# SPDX-License-Identifier: Apache-2.0
"""Preserve module initializer groups with the pinned tx-verify parser.

The original parser, tokenizer, statement/operand parser and label validation
are reused unchanged. Only module-level initializer groups are made opaque
during its header scan and expanded back to their exact tokens afterward.
No opcode, value, register width or memory semantics is interpreted here.
"""
from parse_ptx import Parser, Token


class ModuleStorageParser(Parser):
    def __init__(self, source):
        super().__init__(source)
        original = self.tokens
        used = {token.text for token in original}
        self.initializer_groups = {}
        result, header = [], []
        depth, index = 0, 0
        pairs = {"{": "}", "[": "]", "(": ")"}
        while index < len(original):
            token = original[index]
            storage_header = (
                any(space in header for space in (".global", ".const"))
                and "=" in header
                and not any(kind in header for kind in (".entry", ".func"))
            )
            if depth == 0 and token.text == "{" and storage_header:
                stack, group = ["}"], ["{"]
                end = index + 1
                while end < len(original) and stack:
                    text = original[end].text
                    group.append(text)
                    if text in pairs:
                        stack.append(pairs[text])
                    elif text in pairs.values():
                        if stack.pop() != text:
                            raise ValueError("unbalanced module initializer delimiters")
                    end += 1
                if stack:
                    raise ValueError("unterminated module initializer")
                serial = len(self.initializer_groups)
                placeholder = f"__PTX_MODULE_INITIALIZER_{serial}__"
                while placeholder in used:
                    placeholder += "_"
                used.add(placeholder)
                self.initializer_groups[placeholder] = group
                result.append(Token(placeholder, token.line))
                index = end
                continue
            result.append(token)
            if token.text == "{":
                depth += 1
                header = []
            elif token.text == "}":
                depth -= 1
                if depth < 0:
                    raise ValueError("unbalanced module scope")
                if depth == 0:
                    header = []
            elif depth == 0:
                if token.text == ";":
                    header = []
                else:
                    header.append(token.text)
            index += 1
        self.tokens = result

    def program(self, source):
        program = super().program(source)
        program.globals = [
            [
                token
                for item in declaration
                for token in self.initializer_groups.get(item, [item])
            ]
            for declaration in program.globals
        ]
        return program


def parse(source):
    return ModuleStorageParser(source).program(source)
