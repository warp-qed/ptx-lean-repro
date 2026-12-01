import Frontend

namespace PTX.Tests.SourceLexical
open PTX.Model.Source

theorem decimal_literal : literal "37" = .ok (.integer 37) := by rfl
theorem hexadecimal_literal : literal "0x25" = .ok (.integer 37) := by rfl
theorem uppercase_hex_literal : literal "0X25" = .ok (.integer 37) := by rfl
theorem octal_literal : literal "045" = .ok (.integer 37) := by rfl
theorem binary_literal : literal "0b100101" = .ok (.integer 37) := by rfl
theorem uppercase_binary_literal : literal "0B100101" = .ok (.integer 37) := by rfl
theorem signed_negative_literal : literal "-37" = .ok (.integer (-37)) := by rfl
theorem unsigned_negative_wraps_at_64 :
    literal "-1U" = .ok (.integer 18446744073709551615) := by rfl
theorem negative_unsigned_minimum_preserves_unsigned_type :
    literal "-9223372036854775808" = .ok (.integer 9223372036854775808) := by rfl
theorem largest_unsigned_literal :
    literal "18446744073709551615" = .ok (.integer 18446744073709551615) := by rfl
theorem overflow_is_rejected :
    (literal "18446744073709551616").toOption = none := by rfl
theorem bad_octal_digit_is_rejected : (literal "08").toOption = none := by rfl
theorem empty_hex_is_rejected : (literal "0x").toOption = none := by rfl
theorem empty_binary_is_rejected : (literal "0b").toOption = none := by rfl
theorem empty_literal_is_rejected : (literal "").toOption = none := by rfl
theorem binary32_literal_keeps_exact_bits :
    literal "0f3f800000" = .ok (.binary32 1065353216) := by rfl
theorem short_binary32_is_rejected : (literal "0f1234").toOption = none := by rfl
theorem bad_binary32_digit_is_rejected : (literal "0fzz800000").toOption = none := by rfl

def declarations : List (List String) :=
  [[".reg",".b32","%r","<","3",">"],[".reg",".b64","%rd0"],[".reg",".pred","%p0",",","%p1"]]

def lookup (decls : List (List String)) (name : String) : Except String (Nat × Nat) := do
  let classes ← registerClasses decls
  regInfo classes name

def lookupTyped (decls : List (List String)) (width : Nat) (name : String) : Except String Nat := do
  let classes ← registerClasses decls
  typedRegister classes width name

def declaredNames (decls : List (List String)) : Except String (List String) := do
  let classes ← registerClasses decls
  pure (classes.flatMap RegClass.names)

theorem bank_register_id : lookup declarations "%r2" = .ok (32,2) := by rfl
theorem next_bank_has_distinct_id : lookup declarations "%rd0" = .ok (64,3) := by rfl
theorem predicate_comma_list_ids : lookup declarations "%p1" = .ok (1,5) := by rfl
theorem exact_declared_names :
    declaredNames declarations = .ok ["%r0","%r1","%r2","%rd0","%p0","%p1"] := by rfl
theorem typed_register_width_kept : lookupTyped declarations 64 "%rd0" = .ok 3 := by rfl
theorem wrong_width_is_rejected : (lookupTyped declarations 32 "%rd0").toOption = none := by rfl
theorem undeclared_register_is_rejected : (lookup declarations "%r3").toOption = none := by rfl
theorem noncanonical_bank_index_is_not_an_alias :
    (lookup declarations "%r02").toOption = none := by rfl
theorem bank_and_scalar_overlap_is_rejected :
    (declaredNames [[".reg",".b32","%r","<","3",">"],[".reg",".b32","%r1"]]).toOption = none := by rfl
theorem duplicate_scalar_is_rejected :
    (declaredNames [[".reg",".b32","%r0"],[".reg",".b64","%r0"]]).toOption = none := by rfl
theorem empty_bank_is_rejected :
    (declaredNames [[".reg",".b32","%r","<","0",">"]]).toOption = none := by rfl
theorem bank_accepts_hexadecimal_count :
    declaredNames [[".reg",".b32","%r","<","0x3",">"]] = .ok ["%r0","%r1","%r2"] := by rfl
theorem scalar_name_need_not_have_numeric_suffix :
    lookup [[".reg",".b64","%address"]] "%address" = .ok (64,0) := by rfl
theorem ambiguous_register_lookup_is_rejected :
    (regInfo [⟨"%r0".toList,0,32⟩,⟨"%r0".toList,0,64⟩] "%r0").toOption = none := by rfl

end PTX.Tests.SourceLexical
