# Public organization mirror — maintainer configuration

This page is for maintainers. Readers obtain code and evidence from [warp-qed/ptx-lean-repro](https://github.com/warp-qed/ptx-lean-repro); no access to the development source is required.

`xzx157/ptx-lean-repro` is the only development source. `warp-qed/ptx-lean-repro` is a public display mirror. Develop, commit and push only in the personal repository. All commits reachable from main become public, including deleted files in earlier commits; review sensitive changes before pushing.

## Credential setup

1. After the empty public target exists, open GitHub account Settings > Developer settings > Personal access tokens > Fine-grained tokens.
2. Select resource owner `warp-qed` and repository access **Only select repositories > ptx-lean-repro**. Use an expiry date.
3. Grant **Contents: Read and write**. Mirroring also carries `.github/workflows/publish.yml`, so creating or updating workflow files requires **Workflows: Read and write**. Metadata read is automatic. Do not grant unrelated permissions. Obtain organization approval if requested.
4. In the **personal source** repository, open Settings > Secrets and variables > Actions > New repository secret. Name it `ORG_MIRROR_TOKEN`; enter the token only in GitHub's secret-value field. Do not paste it into chat, source files, command arguments or logs.
5. Open source Actions > Publish organization mirror > Run workflow > main. Check the run summary and compare the two main commit SHAs.

GitHub documents workflow permissions in [repository contents permissions](https://docs.github.com/en/rest/repos/contents#create-or-update-file-contents).

## Daily use

```bash
git push origin main
```

The workflow checks out the latest main with complete history and pushes exactly `HEAD:refs/heads/main`. It does not push tags or experimental branches. Runs are serialized. The mirrored workflow skips its publishing job in the organization repository. Issues, pull requests, wiki and releases are outside this sync.

The destination must be public. Existing destination main must be an ancestor of source main; divergence stops the run. No force push or history rewriting is used. Do not edit or develop in the organization mirror. If synchronization fails, check the source Actions error, token expiry/approval/permissions and destination branch rules; after correcting the cause, rerun the workflow.
