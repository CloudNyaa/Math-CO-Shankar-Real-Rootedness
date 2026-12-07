# Standalone archive evidence — 2026-12-08

## Transfer

The initial full import is [4396acf4f9b48ce30edca6d96ffce997e7a8abf7](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/commit/4396acf4f9b48ce30edca6d96ffce997e7a8abf7). The imported tree has 33 identified project files plus three standalone archive files. The 20 scientific payloads in [ARTIFACTS.json](../ARTIFACTS.json) were fetched from the destination at that commit and every Git blob SHA-1 matched the source inventory: 12 Lean modules, 3 build configuration files, 4 Python scripts and 1 manuscript. This is an exact byte identity check, not a new Lean execution.

## Additional source CI evidence

The latest source revision `6817d29ad87a68e9e4b3b37446a4491068d6d949` also has two successful push runs:
- [Shankar Lean research](https://github.com/CloudNyaa/MATH/actions/runs/47873054375): workflow completed successfully.
- [Research review](https://github.com/CloudNyaa/MATH/actions/runs/47873054334): all five jobs succeeded, including the Shankar manuscript and finite diagnostics jobs.

The [revised manuscript job](https://github.com/CloudNyaa/MATH/actions/runs/47873054334/job/146817412513) executed two pdflatex passes and uploaded the [PDF ZIP artifact](https://github.com/CloudNyaa/MATH/actions/runs/47873054334/artifacts/16084290779), containing the review PDF, build logs, checksum and source revision. The artifact was available at the time of this audit. PDF visual inspection remains pending; the artifact is not a permanent archive or an author-approved publication.

## Standalone CI

[Workflow commit 54a7f511](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/commit/54a7f5117298801a0416f9875d3c05ba09b8c170) adapts the verified source workflow to the standalone layout and adds scientific payload integrity checks, finite diagnostics and a manuscript build. [Initial standalone run](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47880274807) was in progress at the time of this record. Do not treat the new run as passed until its actual result is checked.

## Remaining publication gates

Independent mathematical review, priority comparison with inaccessible competing full texts, visual manuscript inspection, maintainer attribution and licence decisions remain open. No release, Zenodo DOI, formal submission, or author correspondence was performed as part of this handoff.
