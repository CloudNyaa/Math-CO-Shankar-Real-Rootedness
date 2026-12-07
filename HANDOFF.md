# Research handoff

Source: [CloudNyaa/MATH at 6817d29ad87a68e9e4b3b37446a4491068d6d949](https://github.com/CloudNyaa/MATH/tree/6817d29ad87a68e9e4b3b37446a4491068d6d949/math.CO/shankar-real-rootedness). Verified Lean revision: `d6f6abe032ad31a4120049ad36227cd5927ce239`. The [original verification run](https://github.com/CloudNyaa/MATH/actions/runs/47870815024) was re-read during the transfer: all 12 module jobs succeeded, and the actual final audit log reports only `propext`, `Classical.choice`, and `Quot.sound` for the original conjecture, literal-paper theorem and strengthened results.

The standalone archive preserves 33 identified project files, including the mathematical manuscript, twelve Lean modules, three pinned build configuration files, four diagnostic scripts and historical audit records. All 20 scientific payload blob identifiers in [ARTIFACTS.json](ARTIFACTS.json) matched the inspected source revision. README provenance and review navigation were adapted; mathematical sources and scripts were not intentionally modified. The parent monorepository remains intact. See [transfer manifest](TRANSFER-MANIFEST.json).

## Publication gates

- Formal result: previous source-revision verification complete. A standalone replay is separate evidence.
- Manuscript: revised review-draft source preserved; PDF compilation and visual inspection are not implied by the transfer.
- Priority: bounded search found no confirmed earlier matching proof; competing full texts and independent human review remain outstanding.
- Attribution and licence: not assigned. See [AI disclosure](AI-DISCLOSURE.md).
- DOI and submission: not performed. GitHub timestamps record public availability, not a definitive priority determination.

Start with [README](README.md), [reproduction instructions](REPRODUCE.md), [formal audit](records/2026-12-08-statement-audit.md), and [review questions](REVIEW.md). The original commit history and verification links are retained in the source repository.
