# Software deposit preparation (separate from the paper)

The repository is presented as a mathematical research manuscript. Its accompanying executable Lean formalization and Python verification scripts are a distinct research-software archival object; the proposed Zenodo software record should preserve these files **and the complete manuscript**. The software resource type does not change the mathematical claims or exempt this deposit from Zenodo's policies.

## Proposed metadata

- Title: **Real-rootedness of a descent polynomial of restricted lattice words: A proof of Shankar's Conjecture 9.1**
- Resource type: Software
- Proposed version: 1.0.0 (not released)
- Related work: [Shankar's original preprint, v2](https://arxiv.org/abs/2608.30002v2), relation References; do not reuse its DOI for this distinct object.
- Creator: CloudNya (the maintainer's designated public research name). ChatGPT is not a creator; see the contribution disclosure.
- Licence: Apache-2.0 (approved by CloudNya); see [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for scope and third-party rights.
- DOI: not assigned.

The [root Zenodo metadata](../.zenodo.json) and [citation metadata](../CITATION.cff) name CloudNya. The licence is Apache-2.0, recorded in both metadata files. Earlier examples are historical. For GitHub archiving it takes precedence over `CITATION.cff`; see [official documentation](https://help.zenodo.org/docs/github/describe-software/zenodo-json/). Keep the paper-first repository presentation.

## Eligibility and responsibility

Read [Zenodo's generative AI policy](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors). The policy applies to software and papers alike and requires a verifiable basis in human-conducted research, appropriate disclosure and accountable creators. The present project reports an autonomous-AI mathematics experiment and an actually executed formal verification, but its substantive proof was AI-generated. Eligibility is not established merely by labelling it software or by passing Lean. Do not misrepresent human mathematical contributions; seek Zenodo support clarification about this research method before deposit if eligibility is uncertain.

## Freeze and deposit

1. Keep the complete paper, TeX source, Lean modules, lockfile, scripts and verification evidence together. Include the compiled PDF itself in the deposit; an expiring Actions link is not archival evidence. The [archival PDF](../paper/paper.pdf) bears CloudNya's name and is tracked with [its build evidence](../records/attributed-manuscript/) at commit `f1c57448bedbace4140beb4ea05e2e92ad9b4443`, built from the integrated source revision `300448def2e0fd066ca794e5b5368883a0aa3249`. The preceding three-party manuscript and its original build records remain in the pre-merge main history at `88da816f6016d17ad43afd9aa08d0495c758f9d1`. The original unattributed PDF remains in commit `0bd0472d3c05248b207128ad8136399a59fff922`. See [release checklist](RELEASE-CHECKLIST.md).
2. Retain the approved licence and contribution disclosure; verify Zenodo's acceptance and record metadata after release.
3. Either deposit the complete research package manually as Software, or [enable this repository](https://help.zenodo.org/docs/github/enable-repository/) in Zenodo and create a versioned GitHub release with completed metadata. Confirm the archived files actually include the manuscript PDF, or include it by manual deposit. Avoid depositing the same object twice.
4. If manually depositing, use [Reserve a DOI](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/) if needed, and publish only once the record is ready. A reserved but unpublished DOI is not equivalent to an archived public record.
5. After publication, verify the version-specific DOI and its contents and use that DOI when contacting the original author. Later material changes should receive a new version. A DOI is evidence of availability and provenance, not a legal monopoly on mathematical ideas or a guarantee of priority.

The [original source](../HANDOFF.md), exact scientific payload inventory and verification record remain preserved. CloudNya is the designated creator. Apache-2.0 is approved. GitHub publication and DOI issuance must be checked against the actual records; no formal submission is claimed.
