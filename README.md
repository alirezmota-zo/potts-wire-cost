# Three phase transitions, one cubic

**Revision of 26 December 2026.** The two equalities in the common-inventory dual formula now occupy separate lines. The common purchase, branch-dependent maps and subexponential sum are unchanged.

**Wire cost and latent heat in arithmetic tensor geometry**

Ali Reza Motavalli · Independent researcher · 26 December 2026 · [ORCID 0009-0002-7640-125X](https://orcid.org/0009-0002-7640-125X)

[Current preprint](potts_wire_cost.pdf) · [LaTeX source](potts_wire_cost.tex) · [Reproducibility archive](potts_wire_cost_supplement.zip) · [Verification scope](verification.txt) · [SHA-256 manifest](SHA256SUMS)

## Main results

Four parties at the corners of a unit square share a colouring of a growing square lattice. Two neighbours share one more label for every monochromatic edge. How much additional wire is needed when the tolerated squared error decays faster?

Theorem 3.2 determines the exact largest branch cost as a transform of the Potts pressure, permitting subexponentially many branches and simultaneous Frobenius and divisible errors. In Theorem 4.1, all branch maps must instead use a common geometric wire inventory. The exact optimum is the pressure at the mass temperature plus the maximum feasible entropy. One fixed square inventory achieves it, and the price of the common pattern is strictly greater for every positive error exponent when q>4. This is an algebraic sum-of-local-images model, not physical concurrent reuse of a quantum resource.

Theorem 5.2 and Theorem 5.3 identify the full supporting-line contact intervals in both models, with a broader critical alphabet range for the common inventory. When each extra label has 2(1+√q) values, the horizontal interval width W_q equals the latent heat per lattice site at unit coupling.

| Colours | Extra alphabet | Width, rounded |
| ---: | ---: | ---: |
| 9 | 8 | 0.59966824031394 |
| 49 | 16 | 1.56170097882145 |
| 2209 | 96 | 1.95386301932518 |

Set X=15W_9/8, Y=21W_49/16 and Z=329W_2209/288. Each pair is algebraically independent over the rationals. Together they obey 2XZ²=Y(X²+Y²), which generates the ideal of all rational polynomial relations among them (Theorem 6.2). The colour count recurrence q→(q−2)² squares the theta nome.

## Verification and scope

The pinned Lean 4.28.0 development contains the seven original modules and five new common-inventory modules. All twelve freshly passed strict compilation and native replay, using only standard axioms in the printed checks. The external arithmetic tensor theorem is quoted from its primary source and the finite consequence explicitly checked. The Lean checks cover conditional scalar block bounds, dual separation, contact intervals, theta/independence deductions from explicit inputs, exact integer routing, common entropy dual and strict gap. The actual tensor maps, imported spectral and statistical mechanics results, pressure and tiling arguments, analytic theta identities and input transcendence are written proofs or cited theorems, not all kernel-formalized. See Section 7 and [verification.txt](verification.txt).

Run the original finite checks with Python 3.11+ using the standard library: `python3 -I -B checks.py`. Output reproduced the existing checks.txt byte-for-byte. Lean/Lake configuration and proof sources are in lean/, with portable replay and exact fresh logs in the companion archive. With the pinned dependencies already installed, set LEAN_PATH appropriately and run the provided replay. The LaTeX source builds with Tectonic.

This is a revised unrefereed preprint. It uses the Potts jump formula, theta identities and the transcendence theorem to develop the operational interpretation and common-inventory extension. The former Zenodo deposit was voluntarily withdrawn and is not a current distribution source.

## Contributions and AI assistance

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.**  OpenAI ChatGPT and Codex assisted with mathematical development, formalization, computation and drafting; Google Gemini assisted with mathematical critique and refinement.

## Licence

Copyright 2026 Ali Reza Motavalli. Creative Commons Attribution 4.0 International (CC BY 4.0). External dependencies retain their own licences.

## Revision record

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
