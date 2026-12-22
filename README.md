# Three phase transitions, one cubic

**Wire cost and latent heat in arithmetic tensor geometry**  
Ali Reza Motavalli · Independent researcher · 22 December 2026 · v1

[Preprint](potts_wire_cost.pdf) · [LaTeX source](potts_wire_cost.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25511557) · [GitHub](https://github.com/alirezmota-zo/potts-wire-cost)

## The question

Four parties at the corners of a unit square share a colouring of a growing square lattice. Two neighbours share one more label for every monochromatic edge. How much additional wire is needed when the tolerated squared error decays faster?

Theorem 3.2 expresses the optimal largest branch cost as a transform of the Potts pressure. The model permits subexponentially many branches and simultaneous Frobenius and divisibility errors. Theorem 4.2 identifies a straight segment of the cost curve. When each extra label has $2(1+\sqrt q)$ values, its horizontal width $W_q$ equals the latent heat per lattice site at unit coupling.

| Colours | Extra alphabet | Width, rounded |
| ---: | ---: | ---: |
| 9 | 8 | 0.59966824031394 |
| 49 | 16 | 1.56170097882145 |
| 2209 | 96 | 1.95386301932518 |

Set $X=15W_9/8$, $Y=21W_{49}/16$ and $Z=329W_{2209}/288$. Each pair is algebraically independent over the rationals. Together they obey

$$2XZ^2=Y(X^2+Y^2).$$

This cubic generates the ideal of all rational polynomial relations among them. The colour counts follow $q\mapsto(q-2)^2$, which squares the nome of the theta constant in the latent heat.

## What has been verified

This is a preprint. The project does not claim priority for the theta identities, the Potts jump formula or the algebraic independence theorem. The proposed contribution is the operational interpretation and the deductions for these three wire costs. Section 6 describes the formal boundary.

* [Blocks](lean/Blocks.lean) checks the asymptotic block estimate from explicit scalar spectral bounds and the estimate for each retained energy level.
* [Envelope](lean/Envelope.lean) and [Pressure](lean/Pressure.lean) prove the separation argument, dual formula and interval at the chosen slope from stated counting, construction, mixing and strict convexity inputs.
* [Duplication](lean/Duplication.lean) and [Main](lean/Main.lean) derive the rational normalisations, cubic and independence transfer from explicit system and theta hypotheses. The input structures are named LevelBounds, System and ThetaInputs.
* [Uniqueness](lean/Uniqueness.lean) proves the ideal assertion from the cubic and the independence of the first pair. [ThreeTransitions](lean/ThreeTransitions.lean) combines these results in ThreeWidths.all_relations.

Lean does not formalise the tensor construction, the combinatorial proofs of the level bounds, strict convexity, the statistical mechanics, or the external analytic and transcendence theorems. The paper uses [OpenAI, Theorem 1.1](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), [Vrana and Christandl, Theorem 1](https://arxiv.org/abs/1603.03964), [D’Alimonte, Corollary 1.2 in v2](https://arxiv.org/abs/2612.13690v2) and [Elsner, Kaneko and Tachiya, Theorem 1.1](https://www2.math.kyushu-u.ac.jp/~mkaneko/papers/tachiya_theta.pdf). See the paper for the remaining references.

## Reproduce

In the repository root, run the finite counts and high precision comparisons using Python 3.11 or later with its standard library.

~~~sh
python3 -I -B checks.py
~~~

[Recorded results](checks.txt) include the exact free-box counts and the residuals for the theta, Lucas and arithmetic–geometric mean formulas. Finite computations alone cannot validate an infinite-volume identity.

With Lean and Lake installed through elan, use the pinned toolchain and Mathlib revision.

~~~sh
cd lean
lake update
lake exe cache get
lake build
~~~

The [verification log](verification.txt) records the direct Lean 4.28.0 run with the pinned Mathlib dependencies available locally. The order was Blocks, Pressure, Envelope, Duplication, Uniqueness, Main and ThreeTransitions. The printed axiom checks use only propositional extensionality, classical choice and quotient soundness. External assumptions are explicit parameters of the theorems.

To compile the paper, run the following command from the repository root with Tectonic installed.

~~~sh
tectonic potts_wire_cost.tex
~~~

## Citation and licence

Ali Reza Motavalli (2026), *Three phase transitions, one cubic: wire cost and latent heat in arithmetic tensor geometry*, v1, Zenodo. [doi:10.5281/zenodo.25511557](https://doi.org/10.5281/zenodo.25511557).

© 2026 Ali Reza Motavalli. [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their own licences.

OpenAI Codex assisted with the research, proof development, drafting, formalisation and checks.
