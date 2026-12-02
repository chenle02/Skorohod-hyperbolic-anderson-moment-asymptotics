<p align="center"><img src="docs/assets/logo.svg" width="160" alt="Series mark: the Skorohod integral symbol delta, whose tail becomes a growing wave"></p>

# Moment asymptotics for the hyperbolic Anderson model: Skorohod case

[![arXiv](https://img.shields.io/badge/arXiv-2611.37647v1-b31b1b)](https://arxiv.org/abs/2611.37647v1)
[![Lean](https://img.shields.io/badge/Lean-v4.35.0-153e63)](lean/lean-toolchain)
[![Lean code: Apache-2.0](https://img.shields.io/badge/Lean%20code-Apache--2.0-lightgrey)](lean/LICENSE)
[![Site](https://img.shields.io/badge/site-GitHub%20Pages-153e63)](https://chenle02.github.io/Skorohod-hyperbolic-anderson-moment-asymptotics/)

A series of work by Raluca M. Balan, Le Chen and Jinxin Wang: papers, a Lean companion and the Growing waves video series. They study the one-dimensional stochastic wave equation driven by Gaussian noise correlated in space and time, in the Skorohod regime. The colored-noise paper identifies the sharp constant governing both large-time and high-moment growth. Its proof uses the companion note’s growth estimates for a deterministic wave equation with a time-dependent potential.

> **Skorohod case.** This repository is about the Skorohod (Itô–Wick) solution. The Stratonovich case is treated in Le Chen, *Stratonovich Waves Driven by Space-Time Gaussian Noise* ([arXiv:2611.23014](https://arxiv.org/abs/2611.23014)): [site](https://chenle02.github.io/stratonovich-ham-second-moment/) · [repository](https://github.com/chenle02/stratonovich-ham-second-moment) · [Lean companion](https://github.com/chenle02/stratonovich-ham-second-moment-lean).

[Papers](#papers) · [Lean companion](#lean-companion) · [Growing waves](#growing-waves) · [Site](https://chenle02.github.io/Skorohod-hyperbolic-anderson-moment-asymptotics/) · [Citation and license](#citation-and-license) · [Acknowledgments](#acknowledgments)

## Papers

| Paper | Preprint | Materials |
|---|---|---|
| Exact super-exponential moment growth for the one-dimensional hyperbolic Anderson model: Skorohod regime | [arXiv:2611.37647v1](https://arxiv.org/abs/2611.37647v1) | [PDF](https://arxiv.org/pdf/2611.37647v1) · [Source](https://arxiv.org/src/2611.37647v1) · [Version 1 checksums](manuscript/README.md) |
| Exact exponential growth for one-dimensional wave equations with time-dependent potentials | [arXiv:2611.38873v1](https://arxiv.org/abs/2611.38873v1) | [PDF](https://arxiv.org/pdf/2611.38873v1) · [Source](https://arxiv.org/src/2611.38873v1) · [Version 1 checksums](manuscript/README.md#exact-exponential-growth-for-one-dimensional-wave-equations-with-time-dependent-potentials) |

## Lean companion

> [!IMPORTANT]
> **What is checked.** The Lean theorem [`SWEColored.WaveMomentModel.theoremOneOne'''''`](lean/SWEExactMomentsR6/WaveTheoremOneOneSecondMomentLower.lean#L18) proves Theorem 1.1 of the colored-noise paper **conditional on <!--s:lean.premise_count-->7<!--/s--> named premises**, listed with their sources in [lean/README.md](lean/README.md#theorem-11). For α, β ∈ (0,1) and initial data (1, 0), it defines the constant D concretely as a supremum over controls, proves that the objective range is nonempty and bounded above and that D > 0, and derives the joint limit (1.9) and the raw-moment limits (1.10) and (1.11).
>
> Two results on the deterministic wave equation are proved without named premises: [Theorem 4.7](lean/SWEExactMomentsR6/DeterministicWaveGrowthProof.lean#L258) of the colored-noise paper, and Theorem 1.1 of the [wave note](https://arxiv.org/abs/2611.38873v1), [part (i)](lean/SWEExactMomentsR6/DeterministicWaveGrowthProof.lean#L271) and [part (ii)](lean/SWEExactMomentsR6/DeterministicWaveUniformUpper.lean#L271).
>
> The second-moment lower bound that gives D > 0 is [proved](lean/SWEExactMomentsR6/BalanConusSecondMomentLower.lean#L21) for d = 1, 0 < α, β < 1, initial data (1, 0) and intensity θ = H(2H − 1) with H = 1 − β/2, from three of the premises. This special case replaces the earlier citation of Balan and Conus's Theorem 7.2 as a premise; it is not a formalization of that theorem.
>
> **What is not checked.** The premises are inputs, not theorems. The Lean model takes the stochastic variables and Wiener maps as data. No Skorohod solution is constructed in Lean.

The [coverage map](lean/COVERAGE.md) gives the verdict, Lean declaration and hypotheses for each numbered result and display of the paper. To build, use the pinned toolchain and run `lake exe cache get`, `lake build` and `lake env lean AxiomCheck.lean` in `lean/`; see [lean/README.md](lean/README.md#build-and-check).

The papers are on arXiv; [manuscript/README.md](manuscript/README.md) gives the links and the SHA-256 checksums of the version the Lean companion refers to.

## Growing waves

A video series that grows with the work. Six episodes so far, on the first two papers; new episodes will be added as the series continues. The end cards give the arXiv numbers of both papers, and on-screen erratum cards mark where the narration, recorded from the drafts, quotes a number that differs in the posted versions; each description lists these corrections.

| Episode | Paper | Result or topic |
|---|---|---|
| [<img src="docs/assets/thumbs/ep01.jpg" width="160" alt="Episode 1: Waves that grow">](https://www.youtube.com/watch?v=PRw3zq2mPP0)<br>[1. Waves that grow](https://www.youtube.com/watch?v=PRw3zq2mPP0) | Wave note | Constant potentials and the spectral growth rate for a time-independent potential. |
| [<img src="docs/assets/thumbs/ep02.jpg" width="160" alt="Episode 2: A potential that moves">](https://www.youtube.com/watch?v=e3IJmAvhNFE)<br>[2. A potential that moves](https://www.youtube.com/watch?v=e3IJmAvhNFE) | Wave note | The large-speed limit for a time-dependent potential and the uniform upper estimate. |
| [<img src="docs/assets/thumbs/ep03.jpg" width="160" alt="Episode 3: Two bounds">](https://www.youtube.com/watch?v=w4qY-M-YPm0)<br>[3. Two bounds](https://www.youtube.com/watch?v=w4qY-M-YPm0) | Wave note | The upper and lower bounds that prove the deterministic growth rate. |
| [<img src="docs/assets/thumbs/ep04.jpg" width="160" alt="Episode 4: The random wave">](https://www.youtube.com/watch?v=_CB7JKPBAQs)<br>[4. The random wave](https://www.youtube.com/watch?v=_CB7JKPBAQs) | Colored-noise paper | The stochastic wave equation, its chaos expansion and the sharp-constant question. |
| [<img src="docs/assets/thumbs/ep05.jpg" width="160" alt="Episode 5: Noise to a wave">](https://www.youtube.com/watch?v=ekRb-ryS-pA)<br>[5. Noise to a wave](https://www.youtube.com/watch?v=ekRb-ryS-pA) | Colored-noise paper | Rescaling, moment comparison and the use of deterministic waves to identify the variational constant. |
| [<img src="docs/assets/thumbs/ep06.jpg" width="160" alt="Episode 6: One limit">](https://www.youtube.com/watch?v=qvWHiT78z78)<br>[6. One limit](https://www.youtube.com/watch?v=qvWHiT78z78) | Colored-noise paper | The joint limit, its fixed-order and fixed-time consequences, and comparison with time-independent noise. |

[Episode descriptions and captions](episodes/README.md)

## Citation and license

Cite the colored-noise paper as given in [CITATION.cff](CITATION.cff), and the Lean companion as given in [lean/CITATION.cff](lean/CITATION.cff), recording the exact commit you used. The [site](https://chenle02.github.io/Skorohod-hyperbolic-anderson-moment-asymptotics/cite.html) gives a BibTeX entry.

The Lean companion is licensed under [Apache-2.0](lean/LICENSE). The website, the repository text, and the video descriptions and captions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see [LICENSE.md](LICENSE.md). For coding agents, [llms.txt](llms.txt) lists the authoritative files.

## Acknowledgments

Jinxin Wang thanks the Department of Mathematics and Statistics at Auburn University for its hospitality during his research visit. Le Chen thanks OpenAI for providing access to its AI tools through the ChatGPT for Academic Researchers program.

**Funding.** Raluca M. Balan was supported by a grant from the Natural Sciences and Engineering Research Council of Canada. Le Chen was partially supported by the National Science Foundation through CAREER award DMS-2443823 and by the Simons Foundation through award MPS-TSM-00959981. A Mitacs Globalink Research Award Abroad (IT52612) supported Jinxin Wang's visit to Auburn University.

**Tools.** The Lean companion, the website and the Growing waves videos were prepared with the help of Amy, Le Chen's AI system. The Lean development and verification used [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([DOI 10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098)).
