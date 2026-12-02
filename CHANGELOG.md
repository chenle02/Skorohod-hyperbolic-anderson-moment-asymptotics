# Changelog

This file records notable changes to *Moment Asymptotics for the Hyperbolic Anderson Model: Skorohod Case*: the papers, the Growing waves video series, the website and the Lean companion. Versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html) and entries follow [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

## [1.2.0] - 2026-12-02

### Added

- The Lean companion proves the second-moment lower bound that gives D > 0, which was a named premise before. `SWEColored.WaveMomentModel.balanConusSecondMomentLower` proves it for d = 1, 0 < α, β < 1, initial data (1, 0) and intensity θ = H(2H − 1) with H = 1 − β/2, from the premises `RescalingLaw`, `AttenuatedChaosExpansion` and `WienerIsometry`. Earlier versions cited Theorem 7.2 of Balan and Conus for this bound; the Lean proof covers only this special case and does not formalize their theorem or method. [Lean companion](lean/README.md)
- `SWEColored.WaveMomentModel.theoremOneOne'''''` proves Theorem 1.1 of arXiv:2611.37647v1 conditional on 7 named premises, with the same constant D and the same conclusions as the 8-premise form. The forms with 8, 9, 12 and 13 premises keep their statements.

### Changed

- The README, the website and `llms.txt` describe the 7-premise theorem. The coverage map's counts are unchanged.

## [1.1.0] - 2026-12-02

### Added

- The Lean companion proves the growth theorem for the deterministic wave equation, which was a named premise before. [Lean companion](lean/README.md)
  - `SWEColored.deterministicWaveGrowth` proves Theorem 4.7 of arXiv:2611.37647v1, for potentials that are infinitely differentiable in space, as in that paper.
  - `SWEColored.deterministicWaveEndpoint_tendsto_phi` and `SWEColored.deterministicWaveEndpoint_uniformUpper` prove Theorem 1.1(i) and (ii) of arXiv:2611.38873v1, for potentials that are continuously differentiable in space.
- `SWEColored.WaveMomentModel.theoremOneOne''''` proves Theorem 1.1 of arXiv:2611.37647v1 conditional on 8 named premises, with the same constant D and the same conclusions as the 9-premise form. The forms with 9, 12 and 13 premises keep their statements.

### Changed

- The coverage map now classifies the 102 rows as 17 formalised as stated, 9 in an equivalent form, 11 conditional proofs, 5 named premises, 1 weaker, 21 partly and 38 not formalised. [Coverage map](lean/COVERAGE.md)
- The README, the website and `llms.txt` describe the 8-premise theorem and the results on the deterministic wave equation.

## [1.0.1] - 2026-12-01

### Changed

- The six Growing waves episodes now link to new versions on YouTube: the end cards give the arXiv numbers of both papers, and on-screen erratum cards mark the places where the narration, recorded from the drafts, quotes a number or a remark that differs in the posted versions. Each episode description lists these corrections. Shorter YouTube titles, "… · Growing waves (Skorohod case), ep. N". The earlier versions stay reachable by their old links. [Episode index](episodes/README.md)

### Added

- Episode thumbnails on the website's Episodes page and in the README, self-hosted (640×360), each linking to its video.

## [1.0.0] - 2026-12-01

### Added

- Links to the two papers on arXiv, with the SHA-256 checksums of the versions the Lean companion cites: *Exact super-exponential moment growth for the one-dimensional hyperbolic Anderson model: Skorohod regime* ([arXiv:2611.37647v1](https://arxiv.org/abs/2611.37647v1)) and *Exact exponential growth for one-dimensional wave equations with time-dependent potentials* ([arXiv:2611.38873v1](https://arxiv.org/abs/2611.38873v1)). [Manuscripts](manuscript/README.md)
- The first six episodes of *Growing waves*, a video series that grows with the work, with descriptions and captions. [Episode index](episodes/README.md)
- The website ([`docs/`](docs/)) and an entry point for coding agents ([`llms.txt`](llms.txt)).
- The Lean companion, under Apache-2.0. [Lean companion](lean/README.md) · [License](lean/LICENSE)
  - `SWEColored.WaveMomentModel.theoremOneOne'''` proves Theorem 1.1 of arXiv:2611.37647v1 conditional on 9 named premises. It defines the constant D concretely, proves 0 < D and that the objective range is bounded above, and derives the joint limit (1.9) with one threshold for all moment orders p ≥ 2 and times t > 0, and the raw-moment limits (1.10) and (1.11). The Lean model takes the stochastic variables and Wiener maps as data; no Skorohod solution is constructed in Lean.
  - Proved in Lean along the way, among others: Lemma 5.3 and (5.2), (5.9), Lemma 5.14, Lemma 5.15 and (5.11), (5.13) and (5.14), Theorems 5.1, 6.1 and 7.2 (from the premises), and Lemmas 5.12 and 7.1.
  - The coverage map classifies 102 numbered rows: 14 formalised as stated, 7 in an equivalent form, 11 conditional proofs, 5 named premises, 1 weaker, 19 partly and 45 not formalised. [Coverage map](lean/COVERAGE.md)
- A link to Le Chen's separate work on the Stratonovich case: *Stratonovich Waves Driven by Space-Time Gaussian Noise* ([arXiv:2611.23014](https://arxiv.org/abs/2611.23014)).
- Licences: Apache-2.0 for the Lean code; CC BY 4.0 for the website, the repository text and the video descriptions and captions. [LICENSE.md](LICENSE.md)

[Unreleased]: https://github.com/chenle02/Skorohod-hyperbolic-anderson-moment-asymptotics/compare/v1.2.0...main
[1.2.0]: https://github.com/chenle02/Skorohod-hyperbolic-anderson-moment-asymptotics/compare/v1.1.0...v1.2.0
[1.1.0]: https://github.com/chenle02/Skorohod-hyperbolic-anderson-moment-asymptotics/compare/v1.0.1...v1.1.0
[1.0.1]: https://github.com/chenle02/Skorohod-hyperbolic-anderson-moment-asymptotics/compare/v1.0.0...v1.0.1
[1.0.0]: https://github.com/chenle02/Skorohod-hyperbolic-anderson-moment-asymptotics/releases/tag/v1.0.0
