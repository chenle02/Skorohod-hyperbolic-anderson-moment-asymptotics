<p align="center"><img src="../docs/assets/logo.svg" width="120" alt="Series mark: the Skorohod integral symbol delta, whose tail becomes a growing wave"></p>

# Lean companion to the colored-noise hyperbolic Anderson model paper

This Lean 4 package formalises selected deductions for the one-dimensional hyperbolic Anderson model in the Skorohod regime. Examples include the scaling of the ordered wave kernel, the normalized Gaussian convolution, and the transfer of a uniform normalized rate to joint scaling in time and moment order.

## Paper and coverage

Raluca M. Balan, Le Chen and Jinxin Wang, *Exact super-exponential moment growth for the one-dimensional hyperbolic Anderson model: Skorohod regime*. [arXiv:2611.37647v1](https://arxiv.org/abs/2611.37647v1) · [PDF](https://arxiv.org/pdf/2611.37647v1) · [Version 1 checksums](../manuscript/README.md)

The coverage map gives the verdict, Lean declaration and hypotheses for each numbered result and display. [Coverage map](COVERAGE.md)

## Theorem 1.1

[`theoremOneOne'''''`](SWEExactMomentsR6/WaveTheoremOneOneSecondMomentLower.lean#L18) concerns the one-dimensional colored-noise model with constant initial displacement one and zero initial velocity. Assume α and β are in (0,1) and the model satisfies the seven premises below. Write κ = 3−α, δ = 4−α−β, s = δ/κ, and tₚ = (p−1)^(1/δ)t. For intensity θ > 0 and position x, let m be the Lᵖ norm of the physical endpoint at time t and let M be its raw moment, the integral of |u|ᵖ over the probability space.

The constant D is the supremum, over nonnegative smooth compactly supported feature controls f, of Φ(V_f) minus half the squared weighted L² norm of f. Here V_f is the Gaussian feature potential, and Φ integrates the square root of the spatial Rayleigh supremum over unit time as in (1.12)–(1.14). Lean proves that the objective range is nonempty and bounded above and that D is strictly positive.

- **(1.9).** The logarithm of m divided by tₚ^s tends to θ^(1/κ)D as tₚ tends to infinity jointly over real p ≥ 2 and t > 0. For each error tolerance a single positive threshold works for all such pairs.
- **(1.10).** For every fixed t > 0, the logarithm of M divided by p^(1+1/κ) tends to θ^(1/κ)t^s D as p tends to infinity.
- **(1.11).** For every fixed real p ≥ 2, the logarithm of M divided by t^s tends to p(p−1)^(1/κ)θ^(1/κ)D as t tends to infinity.

The result is conditional on the seven premises listed here. It supplies the proved second-moment lower bound to [`theoremOneOne''''`](SWEExactMomentsR6/WaveTheoremOneOneDeterministicGrowth.lean#L18), the eight-premise form. The [nine-premise form](SWEExactMomentsR6/WaveTheoremOneOnePairingEstimates.lean#L17), [12-premise form](SWEExactMomentsR6/WaveTheoremOneOneCutoffNorms.lean#L17) and [13-premise form](SWEExactMomentsR6/WaveTheoremOneOne.lean#L148) remain available. The stochastic variables and Wiener maps are supplied as model data. Construction of the Skorohod solution is outside the formal scope.

Lean proves the specialized second-moment lower bound [`balanConusSecondMomentLower`](SWEExactMomentsR6/BalanConusSecondMomentLower.lean#L21) for dimension one, 0 < α, β < 1, initial data (1,0), and intensity θ = H(2H−1) with H = 1−β/2. The proof uses the ordered pairing series and the three model premises `RescalingLaw`, `AttenuatedChaosExpansion` and `WienerIsometry`. Balan–Conus Theorem 7.2 is the historical reference for this parameter case. The formal result is limited to this specialized estimate, proved by the direct pairing argument.

The colored-noise paper’s Theorem 4.7 is proved with C∞ spatial sections by `deterministicWaveGrowth` [SWEExactMomentsR6/DeterministicWaveGrowthProof.lean:258](SWEExactMomentsR6/DeterministicWaveGrowthProof.lean#L258). Theorem 1.1(i) and (ii) of the [deterministic note](https://arxiv.org/abs/2611.38873v1) are proved with C¹ sections by `deterministicWaveEndpoint_tendsto_phi` [SWEExactMomentsR6/DeterministicWaveGrowthProof.lean:271](SWEExactMomentsR6/DeterministicWaveGrowthProof.lean#L271) and `deterministicWaveEndpoint_uniformUpper` [SWEExactMomentsR6/DeterministicWaveUniformUpper.lean:271](SWEExactMomentsR6/DeterministicWaveUniformUpper.lean#L271).

| Named premise | Source and content |
|---|---|
| `SWEColored.WaveMomentModel.RescalingLaw` [SWEExactMomentsR6/WaveMomentModel.lean:45](SWEExactMomentsR6/WaveMomentModel.lean#L45) | Lemma 3.1. Equality in law with the attenuated rescaled endpoint. |
| `SWEColored.WaveMomentModel.ExtendedMomentComparison` [SWEExactMomentsR6/WaveMomentModel.lean:52](SWEExactMomentsR6/WaveMomentModel.lean#L52) | (1.15), Lê comparison. Extended-norm comparison with the second moment at increased intensity. |
| `SWEColored.WaveMomentModel.AttenuatedChaosExpansion` [SWEExactMomentsR6/WaveEndpointChaos.lean:32](SWEExactMomentsR6/WaveEndpointChaos.lean#L32) | (3.12) and (7.2). Attenuated endpoint expansion in L² with the transported ordered kernels. |
| `SWEColored.WaveMomentModel.IsonormalLaws` [SWEExactMomentsR6/WaveMomentModel.lean:74](SWEExactMomentsR6/WaveMomentModel.lean#L74) | Lemma 4.1. Isonormal Gaussian laws on the feature space. |
| `SWEColored.WaveMomentModel.WienerIsometry` [SWEExactMomentsR6/WaveMomentModel.lean:155](SWEExactMomentsR6/WaveMomentModel.lean#L155) | Nualart (2006), §1.1.2(iii). Multiple Wiener integral isometry and cross-degree orthogonality. |
| `SWEColored.WaveMomentModel.WickExpansion` [SWEExactMomentsR6/WaveMomentModel.lean:197](SWEExactMomentsR6/WaveMomentModel.lean#L197) | (7.1). Wick exponential expansion in L². |
| `SWEColored.FixedCutoffUpper` [SWEExactMomentsR6/WaveCutoffControls.lean:231](SWEExactMomentsR6/WaveCutoffControls.lean#L231) | Theorem 5.2. Fixed-cutoff upper bound in pairing-series form. |

### Proved intermediates

Lean proves the exact cutoff derivative norm in Lemma 5.3 and (5.2), the chain-deletion inequality (5.9), and covariance-series subadditivity in Lemma 5.14. It proves both rough moment inequalities in Lemma 5.15 and (5.11), the full-to-cutoff logarithmic split (5.13), and the four-term discarded-tail estimate (5.14). The proof also derives (3.5) at (1,0), (7.3), the deterministic control pairing, Hypothesis A for the full and cutoff feature potentials (Lemmas 7.1 and 5.12), and the comparison D_N ≤ D. It proves the upper and lower bounds of Theorems 5.1, 6.1 and 7.2 from the named premises, including a uniform lower threshold. The rough upper estimate bounds the objective range and the specialized second-moment lower bound yields strict positivity.

## Build and check

Use the Lean toolchain in `lean-toolchain` (4.35.0) and the exact dependency revisions in `lake-manifest.json`. The Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Import `SWECompanion` for the full library, or import the module containing the declaration you need.

## Trust and axioms

`AxiomCheck.lean` prints the transitive axioms of the declarations cited in the coverage map. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`. A successful build gives Lean proof checking for the statements as encoded. The coverage map records the extra analytic or stochastic inputs needed to apply those statements to the paper.

The `Audit/` and `comparator/` directories contain retained statement-comparison fixtures. Challenge files contain intentional placeholders and are outside the default library build. A Comparator run is separate from the library build and the axiom check.

## Acknowledgments and attribution

The project has used [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([concept DOI](https://doi.org/10.5281/zenodo.23272098)) in its development and verification workflow. AI coding assistants contributed to the Lean development and documentation.

The Lean companion is licensed under [Apache-2.0](LICENSE).

For software attribution and licensing see [CITATION.cff](CITATION.cff), [NOTICE](NOTICE.md), and [LICENSE](LICENSE).
