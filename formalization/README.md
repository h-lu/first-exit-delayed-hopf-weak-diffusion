# Delayed Hopf first exit — Lean 4 formalization

This project aligns ten frozen target declarations with Haibo Lu’s [paper](../paper/paper.pdf), *First exit in delayed Hopf bifurcation with weak complex diffusion*, 45-page edition, [Zenodo DOI 10.5281/zenodo.25708979](https://doi.org/10.5281/zenodo.25708979), paper source fixed at [56d3d5a](https://github.com/h-lu/first-exit-delayed-hopf-weak-diffusion/tree/56d3d5a317e4ee9f1cdbcab34b7c8579e749e010).

The PDE, data, first-hitting times, estimates and observable definitions are fixed in the individual Challenge modules. Every corresponding Solution theorem was elaborated locally with its exact reviewed type and only the three standard axioms. The repaired source snapshot preserves all ten frozen Challenges, exact theorem statements, and complete target theorem proof texts; shared declaration blocks were reorganized into separate modules, and four internal proof steps were made more explicit without changing their types. Official mechanical verification is tracked by [GitHub Actions](https://github.com/h-lu/first-exit-delayed-hopf-weak-diffusion/actions/workflows/lean.yml); local checking does not itself establish official acceptance.

## Theorem map

| Mathematical component | Proof-side declaration | Frozen challenge | Solution |
| --- | --- | --- | --- |
| Leading nonlinear first exits (Theorem 1.1) | `DelayedHopf.nonlinearExits` | [Leading](HopfChallenges/Leading.lean) | [Leading](HopfSolutions/Leading.lean) |
| Linear comparison (Proposition 2.4) | `DelayedHopf.linearExits` | [Linear](HopfChallenges/Linear.lean) | [Linear](HopfSolutions/Linear.lean) |
| Incident bands (Proposition 2.2) | `DelayedHopf.incidentBands` | [Entrance](HopfChallenges/Entrance.lean) | [Entrance](HopfSolutions/Entrance.lean) |
| Carrier singularities | `DelayedHopf.carrierSingularity` | [Singularity](HopfChallenges/Singularity.lean) | [Singularity](HopfSolutions/Singularity.lean) |
| Complex passage | `DelayedHopf.complexPassage` | [Passage](HopfChallenges/Passage.lean) | [Passage](HopfSolutions/Passage.lean) |
| Diffusion arc | `DelayedHopf.diffusionArc` | [Arc](HopfChallenges/Arc.lean) | [Arc](HopfSolutions/Arc.lean) |
| Outgoing signal | `DelayedHopf.outgoingSignal` | [Radiation](HopfChallenges/Radiation.lean) | [Radiation](HopfSolutions/Radiation.lean) |
| Transfer law | `DelayedHopf.transfer` | [Transfer](HopfChallenges/Transfer.lean) | [Transfer](HopfSolutions/Transfer.lean) |
| Saturation | `DelayedHopf.saturation` | [Saturation](HopfChallenges/Saturation.lean) | [Saturation](HopfSolutions/Saturation.lean) |
| Refined first exits (Theorem 8.1) | `DelayedHopf.refinedExits` | [Resolved](HopfChallenges/Resolved.lean) | [Resolved](HopfSolutions/Resolved.lean) |

[Statement map](STATEMENT-MAP.tsv) gives precise paper labels, pages, TeX line ranges and Lean declaration locations; [proof map](PROOF-MAP.tsv) and [proof paths](PROOF-PATHS.tsv) identify supporting Lean declarations and their dependency paths.

## Build and verification

The exact toolchain and dependency versions are in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). From this directory:

```sh
sha256sum -c SOURCE.sha256
lake exe cache get
lake build HopfChallenges.Linear HopfSolutions.Linear
```

Replace `Linear` by another group to build the corresponding Challenge and Solution. Their identical theorem names are intentionally checked in separate Lean environments; do not import both into one verification module. Build each configured Solution as its own root; some Solution pairs have incompatible generated auxiliary proof names despite identical mathematical definitions. The [comparator configurations](comparators/) specify the ten official checks, each with its own metadata. The official workflow uses the full Palomar standard profile and is pinned to one verifier commit. The complete formalization is substantial, so full verification can take time. The unpublished entry-point probe is outside this theorem set.

The initial official run detected differences in automatically extracted auxiliary proof names and one resource failure. Local comparisons of all ten repaired groups passed; these are not official verdicts. The [repair and verification note](../CI-REPAIR.md) records the scope, and the workflow’s own reports determine which checks pass. There has been no registry submission.

Original Lean code is Apache-2.0; the article retains its existing CC BY 4.0 license. See the [license scope](../LICENSE-SCOPE.md) and [third-party notices](third-party-licenses/).
