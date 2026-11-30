# All equality cases of the Alexandrov–Fenchel inequality for arbitrary compact convex bodies

Paper: *All equality cases of the Alexandrov–Fenchel inequality for arbitrary compact convex bodies* ([doi:10.5281/zenodo.24700033](https://doi.org/10.5281/zenodo.24700033)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of the paper's main results, Theorems 1 and 2 and the Corollary. For arbitrary nonempty compact convex bodies in every dimension n ≥ 2, equality in the Alexandrov–Fenchel inequality holds exactly at zero mixed pairing or when the support functions agree, up to dilation, translation and degenerate-pair corrections, on the support of the mixed area measure with the unit ball. Schneider's support conjecture holds for triples in dimension four and for a ball and three bodies in dimension five.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it restates the main results with explicit quantifiers and prints the axioms used by each theorem in the table below. To replay every module's proofs in the Lean kernel after the build, run `lake env leanchecker -v AFEquality`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

All declarations are in the namespace `AFEquality`.

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| §1, mixed volume as the polarization of volume | `mixedVolume`, `afVolume` | `AFEquality/MixedVolume.lean`, `AFEquality/Statements.lean` |
| §1, mixed area measure and its defining integral | `mixedAreaMeasure`, `mixedAreaMeasure_represents` | `AFEquality/FacetInduction.lean` |
| §1, degenerate pairs and the equality condition | `DegeneratePair`, `EqualityOn` | `AFEquality/Statements.lean` |
| §1, the Alexandrov–Fenchel inequality for arbitrary bodies | `alexandrov_fenchel` | `AFEquality/OrdinaryInequality.lean` |
| Theorem 1 | `alexandrov_fenchel_equality_iff`, `supported_classification` | `AFEquality/EqualityCases.lean` |
| §4, positive mixed Monge–Ampère mass near extreme points in ℝ³ | `local_mass_lower_three` | `AFEquality/FourDimensionalSupport.lean` |
| Theorem 2, dimension four | `mixed_area_support_four`, `schneider_four` | `AFEquality/FourDimensionalSupport.lean` |
| Theorem 2, dimension five with a ball | `mixed_area_support_five_with_ball`, `ball_support_five` | `AFEquality/FourDimensionalSupport.lean` |
| Corollary, dimensions three to five | `geometric_classification_through_five` | `AFEquality/FourDimensionalSupport.lean` |

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
