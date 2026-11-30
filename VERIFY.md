# Verification record

Checked on 30 November 2026 from a clean copy of this repository (no build cache), with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `e0676ad9ee21a760a643fb37de542f79b564b627a89fd4b1a7c4928268fef722`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (4458 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 10 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'AFEquality.alexandrov_fenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedAreaMeasure_represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.supported_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.alexandrov_fenchel_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.local_mass_lower_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.schneider_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixed_area_support_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.ball_support_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixed_area_support_five_with_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.geometric_classification_through_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v AFEquality` replayed all 754 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.
