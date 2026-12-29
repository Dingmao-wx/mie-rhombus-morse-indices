# Lean verification report

## Build

The single proof module was compiled from source by Lean 4.19.0, commit `6caaee842e94`, with a fresh output directory, one worker, and precompiled mathlib dependencies. The compiler exited successfully with no errors or warnings. No previously compiled project module was on the import path. The proof imports only mathlib modules.

- Mathlib tag `v4.19.0`, revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- Source SHA-256 of `Mie.lean` with LF line endings
  `5ca8bfae6348e8badac89552d75eadbb1a51ba67ff7c7016fd35b2fee3f19c00`
- Direct check with the dependency search path set and an empty output directory named `clean1`
  `lean -j1 -o clean1/Mie.olean Mie.lean`

The [Lake commands](README.md#reproduce-the-lean-check) provide a portable way to obtain the pinned dependencies. The recorded build used an existing dependency cache.

## Scope

All names below are in the namespace `Mie`.

- `covers` and `frame_unique` relate ordered physical half-diagonals to the normalized frame. The shorter diagonal is listed first, up to rotation and permutation.
- `physical` uses the six unordered pairs. Its two powers apply to distance. `landscape` measures displacements in units of the base side length. `smooth` proves twice continuous differentiability at the base point.
- `general_mie` proves the branch count, the scale formula and the unrestricted directional normal form. `original` specializes the result and includes the existence, uniqueness and sign change of the threshold.
- `hessian_iff` and `original_hessian` characterize vanishing of the Fréchet derivative and prove a congruence certificate for the second Fréchet derivative. The certificate exhibits a linear equivalence of all eight coordinates with three specified rigid motions, four positive coefficients and a final positive multiple of the shape indicator. This directly encodes the inertia table by Sylvester's law.
- `block_bounds` gives strict coefficient bounds. `four_mode_bound` proves the non-strict quadratic estimate on the displayed four-parameter subspace. `modes_norm` gives its Euclidean norm.

The decimal threshold, the conversion from the orthogonal blocks to the spectral list in the paper, and the discussion of prior global minimization results are outside these formal claims.

## Axioms

Each of the following declarations was checked by `#print axioms` in the clean build.

```text
Mie.original
Mie.general_mie
Mie.hessian_iff
Mie.original_hessian
Mie.covers
Mie.frame_unique
Mie.threshold
Mie.level_anti
Mie.det_sign
Mie.normal_jet
Mie.four_mode_bound
```

In every case the reported dependencies were exactly `[propext, Classical.choice, Quot.sound]`. The source contains no added axioms or proof placeholders.
