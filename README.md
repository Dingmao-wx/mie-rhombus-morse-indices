# Morse indices of four planar particles with a Mie interaction

[Read the paper](paper/rhombi.pdf) · [LaTeX source](paper/rhombi.tex) · [Lean proof](Mie.lean) · [Verification report](AUDIT.md)

Four particles in the plane interact through the sum of `r^(-P) - c r^(-Q)` over all six pairs, with `P > Q > 0` and `c > 0`. We classify rhombic equilibria up to rigid motions and relabelling. The Hessian acts on all eight planar coordinates.

Put `B = 1 + Q/2`, `C = 1 + P/2` and `Δ = C(1 + 2^B) - B(1 + 2^C)`. Each triple counts positive, negative and zero directions after removing the two translations and the rotation.

| Equilibrium | Δ > 0 | Δ = 0 | Δ < 0 |
| --- | --- | --- | --- |
| Square | (5, 0, 0) | (4, 0, 1) | (4, 1, 0) |
| Nonsquare rhombus | absent | absent | (5, 0, 0) |

For `P = 2p`, `Q = p` and `c = 2` there is one transition in `1 < p < 2`, numerically near 1.1428454186.

[Luo's global minimization theorem](https://arxiv.org/abs/2611.16990v1) gives the same transition curve. The stationary shape count also follows from that proof. The paper derives the full Hessian, proves a bound on four modes, and gives a separate secant argument connecting the shape derivative to an axial determinant.

## Reproduce the Lean check

With Elan, Git and network access, run these commands from this directory. The configuration pins Lean 4.19.0 and the matching mathlib revision.

```sh
lake update
lake exe cache get
lake build Mie
lake env lean -j1 Mie.lean
```

The last command prints the axiom dependencies. Start with `Mie.original` for the one-parameter result, `Mie.general_mie` for the two-parameter classification, and `Mie.hessian_iff` or `Mie.original_hessian` for the second Fréchet derivative. See [AUDIT.md](AUDIT.md) for the precise correspondence.

## Rebuild the paper

Use a current TeX Live installation with New TX, TikZ, microtype, booktabs and hyperref.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error rhombi.tex
pdflatex -no-shell-escape -halt-on-error rhombi.tex
```
