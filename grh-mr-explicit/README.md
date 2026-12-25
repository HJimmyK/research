# Explicit Miller–Rabin Witness Bounds under GRH

Title: *Explicit Miller–Rabin Witness Bounds under GRH: Piecewise Improvements, Cyclic-Group Reductions, and Sharp Variational Obstructions*

Target venue: **Hexagon** (preprint).

## Scope

This paper establishes four results on pure prime-base Miller–Rabin witness bounds under the Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions:

1. **Optimal Global Constants (Theorem 1)**: Exact suprema $\sup_{n \ge 9} w_{\mathrm{prime}}(n)/(\ln n)^2 = 2/(\ln 9)^2 \approx 0.414268$ and $\sup_{n \ge 15} w_{\mathrm{prime}}(n)/(\ln n)^2 = 2/(\ln 15)^2 \approx 0.272720$.
2. **Piecewise Explicit Bounds and Bottleneck Isolation (Theorem 2)**: Piecewise bounds $c(\ln n)^2$ for $\ln n \ge 56$ with $c \in [0.190, 0.271]$, isolating equal-$v_2$ three-prime Carmichael numbers as the sole obstruction to $0.190$ ($\le 2^{16384}$) and $0.1906$ ($> 2^{16384}$).
3. **Finite-Range Direct Sums and Cyclic-Group Joint Bounds (Theorem 3)**: Direct prime-power summation over finite bit ranges (225 bases at 128 bit, 3,252 at 512 bit) and $\ell$-adic cyclic-group reductions yielding 169 bases at 128 bit ($M \ge 10$) and 2,385 at 512 bit ($M \ge 22$).
4. **Sharp Variational Obstructions (Theorem 4)**: Proof that within the single-character self-convolution framework ($h=2, \lambda=1/2$), the optimal constant over all nonnegative $L^2(0,\infty)$ weights (and even sign-changing $\phi$ with $W \ge 0$) is $B^2/16 \approx 0.190300727742 > 0.190$, and an explicit six-interval Fourier dual certificate giving $c_{\mathrm{crit}} > 0.190026 > 0.190$ even when $W$ may change sign.

Hybrid Miller–Rabin plus Lucas tests (such as 75+6 and multi-limb mixed prefixes) are reserved for a separate follow-up paper.

## Layout

- `tex/` — LaTeX manuscript (`main.tex`, `refs.bib`)
- `code/` — Standalone Python 3 verification scripts (see `code/README.md`)
- `formal/` — Lean 4 / Mathlib4 formalization of the algebraic, group-theoretic, combinatorial, and counterexample core (see `formal/README.md`)

## Build and Verification

Compile the manuscript:

```sh
cd tex
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

Run the independent interval verifiers (Python 3 standard library only, safe under `-O`):

```sh
python -O -B code/verify_global_piecewise.py
python -O -B code/verify_variational_obstruction.py
python -O -B code/verify_grhmr_intervals.py
```

Build and verify the Lean 4 formalization (Lean 4.37.1, Mathlib4 `v4.37.1`):

```sh
cd formal
lake update
lake exe cache get
lake build
```

## AI Assistance Statement

See the dedicated section at the end of `tex/main.tex`.
