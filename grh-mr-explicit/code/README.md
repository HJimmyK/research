# Verification Code (`grh-mr-explicit/code/`)

Standalone verification scripts using only the Python 3 standard library, with zero hardcoded local machine paths. All checks raise `RuntimeError` on failure (safe even under `-O`, though running without `-O` is recommended).

| Script | Precision | Runtime | Covers |
|---|---|---|---|
| `verify_global_piecewise.py` | `10^-40` integer intervals | ~0.5 s | Theorems 1–2: exhaustive $[15, \psi_2)$ check, unconditional `0.190` multiset fraction counting, Table A/B/C constants, concave chord bound $\tau > 0.607$, all 9 default segments, `0.271` tail, Table-A-only global bound, 4 classified branches (`0.190` / `0.1906`), Schoenfeld transition, and counterexamples |
| `verify_grhmr_intervals.py` | `10^-36` integer intervals | ~250 s | Theorem 3: all 188 entries of each 128-bit lookup table (default, `M=6`, `M=8`, and `M>=10`), 112–512 bit default/classified ranges, 30 cyclic-group endpoints, and 459 dyadic large-modulus intervals at `0.130 L^2` |
| `verify_variational_obstruction.py` | `10^-45` integer intervals | ~0.3 s | Theorem 4: root bracketing of $B$ and $c_{\mathrm{crit}} = B^2/16 > 0.190300727742$, delay-ODE initial-value and zero-free checks, polynomial witness $P(z)^2 \ge 0$, and six-interval Fourier dual certificate $\|\widehat{q}\|_\infty < 1.147$ (8,001 points on $[0, 16]$ plus derivative and tail bounds) |

## Running

```sh
python -B code/verify_global_piecewise.py
python -B code/verify_variational_obstruction.py
python -B code/verify_grhmr_intervals.py
```

## Verified Summary Outputs

- `verify_global_piecewise.py`:
  - `[15, psi_2)` odd composites: `581,603` (`581,604` inclusive of `psi_2`); base-2 SPRPs `> 15`: `58` (`59` inclusive); base-`{2,3}` SPRPs `< psi_2`: `0`.
  - `c_9 = 2/(ln 9)^2 ≈ 0.414267724845`, `c_15 = 2/(ln 15)^2 ≈ 0.272719739773`, `tau_A ≈ 0.607618809809`.
  - Default tail `c = 0.271`: `M(16384 ln 2) > 62.7681`, `a_c > 0.00061562`.
  - Classified `c = 0.1906` minimum slope `a_c > 0.00000080` (Table B12, `h=2`).
- `verify_variational_obstruction.py`:
  - `B ∈ (1.74493886536930855, 1.74493886536930856)`, `c_crit = B^2/16 > 0.190300727742`.
  - Six-interval dual certificate: `M_2 < 18.9504 < 19`, tail `(|xi| >= 16) < 0.675033 < 0.676`, grid max `<= 1.146891686961` at `xi = 0`, interp error `<= 0.00000948`, certified `||q_hat||_inf < 1.14690117 < 1.147`, `c_crit >= 1/(4*1.147^2) > 0.1900260639 > 0.190`.
