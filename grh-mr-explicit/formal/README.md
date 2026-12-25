# Lean 4 Formalization (`GrhMrExplicit`)

This directory contains a Lean 4 / Mathlib4 formalization of the algebraic, group-theoretic, combinatorial, and counterexample core of the paper:

*Explicit Miller–Rabin Witness Bounds under GRH: Piecewise Improvements, Cyclic-Group Reductions, and Sharp Variational Obstructions*

The analytic Guinand–Weil explicit formula bounds, interval arithmetic certificates, and variational/Fourier dual bounds remain certified by the standalone Python 3 scripts in `../code/`.

## Requirements and Build

- Lean toolchain: pinned in `lean-toolchain` (`leanprover/lean4:v4.37.1`)
- Dependency: Mathlib4 (`v4.37.1`), fetched automatically via Lake

Build with precompiled Mathlib cache:

```sh
lake update
lake exe cache get
lake build
```

## Module Map

| Module | Paper Statement | Formalized Theorems |
|---|---|---|
| `GrhMrExplicit/Basic.lean` | Section 2, Lemma 2.1 (`lem:prime-closure`) | `StrongMRPass.fermat`, `StrongMRPass.coprime`, `StrongMRPass.unit_mod_dvd`, `prime_base_closure` |
| `GrhMrExplicit/SubgroupReduction.lean` | Section 2, Lemma 2.2 (`lem:reduction`); Section 4, Theorem 2 (Korselt isolation) | `reduction_non_squarefree`, `reduction_non_squarefree_index`, `reduction_semiprime`, `mr_uniform_v2_order`, `legendreSym_eq_neg_one_iff_v2_orderOf_eq`, `reduction_omega_ge_three`, `v2_prod_three_eq`, `korselt_bottleneck_isolation` |
| `GrhMrExplicit/MultisetCounting.lean` | Section 2, Proposition 2.3 (`prop:multiset-counting`) | `multiset_fraction_card_bound` (combinatorial injection and binomial lower bound) |
| `GrhMrExplicit/InputCriteria.lean` | Section 4, Input-dependent exclusion criteria | `bit_block_criterion`, `carmichael3_quotient_props`, `mod4_exclusion`, `mod8_exclusion`, `mod3_exclusion` |
| `GrhMrExplicit/CyclicCriterion.lean` | Section 5, Definition 5.1 (`def:cyclic`), Remark 5.2(2); Section 6, Proposition 6.2 | `cyclic_criterion_equiv`, `witnessPoly_sq`, `witnessPoly_sq_coeff_nonneg`, `witnessPoly_lag2_neg`, `eighth_root_cex_value`, `eighth_root_cex_s3`, `eighth_root_cex_congruences`, `eighth_root_cex_pow` |

## Axiom Hygiene

All theorems are proved with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`. Kernel-level `decide` is used for concrete finite checks, including the 8th-root single-generator counterexample via structurally recursive binary modular exponentiation (`modPowFuel`), connected to standard `Nat.pow` via `modPowFuel_eq_pow_mod`.
