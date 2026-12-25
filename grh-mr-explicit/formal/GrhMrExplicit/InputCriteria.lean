import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import GrhMrExplicit.Basic
import GrhMrExplicit.SubgroupReduction

/-!
# Input-Dependent Exclusion Criteria (Section 4)

This module formalizes the algebraic statements of the input-dependent exclusion criteria:
1. Bit-block criterion for `n = (1 + F*u₁)(1 + F*u₂)(1 + F*u₃) < F^4`, `F = 2^s` (`s ≥ 2`).
2. Granville-Pomerance pairwise coprimality of `uᵢ = (pᵢ - 1) / G` for equal-`v₂`
   three-prime Carmichael numbers, and the quotient `K = (n - 1) / (G * C)` with
   `G² < K < (G + 1)²` and `K ∣ d`.
3. Modular root obstructions:
   - Mod 4 (`s ≥ 2`): `K ≡ 3 [MOD 4]`, so `r² ≡ -1 [ZMOD d]` is impossible.
   - Mod 8 (`n ≡ 3 [MOD 8]`, base `2` passes MR): `K ≡ 5 [MOD 8]`, so
     `r⁴ ≡ -1`, `r² ≡ 2`, and `r² ≡ -2 [ZMOD d]` are all impossible.
   - Mod 3 (`v₃(n - 1) = 1`, base `3` passes MR): `K ≡ 2 [MOD 3]` and `K ∣ d / 3`, so
     `r² + r + 1 ≡ 0 [ZMOD (d / 3)]` is impossible.
-/

namespace GrhMrExplicit

section Helpers

private lemma ic_pval_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    a.factorization p ≤ b.factorization p :=
  (Nat.factorization_le_iff_dvd (by rintro rfl; simp at h; exact hb h) hb).mpr h p

private lemma ic_pval_pos_of_dvd {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) (h : p ∣ n) :
    0 < n.factorization p := by
  have hp : p.Prime := Fact.out
  have h1 : p ^ 1 ∣ n := by simpa using h
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 1 hp.ne_zero) hn).mpr h1 p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hle
  omega

private lemma ic_fac_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).factorization p = k := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

/-- Bounds `5*A ≤ 3*C` and `15*B ≤ 23*C` for distinct positive odd `u₁ < u₂ < u₃`. -/
private lemma odd_triple_bounds {u₁ u₂ u₃ : ℕ}
    (ho1 : Odd u₁) (ho2 : Odd u₂) (ho3 : Odd u₃) (h12 : u₁ < u₂) (h23 : u₂ < u₃) :
    5 * (u₁ + u₂ + u₃) ≤ 3 * (u₁ * u₂ * u₃) ∧
    15 * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) ≤ 23 * (u₁ * u₂ * u₃) := by
  have hu1_ge : 1 ≤ u₁ := by rcases ho1 with ⟨k, rfl⟩; omega
  have hu2_ge : 3 ≤ u₂ := by rcases ho1 with ⟨k1, rfl⟩; rcases ho2 with ⟨k2, rfl⟩; omega
  have hu3_ge : 5 ≤ u₃ := by
    rcases ho1 with ⟨k1, rfl⟩; rcases ho2 with ⟨k2, rfl⟩; rcases ho3 with ⟨k3, rfl⟩; omega
  have ha1 : 15 * u₁ ≤ u₁ * u₂ * u₃ := by
    have : 15 ≤ u₂ * u₃ := by calc 15 = 3 * 5 := by norm_num
      _ ≤ u₂ * u₃ := Nat.mul_le_mul hu2_ge hu3_ge
    calc 15 * u₁ ≤ (u₂ * u₃) * u₁ := Nat.mul_le_mul_right u₁ this
      _ = u₁ * u₂ * u₃ := by ring
  have ha2 : 15 * u₂ ≤ 3 * (u₁ * u₂ * u₃) := by
    have : 5 ≤ u₁ * u₃ := by calc 5 = 1 * 5 := by norm_num
      _ ≤ u₁ * u₃ := Nat.mul_le_mul hu1_ge hu3_ge
    calc 15 * u₂ = 3 * (5 * u₂) := by ring
      _ ≤ 3 * ((u₁ * u₃) * u₂) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right u₂ this)
      _ = 3 * (u₁ * u₂ * u₃) := by ring
  have ha3 : 15 * u₃ ≤ 5 * (u₁ * u₂ * u₃) := by
    have : 3 ≤ u₁ * u₂ := by calc 3 = 1 * 3 := by norm_num
      _ ≤ u₁ * u₂ := Nat.mul_le_mul hu1_ge hu2_ge
    calc 15 * u₃ = 5 * (3 * u₃) := by ring
      _ ≤ 5 * ((u₁ * u₂) * u₃) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right u₃ this)
      _ = 5 * (u₁ * u₂ * u₃) := by ring
  have hb1 : 15 * (u₁ * u₂) ≤ 3 * (u₁ * u₂ * u₃) := by
    have : 5 * (u₁ * u₂) ≤ u₁ * u₂ * u₃ := by
      calc 5 * (u₁ * u₂) ≤ u₃ * (u₁ * u₂) := Nat.mul_le_mul_right _ hu3_ge
        _ = u₁ * u₂ * u₃ := by ring
    omega
  have hb2 : 15 * (u₁ * u₃) ≤ 5 * (u₁ * u₂ * u₃) := by
    have : 3 * (u₁ * u₃) ≤ u₁ * u₂ * u₃ := by
      calc 3 * (u₁ * u₃) ≤ u₂ * (u₁ * u₃) := Nat.mul_le_mul_right _ hu2_ge
        _ = u₁ * u₂ * u₃ := by ring
    omega
  have hb3 : 15 * (u₂ * u₃) ≤ 15 * (u₁ * u₂ * u₃) := by
    have : u₂ * u₃ ≤ u₁ * u₂ * u₃ := by
      calc u₂ * u₃ = 1 * (u₂ * u₃) := by ring
        _ ≤ u₁ * (u₂ * u₃) := Nat.mul_le_mul_right _ hu1_ge
        _ = u₁ * u₂ * u₃ := by ring
    omega
  constructor <;> omega

private lemma zmod4_K_eq_three : ∀ (u₁ u₂ u₃ K : ZMod 4),
    (u₁ = 1 ∨ u₁ = 3) → (u₂ = 1 ∨ u₂ = 3) → (u₃ = 1 ∨ u₃ = 3) →
    K * (u₁ * u₂ * u₃) = u₁ + u₂ + u₃ → K = 3 := by
  decide

private lemma zmod8_K_eq_five_aux : ∀ (G u₁ u₂ u₃ : ZMod 8),
    (G = 2 ∨ G = 6) → 1 + G * u₁ = 3 → 1 + G * u₂ = 3 → 1 + G * u₃ = 3 →
    (G ^ 2 * (u₁ * u₂ * u₃) + G * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) + (u₁ + u₂ + u₃)) *
      (u₁ * u₂ * u₃) = 5 := by
  decide

private lemma zmod8_K_eq_five (G u₁ u₂ u₃ K : ZMod 8)
    (hG : G = 2 ∨ G = 6) (h1 : 1 + G * u₁ = 3) (h2 : 1 + G * u₂ = 3) (h3 : 1 + G * u₃ = 3)
    (hK : K * (u₁ * u₂ * u₃) =
      G ^ 2 * (u₁ * u₂ * u₃) + G * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) + (u₁ + u₂ + u₃)) :
    K = 5 := by
  have hsq : ∀ (x y z : ZMod 8),
      (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) →
      (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7) →
      (z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 7) →
      (x * y * z) * (x * y * z) = 1 := by decide
  have hodd : ∀ (x : ZMod 8), 1 + G * x = 3 → x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by
    intro x hx; rcases hG with rfl | rfl <;> revert x hx <;> decide
  have hC2 : (u₁ * u₂ * u₃) * (u₁ * u₂ * u₃) = 1 :=
    hsq u₁ u₂ u₃ (hodd u₁ h1) (hodd u₂ h2) (hodd u₃ h3)
  calc K = K * ((u₁ * u₂ * u₃) * (u₁ * u₂ * u₃)) := by rw [hC2, mul_one]
    _ = K * (u₁ * u₂ * u₃) * (u₁ * u₂ * u₃) := by ring
    _ = (G ^ 2 * (u₁ * u₂ * u₃) + G * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) + (u₁ + u₂ + u₃)) *
          (u₁ * u₂ * u₃) := by rw [hK]
    _ = 5 := zmod8_K_eq_five_aux G u₁ u₂ u₃ hG h1 h2 h3

private lemma zmod3_K_eq_two : ∀ (u₁ u₂ u₃ K : ZMod 3),
    u₁ ≠ 0 → u₂ ≠ 0 → u₃ ≠ 0 → K ≠ 0 →
    K * (u₁ * u₂ * u₃) = u₁ + u₂ + u₃ → K = 2 := by
  decide

private lemma not_isSquare_two_mod3 : ¬ IsSquare (2 : ZMod 3) := by
  intro ⟨x, hx⟩
  have h : ∀ y : ZMod 3, y * y ≠ 2 := by decide
  exact h x hx.symm

/-- Multiplicative closure helper on divisors of `d`. -/
private lemma prime_factor_closure_mod {m : ℕ} (P : ℕ → Prop)
    (hP1 : P (1 % m)) (hPmul : ∀ a b, P (a % m) → P (b % m) → P ((a * b) % m))
    {K d : ℕ} (hK : 0 < K) (hdvd : K ∣ d) (hpf : ∀ q, q.Prime → q ∣ d → P (q % m)) :
    P (K % m) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    by_cases h1 : K = 1
    · subst h1; exact hP1
    · let q := K.minFac
      have hq : q.Prime := Nat.minFac_prime h1
      have hqd : q ∣ K := Nat.minFac_dvd K
      rcases hqd with ⟨r, hr⟩
      have hr_pos : 0 < r := by
        rcases eq_or_ne r 0 with rfl | hne
        · simp at hr; omega
        · omega
      have hr_lt : r < K := by
        have hq2 := hq.two_le
        calc r = 1 * r := by ring
          _ < q * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pos
          _ = K := hr.symm
      have hPq : P (q % m) := hpf q hq (dvd_trans (by rw [hr]; exact dvd_mul_right q r) hdvd)
      have hPr : P (r % m) := ih r hr_lt hr_pos (dvd_trans (by rw [hr]; exact dvd_mul_left r q) hdvd)
      rw [hr]; exact hPmul q r hPq hPr

end Helpers

/-- **Bit-block criterion (Section 4, item 1).**
For distinct positive odd integers `u₁ < u₂ < u₃`, `F = 2 ^ s` with `s ≥ 2`, and
`n = (1 + F*u₁)*(1 + F*u₂)*(1 + F*u₃) < F ^ 4`, the `s`-bit blocks
`A₀ = (n / F) % F`, `B₀ = (n / F²) % F`, `C₀ = n / F³` satisfy `B₀ % 4 = 3` and
`(A₀ + C₀) % 4 = κ ∈ {0, 1}`, with `κ = 0` whenever `23 * n ≤ 15 * F ^ 4`. -/
theorem bit_block_criterion {s u₁ u₂ u₃ : ℕ}
    (hs : 2 ≤ s) (hodd1 : Odd u₁) (hodd2 : Odd u₂) (hodd3 : Odd u₃)
    (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    (hbound : (1 + 2 ^ s * u₁) * (1 + 2 ^ s * u₂) * (1 + 2 ^ s * u₃) < (2 ^ s) ^ 4) :
    let F := 2 ^ s
    let n := (1 + F * u₁) * (1 + F * u₂) * (1 + F * u₃)
    let A := u₁ + u₂ + u₃
    let B := u₁ * u₂ + u₁ * u₃ + u₂ * u₃
    let C := u₁ * u₂ * u₃
    let A₀ := (n / F) % F
    let B₀ := (n / F ^ 2) % F
    let C₀ := n / F ^ 3
    let κ := B / F
    n = 1 + F * A + F ^ 2 * B + F ^ 3 * C ∧
    5 * A ≤ 3 * C ∧
    15 * B ≤ 23 * C ∧
    C < F ∧ A < F ∧ B < 2 * F ∧ κ ≤ 1 ∧
    A₀ = A ∧ B₀ = B - κ * F ∧ C₀ = C + κ ∧
    B₀ % 4 = 3 ∧ (A₀ + C₀) % 4 = κ ∧
    (23 * n ≤ 15 * F ^ 4 → κ = 0) := by
  intro F n A B C A₀ B₀ C₀ κ
  have hF4 : 4 ∣ F := by
    have : 2 ^ 2 ∣ 2 ^ s := Nat.pow_dvd_pow 2 hs
    simpa using this
  have hF_pos : 0 < F := by positivity
  have hn_exp : n = 1 + F * A + F ^ 2 * B + F ^ 3 * C := by
    change (1 + F * u₁) * (1 + F * u₂) * (1 + F * u₃) = _
    ring
  obtain ⟨h5A, h15B⟩ := odd_triple_bounds hodd1 hodd2 hodd3 h12 h23
  have hC_lt : C < F := by
    have : F ^ 3 * C < F ^ 3 * F := by
      calc F ^ 3 * C < n := by omega
        _ < F ^ 4 := hbound
        _ = F ^ 3 * F := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hA_lt : A < F := by omega
  have hB_lt : B < 2 * F := by omega
  have hκ_le : κ ≤ 1 := by
    change B / F ≤ 1
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hF_pos).mpr hB_lt)
  have hA0 : A₀ = A := by
    have hdiv : n / F = A + F * (B + F * C) := by
      have : n = 1 + F * (A + F * (B + F * C)) := by rw [hn_exp]; ring
      rw [this, Nat.add_mul_div_left _ _ hF_pos]
      have h1F : 1 / F = 0 := Nat.div_eq_of_lt (by have := Nat.le_of_dvd hF_pos hF4; omega)
      omega
    change (n / F) % F = A
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA_lt]
  have hBdiv : B = κ * F + B % F := (Nat.div_add_mod' B F).symm
  have hB0 : B₀ = B - κ * F := by
    have hdiv2 : n / F ^ 2 = B + F * C := by
      have : n = (1 + F * A) + F ^ 2 * (B + F * C) := by rw [hn_exp]; ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity)]
      have hsmall : 1 + F * A < F ^ 2 := by
        calc 1 + F * A < F + F * A := by omega
          _ = F * (A + 1) := by ring
          _ ≤ F * F := Nat.mul_le_mul_left F (by omega)
          _ = F ^ 2 := by ring
      have : (1 + F * A) / F ^ 2 = 0 := Nat.div_eq_of_lt hsmall
      omega
    change (n / F ^ 2) % F = B - κ * F
    rw [hdiv2, Nat.add_mul_mod_self_left]
    omega
  have hC0 : C₀ = C + κ := by
    have hdiv3 : n / F ^ 3 = C + κ := by
      have : n = (1 + F * A + F ^ 2 * (B % F)) + F ^ 3 * (C + κ) := by
        calc n = 1 + F * A + F ^ 2 * B + F ^ 3 * C := hn_exp
          _ = 1 + F * A + F ^ 2 * (κ * F + B % F) + F ^ 3 * C := by rw [← hBdiv]
          _ = (1 + F * A + F ^ 2 * (B % F)) + F ^ 3 * (C + κ) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity)]
      have hBmod : B % F < F := Nat.mod_lt B hF_pos
      have hsmall : 1 + F * A + F ^ 2 * (B % F) < F ^ 3 := by
        have h1 : 1 + F * A < F ^ 2 := by
          calc 1 + F * A < F + F * A := by omega
            _ = F * (A + 1) := by ring
            _ ≤ F * F := Nat.mul_le_mul_left F (by omega)
            _ = F ^ 2 := by ring
        calc 1 + F * A + F ^ 2 * (B % F) < F ^ 2 + F ^ 2 * (B % F) := by omega
          _ = F ^ 2 * (B % F + 1) := by ring
          _ ≤ F ^ 2 * F := Nat.mul_le_mul_left (F ^ 2) (by omega)
          _ = F ^ 3 := by ring
      have : (1 + F * A + F ^ 2 * (B % F)) / F ^ 3 = 0 := Nat.div_eq_of_lt hsmall
      omega
    exact hdiv3
  have hB4 : B % 4 = 3 := by
    rcases hodd1 with ⟨v₁, rfl⟩
    rcases hodd2 with ⟨v₂, rfl⟩
    rcases hodd3 with ⟨v₃, rfl⟩
    have : (2 * v₁ + 1) * (2 * v₂ + 1) + (2 * v₁ + 1) * (2 * v₃ + 1) +
        (2 * v₂ + 1) * (2 * v₃ + 1) =
        4 * (v₁ * v₂ + v₁ * v₃ + v₂ * v₃ + v₁ + v₂ + v₃) + 3 := by ring
    change ((2 * v₁ + 1) * (2 * v₂ + 1) + (2 * v₁ + 1) * (2 * v₃ + 1) +
      (2 * v₂ + 1) * (2 * v₃ + 1)) % 4 = 3
    rw [this]; omega
  have hAC4 : (A + C) % 4 = 0 := by
    rcases hodd1 with ⟨v₁, rfl⟩
    rcases hodd2 with ⟨v₂, rfl⟩
    rcases hodd3 with ⟨v₃, rfl⟩
    have : (2 * v₁ + 1) + (2 * v₂ + 1) + (2 * v₃ + 1) +
        (2 * v₁ + 1) * (2 * v₂ + 1) * (2 * v₃ + 1) =
        4 * (2 * v₁ * v₂ * v₃ + v₁ * v₂ + v₁ * v₃ + v₂ * v₃ + v₁ + v₂ + v₃ + 1) := by ring
    change ((2 * v₁ + 1) + (2 * v₂ + 1) + (2 * v₃ + 1) +
      (2 * v₁ + 1) * (2 * v₂ + 1) * (2 * v₃ + 1)) % 4 = 0
    rw [this]; omega
  have hB0_4 : B₀ % 4 = 3 := by
    rw [hB0]
    rcases hF4 with ⟨q, hq⟩
    have hle : κ * F ≤ B := by rw [mul_comm]; exact Nat.mul_div_le B F
    have hsub : B = B - κ * F + 4 * (κ * q) := by
      have : κ * F = 4 * (κ * q) := by rw [hq]; ring
      omega
    have hm := congrArg (· % 4) hsub
    rw [Nat.add_mul_mod_self_left] at hm
    omega
  have hAC0_4 : (A₀ + C₀) % 4 = κ := by
    rw [hA0, hC0]
    have hsum : A + (C + κ) = (A + C) + κ := by ring
    rw [hsum, Nat.add_mod, hAC4, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hno_carry : 23 * n ≤ 15 * F ^ 4 → κ = 0 := by
    intro h23
    have hBF : B < F := by
      have h1 : 15 * F ^ 3 * B ≤ 23 * F ^ 3 * C := by
        calc 15 * F ^ 3 * B = F ^ 3 * (15 * B) := by ring
          _ ≤ F ^ 3 * (23 * C) := Nat.mul_le_mul_left _ h15B
          _ = 23 * F ^ 3 * C := by ring
      have h2 : 23 * F ^ 3 * C < 23 * n := by
        have hlt : F ^ 3 * C < n := by rw [hn_exp]; omega
        calc 23 * F ^ 3 * C = 23 * (F ^ 3 * C) := by ring
          _ < 23 * n := Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
      have h3 : (15 * F ^ 3) * B < (15 * F ^ 3) * F := by
        calc (15 * F ^ 3) * B = 15 * F ^ 3 * B := by ring
          _ ≤ 23 * F ^ 3 * C := h1
          _ < 23 * n := h2
          _ ≤ 15 * F ^ 4 := h23
          _ = (15 * F ^ 3) * F := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    exact Nat.div_eq_of_lt hBF
  exact ⟨hn_exp, h5A, h15B, hC_lt, hA_lt, hB_lt, hκ_le, hA0, hB0, hC0, hB0_4, hAC0_4, hno_carry⟩

/-- **Granville-Pomerance pairwise coprimality & quotient `K` properties (Section 4).** -/
theorem carmichael3_quotient_props {p₁ p₂ p₃ t : ℕ}
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hv1 : (p₁ - 1).factorization 2 = t)
    (hv2 : (p₂ - 1).factorization 2 = t)
    (hv3 : (p₃ - 1).factorization 2 = t)
    (hk1 : p₁ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk2 : p₂ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk3 : p₃ - 1 ∣ p₁ * p₂ * p₃ - 1) :
    let n := p₁ * p₂ * p₃
    let d := (n - 1) / 2 ^ t
    let G := Nat.gcd (p₁ - 1) (Nat.gcd (p₂ - 1) (p₃ - 1))
    let u₁ := (p₁ - 1) / G
    let u₂ := (p₂ - 1) / G
    let u₃ := (p₃ - 1) / G
    let A := u₁ + u₂ + u₃
    let B := u₁ * u₂ + u₁ * u₃ + u₂ * u₃
    let C := u₁ * u₂ * u₃
    let K := (n - 1) / (G * C)
    Nat.Coprime u₁ u₂ ∧ Nat.Coprime u₁ u₃ ∧ Nat.Coprime u₂ u₃ ∧
    Odd u₁ ∧ Odd u₂ ∧ Odd u₃ ∧
    G * C ∣ n - 1 ∧
    K * C = G ^ 2 * C + G * B + A ∧
    G ^ 2 < K ∧ K < (G + 1) ^ 2 ∧ K ∣ d := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro n d G u₁ u₂ u₃ A B C K
  have hG_pos : 0 < G := by
    apply Nat.gcd_pos_of_pos_left
    have := hp1.two_le; omega
  have hGp1 : G ∣ p₁ - 1 := Nat.gcd_dvd_left _ _
  have hGp2 : G ∣ p₂ - 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hGp3 : G ∣ p₃ - 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hp1_eq : p₁ = 1 + G * u₁ := by
    have hm : G * u₁ = p₁ - 1 := Nat.mul_div_cancel' hGp1
    have := hp1.two_le; omega
  have hp2_eq : p₂ = 1 + G * u₂ := by
    have hm : G * u₂ = p₂ - 1 := Nat.mul_div_cancel' hGp2
    have := hp2.two_le; omega
  have hp3_eq : p₃ = 1 + G * u₃ := by
    have hm : G * u₃ = p₃ - 1 := Nat.mul_div_cancel' hGp3
    have := hp3.two_le; omega
  have hcop_aux : ∀ (a b c : ℕ), a.Prime → b.Prime → c.Prime →
      a - 1 ∣ a * b * c - 1 → b - 1 ∣ a * b * c - 1 →
      Nat.gcd (a - 1) (Nat.gcd (b - 1) (c - 1)) = G →
      Nat.Coprime ((a - 1) / G) ((b - 1) / G) := by
    intro a b c ha hb hc hka hkb hGeq
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (Nat.gcd ((a - 1) / G) ((b - 1) / G)).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hq1 : q ∣ (a - 1) / G := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ (b - 1) / G := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hGa : G * q ∣ a - 1 := by
      rcases hq1 with ⟨k, hk⟩
      have hm := Nat.mul_div_cancel' (hGeq ▸ Nat.gcd_dvd_left (a - 1) (Nat.gcd (b - 1) (c - 1)))
      exact ⟨k, by rw [← hm, hk]; ring⟩
    have hGb : G * q ∣ b - 1 := by
      rcases hq2 with ⟨k, hk⟩
      have hm := Nat.mul_div_cancel' (hGeq ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      exact ⟨k, by rw [← hm, hk]; ring⟩
    have hGqn : G * q ∣ a * b * c - 1 := dvd_trans hGa hka
    have hGqc : G * q ∣ c - 1 := by
      have ⟨k₁, hk₁⟩ := hGa
      have ⟨k₂, hk₂⟩ := hGb
      have ha_eq : a = 1 + (G * q) * k₁ := by have := ha.two_le; omega
      have hb_eq : b = 1 + (G * q) * k₂ := by have := hb.two_le; omega
      have hdecomp : a * b * c - 1 = (c - 1) + (G * q) * ((k₁ + k₂ + (G * q) * k₁ * k₂) * c) := by
        have hc1 : 1 ≤ c := hc.one_lt.le
        have hmul_eq : a * b * c = c + (G * q) * ((k₁ + k₂ + (G * q) * k₁ * k₂) * c) := by
          rw [ha_eq, hb_eq]; ring
        omega
      rw [hdecomp] at hGqn
      exact (Nat.dvd_add_left (dvd_mul_right (G * q) _)).mp hGqn
    have hGqG : G * q ∣ G := by
      have hG_dvd : G * q ∣ Nat.gcd (a - 1) (Nat.gcd (b - 1) (c - 1)) :=
        Nat.dvd_gcd hGa (Nat.dvd_gcd hGb hGqc)
      rwa [hGeq] at hG_dvd
    have hq_le : q ≤ 1 := by
      have hle := Nat.le_of_dvd hG_pos hGqG
      exact Nat.le_of_mul_le_mul_left (by simpa using hle) hG_pos
    have := hq.two_le
    omega
  have hcop12 : Nat.Coprime u₁ u₂ := hcop_aux p₁ p₂ p₃ hp1 hp2 hp3 hk1 hk2 rfl
  have hcop13 : Nat.Coprime u₁ u₃ := by
    have hGeq : Nat.gcd (p₁ - 1) (Nat.gcd (p₃ - 1) (p₂ - 1)) = G := by
      rw [Nat.gcd_comm (p₃ - 1) (p₂ - 1)]
    have heq : p₁ * p₃ * p₂ = p₁ * p₂ * p₃ := by ring
    exact hcop_aux p₁ p₃ p₂ hp1 hp3 hp2 (heq ▸ hk1) (heq ▸ hk3) hGeq
  have hcop23 : Nat.Coprime u₂ u₃ := by
    have hGeq : Nat.gcd (p₂ - 1) (Nat.gcd (p₃ - 1) (p₁ - 1)) = G := by
      change Nat.gcd (p₂ - 1) (Nat.gcd (p₃ - 1) (p₁ - 1)) =
        Nat.gcd (p₁ - 1) (Nat.gcd (p₂ - 1) (p₃ - 1))
      rw [Nat.gcd_comm (p₃ - 1) (p₁ - 1), Nat.gcd_left_comm]
    have heq : p₂ * p₃ * p₁ = p₁ * p₂ * p₃ := by ring
    exact hcop_aux p₂ p₃ p₁ hp2 hp3 hp1 (heq ▸ hk2) (heq ▸ hk3) hGeq
  have hvG : G.factorization 2 = t := by
    have hle : G.factorization 2 ≤ t := by
      rw [← hv1]
      exact ic_pval_le_of_dvd (by have := hp1.two_le; omega) hGp1
    have hge : t ≤ G.factorization 2 := by
      have hd1 : 2 ^ t ∣ p₁ - 1 := hv1 ▸ Nat.ordProj_dvd (p₁ - 1) 2
      have hd2 : 2 ^ t ∣ p₂ - 1 := hv2 ▸ Nat.ordProj_dvd (p₂ - 1) 2
      have hd3 : 2 ^ t ∣ p₃ - 1 := hv3 ▸ Nat.ordProj_dvd (p₃ - 1) 2
      have hdg : 2 ^ t ∣ G := Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3)
      have h := ic_pval_le_of_dvd (p := 2) (Nat.ne_of_gt hG_pos) hdg
      rwa [ic_fac_prime_pow Nat.prime_two t] at h
    omega
  have hodd_u : ∀ p, p.Prime → (p - 1).factorization 2 = t → G ∣ p - 1 → Odd ((p - 1) / G) := by
    intro p hp hv hGd
    have hmul : G * ((p - 1) / G) = p - 1 := Nat.mul_div_cancel' hGd
    have hu_ne : (p - 1) / G ≠ 0 := by
      rcases eq_or_ne ((p - 1) / G) 0 with h0 | hne
      · simp [h0] at hmul; have := hp.two_le; omega
      · exact hne
    have h : (G * ((p - 1) / G)).factorization 2 = G.factorization 2 + ((p - 1) / G).factorization 2 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt hG_pos) hu_ne, add_apply]
    rw [hmul, hv, hvG] at h
    have hndvd : ¬ 2 ∣ (p - 1) / G := fun hd => by
      have := ic_pval_pos_of_dvd (p := 2) hu_ne hd; omega
    exact Nat.odd_iff.mpr (by omega)
  have ho1 : Odd u₁ := hodd_u p₁ hp1 hv1 hGp1
  have ho2 : Odd u₂ := hodd_u p₂ hp2 hv2 hGp2
  have ho3 : Odd u₃ := hodd_u p₃ hp3 hv3 hGp3
  have hGC_dvd : G * C ∣ n - 1 := by
    have h1 : u₁ ∣ (n - 1) / G := by
      have hmul : G * ((n - 1) / G) = n - 1 := Nat.mul_div_cancel' (dvd_trans hGp1 hk1)
      have hmul1 : G * u₁ = p₁ - 1 := Nat.mul_div_cancel' hGp1
      exact Nat.dvd_of_mul_dvd_mul_left hG_pos (by rwa [hmul, hmul1])
    have h2 : u₂ ∣ (n - 1) / G := by
      have hmul : G * ((n - 1) / G) = n - 1 := Nat.mul_div_cancel' (dvd_trans hGp1 hk1)
      have hmul2 : G * u₂ = p₂ - 1 := Nat.mul_div_cancel' hGp2
      exact Nat.dvd_of_mul_dvd_mul_left hG_pos (by rwa [hmul, hmul2])
    have h3 : u₃ ∣ (n - 1) / G := by
      have hmul : G * ((n - 1) / G) = n - 1 := Nat.mul_div_cancel' (dvd_trans hGp1 hk1)
      have hmul3 : G * u₃ = p₃ - 1 := Nat.mul_div_cancel' hGp3
      exact Nat.dvd_of_mul_dvd_mul_left hG_pos (by rwa [hmul, hmul3])
    have h12 : u₁ * u₂ ∣ (n - 1) / G := hcop12.mul_dvd_of_dvd_of_dvd h1 h2
    have h123 : C ∣ (n - 1) / G := (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd h12 h3
    have hmul : G * ((n - 1) / G) = n - 1 := Nat.mul_div_cancel' (dvd_trans hGp1 hk1)
    rw [← hmul]
    exact Nat.mul_dvd_mul_left G h123
  have hn_exp : n - 1 = G * A + G ^ 2 * B + G ^ 3 * C := by
    have : n = 1 + G * A + G ^ 2 * B + G ^ 3 * C := by
      change p₁ * p₂ * p₃ = _
      rw [hp1_eq, hp2_eq, hp3_eq]
      ring
    omega
  have hKC : K * C = G ^ 2 * C + G * B + A := by
    have hmul : G * C * K = n - 1 := Nat.mul_div_cancel' hGC_dvd
    have : G * (K * C) = G * (G ^ 2 * C + G * B + A) := by
      calc G * (K * C) = G * C * K := by ring
        _ = n - 1 := hmul
        _ = G * A + G ^ 2 * B + G ^ 3 * C := hn_exp
        _ = G * (G ^ 2 * C + G * B + A) := by ring
    exact Nat.eq_of_mul_eq_mul_left hG_pos this
  have hu12 : u₁ < u₂ := by
    have : G * u₁ < G * u₂ := by
      have := Nat.mul_div_cancel' hGp1; have := Nat.mul_div_cancel' hGp2; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hu23 : u₂ < u₃ := by
    have : G * u₂ < G * u₃ := by
      have := Nat.mul_div_cancel' hGp2; have := Nat.mul_div_cancel' hGp3; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hu1_pos : 0 < u₁ := by rcases ho1 with ⟨k, hk⟩; omega
  have hu2_pos : 0 < u₂ := by rcases ho2 with ⟨k, hk⟩; omega
  have hu3_pos : 0 < u₃ := by rcases ho3 with ⟨k, hk⟩; omega
  have hC_pos : 0 < C := Nat.mul_pos (Nat.mul_pos hu1_pos hu2_pos) hu3_pos
  have hG2_lt : G ^ 2 < K := by
    have hA_pos : 0 < A := by omega
    have : G ^ 2 * C < K * C := by rw [hKC]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hK_lt : K < (G + 1) ^ 2 := by
    obtain ⟨h5A, h15B⟩ := odd_triple_bounds ho1 ho2 ho3 hu12 hu23
    have hgb : 15 * (G * B) ≤ 23 * (G * C) := by
      calc 15 * (G * B) = G * (15 * B) := by ring
        _ ≤ G * (23 * C) := Nat.mul_le_mul_left G h15B
        _ = 23 * (G * C) := by ring
    have hsum_lt : 15 * (G * B + A) < 15 * ((2 * G + 1) * C) := by
      have h1 : 15 * A ≤ 9 * C := by omega
      have h2 : 15 * (G * B + A) ≤ 23 * (G * C) + 9 * C := by omega
      have h3 : 23 * (G * C) + 9 * C < 30 * (G * C) + 15 * C := by
        have hGC_pos : 0 < G * C := Nat.mul_pos hG_pos hC_pos
        omega
      have h4 : 30 * (G * C) + 15 * C = 15 * ((2 * G + 1) * C) := by ring
      omega
    have hgb_a : G * B + A < (2 * G + 1) * C := Nat.lt_of_mul_lt_mul_left hsum_lt
    have : K * C < (G + 1) ^ 2 * C := by
      rw [hKC]
      have hexp : (G + 1) ^ 2 * C = G ^ 2 * C + (2 * G + 1) * C := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hKd : K ∣ d := by
    have h2tG : 2 ^ t ∣ G := hvG ▸ Nat.ordProj_dvd G 2
    have hmul_d : 2 ^ t * d = n - 1 := by
      have hv_n := v2_prod_three_eq hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd hv1 hv2 hv3
      exact Nat.mul_div_cancel' (hv_n ▸ Nat.ordProj_dvd (n - 1) 2)
    have hmul_K : G * C * K = n - 1 := Nat.mul_div_cancel' hGC_dvd
    rcases h2tG with ⟨g, hg⟩
    have : 2 ^ t * (g * C * K) = 2 ^ t * d := by
      calc 2 ^ t * (g * C * K) = G * C * K := by rw [hg]; ring
        _ = n - 1 := hmul_K
        _ = 2 ^ t * d := hmul_d.symm
    have hgd : g * C * K = d := Nat.eq_of_mul_eq_mul_left (by positivity) this
    exact ⟨g * C, by rw [← hgd]; ring⟩
  exact ⟨hcop12, hcop13, hcop23, ho1, ho2, ho3, hGC_dvd, hKC, hG2_lt, hK_lt, hKd⟩

/-- **Mod 4 exclusion criterion (Section 4, item 2).**
If `s ≥ 2` (so `4 ∣ G`), then `K % 4 = 3`, and no integer `r` satisfies `r ^ 2 ≡ -1 [ZMOD d]`. -/
theorem mod4_exclusion {p₁ p₂ p₃ t : ℕ}
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (ht : 2 ≤ t)
    (hv1 : (p₁ - 1).factorization 2 = t)
    (hv2 : (p₂ - 1).factorization 2 = t)
    (hv3 : (p₃ - 1).factorization 2 = t)
    (hk1 : p₁ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk2 : p₂ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk3 : p₃ - 1 ∣ p₁ * p₂ * p₃ - 1) :
    let n := p₁ * p₂ * p₃
    let d := (n - 1) / 2 ^ t
    let G := Nat.gcd (p₁ - 1) (Nat.gcd (p₂ - 1) (p₃ - 1))
    let C := ((p₁ - 1) / G) * ((p₂ - 1) / G) * ((p₃ - 1) / G)
    let K := (n - 1) / (G * C)
    K % 4 = 3 ∧ ¬ ∃ r : ℤ, r ^ 2 ≡ -1 [ZMOD (d : ℤ)] := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro n d G C K
  obtain ⟨_, _, _, ho1, ho2, ho3, _, hKC, hG2_lt, _, hKd⟩ :=
    carmichael3_quotient_props hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd h12 h23
      hv1 hv2 hv3 hk1 hk2 hk3
  have h4G : 4 ∣ G := by
    have hd1 : 4 ∣ p₁ - 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ht) (hv1 ▸ Nat.ordProj_dvd (p₁ - 1) 2)
    have hd2 : 4 ∣ p₂ - 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ht) (hv2 ▸ Nat.ordProj_dvd (p₂ - 1) 2)
    have hd3 : 4 ∣ p₃ - 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ht) (hv3 ▸ Nat.ordProj_dvd (p₃ - 1) 2)
    exact Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3)
  have hK4 : K % 4 = 3 := by
    have hGz : (G : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff G 4).mpr h4G
    have hodd_z : ∀ x : ℕ, Odd x → (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
      intro x ⟨m, hm⟩
      rw [hm]; push_cast
      have h2m : ∀ z : ZMod 4, (2 : ZMod 4) * z + 1 = 1 ∨ (2 : ZMod 4) * z + 1 = 3 := by decide
      exact h2m (m : ZMod 4)
    have hcast := congrArg (Nat.cast : ℕ → ZMod 4) hKC
    push_cast at hcast
    rw [hGz] at hcast
    have heq : (K : ZMod 4) * (((p₁ - 1) / G : ZMod 4) * ((p₂ - 1) / G : ZMod 4) * ((p₃ - 1) / G : ZMod 4)) =
        ((p₁ - 1) / G : ZMod 4) + ((p₂ - 1) / G : ZMod 4) + ((p₃ - 1) / G : ZMod 4) := by
      simpa [C] using hcast
    have hKz : (K : ZMod 4) = 3 :=
      zmod4_K_eq_three _ _ _ _ (hodd_z _ ho1) (hodd_z _ ho2) (hodd_z _ ho3) heq
    have hval := congrArg ZMod.val hKz
    rw [ZMod.val_natCast] at hval
    exact hval
  refine ⟨hK4, ?_⟩
  rintro ⟨r, hr⟩
  have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hG2_lt
  have hv_n : (n - 1).factorization 2 = t :=
    v2_prod_three_eq hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd hv1 hv2 hv3
  have hd_odd : ¬ 2 ∣ d := by
    have hmul : 2 ^ t * d = n - 1 := Nat.mul_div_cancel' (hv_n ▸ Nat.ordProj_dvd (n - 1) 2)
    have hd_ne : d ≠ 0 := by
      intro h0; simp [h0] at hmul
      have : 1 < n := by
        calc 1 < 2 * 2 * 2 := by norm_num
          _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul hp1.two_le hp2.two_le) hp3.two_le
      omega
    intro h2d
    have h : (2 ^ t * d).factorization 2 = (2 ^ t).factorization 2 + d.factorization 2 := by
      rw [Nat.factorization_mul (pow_ne_zero t (by norm_num)) hd_ne, add_apply]
    rw [hmul, hv_n, ic_fac_prime_pow Nat.prime_two t] at h
    have := ic_pval_pos_of_dvd (p := 2) hd_ne h2d
    omega
  have hK1 : K % 4 = 1 := prime_factor_closure_mod (m := 4) (fun x => x = 1) rfl
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) hK_pos hKd (fun q hq hqd => by
      haveI : Fact q.Prime := ⟨hq⟩
      have hq_odd : q ≠ 2 := fun h2 => hd_odd (h2 ▸ hqd)
      have hsq : (r : ZMod q) ^ 2 = -1 := by
        have hdvd : (q : ℤ) ∣ r ^ 2 - (-1) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.modEq_iff_dvd.mp hr.symm)
        have h0 : ((r ^ 2 - (-1) : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0; exact sub_eq_zero.mp h0
      have hq_ne3 : q % 4 ≠ 3 :=
        (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp ⟨(r : ZMod q), by rw [← sq]; exact hsq.symm⟩
      have hqo : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | h; exact absurd rfl hq_odd; exact h
      omega)
  omega

/-- **Mod 8 exclusion criterion (Section 4, item 2).**
If `t = 1`, `n % 8 = 3`, and base `2` passes the strong MR test for `n`, then
`K % 8 = 5`, and none of `r² ≡ 2`, `r² ≡ -2`, or `r⁴ ≡ -1 [ZMOD d]` has an integer solution. -/
theorem mod8_exclusion {p₁ p₂ p₃ : ℕ}
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hv1 : (p₁ - 1).factorization 2 = 1)
    (hv2 : (p₂ - 1).factorization 2 = 1)
    (hv3 : (p₃ - 1).factorization 2 = 1)
    (hk1 : p₁ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk2 : p₂ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk3 : p₃ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hn8 : (p₁ * p₂ * p₃) % 8 = 3)
    (hpass2 : StrongMRPass (p₁ * p₂ * p₃) ((p₁ * p₂ * p₃ - 1) / 2) 1 2) :
    let n := p₁ * p₂ * p₃
    let d := (n - 1) / 2
    let G := Nat.gcd (p₁ - 1) (Nat.gcd (p₂ - 1) (p₃ - 1))
    let C := ((p₁ - 1) / G) * ((p₂ - 1) / G) * ((p₃ - 1) / G)
    let K := (n - 1) / (G * C)
    K % 8 = 5 ∧
    (¬ ∃ r : ℤ, r ^ 2 ≡ 2 [ZMOD (d : ℤ)]) ∧
    (¬ ∃ r : ℤ, r ^ 2 ≡ -2 [ZMOD (d : ℤ)]) ∧
    (¬ ∃ r : ℤ, r ^ 4 ≡ -1 [ZMOD (d : ℤ)]) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact p₁.Prime := ⟨hp1⟩
  haveI : Fact p₂.Prime := ⟨hp2⟩
  haveI : Fact p₃.Prime := ⟨hp3⟩
  intro n d G C K
  obtain ⟨_, _, _, _, _, _, _, hKC, hG2_lt, _, hKd⟩ :=
    carmichael3_quotient_props hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd h12 h23
      hv1 hv2 hv3 hk1 hk2 hk3
  have hv_n : (n - 1).factorization 2 = 1 :=
    v2_prod_three_eq hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd hv1 hv2 hv3
  have hmul_d : 2 * d = n - 1 := by
    have := Nat.mul_div_cancel' (hv_n ▸ Nat.ordProj_dvd (n - 1) 2)
    simpa using this
  have hn1 : 1 < n := by
    calc 1 < 2 * 2 * 2 := by norm_num
      _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul hp1.two_le hp2.two_le) hp3.two_le
  have hd_odd : Odd d := by
    have hd_ne : d ≠ 0 := by intro h0; simp [h0] at hmul_d; omega
    have hndvd : ¬ 2 ∣ d := fun h2d => by
      have h : (2 * d).factorization 2 = (2 : ℕ).factorization 2 + d.factorization 2 := by
        rw [Nat.factorization_mul (by norm_num) hd_ne, add_apply]
      rw [hmul_d, hv_n, Nat.Prime.factorization_self Nat.prime_two] at h
      have := ic_pval_pos_of_dvd (p := 2) hd_ne h2d; omega
    exact Nat.odd_iff.mpr (by omega)
  have hleg_eq := (reduction_omega_ge_three hn1 (by simpa using hmul_d.symm) hd_odd
    hp1 hp1_odd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    hp2 hp2_odd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    hp3 hp3_odd (dvd_mul_left _ _)
    hpass2).1 ⟨by rw [hv1, hv2], by rw [hv2, hv3]⟩
  have hp_mod4_3 : ∀ p, p.Prime → p ≠ 2 → (p - 1).factorization 2 = 1 → p % 8 = 3 ∨ p % 8 = 7 := by
    intro p hp hpo hvp
    have h2 : 2 ∣ p - 1 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hpo; omega
    have h4 : ¬ 4 ∣ p - 1 := fun hd4 => by
      have h := ic_pval_le_of_dvd (p := 2) (by have := hp.two_le; omega) hd4
      change (2 ^ 2).factorization 2 ≤ (p - 1).factorization 2 at h
      rw [ic_fac_prime_pow Nat.prime_two 2, hvp] at h; omega
    omega
  have hp_mod8_eq : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
      (p % 8 = 3 ∨ p % 8 = 7) → (q % 8 = 3 ∨ q % 8 = 7) →
      legendreSym p 2 = legendreSym q 2 → p % 8 = q % 8 := by
    intro p q _ _ hpm hqm hl
    have h2p : legendreSym p 2 = -1 ↔ p % 8 = 3 ∨ p % 8 = 5 := by
      have hp_ne : p ≠ 2 := by rcases hpm with h | h <;> omega
      rw [legendreSym.at_two hp_ne]
      have hodd : p % 2 = 1 := by rcases hpm with h | h <;> omega
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      rcases hpm with h | h <;> simp [h, hodd]
    have h2q : legendreSym q 2 = -1 ↔ q % 8 = 3 ∨ q % 8 = 5 := by
      have hq_ne : q ≠ 2 := by rcases hqm with h | h <;> omega
      rw [legendreSym.at_two hq_ne]
      have hodd : q % 2 = 1 := by rcases hqm with h | h <;> omega
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      rcases hqm with h | h <;> simp [h, hodd]
    have hiff : p % 8 = 3 ↔ q % 8 = 3 := by
      constructor
      · intro hp3; have h := h2p.mpr (Or.inl hp3); rw [hl] at h; rcases h2q.mp h with hq3 | hq5 <;> omega
      · intro hq3; have h := h2q.mpr (Or.inl hq3); rw [← hl] at h; rcases h2p.mp h with hp3 | hp5 <;> omega
    omega
  have hp1_37 := hp_mod4_3 p₁ hp1 hp1_odd hv1
  have hp2_37 := hp_mod4_3 p₂ hp2 hp2_odd hv2
  have hp3_37 := hp_mod4_3 p₃ hp3 hp3_odd hv3
  have h12_8 : p₁ % 8 = p₂ % 8 := hp_mod8_eq p₁ p₂ hp1_37 hp2_37 hleg_eq.1
  have h23_8 : p₂ % 8 = p₃ % 8 := hp_mod8_eq p₂ p₃ hp2_37 hp3_37 hleg_eq.2
  have hp1_8 : p₁ % 8 = 3 := by
    have hm : (p₁ * p₂ * p₃) % 8 = (p₁ % 8 * (p₂ % 8) * (p₃ % 8)) % 8 := by simp [Nat.mul_mod]
    rw [hm, ← h23_8, ← h12_8] at hn8
    rcases hp1_37 with h | h
    · exact h
    · rw [h] at hn8; exact absurd hn8 (by decide)
  have hp2_8 : p₂ % 8 = 3 := by omega
  have hp3_8 : p₃ % 8 = 3 := by omega
  have hG_eq : (G : ZMod 8) = 2 ∨ (G : ZMod 8) = 6 := by
    have h2G : 2 ∣ G := Nat.dvd_gcd (by have := hp1.two_le; omega)
      (Nat.dvd_gcd (by have := hp2.two_le; omega) (by have := hp3.two_le; omega))
    have h4G : ¬ 4 ∣ G := fun hd4 => by
      have hd1 : 4 ∣ p₁ - 1 := dvd_trans hd4 (Nat.gcd_dvd_left _ _)
      have := hp1.two_le; omega
    have hG4 : G % 8 = 2 ∨ G % 8 = 6 := by omega
    rcases hG4 with h | h
    · left; have : (G : ZMod 8) = ((G % 8 : ℕ) : ZMod 8) := by simp
      rw [this, h]; norm_num
    · right; have : (G : ZMod 8) = ((G % 8 : ℕ) : ZMod 8) := by simp
      rw [this, h]; norm_num
  have hGp1 : G ∣ p₁ - 1 := Nat.gcd_dvd_left _ _
  have hGp2 : G ∣ p₂ - 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hGp3 : G ∣ p₃ - 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hpi_z : ∀ p, p.Prime → p % 8 = 3 → G ∣ p - 1 →
      (1 : ZMod 8) + (G : ZMod 8) * (((p - 1) / G : ℕ) : ZMod 8) = 3 := by
    intro p hp hp8 hGp
    have hm : 1 + G * ((p - 1) / G) = p := by
      have := Nat.mul_div_cancel' hGp; have := hp.two_le; omega
    have hc := congrArg (Nat.cast : ℕ → ZMod 8) hm
    push_cast at hc
    rw [hc]
    have : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by simp
    rw [this, hp8]; norm_num
  have hK8 : K % 8 = 5 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod 8) hKC
    push_cast at hcast
    have hKz : (K : ZMod 8) = 5 := zmod8_K_eq_five (G : ZMod 8)
      (((p₁ - 1) / G : ℕ) : ZMod 8) (((p₂ - 1) / G : ℕ) : ZMod 8) (((p₃ - 1) / G : ℕ) : ZMod 8)
      (K : ZMod 8) hG_eq (hpi_z p₁ hp1 hp1_8 hGp1) (hpi_z p₂ hp2 hp2_8 hGp2)
      (hpi_z p₃ hp3 hp3_8 hGp3) (by simpa [C] using hcast)
    have hval := congrArg ZMod.val hKz
    rw [ZMod.val_natCast] at hval
    exact hval
  have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hG2_lt
  have hq_odd_of_dvd : ∀ q, q.Prime → q ∣ d → q ≠ 2 := by
    intro q _ hqd h2; subst h2; rcases hd_odd with ⟨m, hm⟩; omega
  refine ⟨hK8, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have hK17 : K % 8 = 1 ∨ K % 8 = 7 :=
      prime_factor_closure_mod (m := 8) (fun x => x = 1 ∨ x = 7) (Or.inl rfl)
        (fun a b ha hb => by rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [Nat.mul_mod, ha, hb] <;> simp)
        hK_pos hKd (fun q hq hqd => by
          haveI : Fact q.Prime := ⟨hq⟩
          have hqo := hq_odd_of_dvd q hq hqd
          have hsq : (r : ZMod q) ^ 2 = 2 := by
            have hdvd : (q : ℤ) ∣ r ^ 2 - 2 :=
              dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.modEq_iff_dvd.mp hr.symm)
            have h0 : ((r ^ 2 - 2 : ℤ) : ZMod q) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
            push_cast at h0; exact sub_eq_zero.mp h0
          exact (ZMod.exists_sq_eq_two_iff hqo).mp ⟨(r : ZMod q), by rw [← sq]; exact hsq.symm⟩)
    omega
  · rintro ⟨r, hr⟩
    have hK13 : K % 8 = 1 ∨ K % 8 = 3 :=
      prime_factor_closure_mod (m := 8) (fun x => x = 1 ∨ x = 3) (Or.inl rfl)
        (fun a b ha hb => by rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [Nat.mul_mod, ha, hb] <;> simp)
        hK_pos hKd (fun q hq hqd => by
          haveI : Fact q.Prime := ⟨hq⟩
          have hqo := hq_odd_of_dvd q hq hqd
          have hsq : (r : ZMod q) ^ 2 = -2 := by
            have hdvd : (q : ℤ) ∣ r ^ 2 - (-2) :=
              dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.modEq_iff_dvd.mp hr.symm)
            have h0 : ((r ^ 2 - (-2) : ℤ) : ZMod q) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
            push_cast at h0; exact sub_eq_zero.mp h0
          have hm2_nz : ((-2 : ℤ) : ZMod q) ≠ 0 := by
            intro h0
            rw [Int.cast_neg, Int.cast_ofNat] at h0
            have h20 : (2 : ZMod q) = 0 := neg_eq_zero.mp h0
            have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
            exact hqo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
          have hleg1 : legendreSym q (-2) = 1 :=
            (legendreSym.eq_one_iff q hm2_nz).mpr ⟨(r : ZMod q), by rw [← sq]; simpa using hsq.symm⟩
          have hmul_leg : legendreSym q (-2) = legendreSym q (-1) * legendreSym q 2 := by
            rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul]
          rw [hmul_leg, legendreSym.at_neg_one hqo, legendreSym.at_two hqo] at hleg1
          have hc4 : ZMod.χ₄ (q : ℕ) = if q % 4 = 1 then 1 else -1 := by
            rw [ZMod.χ₄_nat_eq_if_mod_four]
            have : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | ho; exact absurd rfl hqo; exact ho
            split_ifs <;> omega
          have hc8 : ZMod.χ₈ (q : ℕ) = if q % 8 = 1 ∨ q % 8 = 7 then 1 else -1 := by
            rw [ZMod.χ₈_nat_eq_if_mod_eight]
            have : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | ho; exact absurd rfl hqo; exact ho
            split_ifs <;> omega
          rw [hc4, hc8] at hleg1
          by_cases h1 : q % 4 = 1 <;> by_cases h2 : q % 8 = 1 ∨ q % 8 = 7
          · rcases h2 with h2 | h2 <;> [exact Or.inl h2; omega]
          · simp [h1, h2] at hleg1
          · simp [h1, h2] at hleg1
          · have hqo' : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | ho; exact absurd rfl hqo; exact ho
            omega)
    omega
  · rintro ⟨r, hr⟩
    have hK1 : K % 8 = 1 :=
      prime_factor_closure_mod (m := 8) (fun x => x = 1) rfl
        (fun a b ha hb => by rw [Nat.mul_mod, ha, hb])
        hK_pos hKd (fun q hq hqd => by
          haveI : Fact q.Prime := ⟨hq⟩
          have hqo := hq_odd_of_dvd q hq hqd
          have h4 : (r : ZMod q) ^ 4 = -1 := by
            have hdvd : (q : ℤ) ∣ r ^ 4 - (-1) :=
              dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.modEq_iff_dvd.mp hr.symm)
            have h0 : ((r ^ 4 - (-1) : ℤ) : ZMod q) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
            push_cast at h0; exact sub_eq_zero.mp h0
          have hr_ne0 : (r : ZMod q) ≠ 0 := by
            intro h0; rw [h0] at h4; norm_num at h4
          let ru : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
          have h8 : ru ^ 8 = 1 := by
            ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, ru, Units.val_mk0]
            have : (r : ZMod q) ^ 8 = ((r : ZMod q) ^ 4) ^ 2 := by ring
            rw [this, h4]; norm_num
          have hne4 : ru ^ 4 ≠ 1 := by
            intro h1
            have h41 : (r : ZMod q) ^ 4 = 1 := by simpa [ru] using congrArg Units.val h1
            have h20 : (2 : ZMod q) = 0 := by
              have h1 : (r : ZMod q) ^ 4 - (r : ZMod q) ^ 4 = 0 := sub_self _
              have hs : (1 : ZMod q) - (-1) = (r : ZMod q) ^ 4 - (r : ZMod q) ^ 4 :=
                congrArg₂ Sub.sub h41.symm h4.symm
              rw [show (2 : ZMod q) = 1 - (-1) by ring, hs, h1]
            have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
            exact hqo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
          have hdvd8 : orderOf ru ∣ 8 := orderOf_dvd_iff_pow_eq_one.mpr h8
          have hndvd4 : ¬ orderOf ru ∣ 4 := fun h => hne4 (orderOf_dvd_iff_pow_eq_one.mp h)
          have hord8 : orderOf ru = 8 := by
            have hle : orderOf ru ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd8
            have hne1 : orderOf ru ≠ 1 := fun h => hndvd4 (by rw [h]; norm_num)
            have hne2 : orderOf ru ≠ 2 := fun h => hndvd4 (by rw [h]; norm_num)
            have hne4' : orderOf ru ≠ 4 := fun h => hndvd4 (by rw [h])
            interval_cases orderOf ru <;> omega
          have h8q : 8 ∣ q - 1 := by
            rw [← hord8, ← Nat.totient_prime hq, ← ZMod.card_units_eq_totient]
            exact orderOf_dvd_card
          have hq_ge : 1 ≤ q := hq.one_lt.le
          rcases h8q with ⟨k, hk⟩
          omega)
    omega

/-- **Mod 3 exclusion criterion (Section 4, item 2).**
If `v₃(n - 1) = 1` and base `3` passes the strong MR test for `n`, then `K % 3 = 2`,
`K ∣ d / 3`, and no integer `r` satisfies `r ^ 2 + r + 1 ≡ 0 [ZMOD (d / 3)]`. -/
theorem mod3_exclusion {p₁ p₂ p₃ t : ℕ}
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hv1 : (p₁ - 1).factorization 2 = t)
    (hv2 : (p₂ - 1).factorization 2 = t)
    (hv3 : (p₃ - 1).factorization 2 = t)
    (hk1 : p₁ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk2 : p₂ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hk3 : p₃ - 1 ∣ p₁ * p₂ * p₃ - 1)
    (hv3_n : (p₁ * p₂ * p₃ - 1).factorization 3 = 1)
    (hpass3 : StrongMRPass (p₁ * p₂ * p₃) ((p₁ * p₂ * p₃ - 1) / 2 ^ t) t 3) :
    let n := p₁ * p₂ * p₃
    let d := (n - 1) / 2 ^ t
    let G := Nat.gcd (p₁ - 1) (Nat.gcd (p₂ - 1) (p₃ - 1))
    let C := ((p₁ - 1) / G) * ((p₂ - 1) / G) * ((p₃ - 1) / G)
    let K := (n - 1) / (G * C)
    K % 3 = 2 ∧ K ∣ d / 3 ∧ ¬ ∃ r : ℤ, r ^ 2 + r + 1 ≡ 0 [ZMOD ((d / 3) : ℤ)] := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Fact p₁.Prime := ⟨hp1⟩
  haveI : Fact p₂.Prime := ⟨hp2⟩
  haveI : Fact p₃.Prime := ⟨hp3⟩
  intro n d G C K
  obtain ⟨_, _, _, _, _, _, hGC_dvd, hKC, hG2_lt, _, _⟩ :=
    carmichael3_quotient_props hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd h12 h23
      hv1 hv2 hv3 hk1 hk2 hk3
  have hv_n : (n - 1).factorization 2 = t :=
    v2_prod_three_eq hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd hv1 hv2 hv3
  have hmul_d : 2 ^ t * d = n - 1 := Nat.mul_div_cancel' (hv_n ▸ Nat.ordProj_dvd (n - 1) 2)
  have hn1 : 1 < n := by
    calc 1 < 2 * 2 * 2 := by norm_num
      _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul hp1.two_le hp2.two_le) hp3.two_le
  have hd_odd : Odd d := by
    have hd_ne : d ≠ 0 := by intro h0; simp [h0] at hmul_d; omega
    have hndvd : ¬ 2 ∣ d := fun h2d => by
      have h : (2 ^ t * d).factorization 2 = (2 ^ t).factorization 2 + d.factorization 2 := by
        rw [Nat.factorization_mul (pow_ne_zero t (by norm_num)) hd_ne, add_apply]
      rw [hmul_d, hv_n, ic_fac_prime_pow Nat.prime_two t] at h
      have := ic_pval_pos_of_dvd (p := 2) hd_ne h2d; omega
    exact Nat.odd_iff.mpr (by omega)
  have h3_dvd_n1 : 3 ∣ n - 1 := by
    have h3 : 3 ^ (n - 1).factorization 3 ∣ n - 1 := Nat.ordProj_dvd (n - 1) 3
    rw [hv3_n, pow_one] at h3; exact h3
  have h3_cop_n : Nat.Coprime 3 n := hpass3.coprime hn1 hmul_d.symm
  -- Equal Legendre symbols (3 / p₁) = (3 / p₂) = (3 / p₃) via `reduction_omega_ge_three`
  have hleg3_eq := (reduction_omega_ge_three hn1 hmul_d.symm hd_odd
    hp1 hp1_odd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    hp2 hp2_odd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    hp3 hp3_odd (dvd_mul_left _ _)
    hpass3).1 ⟨by rw [hv1, hv2], by rw [hv2, hv3]⟩
  have hp_mod4_eq : ∀ (p q : ℕ), p.Prime → p ≠ 2 → (p - 1).factorization 2 = t →
      q.Prime → q ≠ 2 → (q - 1).factorization 2 = t → p % 4 = q % 4 := by
    intro p q hp hpo hvp hq hqo hvq
    have ht1 : 1 ≤ t := by
      have : 2 ∣ p - 1 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hpo; omega
      rw [← hvp]; exact Nat.succ_le_of_lt (ic_pval_pos_of_dvd (p := 2) (by have := hp.two_le; omega) this)
    by_cases ht2 : t = 1
    · rw [ht2] at hvp hvq
      have hnp : ¬ 4 ∣ p - 1 := fun h4 => by
        have := ic_pval_le_of_dvd (p := 2) (by have := hp.two_le; omega) h4
        change (2 ^ 2).factorization 2 ≤ _ at this
        rw [ic_fac_prime_pow Nat.prime_two 2] at this; omega
      have hnq : ¬ 4 ∣ q - 1 := fun h4 => by
        have := ic_pval_le_of_dvd (p := 2) (by have := hq.two_le; omega) h4
        change (2 ^ 2).factorization 2 ≤ _ at this
        rw [ic_fac_prime_pow Nat.prime_two 2] at this; omega
      have hp2 : 2 ∣ p - 1 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hpo; omega
      have hq2 : 2 ∣ q - 1 := by rcases hq.eq_two_or_odd with rfl | h; exact absurd rfl hqo; omega
      omega
    · have ht_ge2 : 2 ≤ t := by omega
      have h4p : 4 ∣ p - 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ht_ge2) (hvp ▸ Nat.ordProj_dvd (p - 1) 2)
      have h4q : 4 ∣ q - 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ht_ge2) (hvq ▸ Nat.ordProj_dvd (q - 1) 2)
      have := hp.two_le; have := hq.two_le; omega
  have hp_mod3_eq : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ 2 → p ∣ n → (p - 1).factorization 2 = t →
      q ≠ 2 → q ∣ n → (q - 1).factorization 2 = t → legendreSym p 3 = legendreSym q 3 → p % 3 = q % 3 := by
    intro p q _ _ hpo hpd hvp hqo hqd hvq hleg_eq
    have hp : p.Prime := Fact.out
    have hq : q.Prime := Fact.out
    have h4eq := hp_mod4_eq p q hp hpo hvp hq hqo hvq
    have hp_m3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnd : ¬ 3 ∣ p := by
        exact (Nat.prime_three.coprime_iff_not_dvd.mp (h3_cop_n.coprime_dvd_right hpd))
      omega
    have hq_m3 : q % 3 = 1 ∨ q % 3 = 2 := by
      have hnd : ¬ 3 ∣ q := by
        exact (Nat.prime_three.coprime_iff_not_dvd.mp (h3_cop_n.coprime_dvd_right hqd))
      omega
    have hlp3_eq : legendreSym 3 (p : ℤ) = legendreSym 3 (q : ℤ) := by
      by_cases hm4 : p % 4 = 1
      · have hqm4 : q % 4 = 1 := by omega
        have hr1 : legendreSym 3 (p : ℤ) = legendreSym p (3 : ℤ) :=
          legendreSym.quadratic_reciprocity_one_mod_four hm4 (by norm_num : 3 ≠ 2)
        have hr2 : legendreSym 3 (q : ℤ) = legendreSym q (3 : ℤ) :=
          legendreSym.quadratic_reciprocity_one_mod_four hqm4 (by norm_num : 3 ≠ 2)
        rw [hr1, hr2, hleg_eq]
      · have h4_ne : p % 4 = 3 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hpo; omega
        have hqm4 : q % 4 = 3 := by omega
        have h1 : legendreSym 3 (p : ℤ) = -legendreSym p (3 : ℤ) :=
          legendreSym.quadratic_reciprocity_three_mod_four h4_ne (by norm_num : 3 % 4 = 3)
        have h2 : legendreSym 3 (q : ℤ) = -legendreSym q (3 : ℤ) :=
          legendreSym.quadratic_reciprocity_three_mod_four hqm4 (by norm_num : 3 % 4 = 3)
        rw [h1, h2, hleg_eq]
    have h1_3 : legendreSym 3 (1 : ℤ) = 1 := legendreSym.at_one 3
    have h2_3 : legendreSym 3 (2 : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff 3).mpr (by simpa using not_isSquare_two_mod3)
    rcases hp_m3 with hpm | hpm <;> rcases hq_m3 with hqm | hqm
    · omega
    · exfalso
      have hp_l : legendreSym 3 (p : ℤ) = 1 := by
        rw [legendreSym.mod 3 (p : ℤ)]
        have hmod : (p : ℤ) % (3 : ℕ) = 1 := by omega
        rw [hmod]; exact h1_3
      have hq_l : legendreSym 3 (q : ℤ) = -1 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        have hmod : (q : ℤ) % (3 : ℕ) = 2 := by omega
        rw [hmod]; exact h2_3
      omega
    · exfalso
      have hp_l : legendreSym 3 (p : ℤ) = -1 := by
        rw [legendreSym.mod 3 (p : ℤ)]
        have hmod : (p : ℤ) % (3 : ℕ) = 2 := by omega
        rw [hmod]; exact h2_3
      have hq_l : legendreSym 3 (q : ℤ) = 1 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        have hmod : (q : ℤ) % (3 : ℕ) = 1 := by omega
        rw [hmod]; exact h1_3
      omega
    · omega
  have h12_m3 : p₁ % 3 = p₂ % 3 :=
    hp_mod3_eq p₁ p₂ hp1_odd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hv1
      hp2_odd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hv2 hleg3_eq.1
  have h23_m3 : p₂ % 3 = p₃ % 3 :=
    hp_mod3_eq p₂ p₃ hp2_odd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hv2
      hp3_odd (dvd_mul_left _ _) hv3 hleg3_eq.2
  have hp1_m3 : p₁ % 3 = 1 := by
    have hn_m3 : (p₁ * p₂ * p₃) % 3 = 1 := by rcases h3_dvd_n1 with ⟨k, hk⟩; omega
    have hm : (p₁ * p₂ * p₃) % 3 = (p₁ % 3 * (p₂ % 3) * (p₃ % 3)) % 3 := by simp [Nat.mul_mod]
    rw [hm, ← h23_m3, ← h12_m3] at hn_m3
    have : p₁ % 3 = 0 ∨ p₁ % 3 = 1 ∨ p₁ % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [h] at hn_m3; exact absurd hn_m3 (by decide)
    · exact h
    · rw [h] at hn_m3; exact absurd hn_m3 (by decide)
  have hp2_m3 : p₂ % 3 = 1 := by omega
  have hp3_m3 : p₃ % 3 = 1 := by omega
  have h3G : 3 ∣ G := Nat.dvd_gcd (by have := hp1.two_le; omega)
    (Nat.dvd_gcd (by have := hp2.two_le; omega) (by have := hp3.two_le; omega))
  have h3_ndvd_C : ¬ 3 ∣ C := by
    intro h3C
    have hmul : G * C * K = n - 1 := Nat.mul_div_cancel' hGC_dvd
    have h9 : 9 ∣ n - 1 := by
      rcases h3G with ⟨g, hg⟩; rcases h3C with ⟨c, hc⟩
      exact ⟨g * c * K, by rw [← hmul, hg, hc]; ring⟩
    have hle := ic_pval_le_of_dvd (p := 3) (by omega) h9
    have h9eq : (3 ^ 2).factorization 3 = 2 := ic_fac_prime_pow Nat.prime_three 2
    change (3 ^ 2).factorization 3 ≤ (n - 1).factorization 3 at hle
    rw [h9eq, hv3_n] at hle; omega
  have h3_ndvd_K : ¬ 3 ∣ K := by
    intro h3K
    have hmul : G * C * K = n - 1 := Nat.mul_div_cancel' hGC_dvd
    have h9 : 9 ∣ n - 1 := by
      rcases h3G with ⟨g, hg⟩; rcases h3K with ⟨k, hk⟩
      exact ⟨g * C * k, by rw [← hmul, hg, hk]; ring⟩
    have hle := ic_pval_le_of_dvd (p := 3) (by omega) h9
    have h9eq : (3 ^ 2).factorization 3 = 2 := ic_fac_prime_pow Nat.prime_three 2
    change (3 ^ 2).factorization 3 ≤ (n - 1).factorization 3 at hle
    rw [h9eq, hv3_n] at hle; omega
  have h3d : 3 ∣ d := by
    have hcop23 : Nat.Coprime (2 ^ t) 3 := (by decide : Nat.Coprime 2 3).pow_left t
    exact hcop23.symm.dvd_of_dvd_mul_left (by rw [hmul_d]; exact h3_dvd_n1)
  have hK_dvd_d3 : K ∣ d / 3 := by
    have hmul3 : 3 * (d / 3) = d := Nat.mul_div_cancel' h3d
    have hmul_K : G * C * K = n - 1 := Nat.mul_div_cancel' hGC_dvd
    have h2tG : 2 ^ t ∣ G :=
      Nat.dvd_gcd (hv1 ▸ Nat.ordProj_dvd (p₁ - 1) 2)
        (Nat.dvd_gcd (hv2 ▸ Nat.ordProj_dvd (p₂ - 1) 2) (hv3 ▸ Nat.ordProj_dvd (p₃ - 1) 2))
    have h6tG : 3 * 2 ^ t ∣ G :=
      ((by decide : Nat.Coprime 3 2).pow_right t).mul_dvd_of_dvd_of_dvd h3G h2tG
    rcases h6tG with ⟨g', hg'⟩
    have hmul_eq : (3 * 2 ^ t) * (g' * C * K) = (3 * 2 ^ t) * (d / 3) := by
      calc (3 * 2 ^ t) * (g' * C * K) = G * C * K := by rw [hg']; ring
        _ = n - 1 := hmul_K
        _ = 2 ^ t * d := hmul_d.symm
        _ = 2 ^ t * (3 * (d / 3)) := by rw [hmul3]
        _ = (3 * 2 ^ t) * (d / 3) := by ring
    have heq : g' * C * K = d / 3 := Nat.eq_of_mul_eq_mul_left (by positivity) hmul_eq
    exact ⟨g' * C, by rw [← heq]; ring⟩
  have hK_mod3 : K % 3 = 2 := by
    have hGz : (G : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff G 3).mpr h3G
    have hu_nz : ∀ x : ℕ, ¬ 3 ∣ x → (x : ZMod 3) ≠ 0 :=
      fun x hx h0 => hx ((ZMod.natCast_eq_zero_iff x 3).mp h0)
    have h1_nd : ¬ 3 ∣ (p₁ - 1) / G := fun h => h3_ndvd_C (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have h2_nd : ¬ 3 ∣ (p₂ - 1) / G := fun h => h3_ndvd_C (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have h3_nd : ¬ 3 ∣ (p₃ - 1) / G := fun h => h3_ndvd_C (dvd_mul_of_dvd_right h _)
    have hcast := congrArg (Nat.cast : ℕ → ZMod 3) hKC
    push_cast at hcast
    rw [hGz] at hcast
    have heq : (K : ZMod 3) * ((((p₁ - 1) / G : ℕ) : ZMod 3) * (((p₂ - 1) / G : ℕ) : ZMod 3) * (((p₃ - 1) / G : ℕ) : ZMod 3)) =
        (((p₁ - 1) / G : ℕ) : ZMod 3) + (((p₂ - 1) / G : ℕ) : ZMod 3) + (((p₃ - 1) / G : ℕ) : ZMod 3) := by
      have h := hcast
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at h
      simpa [C] using h
    have hKz : (K : ZMod 3) = 2 :=
      zmod3_K_eq_two _ _ _ _ (hu_nz _ h1_nd) (hu_nz _ h2_nd) (hu_nz _ h3_nd) (hu_nz _ h3_ndvd_K) heq
    have hval := congrArg ZMod.val hKz
    rw [ZMod.val_natCast] at hval
    exact hval
  refine ⟨hK_mod3, hK_dvd_d3, ?_⟩
  rintro ⟨r, hr⟩
  have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hG2_lt
  have hK1 : K % 3 = 1 := prime_factor_closure_mod (m := 3) (fun x => x = 1) rfl
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) hK_pos hK_dvd_d3 (fun q hq hqd => by
      haveI : Fact q.Prime := ⟨hq⟩
      have hq_ne3 : q ≠ 3 := by
        intro h3; subst h3
        have hmul3 : 3 * (d / 3) = d := Nat.mul_div_cancel' h3d
        have h9 : 9 ∣ n - 1 := by
          rcases hqd with ⟨k, hk⟩
          exact ⟨2 ^ t * k, by rw [← hmul_d, ← hmul3, hk]; ring⟩
        have hle := ic_pval_le_of_dvd (p := 3) (by omega) h9
        have h9eq : (3 ^ 2).factorization 3 = 2 := ic_fac_prime_pow Nat.prime_three 2
        change (3 ^ 2).factorization 3 ≤ (n - 1).factorization 3 at hle
        rw [h9eq, hv3_n] at hle; omega
      have hpoly : (r : ZMod q) ^ 2 + (r : ZMod q) + 1 = 0 := by
        have hdvd_d3 : ((d / 3 : ℕ) : ℤ) ∣ r ^ 2 + r + 1 := by
          have := Int.modEq_iff_dvd.mp hr.symm
          simpa using this
        have hdvd : (q : ℤ) ∣ r ^ 2 + r + 1 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hqd) hdvd_d3
        have h0 : ((r ^ 2 + r + 1 : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0; exact h0
      have hr_cube : (r : ZMod q) ^ 3 = 1 := by
        have : (r : ZMod q) ^ 3 - 1 = ((r : ZMod q) - 1) * ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) := by ring
        rw [hpoly, mul_zero] at this; exact sub_eq_zero.mp this
      have hr_ne1 : (r : ZMod q) ≠ 1 := by
        intro h1; rw [h1] at hpoly
        have h30 : (3 : ZMod q) = 0 := by linear_combination hpoly
        have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
        exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hdvd)
      have hr_ne0 : (r : ZMod q) ≠ 0 := by
        intro h0; rw [h0] at hpoly; norm_num at hpoly
      let ru : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
      have hord_dvd3 : orderOf ru ∣ 3 := by
        rw [orderOf_dvd_iff_pow_eq_one]; ext; simpa [ru] using hr_cube
      have hord_ne1 : orderOf ru ≠ 1 := by
        intro h1; exact hr_ne1 (by simpa [ru] using congrArg Units.val (orderOf_eq_one_iff.mp h1))
      have hord3 : orderOf ru = 3 :=
        (Nat.prime_three.eq_one_or_self_of_dvd _ hord_dvd3).resolve_left hord_ne1
      have h3_dvd_qm1 : 3 ∣ q - 1 := by
        rw [← hord3, ← Nat.totient_prime hq, ← ZMod.card_units_eq_totient]
        exact orderOf_dvd_card
      have hq_ge : 1 ≤ q := hq.one_lt.le
      rcases h3_dvd_qm1 with ⟨k, hk⟩
      omega)
  omega

end GrhMrExplicit
