import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Basic Definitions and Prime-Base Closure (Lemma 2.1)

This module defines the strong Miller-Rabin (MR) pass condition for an odd integer `n > 1`
with `n - 1 = 2 ^ s * d` (`Odd d`, `s ≥ 1`), proves its basic consequences (Fermat's
congruence, coprimality to `n` and any divisor `m ∣ n`), and formalizes the forward
prime-base closure principle (Lemma 2.1 of the paper).
-/

namespace GrhMrExplicit

/-- A base `a : ℕ` passes the strong Miller-Rabin test for `n` (with `n - 1 = 2 ^ s * d`). -/
def StrongMRPass (n d s a : ℕ) : Prop :=
  (a : ZMod n) ^ d = 1 ∨ ∃ j < s, (a : ZMod n) ^ (2 ^ j * d) = -1

/-- Every base passing the strong MR test satisfies Fermat's congruence `a ^ (n - 1) ≡ 1 [MOD n]`. -/
theorem StrongMRPass.fermat {n d s a : ℕ} (hn : n - 1 = 2 ^ s * d)
    (hpass : StrongMRPass n d s a) :
    (a : ZMod n) ^ (n - 1) = 1 := by
  rw [hn]
  rcases hpass with h | ⟨j, hj, h⟩
  · rw [pow_mul', h, one_pow]
  · have hstep : 2 ^ (j + 1) * d = (2 ^ j * d) * 2 := by ring
    have hs : j + 1 ≤ s := hj
    have hdvd : 2 ^ (j + 1) * d ∣ 2 ^ s * d :=
      Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hs) d
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hstep, pow_mul, h]
    simp

/-- Every base passing the strong MR test for `n > 1` is coprime to `n`. -/
theorem StrongMRPass.coprime {n d s a : ℕ} (hn1 : 1 < n) (hn : n - 1 = 2 ^ s * d)
    (hpass : StrongMRPass n d s a) :
    Nat.Coprime a n := by
  have hferm : (a : ZMod n) ^ (n - 1) = 1 := hpass.fermat hn
  have hpos : 0 < n - 1 := Nat.sub_pos_of_lt hn1
  have hu : IsUnit (a : ZMod n) := isUnit_iff_exists_inv.mpr ⟨(a : ZMod n) ^ (n - 2), by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]; exact hferm⟩
  exact (ZMod.isUnit_iff_coprime a n).mp hu

/-- Every base passing the strong MR test for `n` maps to a unit mod any divisor `m ∣ n`
whose `(n - 1)`-st power is `1`. -/
theorem StrongMRPass.unit_mod_dvd {n d s a m : ℕ} (hn1 : 1 < n) (hn : n - 1 = 2 ^ s * d)
    (hm : m ∣ n) (hpass : StrongMRPass n d s a) :
    ∃ hcop : Nat.Coprime a m, (ZMod.unitOfCoprime a hcop) ^ (n - 1) = 1 := by
  have hcop_n : Nat.Coprime a n := hpass.coprime hn1 hn
  have hcop_m : Nat.Coprime a m := hcop_n.coprime_dvd_right hm
  refine ⟨hcop_m, ?_⟩
  ext
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
  have hferm : (a : ZMod n) ^ (n - 1) = 1 := hpass.fermat hn
  have hmap := congrArg (ZMod.castHom hm (ZMod m)) hferm
  simpa only [map_pow, map_natCast, map_one] using hmap

/-- **Lemma 2.1 (Prime-base closure).**
Let `m ∣ n`, let `H` be a subgroup of `(ZMod m)ˣ`, and let `X : ℕ`.
If no prime `ℓ ≤ X` divides `n` and every prime `ℓ ≤ X` maps into `H`, then every integer
`k` with `1 ≤ k ≤ X` is coprime to `m` and maps into `H`. -/
theorem prime_base_closure {n m X : ℕ} (_hm : m ∣ n) (H : Subgroup (ZMod m)ˣ)
    (hprime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ X →
      ¬ ℓ ∣ n ∧ ∃ hcop : Nat.Coprime ℓ m, ZMod.unitOfCoprime ℓ hcop ∈ H) :
    ∀ k : ℕ, 1 ≤ k → k ≤ X →
      ∃ hcop : Nat.Coprime k m, ZMod.unitOfCoprime k hcop ∈ H := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkX
    by_cases h1 : k = 1
    · subst h1
      refine ⟨Nat.coprime_one_left m, ?_⟩
      have : ZMod.unitOfCoprime 1 (Nat.coprime_one_left m) = 1 := by
        ext; simp
      rw [this]
      exact H.one_mem
    · have hgt1 : 1 < k := lt_of_le_of_ne hk1 (Ne.symm h1)
      let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ k := Nat.minFac_dvd k
      have hplek : p ≤ k := Nat.le_of_dvd (by omega) hpdvd
      have hpleX : p ≤ X := le_trans hplek hkX
      rcases hpdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hq; omega
        · omega
      have hqlt : q < k := by
        have hp2 : 2 ≤ p := hp.two_le
        calc q = 1 * q := by ring
          _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = k := hq.symm
      obtain ⟨_, hcop_p, hpH⟩ := hprime p hp hpleX
      obtain ⟨hcop_q, hqH⟩ := ih q hqlt hq1 (le_trans (le_of_lt hqlt) hkX)
      have hcop_k : Nat.Coprime k m := by
        rw [hq]
        exact hcop_p.mul_left hcop_q
      refine ⟨hcop_k, ?_⟩
      have hmul : ZMod.unitOfCoprime k hcop_k =
          ZMod.unitOfCoprime p hcop_p * ZMod.unitOfCoprime q hcop_q := by
        ext
        simp [hq, ZMod.coe_unitOfCoprime]
      rw [hmul]
      exact H.mul_mem hpH hqH

end GrhMrExplicit
