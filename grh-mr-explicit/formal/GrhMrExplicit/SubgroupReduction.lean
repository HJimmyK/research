import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import GrhMrExplicit.Basic

/-!
# Local Subgroup Reduction (Lemma 2.2) and Korselt Bottleneck Isolation (Theorem 2)

This module formalizes:
1. Non-squarefree case (`p ^ 2 ∣ n`): `H = {u ∈ (ZMod (p ^ 2))ˣ | u ^ (p - 1) = 1}` has
   index `p` and contains every MR-passing base.
2. Semiprime case (`n = p * q`, `p < q` odd primes): `H = {u ∈ (ZMod q)ˣ | u ^ (n - 1) = 1}`
   has cardinality `gcd(p - 1, q - 1)`, index `(q - 1) / gcd(p - 1, q - 1) ≥ 2`, and satisfies
   `q - 1 ≤ H.index * (p - 1)` and `q ^ 3 > n ^ 2 → (Nat.card H) ^ 2 < q`.
3. Squarefree `ω(n) ≥ 3` case: uniform 2-adic order valuation across all prime divisors `p ∣ n`,
   Legendre symbol characterization `legendreSym p u = -1 ↔ v₂(ord u) = v₂(p - 1)`, and the
   three subcases (equal `v₂`, unique minimum `v₂`, two attaining minimum `v₂`).
4. Korselt bottleneck isolation (Theorem 2): if `n = p₁ * p₂ * p₃` with distinct odd primes
   sharing `v₂(pᵢ - 1) = t` is not Carmichael, then for a prime `p ∈ {p₁, p₂, p₃}` with
   `¬ (p - 1 ∣ n - 1)`, the subgroup `H = {u ∈ (ZMod p)ˣ | u ^ (n - 1) = 1}` has odd index
   `H.index ≥ 3`.
-/

namespace GrhMrExplicit

/-- Subgroup of `(ZMod m)ˣ` consisting of elements killed by exponent `e`. -/
def powEqOneSubgroup (m e : ℕ) : Subgroup (ZMod m)ˣ where
  carrier := {u | u ^ e = 1}
  one_mem' := one_pow e
  mul_mem' {a b} ha hb := by
    show (a * b) ^ e = 1
    rw [mul_pow, ha, hb, one_mul]
  inv_mem' {a} ha := by
    show a⁻¹ ^ e = 1
    rw [inv_pow, ha, inv_one]

/-- In a finite cyclic group `G` of order `N`, the subgroup `{u | u ^ e = 1}` has
cardinality `Nat.gcd N e` and index `N / Nat.gcd N e`. -/
lemma card_pow_eq_one_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G] {e : ℕ}
    (he : 0 < e) :
    Nat.card {u : G // u ^ e = 1} = Nat.gcd (Fintype.card G) e := by
  classical
  have hN : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  let d := Nat.gcd (Fintype.card G) e
  let q := Fintype.card G / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left e hN
  have hd_dvd_N : d ∣ Fintype.card G := Nat.gcd_dvd_left _ _
  have hq_mul : q * d = Fintype.card G := Nat.div_mul_cancel hd_dvd_N
  let h : G := g ^ q
  have hord_h : orderOf h = d := by
    have hq_pos : 0 < q := by
      have := Nat.div_pos (Nat.le_of_dvd hN hd_dvd_N) hd_pos
      exact this
    rw [orderOf_pow g, hord_g, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd_dvd_N)]
    exact Nat.div_div_self hd_dvd_N (Nat.ne_of_gt hN)
  -- The set `{u | u ^ e = 1}` equals `Subgroup.zpowers h`
  have hset : ∀ u : G, u ^ e = 1 ↔ u ∈ Subgroup.zpowers h := by
    intro u
    constructor
    · intro hu
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      rw [← zpow_natCast, ← zpow_mul] at hu
      have hdvd : (Fintype.card G : ℤ) ∣ k * e := by
        rw [← hord_g]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hu
      have hdvd_nat : Fintype.card G ∣ (k * e).natAbs := Int.natCast_dvd.mp hdvd
      have hdvd' : q ∣ k.natAbs := by
        have h1 : q * d ∣ k.natAbs * e := by
          simpa [hq_mul, Int.natAbs_mul] using hdvd_nat
        have hcop : Nat.Coprime q (e / d) := by
          have := Nat.coprime_div_gcd_div_gcd (m := Fintype.card G) (n := e) hd_pos
          exact this
        have h2 : q * d ∣ k.natAbs * (d * (e / d)) := by
          rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        have h3 : q * d ∣ (k.natAbs * (e / d)) * d := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using h2
        have h4 : q ∣ k.natAbs * (e / d) := Nat.dvd_of_mul_dvd_mul_right hd_pos h3
        exact hcop.dvd_of_dvd_mul_right h4
      have hqdvd_int : (q : ℤ) ∣ k := Int.natCast_dvd.mpr hdvd'
      rcases hqdvd_int with ⟨m, rfl⟩
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨m, ?_⟩
      show h ^ m = g ^ ((q : ℤ) * m)
      dsimp only [h]
      rw [← zpow_natCast, zpow_mul]
    · intro hu
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      have hhe : h ^ e = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord_h]
        exact Nat.gcd_dvd_right _ _
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hhe, one_zpow]
  have hcard_eq : Nat.card {u : G // u ^ e = 1} = Nat.card (Subgroup.zpowers h) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight hset)
  rw [hcard_eq, Nat.card_zpowers, hord_h]

/-- **Lemma 2.2(1): Non-squarefree case (`p ^ 2 ∣ n`).**
For an odd prime `p` with `p ^ 2 ∣ n`, every MR-passing base maps into
`H = powEqOneSubgroup (p ^ 2) (p - 1)`, and `H.index = p`. -/
theorem reduction_non_squarefree {n d s p a : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hn1 : 1 < n) (hn : n - 1 = 2 ^ s * d)
    (hp2 : p ^ 2 ∣ n) (hpass : StrongMRPass n d s a) :
    ∃ hcop : Nat.Coprime a (p ^ 2),
      ZMod.unitOfCoprime a hcop ∈ powEqOneSubgroup (p ^ 2) (p - 1) := by
  obtain ⟨hcop, hferm⟩ := hpass.unit_mod_dvd hn1 hn hp2
  refine ⟨hcop, ?_⟩
  show (ZMod.unitOfCoprime a hcop) ^ (p - 1) = 1
  have hpdvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hp2
  have hcop_pn1 : Nat.Coprime p (n - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ∣ n - (n - 1) := Nat.dvd_sub hpdvd_n hdvd
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub] at h1
    exact hp.not_dvd_one h1
  have hcard : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by norm_num)]
    ring
  have hord_dvd1 : orderOf (ZMod.unitOfCoprime a hcop) ∣ n - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr hferm
  have hord_dvd2 : orderOf (ZMod.unitOfCoprime a hcop) ∣ p * (p - 1) := by
    rw [← hcard]
    haveI : Fintype (ZMod (p ^ 2))ˣ := by
      haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      infer_instance
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hord_dvd_gcd : orderOf (ZMod.unitOfCoprime a hcop) ∣ Nat.gcd (n - 1) (p * (p - 1)) :=
    Nat.dvd_gcd hord_dvd1 hord_dvd2
  have hord_dvd_pm1 : orderOf (ZMod.unitOfCoprime a hcop) ∣ p - 1 := by
    have h1 : orderOf (ZMod.unitOfCoprime a hcop) ∣ p * (p - 1) :=
      dvd_trans hord_dvd_gcd (Nat.gcd_dvd_right (n - 1) (p * (p - 1)))
    have hcop_ord : Nat.Coprime (orderOf (ZMod.unitOfCoprime a hcop)) p :=
      (hcop_pn1.symm.coprime_dvd_left hord_dvd1)
    exact hcop_ord.dvd_of_dvd_mul_left h1
  exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_pm1

theorem reduction_non_squarefree_index {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    (powEqOneSubgroup (p ^ 2) (p - 1)).index = p := by
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  haveI : IsCyclic (ZMod (p ^ 2))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp_odd 2
  have hcardG : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by norm_num)]
    ring
  have hcardH : Nat.card (powEqOneSubgroup (p ^ 2) (p - 1)) = p - 1 := by
    have hpm1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have h := card_pow_eq_one_of_isCyclic (G := (ZMod (p ^ 2))ˣ) hpm1
    have hcardG' : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [← Nat.card_eq_fintype_card]; exact hcardG
    rw [hcardG', Nat.gcd_eq_right (dvd_mul_left (p - 1) p)] at h
    exact h
  have hmul := Subgroup.card_mul_index (powEqOneSubgroup (p ^ 2) (p - 1))
  rw [hcardH, hcardG] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
    (by calc (p - 1) * (powEqOneSubgroup (p ^ 2) (p - 1)).index = p * (p - 1) := hmul
          _ = (p - 1) * p := mul_comm _ _)

/-- **Lemma 2.2(2): Semiprime case (`n = p * q`, `p < q` odd primes).** -/
theorem reduction_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let n := p * q
    let H := powEqOneSubgroup q (n - 1)
    Nat.card H = Nat.gcd (p - 1) (q - 1) ∧
    H.index = (q - 1) / Nat.gcd (p - 1) (q - 1) ∧
    2 ≤ H.index ∧
    q - 1 ≤ H.index * (p - 1) ∧
    (n ^ 2 < q ^ 3 → (Nat.card H) ^ 2 < q) := by
  intro n H
  haveI : Fact q.Prime := ⟨hq⟩
  have hn_pos : 0 < n - 1 := by
    have : 1 < n := Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩
    omega
  have hgcd_eq : Nat.gcd (q - 1) (n - 1) = Nat.gcd (p - 1) (q - 1) := by
    have hdecomp : n - 1 = p * (q - 1) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hq1 : 1 ≤ q := hq.one_lt.le
      change p * q - 1 = p * (q - 1) + (p - 1)
      zify [hp1, hq1, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)]
      ring
    rw [hdecomp]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
      have h1 : Nat.gcd (q - 1) (p * (q - 1) + (p - 1)) ∣ p * (q - 1) + (p - 1) :=
        Nat.gcd_dvd_right _ _
      have h2 : Nat.gcd (q - 1) (p * (q - 1) + (p - 1)) ∣ p * (q - 1) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) p
      exact (Nat.dvd_add_right h2).mp h1
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
      exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) p) (Nat.gcd_dvd_left _ _)
  have hcardG : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hcardH : Nat.card H = Nat.gcd (p - 1) (q - 1) := by
    have h := card_pow_eq_one_of_isCyclic (G := (ZMod q)ˣ) hn_pos
    rw [hcardG, hgcd_eq] at h
    exact h
  have hdvd : Nat.gcd (p - 1) (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
  have hgcd_pos : 0 < Nat.gcd (p - 1) (q - 1) :=
    Nat.gcd_pos_of_pos_right _ (Nat.sub_pos_of_lt hq.one_lt)
  have hindex : H.index = (q - 1) / Nat.gcd (p - 1) (q - 1) := by
    have hmul := Subgroup.card_mul_index H
    rw [hcardH, Nat.card_eq_fintype_card, hcardG] at hmul
    exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hgcd_pos) hmul
  have hindex_ge2 : 2 ≤ H.index := by
    have hle : Nat.gcd (p - 1) (q - 1) ≤ p - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.gcd_dvd_left _ _)
    have hlt : Nat.gcd (p - 1) (q - 1) < q - 1 := by omega
    have hmul : Nat.gcd (p - 1) (q - 1) * H.index = q - 1 := by
      rw [hindex, Nat.mul_div_cancel' hdvd]
    by_contra hcon
    push_neg at hcon
    interval_cases hval : H.index
    · simp [hval] at hmul; omega
    · simp [hval] at hmul; omega
  have hq_le : q - 1 ≤ H.index * (p - 1) := by
    have hmul : H.index * Nat.gcd (p - 1) (q - 1) = q - 1 := by
      rw [hindex, mul_comm, Nat.mul_div_cancel' hdvd]
    calc q - 1 = H.index * Nat.gcd (p - 1) (q - 1) := hmul.symm
      _ ≤ H.index * (p - 1) := Nat.mul_le_mul_left _
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.gcd_dvd_left _ _))
  have hsq : n ^ 2 < q ^ 3 → (Nat.card H) ^ 2 < q := by
    intro hq3
    have hp2_lt : p ^ 2 < q := by
      have : p ^ 2 * q ^ 2 < q * q ^ 2 := by
        change (p * q) ^ 2 < q ^ 3 at hq3
        calc p ^ 2 * q ^ 2 = (p * q) ^ 2 := by ring
          _ < q ^ 3 := hq3
          _ = q * q ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    have hle : Nat.card H ≤ p - 1 := by
      rw [hcardH]
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.gcd_dvd_left _ _)
    calc (Nat.card H) ^ 2 ≤ (p - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      _ ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
      _ < q := hp2_lt
  exact ⟨hcardH, hindex, hindex_ge2, hq_le, hsq⟩

/-- Local helper: `padicValNat p n = 0` when `¬ p ∣ n`. -/
private lemma pval_eq_zero_of_not_dvd {p n : ℕ} [Fact p.Prime] (h : ¬ p ∣ n) :
    n.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

/-- Local helper: `a ∣ b` with `b ≠ 0` implies `a.factorization p ≤ b.factorization p`. -/
private lemma pval_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    a.factorization p ≤ b.factorization p :=
  (Nat.factorization_le_iff_dvd (by rintro rfl; simp at h; exact hb h) hb).mpr h p

/-- Local helper: `p ∣ n` with `n ≠ 0` implies `0 < n.factorization p`. -/
private lemma pval_pos_of_dvd {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) (h : p ∣ n) :
    0 < n.factorization p := by
  have hp : p.Prime := Fact.out
  have h1 : p ^ 1 ∣ n := by simpa using h
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 1 hp.ne_zero) hn).mpr h1 p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hle
  omega

/-- Local helper: `(2 ^ k * d).factorization 2 = k` for odd `d`. -/
private lemma fac2_pow_mul_odd {k d : ℕ} (hd : Odd d) :
    (2 ^ k * d).factorization 2 = k := by
  have hd_ne : d ≠ 0 := by rcases hd with ⟨m, hm⟩; omega
  have hndvd : ¬ 2 ∣ d := by rcases hd with ⟨m, hm⟩; omega
  rw [Nat.factorization_mul (pow_ne_zero k (by norm_num)) hd_ne, add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two, mul_one,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- For an odd prime `p`, a unit `u : (ZMod p)ˣ` has order dividing `2 ^ k * d` (`d` odd)
and not dividing `2 ^ (k - 1) * d` iff `v₂(ord u) = k`. -/
lemma padicValNat_two_orderOf_of_mr_case {p d s a : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hd : Odd d) (hcop : Nat.Coprime a p) :
    ((a : ZMod p) ^ d = 1 → (orderOf (ZMod.unitOfCoprime a hcop)).factorization 2 = 0) ∧
    (∀ j < s, (a : ZMod p) ^ (2 ^ j * d) = -1 →
      (orderOf (ZMod.unitOfCoprime a hcop)).factorization 2 = j + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let u := ZMod.unitOfCoprime a hcop
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  constructor
  · intro h1
    have hu : u ^ d = 1 := by ext; simpa [u, ZMod.coe_unitOfCoprime] using h1
    have hord_dvd : orderOf u ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hu
    have hnot2 : ¬ 2 ∣ orderOf u := by
      intro h2
      have h2d : 2 ∣ d := dvd_trans h2 hord_dvd
      rcases hd with ⟨m, hm⟩
      omega
    exact pval_eq_zero_of_not_dvd hnot2
  · intro j _ hneg
    have hsq : u ^ (2 ^ (j + 1) * d) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      have hval : u.val = (a : ZMod p) := ZMod.coe_unitOfCoprime a hcop
      have : 2 ^ (j + 1) * d = (2 ^ j * d) * 2 := by ring
      rw [hval, this, pow_mul, hneg]; simp
    have hne : u ^ (2 ^ j * d) ≠ 1 := by
      intro h1
      have : (a : ZMod p) ^ (2 ^ j * d) = 1 := by
        simpa [u, ZMod.coe_unitOfCoprime] using congrArg Units.val h1
      exact hneg_ne_one (hneg.symm.trans this)
    have hdvd1 : orderOf u ∣ 2 ^ (j + 1) * d := orderOf_dvd_iff_pow_eq_one.mpr hsq
    have hndvd : ¬ orderOf u ∣ 2 ^ j * d := fun h => hne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hord_ne : orderOf u ≠ 0 := Nat.ne_of_gt (orderOf_pos u)
    have hle : (orderOf u).factorization 2 ≤ j + 1 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h := pval_le_of_dvd (p := 2) (by
        rcases hd with ⟨m, hm⟩
        exact Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)) hdvd1
      rwa [fac2_pow_mul_odd hd] at h
    have hgt : j < (orderOf u).factorization 2 := by
      by_contra hcon
      push Not at hcon
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply hndvd
      have hdvd_pow : 2 ^ (orderOf u).factorization 2 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hcon
      have hfac := Nat.ordProj_mul_ordCompl_eq_self (orderOf u) 2
      have hcompl_dvd_d : ordCompl[2] (orderOf u) ∣ d := by
        have h1 : ordCompl[2] (orderOf u) ∣ 2 ^ (j + 1) * d :=
          dvd_trans (Nat.ordCompl_dvd (orderOf u) 2) hdvd1
        have hcop2 : Nat.Coprime (ordCompl[2] (orderOf u)) (2 ^ (j + 1)) :=
          (Nat.coprime_ordCompl Nat.prime_two hord_ne).symm.pow_right _
        exact hcop2.dvd_of_dvd_mul_left h1
      rw [← hfac]
      exact Nat.mul_dvd_mul hdvd_pow hcompl_dvd_d
    exact by dsimp only [u] at hle hgt; omega

/-- **Lemma 2.2(3): Uniform 2-adic order valuation across all odd prime divisors `p ∣ n`.** -/
theorem mr_uniform_v2_order {n d s a p q : ℕ}
    (hn1 : 1 < n) (hn : n - 1 = 2 ^ s * d) (hd : Odd d)
    (hp : p.Prime) (hp_odd : p ≠ 2) (hpdvd : p ∣ n)
    (hq : q.Prime) (hq_odd : q ≠ 2) (hqdvd : q ∣ n)
    (hpass : StrongMRPass n d s a) :
    ∃ (hp_cop : Nat.Coprime a p) (hq_cop : Nat.Coprime a q),
      (orderOf (ZMod.unitOfCoprime a hp_cop)).factorization 2 =
      (orderOf (ZMod.unitOfCoprime a hq_cop)).factorization 2 := by
  have hp_cop := (hpass.coprime hn1 hn).coprime_dvd_right hpdvd
  have hq_cop := (hpass.coprime hn1 hn).coprime_dvd_right hqdvd
  refine ⟨hp_cop, hq_cop, ?_⟩
  rcases hpass with h1 | ⟨j, hj, hneg⟩
  · have h1p : (a : ZMod p) ^ d = 1 := by
      have := congrArg (ZMod.castHom hpdvd (ZMod p)) h1
      rwa [map_pow, map_natCast, map_one] at this
    have h1q : (a : ZMod q) ^ d = 1 := by
      have := congrArg (ZMod.castHom hqdvd (ZMod q)) h1
      rwa [map_pow, map_natCast, map_one] at this
    rw [(padicValNat_two_orderOf_of_mr_case (s := s) hp hp_odd hd hp_cop).1 h1p,
        (padicValNat_two_orderOf_of_mr_case (s := s) hq hq_odd hd hq_cop).1 h1q]
  · have hnp : (a : ZMod p) ^ (2 ^ j * d) = -1 := by
      have := congrArg (ZMod.castHom hpdvd (ZMod p)) hneg
      rwa [map_pow, map_natCast, map_neg, map_one] at this
    have hnq : (a : ZMod q) ^ (2 ^ j * d) = -1 := by
      have := congrArg (ZMod.castHom hqdvd (ZMod q)) hneg
      rwa [map_pow, map_natCast, map_neg, map_one] at this
    rw [(padicValNat_two_orderOf_of_mr_case hp hp_odd hd hp_cop).2 j hj hnp,
        (padicValNat_two_orderOf_of_mr_case hq hq_odd hd hq_cop).2 j hj hnq]

/-- For an odd prime `p` and unit `u : (ZMod p)ˣ`,
`legendreSym p (u.val.val : ℤ) = -1 ↔ (orderOf u).factorization 2 = (p - 1).factorization 2`. -/
theorem legendreSym_eq_neg_one_iff_v2_orderOf_eq {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (u : (ZMod p)ˣ) :
    legendreSym p (u.val.val : ℤ) = -1 ↔ (orderOf u).factorization 2 = (p - 1).factorization 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : p.Prime := Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord_dvd : orderOf u ∣ p - 1 := by rw [← hcard]; exact orderOf_dvd_card
  have hord_ne : orderOf u ≠ 0 := Nat.ne_of_gt (orderOf_pos u)
  have hpm1_ne : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
  have hv_le : (orderOf u).factorization 2 ≤ (p - 1).factorization 2 :=
    pval_le_of_dvd hpm1_ne hord_dvd
  have hhalf_pos : 2 * ((p - 1) / 2) = p - 1 := by
    have hp_odd_nat : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp_odd
      · exact hodd
    omega
  have hv_half : (p - 1).factorization 2 = ((p - 1) / 2).factorization 2 + 1 := by
    have h1 : (2 * ((p - 1) / 2)).factorization 2 =
        (2 : ℕ).factorization 2 + ((p - 1) / 2).factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) (by have := hp.two_le; omega), add_apply]
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    rw [hhalf_pos, h2] at h1
    omega
  have hdiv_iff : orderOf u ∣ (p - 1) / 2 ↔ (orderOf u).factorization 2 < (p - 1).factorization 2 := by
    constructor
    · intro hdvd
      have h := pval_le_of_dvd (p := 2) (by have := hp.two_le; omega) hdvd
      omega
    · intro hlt
      have hfac := Nat.ordProj_mul_ordCompl_eq_self (orderOf u) 2
      have h2dvd : 2 ^ (orderOf u).factorization 2 ∣ 2 ^ ((p - 1) / 2).factorization 2 :=
        Nat.pow_dvd_pow 2 (by omega)
      have h2d : 2 ^ ((p - 1) / 2).factorization 2 ∣ (p - 1) / 2 := Nat.ordProj_dvd _ 2
      have hcompl_dvd_pm1 : ordCompl[2] (orderOf u) ∣ p - 1 :=
        dvd_trans (Nat.ordCompl_dvd (orderOf u) 2) hord_dvd
      have hcop : Nat.Coprime (ordCompl[2] (orderOf u)) 2 :=
        (Nat.coprime_ordCompl Nat.prime_two hord_ne).symm
      have hcompl_dvd_half : ordCompl[2] (orderOf u) ∣ (p - 1) / 2 :=
        hcop.dvd_of_dvd_mul_left (by rw [hhalf_pos]; exact hcompl_dvd_pm1)
      have h2_part : 2 ^ (orderOf u).factorization 2 ∣ (p - 1) / 2 := dvd_trans h2dvd h2d
      have hcop_parts : Nat.Coprime (2 ^ (orderOf u).factorization 2) (ordCompl[2] (orderOf u)) :=
        hcop.symm.pow_left _
      rw [← hfac]
      exact hcop_parts.mul_dvd_of_dvd_of_dvd h2_part hcompl_dvd_half
  -- Euler's criterion: (legendreSym p u.val.val : ZMod p) = u.val ^ (p / 2)
  have heuler : (legendreSym p (u.val.val : ℤ) : ZMod p) = u.val ^ ((p - 1) / 2) := by
    have h := legendreSym.eq_pow p (u.val.val : ℤ)
    have hcast : ((u.val.val : ℤ) : ZMod p) = u.val := by simp
    have hpdiv : p / 2 = (p - 1) / 2 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp_odd
      · omega
    rw [hcast, hpdiv] at h
    exact h
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  have hne0 : (u.val.val : ℤ) % (p : ℤ) ≠ 0 := by
    intro h
    have hdvd : p ∣ u.val.val := by
      rw [← Int.natCast_dvd_natCast]
      exact Int.dvd_of_emod_eq_zero h
    have hz : u.val = 0 := by
      rw [← ZMod.natCast_zmod_val u.val]
      exact (ZMod.natCast_eq_zero_iff u.val.val p).mpr hdvd
    exact u.ne_zero hz
  have hpm : legendreSym p (u.val.val : ℤ) = 1 ∨ legendreSym p (u.val.val : ℤ) = -1 := by
    rcases legendreSym.eq_one_or_neg_one p (by
      intro h; apply hne0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h |> Int.emod_eq_zero_of_dvd) with h | h
    · exact Or.inl h
    · exact Or.inr h
  constructor
  · intro hleg
    have hne1 : u ^ ((p - 1) / 2) ≠ 1 := by
      intro h1
      have : u.val ^ ((p - 1) / 2) = 1 := by simpa using congrArg Units.val h1
      rw [← heuler, hleg] at this
      exact hneg_ne_one (by simpa using this)
    have hndvd : ¬ orderOf u ∣ (p - 1) / 2 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnlt : ¬ (orderOf u).factorization 2 < (p - 1).factorization 2 := mt hdiv_iff.mpr hndvd
    omega
  · intro hveq
    rcases hpm with h1 | hm1
    · exfalso
      have h1u : u ^ ((p - 1) / 2) = 1 := by
        ext
        simp only [Units.val_pow_eq_pow_val, Units.val_one]
        rw [← heuler, h1]; simp
      have hlt : (orderOf u).factorization 2 < (p - 1).factorization 2 :=
        hdiv_iff.mp (orderOf_dvd_iff_pow_eq_one.mpr h1u)
      omega
    · exact hm1

/-- **Lemma 2.2(3)(a)–(c): Legendre-symbol constraints for three odd prime divisors.**
For any MR-passing base `a` and three distinct odd primes `p₁, p₂, p₃ ∣ n`:
(a) if `v₂(p₁ - 1) = v₂(p₂ - 1) = v₂(p₃ - 1)`, all three Legendre symbols agree;
(b) if `v₂(p₁ - 1)` is strictly smaller than `v₂(p₂ - 1)` and `v₂(p₃ - 1)`, then
    `legendreSym p₂ a = 1` and `legendreSym p₃ a = 1`;
(c) if `v₂(p₁ - 1) = v₂(p₂ - 1) < v₂(p₃ - 1)`, then
    `legendreSym p₁ a * legendreSym p₂ a = 1` and `legendreSym p₃ a = 1`. -/
theorem reduction_omega_ge_three {n d s a p₁ p₂ p₃ : ℕ}
    (hn1 : 1 < n) (hn : n - 1 = 2 ^ s * d) (hd : Odd d)
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2) (hd1 : p₁ ∣ n)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2) (hd2 : p₂ ∣ n)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2) (hd3 : p₃ ∣ n)
    (hpass : StrongMRPass n d s a) :
    letI : Fact p₁.Prime := ⟨hp1⟩
    letI : Fact p₂.Prime := ⟨hp2⟩
    letI : Fact p₃.Prime := ⟨hp3⟩
    let r₁ := (p₁ - 1).factorization 2
    let r₂ := (p₂ - 1).factorization 2
    let r₃ := (p₃ - 1).factorization 2
    (r₁ = r₂ ∧ r₂ = r₃ →
      legendreSym p₁ a = legendreSym p₂ a ∧ legendreSym p₂ a = legendreSym p₃ a) ∧
    (r₁ < r₂ ∧ r₁ < r₃ →
      legendreSym p₂ a = 1 ∧ legendreSym p₃ a = 1) ∧
    (r₁ = r₂ ∧ r₁ < r₃ →
      legendreSym p₁ a * legendreSym p₂ a = 1 ∧ legendreSym p₃ a = 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact p₁.Prime := ⟨hp1⟩
  haveI : Fact p₂.Prime := ⟨hp2⟩
  haveI : Fact p₃.Prime := ⟨hp3⟩
  have hcop_n : Nat.Coprime a n := hpass.coprime hn1 hn
  have hleg_eq_unit : ∀ (p : ℕ) [Fact p.Prime] (hc : Nat.Coprime a p),
      legendreSym p ((ZMod.unitOfCoprime a hc).val.val : ℤ) = legendreSym p (a : ℤ) := by
    intro p _ hc
    have hmod : ((ZMod.unitOfCoprime a hc).val.val : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by
      simp only [ZMod.coe_unitOfCoprime]
      simpa using (ZMod.val_natCast a (n := p))
    have h1 := legendreSym.mod p ((ZMod.unitOfCoprime a hc).val.val : ℤ)
    have h2 := legendreSym.mod p (a : ℤ)
    rw [h1, h2, hmod]
  have hleg_pm : ∀ (p : ℕ) [Fact p.Prime] (_hc : Nat.Coprime a p),
      legendreSym p (a : ℤ) = 1 ∨ legendreSym p (a : ℤ) = -1 := by
    intro p _ hc
    apply legendreSym.eq_one_or_neg_one
    intro hz
    have hpdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp (by simpa using hz)
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc.symm) hpdvd
  have hneg_iff : ∀ (p : ℕ) [Fact p.Prime] (hpo : p ≠ 2) (hc : Nat.Coprime a p),
      legendreSym p (a : ℤ) = -1 ↔
        (orderOf (ZMod.unitOfCoprime a hc)).factorization 2 = (p - 1).factorization 2 := by
    intro p _ hpo hc
    rw [← hleg_eq_unit p hc]
    exact legendreSym_eq_neg_one_iff_v2_orderOf_eq hpo (ZMod.unitOfCoprime a hc)
  have hord_le : ∀ (p : ℕ) [Fact p.Prime] (hc : Nat.Coprime a p),
      (orderOf (ZMod.unitOfCoprime a hc)).factorization 2 ≤ (p - 1).factorization 2 := by
    intro p _ hc
    have hp : p.Prime := Fact.out
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hdvd : orderOf (ZMod.unitOfCoprime a hc) ∣ p - 1 := by
      rw [← hcard]; exact orderOf_dvd_card
    exact pval_le_of_dvd (Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)) hdvd
  obtain ⟨hc1, hc2, hv12⟩ := mr_uniform_v2_order hn1 hn hd hp1 hp1_odd hd1 hp2 hp2_odd hd2 hpass
  obtain ⟨_, hc3, hv13⟩ := mr_uniform_v2_order hn1 hn hd hp1 hp1_odd hd1 hp3 hp3_odd hd3 hpass
  have h12_eq : (p₁ - 1).factorization 2 = (p₂ - 1).factorization 2 →
      legendreSym p₁ (a : ℤ) = legendreSym p₂ (a : ℤ) := by
    intro heq
    have hiff : legendreSym p₁ (a : ℤ) = -1 ↔ legendreSym p₂ (a : ℤ) = -1 := by
      rw [hneg_iff p₁ hp1_odd hc1, hneg_iff p₂ hp2_odd hc2, hv12, heq]
    rcases hleg_pm p₁ hc1 with h1 | h1 <;> rcases hleg_pm p₂ hc2 with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mpr h2; omega
    · exfalso; have := hiff.mp h1; omega
    · rw [h1, h2]
  have h23_eq : (p₂ - 1).factorization 2 = (p₃ - 1).factorization 2 →
      legendreSym p₂ (a : ℤ) = legendreSym p₃ (a : ℤ) := by
    intro heq
    have hiff : legendreSym p₂ (a : ℤ) = -1 ↔ legendreSym p₃ (a : ℤ) = -1 := by
      rw [hneg_iff p₂ hp2_odd hc2, hneg_iff p₃ hp3_odd hc3, ← hv12, hv13, heq]
    rcases hleg_pm p₂ hc2 with h2 | h2 <;> rcases hleg_pm p₃ hc3 with h3 | h3
    · rw [h2, h3]
    · exfalso; have := hiff.mpr h3; omega
    · exfalso; have := hiff.mp h2; omega
    · rw [h2, h3]
  have hgt_one : ∀ (p : ℕ) [Fact p.Prime] (hpo : p ≠ 2) (hc : Nat.Coprime a p),
      (orderOf (ZMod.unitOfCoprime a hc)).factorization 2 =
        (orderOf (ZMod.unitOfCoprime a hc1)).factorization 2 →
      (p₁ - 1).factorization 2 < (p - 1).factorization 2 →
      legendreSym p (a : ℤ) = 1 := by
    intro p _ hpo hc hveq hlt
    have hle1 := hord_le p₁ hc1
    have hne : (orderOf (ZMod.unitOfCoprime a hc)).factorization 2 ≠ (p - 1).factorization 2 := by
      omega
    exact (hleg_pm p hc).resolve_right (mt (hneg_iff p hpo hc).mp hne)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h12, h23⟩
    exact ⟨h12_eq h12, h23_eq h23⟩
  · rintro ⟨h12, h13⟩
    exact ⟨hgt_one p₂ hp2_odd hc2 hv12.symm h12, hgt_one p₃ hp3_odd hc3 hv13.symm h13⟩
  · rintro ⟨h12, h13⟩
    have heq := h12_eq h12
    have hprod : legendreSym p₁ (a : ℤ) * legendreSym p₂ (a : ℤ) = 1 := by
      rw [heq]
      rcases hleg_pm p₂ hc2 with h2 | h2 <;> simp [h2]
    exact ⟨hprod, hgt_one p₃ hp3_odd hc3 hv13.symm h13⟩

/-- If `n = p₁ * p₂ * p₃` with odd primes satisfying `v₂(pᵢ - 1) = t`, then `v₂(n - 1) = t`. -/
theorem v2_prod_three_eq {p₁ p₂ p₃ t : ℕ}
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2)
    (hv1 : (p₁ - 1).factorization 2 = t)
    (hv2 : (p₂ - 1).factorization 2 = t)
    (hv3 : (p₃ - 1).factorization 2 = t) :
    (p₁ * p₂ * p₃ - 1).factorization 2 = t := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht_pos : 1 ≤ t := by
    have h2 : 2 ∣ p₁ - 1 := by
      rcases hp1.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp1_odd
      · omega
    rw [← hv1]
    exact Nat.succ_le_of_lt (pval_pos_of_dvd (by have := hp1.two_le; omega) h2)
  have hform : ∀ p, p.Prime → (p - 1).factorization 2 = t → ∃ m, Odd m ∧ p = 1 + 2 ^ t * m := by
    intro p hp hv
    have hfac : 2 ^ t * ordCompl[2] (p - 1) = p - 1 := by
      rw [← hv]
      exact Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
    refine ⟨ordCompl[2] (p - 1), ?_, ?_⟩
    · have hndvd : ¬ 2 ∣ ordCompl[2] (p - 1) :=
        Nat.not_dvd_ordCompl Nat.prime_two (by have := hp.two_le; omega)
      exact Nat.odd_iff.mpr (by omega)
    · have := hp.two_le; omega
  obtain ⟨m₁, hm1, rfl⟩ := hform p₁ hp1 hv1
  obtain ⟨m₂, hm2, rfl⟩ := hform p₂ hp2 hv2
  obtain ⟨m₃, hm3, rfl⟩ := hform p₃ hp3 hv3
  have hexp : (1 + 2 ^ t * m₁) * (1 + 2 ^ t * m₂) * (1 + 2 ^ t * m₃) - 1 =
      2 ^ t * (m₁ + m₂ + m₃ + 2 ^ t * (m₁ * m₂ + m₁ * m₃ + m₂ * m₃) + 2 ^ (2 * t) * (m₁ * m₂ * m₃)) := by
    have hpow : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← pow_add, two_mul]
    rw [hpow]
    have : 1 + 2 ^ t * (m₁ + m₂ + m₃ + 2 ^ t * (m₁ * m₂ + m₁ * m₃ + m₂ * m₃) +
        2 ^ t * 2 ^ t * (m₁ * m₂ * m₃)) =
        (1 + 2 ^ t * m₁) * (1 + 2 ^ t * m₂) * (1 + 2 ^ t * m₃) := by ring
    omega
  rw [hexp]
  have hodd_q : Odd (m₁ + m₂ + m₃ + 2 ^ t * (m₁ * m₂ + m₁ * m₃ + m₂ * m₃) +
      2 ^ (2 * t) * (m₁ * m₂ * m₃)) := by
    rcases hm1 with ⟨k₁, rfl⟩
    rcases hm2 with ⟨k₂, rfl⟩
    rcases hm3 with ⟨k₃, rfl⟩
    have h2t : Even (2 ^ t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have h22t : Even (2 ^ (2 * t)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases h2t with ⟨a, ha⟩
    rcases h22t with ⟨b, hb⟩
    refine ⟨k₁ + k₂ + k₃ + 1 + a * ((2 * k₁ + 1) * (2 * k₂ + 1) + (2 * k₁ + 1) * (2 * k₃ + 1) +
        (2 * k₂ + 1) * (2 * k₃ + 1)) + b * ((2 * k₁ + 1) * (2 * k₂ + 1) * (2 * k₃ + 1)), ?_⟩
    rw [ha, hb]; ring
  exact fac2_pow_mul_odd hodd_q

/-- **Korselt Bottleneck Isolation (Theorem 2).**
If `n = p₁ * p₂ * p₃` with odd primes satisfying `v₂(pᵢ - 1) = t`, and some `p ∈ {p₁, p₂, p₃}`
fails Korselt's divisibility condition `¬ (p - 1 ∣ n - 1)`, then the subgroup
`H = powEqOneSubgroup p (n - 1)` has odd index `H.index ≥ 3`. -/
theorem korselt_bottleneck_isolation {p₁ p₂ p₃ p t : ℕ}
    (hp1 : p₁.Prime) (hp1_odd : p₁ ≠ 2)
    (hp2 : p₂.Prime) (hp2_odd : p₂ ≠ 2)
    (hp3 : p₃.Prime) (hp3_odd : p₃ ≠ 2)
    (hv1 : (p₁ - 1).factorization 2 = t)
    (hv2 : (p₂ - 1).factorization 2 = t)
    (hv3 : (p₃ - 1).factorization 2 = t)
    (hmem : p = p₁ ∨ p = p₂ ∨ p = p₃)
    (hnot_dvd : ¬ (p - 1 ∣ p₁ * p₂ * p₃ - 1)) :
    let H := powEqOneSubgroup p (p₁ * p₂ * p₃ - 1)
    Odd H.index ∧ 3 ≤ H.index := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro H
  have hp : p.Prime := by rcases hmem with rfl | rfl | rfl <;> assumption
  have hv_p : (p - 1).factorization 2 = t := by rcases hmem with rfl | rfl | rfl <;> assumption
  haveI : Fact p.Prime := ⟨hp⟩
  have hv_n : (p₁ * p₂ * p₃ - 1).factorization 2 = t :=
    v2_prod_three_eq hp1 hp1_odd hp2 hp2_odd hp3 hp3_odd hv1 hv2 hv3
  have hn1 : 1 < p₁ * p₂ * p₃ := by
    have h1 := hp1.two_le; have h2 := hp2.two_le; have h3 := hp3.two_le
    calc 1 < 2 * 2 * 2 := by norm_num
      _ ≤ p₁ * p₂ * p₃ := by gcongr
  have hn_pos : 0 < p₁ * p₂ * p₃ - 1 := by omega
  have hcardG : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hcardH : Nat.card H = Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1) := by
    have h := card_pow_eq_one_of_isCyclic (G := (ZMod p)ˣ) hn_pos
    rw [hcardG] at h
    exact h
  have hmul : Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1) * H.index = p - 1 := by
    have h := Subgroup.card_mul_index H
    rw [hcardH, Nat.card_eq_fintype_card, hcardG] at h
    exact h
  have hgcd_pos : 0 < Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1) :=
    Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have hindex_pos : 0 < H.index := by
    rcases eq_or_ne H.index 0 with h0 | hne
    · simp [h0] at hmul; have := hp.two_le; omega
    · omega
  have hgcd_v2 : (Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1)).factorization 2 = t := by
    have hpm1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hle1 : (Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1)).factorization 2 ≤ t := by
      rw [← hv_p]
      exact pval_le_of_dvd hpm1_ne (Nat.gcd_dvd_left _ _)
    have hge : t ≤ (Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1)).factorization 2 := by
      have hd1 : 2 ^ t ∣ p - 1 := hv_p ▸ Nat.ordProj_dvd (p - 1) 2
      have hd2 : 2 ^ t ∣ p₁ * p₂ * p₃ - 1 := hv_n ▸ Nat.ordProj_dvd (p₁ * p₂ * p₃ - 1) 2
      have hdg : 2 ^ t ∣ Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1) := Nat.dvd_gcd hd1 hd2
      have h := pval_le_of_dvd (p := 2) (Nat.ne_of_gt hgcd_pos) hdg
      have hp2t : (2 ^ t).factorization 2 = t := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one]
      rwa [hp2t] at h
    omega
  have hindex_v2 : H.index.factorization 2 = 0 := by
    have h : (Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1) * H.index).factorization 2 =
        (Nat.gcd (p - 1) (p₁ * p₂ * p₃ - 1)).factorization 2 + H.index.factorization 2 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt hgcd_pos) (Nat.ne_of_gt hindex_pos), add_apply]
    rw [hmul, hv_p, hgcd_v2] at h
    omega
  have hodd : Odd H.index := by
    have hndvd : ¬ 2 ∣ H.index := by
      intro hd2
      have := pval_pos_of_dvd (Nat.ne_of_gt hindex_pos) hd2
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hne1 : H.index ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hmul
    apply hnot_dvd
    rw [← hmul]
    exact Nat.gcd_dvd_right _ _
  refine ⟨hodd, ?_⟩
  rcases hodd with ⟨k, hk⟩
  omega

end GrhMrExplicit
