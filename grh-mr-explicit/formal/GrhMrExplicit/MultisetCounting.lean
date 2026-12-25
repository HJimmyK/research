import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Sym
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Combinatorial Core of Unconditional Multiset Fraction Counting (Proposition 2.3)

Given a subgroup `H ≤ (ZMod m)ˣ` and a finite set `S` of `P` primes, each `≤ t`, coprime
to `m`, and mapping into `H`, if `t ^ (2 * k) ≤ m`, then choosing a numerator multiset `A`
of `k` primes from `S` (with repetition) and a denominator multiset `B` of `k` primes from
`S \ A.toFinset` (with repetition) produces distinct reduced fractions `(∏ A) * (∏ B)⁻¹ ∈ H`.

Hence `Nat.choose (P + k - 1) k * Nat.choose (P - 1) k ≤ Nat.card H`.
-/

namespace GrhMrExplicit

/-- Product of a `k`-element multiset of elements `≤ t` is bounded by `t ^ k`. -/
private lemma multiset_prod_le_pow {M : Multiset ℕ} {t k : ℕ}
    (hcard : M.card = k) (hle : ∀ x ∈ M, x ≤ t) :
    M.prod ≤ t ^ k := by
  subst hcard
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Nat.mul_le_mul (hle a (Multiset.mem_cons_self a s))
      (ih (fun x hx => hle x (Multiset.mem_cons_of_mem hx)))

/-- Product of a multiset of positive integers is positive. -/
private lemma multiset_prod_pos {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) :
    0 < M.prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons]
    exact Nat.mul_pos (hpos a (Multiset.mem_cons_self a s))
      (ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)))

/-- Product of a multiset of integers coprime to `m` is coprime to `m`. -/
private lemma multiset_prod_coprime {M : Multiset ℕ} {m : ℕ}
    (hcop : ∀ x ∈ M, Nat.Coprime x m) :
    Nat.Coprime M.prod m := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons]
    exact (hcop a (Multiset.mem_cons_self a s)).mul_left
      (ih (fun x hx => hcop x (Multiset.mem_cons_of_mem hx)))

/-- Two multisets of primes with equal products are equal (by unique prime factorization). -/
private lemma eq_of_multiset_prime_prod_eq {A B : Multiset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) (heq : A.prod = B.prod) :
    A = B := by
  exact Multiset.ext.mpr (fun p => by
    have hcountA : ∀ M : Multiset ℕ, (∀ q ∈ M, q.Prime) →
        M.prod.factorization p = M.count p := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons q s ih =>
        have hq : q.Prime := hM q (Multiset.mem_cons_self q s)
        have hs : ∀ r ∈ s, r.Prime := fun r hr => hM r (Multiset.mem_cons_of_mem hr)
        have hsnz : s.prod ≠ 0 := Nat.ne_of_gt (multiset_prod_pos (fun r hr => (hs r hr).pos))
        rw [Multiset.prod_cons, Nat.factorization_mul hq.ne_zero hsnz, add_apply,
          hq.factorization, ih hs, Multiset.count_cons]
        by_cases hqp : q = p
        · subst hqp; simp [add_comm]
        · simp [Finsupp.single_eq_of_ne (Ne.symm hqp), Ne.symm hqp]
    rw [← hcountA A hA, ← hcountA B hB, heq])

/-- Coprimality of a prime `p` with the product of a multiset of primes not containing `p`. -/
private lemma prime_coprime_multiset_prod {p : ℕ} (hp : p.Prime) {B : Multiset ℕ}
    (hB : ∀ q ∈ B, q.Prime) (hpB : p ∉ B) :
    Nat.Coprime p B.prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons q r ih =>
    have hq : q.Prime := hB q (Multiset.mem_cons_self q r)
    have hpq : p ≠ q := fun h => hpB (h ▸ Multiset.mem_cons_self q r)
    rw [Multiset.prod_cons]
    exact ((Nat.coprime_primes hp hq).mpr hpq).mul_right
      (ih (fun x hx => hB x (Multiset.mem_cons_of_mem hx))
          (fun hmem => hpB (Multiset.mem_cons_of_mem hmem)))

/-- Coprimality of products of two multisets of primes with disjoint supports. -/
private lemma multiset_prod_coprime_of_disjoint {A B : Multiset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hdisj : ∀ p, p ∈ A → p ∉ B) :
    Nat.Coprime A.prod B.prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : p.Prime := hA p (Multiset.mem_cons_self p s)
    have hpnB : p ∉ B := hdisj p (Multiset.mem_cons_self p s)
    rw [Multiset.prod_cons]
    exact (prime_coprime_multiset_prod hp hB hpnB).mul_left
      (ih (fun x hx => hA x (Multiset.mem_cons_of_mem hx))
          (fun x hx => hdisj x (Multiset.mem_cons_of_mem hx)))

/-- If `a, b, a', b' ∈ [1, m]` satisfy `gcd(a,b) = gcd(a',b') = 1`, `a*b' ≤ m`, `a'*b ≤ m`,
and `a * b' ≡ a' * b [MOD m]`, then `a = a'` and `b = b'`. -/
private lemma reduced_fraction_inj {m a b a' b' : ℕ}
    (hcop : Nat.Coprime a b) (hcop' : Nat.Coprime a' b')
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : 1 ≤ a') (hb' : 1 ≤ b')
    (hle1 : a * b' ≤ m) (hle2 : a' * b ≤ m)
    (hmod : ((a * b' : ℕ) : ZMod m) = ((a' * b : ℕ) : ZMod m)) :
    a = a' ∧ b = b' := by
  have heq : a * b' = a' * b := by
    have hme : a * b' ≡ a' * b [MOD m] := (ZMod.natCast_eq_natCast_iff (a * b') (a' * b) m).mp hmod
    have hp1 : 0 < a * b' := Nat.mul_pos (by omega) (by omega)
    have hp2 : 0 < a' * b := Nat.mul_pos (by omega) (by omega)
    have hdvd : (m : ℤ) ∣ (a * b' : ℤ) - (a' * b : ℤ) := by
      exact (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hme.symm))
    rcases le_total (a * b') (a' * b) with h | h
    · have hsub : a' * b - a * b' < m := by omega
      have hdvd' : m ∣ a' * b - a * b' := by
        rw [← Int.natCast_dvd_natCast]
        have : ((a' * b - a * b' : ℕ) : ℤ) = -((a * b' : ℤ) - (a' * b : ℤ)) := by omega
        rw [this]
        exact dvd_neg.mpr hdvd
      have hz : a' * b - a * b' = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hsub
      omega
    · have hsub : a * b' - a' * b < m := by omega
      have hdvd' : m ∣ a * b' - a' * b := by
        rw [← Int.natCast_dvd_natCast]
        have : ((a * b' - a' * b : ℕ) : ℤ) = (a * b' : ℤ) - (a' * b : ℤ) := by omega
        rw [this]
        exact hdvd
      have hz : a * b' - a' * b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hsub
      omega
  have ha_dvd : a ∣ a' := by
    have : a ∣ a' * b := heq ▸ dvd_mul_right a b'
    exact hcop.dvd_of_dvd_mul_right this
  have ha'_dvd : a' ∣ a := by
    have : a' ∣ a * b' := heq.symm ▸ dvd_mul_right a' b
    exact hcop'.dvd_of_dvd_mul_right this
  have haeq : a = a' := Nat.dvd_antisymm ha_dvd ha'_dvd
  subst haeq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) heq.symm⟩

/-- **Proposition 2.3 (Combinatorial Core).**
Let `S` be a finite set of `P` primes, each `≤ t`, coprime to `m`, and mapping into
`H : Subgroup (ZMod m)ˣ`. If `t ^ (2 * k) ≤ m`, then
`Nat.choose (P + k - 1) k * Nat.choose (P - 1) k ≤ Nat.card H`. -/
theorem multiset_fraction_card_bound {m t k : ℕ} (H : Subgroup (ZMod m)ˣ)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime) (hS_le : ∀ p ∈ S, p ≤ t)
    (hS_cop : ∀ p ∈ S, Nat.Coprime p m)
    (hS_mem : ∀ p ∈ S, ∀ hcop : Nat.Coprime p m, ZMod.unitOfCoprime p hcop ∈ H)
    (htm : t ^ (2 * k) ≤ m) (hk : 1 ≤ k) :
    Nat.choose (S.card + k - 1) k * Nat.choose (S.card - 1) k ≤ Nat.card H := by
  classical
  let P := S.card
  -- Helper: mapping a multiset of elements of S to H
  have hprod_mem : ∀ (M : Multiset ℕ), (∀ p ∈ M, p ∈ S) →
      ∃ hcop : Nat.Coprime M.prod m, ZMod.unitOfCoprime M.prod hcop ∈ H := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      have : ZMod.unitOfCoprime (Multiset.prod (0 : Multiset ℕ)) (by simp) = (1 : (ZMod m)ˣ) := by
        ext; simp
      rw [this]
      exact H.one_mem
    | cons p s ih =>
      have hpS : p ∈ S := hM p (Multiset.mem_cons_self p s)
      have hcop_p := hS_cop p hpS
      have hpH := hS_mem p hpS hcop_p
      obtain ⟨hcop_s, hsH⟩ := ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
      have hcop_ps : Nat.Coprime (p ::ₘ s).prod m := by
        rw [Multiset.prod_cons]; exact hcop_p.mul_left hcop_s
      refine ⟨hcop_ps, ?_⟩
      have heq : ZMod.unitOfCoprime (p ::ₘ s).prod hcop_ps =
          ZMod.unitOfCoprime p hcop_p * ZMod.unitOfCoprime s.prod hcop_s := by
        ext; simp [Multiset.prod_cons, ZMod.coe_unitOfCoprime]
      rw [heq]
      exact H.mul_mem hpH hsH
  -- Valid pairs of k-element multisets (A, B) from S with disjoint supports
  let validPairs : Finset (Sym ℕ k × Sym ℕ k) :=
    (S.sym k ×ˢ S.sym k).filter (fun pair => Disjoint pair.1.val.toFinset pair.2.val.toFinset)
  -- Define the fraction map validPairs → H
  let frac : validPairs → H := fun p =>
    let A := p.1.1
    let B := p.1.2
    let hAB := (Finset.mem_filter.mp p.2).1
    let hA_S : ∀ q ∈ A.1, q ∈ S := fun q hq =>
      (Finset.mem_sym_iff.mp (Finset.mem_product.mp hAB).1) q hq
    let hB_S : ∀ q ∈ B.1, q ∈ S := fun q hq =>
      (Finset.mem_sym_iff.mp (Finset.mem_product.mp hAB).2) q hq
    let uA := hprod_mem A.1 hA_S
    let uB := hprod_mem B.1 hB_S
    ⟨ZMod.unitOfCoprime A.1.prod uA.1 * (ZMod.unitOfCoprime B.1.prod uB.1)⁻¹,
     H.mul_mem uA.2 (H.inv_mem uB.2)⟩
  -- Show `frac` is injective
  have hfrac_inj : Function.Injective frac := by
    intro ⟨⟨A, B⟩, hmem1⟩ ⟨⟨A', B'⟩, hmem2⟩ heq
    have hAB1 := Finset.mem_filter.mp hmem1
    have hAB2 := Finset.mem_filter.mp hmem2
    have hA_S : ∀ p ∈ A.1, p ∈ S := fun p hp =>
      (Finset.mem_sym_iff.mp (Finset.mem_product.mp hAB1.1).1) p hp
    have hB_S : ∀ p ∈ B.1, p ∈ S := fun p hp =>
      (Finset.mem_sym_iff.mp (Finset.mem_product.mp hAB1.1).2) p hp
    have hA'_S : ∀ p ∈ A'.1, p ∈ S := fun p hp =>
      (Finset.mem_sym_iff.mp (Finset.mem_product.mp hAB2.1).1) p hp
    have hB'_S : ∀ p ∈ B'.1, p ∈ S := fun p hp =>
      (Finset.mem_sym_iff.mp (Finset.mem_product.mp hAB2.1).2) p hp
    have hdisj1 : ∀ p, p ∈ A.1 → p ∉ B.1 := fun p hpA hpB =>
      Finset.disjoint_left.mp hAB1.2 (Multiset.mem_toFinset.mpr hpA) (Multiset.mem_toFinset.mpr hpB)
    have hdisj2 : ∀ p, p ∈ A'.1 → p ∉ B'.1 := fun p hpA hpB =>
      Finset.disjoint_left.mp hAB2.2 (Multiset.mem_toFinset.mpr hpA) (Multiset.mem_toFinset.mpr hpB)
    have hcop1 := multiset_prod_coprime_of_disjoint
      (fun p hp => hS_prime p (hA_S p hp)) (fun p hp => hS_prime p (hB_S p hp)) hdisj1
    have hcop2 := multiset_prod_coprime_of_disjoint
      (fun p hp => hS_prime p (hA'_S p hp)) (fun p hp => hS_prime p (hB'_S p hp)) hdisj2
    have hmod_u : ZMod.unitOfCoprime A.1.prod (hprod_mem A.1 hA_S).1 *
        (ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1)⁻¹ =
        ZMod.unitOfCoprime A'.1.prod (hprod_mem A'.1 hA'_S).1 *
        (ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1)⁻¹ :=
      congrArg Subtype.val heq
    have hcross : ZMod.unitOfCoprime A.1.prod (hprod_mem A.1 hA_S).1 *
        ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1 =
        ZMod.unitOfCoprime A'.1.prod (hprod_mem A'.1 hA'_S).1 *
        ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1 := by
      have hmul := congrArg (fun x => x * ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1 *
        ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1) hmod_u
      calc ZMod.unitOfCoprime A.1.prod (hprod_mem A.1 hA_S).1 *
            ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1
          = ZMod.unitOfCoprime A.1.prod (hprod_mem A.1 hA_S).1 *
            (ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1)⁻¹ *
            ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1 *
            ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1 := by simp
        _ = ZMod.unitOfCoprime A'.1.prod (hprod_mem A'.1 hA'_S).1 *
            (ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1)⁻¹ *
            ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1 *
            ZMod.unitOfCoprime B'.1.prod (hprod_mem B'.1 hB'_S).1 := by
            exact hmul
        _ = ZMod.unitOfCoprime A'.1.prod (hprod_mem A'.1 hA'_S).1 *
            ZMod.unitOfCoprime B.1.prod (hprod_mem B.1 hB_S).1 := by
            rw [mul_right_comm _ (ZMod.unitOfCoprime B.1.prod _)]
            simp [mul_assoc]
    have hmod : ((A.1.prod * B'.1.prod : ℕ) : ZMod m) =
        ((A'.1.prod * B.1.prod : ℕ) : ZMod m) := by
      have := congrArg Units.val hcross
      simpa [ZMod.coe_unitOfCoprime] using this
    have hleA : A.1.prod ≤ t ^ k :=
      multiset_prod_le_pow A.2 (fun p hp => hS_le p (hA_S p hp))
    have hleB : B.1.prod ≤ t ^ k :=
      multiset_prod_le_pow B.2 (fun p hp => hS_le p (hB_S p hp))
    have hleA' : A'.1.prod ≤ t ^ k :=
      multiset_prod_le_pow A'.2 (fun p hp => hS_le p (hA'_S p hp))
    have hleB' : B'.1.prod ≤ t ^ k :=
      multiset_prod_le_pow B'.2 (fun p hp => hS_le p (hB'_S p hp))
    have hprod_le1 : A.1.prod * B'.1.prod ≤ m :=
      le_trans (Nat.mul_le_mul hleA hleB') (by rw [← pow_add, ← two_mul]; exact htm)
    have hprod_le2 : A'.1.prod * B.1.prod ≤ m :=
      le_trans (Nat.mul_le_mul hleA' hleB) (by rw [← pow_add, ← two_mul]; exact htm)
    have ⟨heqA_prod, heqB_prod⟩ := reduced_fraction_inj hcop1 hcop2
      (multiset_prod_pos (fun p hp => (hS_prime p (hA_S p hp)).pos))
      (multiset_prod_pos (fun p hp => (hS_prime p (hB_S p hp)).pos))
      (multiset_prod_pos (fun p hp => (hS_prime p (hA'_S p hp)).pos))
      (multiset_prod_pos (fun p hp => (hS_prime p (hB'_S p hp)).pos))
      hprod_le1 hprod_le2 hmod
    have hA_eq : A = A' := Sym.ext (eq_of_multiset_prime_prod_eq
      (fun p hp => hS_prime p (hA_S p hp)) (fun p hp => hS_prime p (hA'_S p hp)) heqA_prod)
    have hB_eq : B = B' := Sym.ext (eq_of_multiset_prime_prod_eq
      (fun p hp => hS_prime p (hB_S p hp)) (fun p hp => hS_prime p (hB'_S p hp)) heqB_prod)
    exact Subtype.ext (Prod.ext hA_eq hB_eq)
  -- Helper: cardinality of `T.sym k` equals `Nat.choose (T.card + k - 1) k`
  have hcard_sym : ∀ (T : Finset ℕ), (T.sym k).card = Nat.choose (T.card + k - 1) k := by
    intro T
    have hbij : (T.sym k).card = Fintype.card (Sym T k) := by
      have : Fintype.card (Sym T k) = Fintype.card (T.sym k) := by
        refine Fintype.card_congr ?_
        refine
          { toFun := fun s => ⟨s.map Subtype.val, by
              rw [Finset.mem_sym_iff]
              intro x hx
              have hx' : x ∈ Multiset.map Subtype.val s.1 := by simpa using hx
              rcases Multiset.mem_map.mp hx' with ⟨y, _, rfl⟩
              exact y.2⟩
            invFun := fun s => ⟨s.1.1.pmap (fun x (hx : x ∈ T) => (⟨x, hx⟩ : T))
              (Finset.mem_sym_iff.mp s.2), by simp⟩
            left_inv := fun s => by
              apply Sym.ext
              change Multiset.pmap (fun x (hx : x ∈ T) => (⟨x, hx⟩ : T)) (Multiset.map Subtype.val s.1) _ = s.1
              have haux : ∀ (m : Multiset T) (hm : ∀ x ∈ Multiset.map Subtype.val m, x ∈ T),
                  Multiset.pmap (fun x (hx : x ∈ T) => (⟨x, hx⟩ : T)) (Multiset.map Subtype.val m) hm = m := by
                intro m
                induction m using Multiset.induction_on with
                | empty => intro _; rfl
                | cons a r ih => intro hm; simp [ih]
              exact haux s.1 _
            right_inv := fun s => by
              apply Subtype.ext; apply Sym.ext
              change Multiset.map Subtype.val (Multiset.pmap (fun x (hx : x ∈ T) => (⟨x, hx⟩ : T)) s.1.1 _) = s.1.1
              have haux : ∀ (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ T),
                  Multiset.map Subtype.val (Multiset.pmap (fun x (hx : x ∈ T) => (⟨x, hx⟩ : T)) m hm) = m := by
                intro m
                induction m using Multiset.induction_on with
                | empty => intro _; rfl
                | cons a r ih => intro hm; simp [ih]
              exact haux s.1.1 _ }
      simpa [Fintype.card_coe] using this.symm
    rw [hbij, Sym.card_sym_eq_choose, Fintype.card_coe]
  -- Lower bound on validPairs.card
  have hcard_valid : Nat.choose (P + k - 1) k * Nat.choose (P - 1) k ≤ validPairs.card := by
    have hsum : validPairs.card = ∑ A ∈ S.sym k, ((S \ A.1.toFinset).sym k).card := by
      have : validPairs = (S.sym k).biUnion (fun A => ((S \ A.1.toFinset).sym k).map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨A, B⟩
        simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_sym_iff, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hA, hB⟩, hdisj⟩
          refine ⟨A, hA, B, fun p hp => ⟨hB p hp, fun hpA =>
            Finset.disjoint_left.mp hdisj hpA (Multiset.mem_toFinset.mpr hp)⟩, rfl⟩
        · rintro ⟨A0, hA0, B0, hB0, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨⟨hA0, fun p hp => (hB0 p hp).1⟩, Finset.disjoint_left.mpr (fun p hpA hpB =>
            (hB0 p (Multiset.mem_toFinset.mp hpB)).2 hpA)⟩
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun A _ => by simp)
      · intro A1 _ A2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨A, B⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, hp1⟩
        rcases h2 with ⟨_, _, hp2⟩
        exact hne ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm)
    rw [hsum]
    have hterm : ∀ A ∈ S.sym k, Nat.choose (P - 1) k ≤ ((S \ A.1.toFinset).sym k).card := by
      intro A _
      rw [hcard_sym]
      have hcardA : A.1.toFinset.card ≤ k :=
        le_trans (Multiset.toFinset_card_le A.1) (le_of_eq A.2)
      have hsdiff : P - k ≤ (S \ A.1.toFinset).card := by
        have := Finset.card_sdiff_add_card_inter S A.1.toFinset
        have hinter : (S ∩ A.1.toFinset).card ≤ k :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) hcardA
        omega
      have hle_top : P - 1 ≤ (S \ A.1.toFinset).card + k - 1 := by omega
      exact Nat.choose_le_choose k hle_top
    calc Nat.choose (P + k - 1) k * Nat.choose (P - 1) k
        = (S.sym k).card * Nat.choose (P - 1) k := by rw [hcard_sym]
      _ = ∑ _A ∈ S.sym k, Nat.choose (P - 1) k := by simp
      _ ≤ ∑ A ∈ S.sym k, ((S \ A.1.toFinset).sym k).card := Finset.sum_le_sum hterm
  -- Combine injection with cardinality lower bound
  have hinj_card : validPairs.card ≤ Nat.card H := by
    have h1 : Fintype.card validPairs ≤ Nat.card H := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective frac hfrac_inj
    simpa [Fintype.card_coe] using h1
  exact le_trans hcard_valid hinj_card

end GrhMrExplicit
