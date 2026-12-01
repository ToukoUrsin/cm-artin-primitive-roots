/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Helper lemmas for `LucasArtin.torusDiscFromCalc` (part LDISC, 1 December 2026): the arithmetic of
the two integers `q² Q^(2q-2) P² D` and `q² Q² D U²`, the core bound, and the roots of
`divPolyZ P Q q` in `TorusField P Q q`.
Adapted from `PiArtin/W/DISCA.lean` (part PDEG) and `CircleArtin/W/CDISCB.lean` (part CDISC);
changed on 1 December 2026: parameters `P, Q` instead of `m, n`; the prime `l` with `l ∤ B`
becomes an integer `Q` with `IsCoprime Q U` (no primality), `4 b²` becomes `-P² D`, the integer
in the different is `Q² P² D q²`; `tOf`, `x_eq`, `deriv_sq` have the shape of
`LucasArtin/Interfaces.lean`.  The different-ideal lemmas and the field-generation lemmas of
`CDISCA`/`CDISCB` are imported.
-/
import Mathlib
import ArtinPrimitiveRoots.W.KDISC1
import LucasArtin.Interfaces
import CircleArtin.W.CDISCA
import CircleArtin.W.CDISCB

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace LucasArtin

/-- `Q` and `U_(n+1)` are coprime when `P`, `Q` are (`U_(n+1) ≡ P^n mod Q`). -/
lemma LDISC_coprime_lucasU (P Q : ℤ) (hc : IsCoprime P Q) (n : ℕ) :
    IsCoprime Q (lucasU P Q (n + 1)) := by
  have hdvd : ∀ n : ℕ, Q ∣ lucasU P Q (n + 1) - P ^ n := by
    intro n
    induction n with
    | zero => simp [lucasU]
    | succ n ih =>
      obtain ⟨c, hc'⟩ := ih
      refine ⟨P * c - lucasU P Q n, ?_⟩
      have e : lucasU P Q (n + 1 + 1) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl
      rw [e]; linear_combination P * hc'
  obtain ⟨c, hc'⟩ := hdvd n
  have h1 : lucasU P Q (n + 1) = P ^ n + Q * c := by linear_combination hc'
  rw [h1]
  exact (hc.symm.pow_right).add_mul_left_right c

/-- The arithmetic: `Q² P² D q² = a · q² Q^(2q-2) P² D + P² c · q² Q² D U²` when
`a Q^(2q-4) + c U² = 1`. -/
lemma LDISC_bezout {R : Type} [CommRing R] (I : Ideal R) (q : ℕ) (hq : 3 ≤ q) (P Q D U : ℤ)
    (hcop : IsCoprime Q U)
    (m₁ : (q : R) ^ 2 * (Q : R) ^ (2 * q - 2) * (P : R) ^ 2 * (D : R) ∈ I)
    (m₂ : (q : R) ^ 2 * (Q : R) ^ 2 * (D : R) * (U : R) ^ 2 ∈ I) :
    ((Q ^ 2 * P ^ 2 * D * (q : ℤ) ^ 2 : ℤ) : R) ∈ I := by
  have hcop' : IsCoprime (Q ^ (2 * q - 4)) (U ^ 2) := hcop.pow
  obtain ⟨a, c, hac⟩ := hcop'
  have hac' : (a : R) * (Q : R) ^ (2 * q - 4) + (c : R) * (U : R) ^ 2 = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) hac
  have hpow : (Q : R) ^ (2 * q - 2) = (Q : R) ^ 2 * (Q : R) ^ (2 * q - 4) := by
    rw [← pow_add]; congr 1; omega
  have e : ((Q ^ 2 * P ^ 2 * D * (q : ℤ) ^ 2 : ℤ) : R) =
      (a : R) * ((q : R) ^ 2 * (Q : R) ^ (2 * q - 2) * (P : R) ^ 2 * (D : R)) +
        (P : R) ^ 2 * (c : R) * ((q : R) ^ 2 * (Q : R) ^ 2 * (D : R) * (U : R) ^ 2) := by
    rw [hpow]; push_cast
    linear_combination (-((Q : R) ^ 2 * (P : R) ^ 2 * (D : R) * (q : R) ^ 2)) * hac'
  rw [e]
  exact I.add_mem (I.mul_mem_left _ m₁) (I.mul_mem_left _ m₂)

/-- The core bound: two generators `x`, `t` of `L` over the base, roots of monic integer
polynomials `F`, `G` with `F'(x)² (4Q² - x²) = -q² Q^(2q-2) P² D` and
`G'(t)² (4Q - t²) = -q² Q² D U²`, `gcd(Q, U) = 1`, put `Q² P² D q²` into the different. The
identities may be given in any extension `Ω` of `L`. -/
lemma LDISC_core {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    (I : Ideal (𝓞 L)) (Pr : L → Prop)
    (hI : ∀ (u : 𝓞 L) (f : ℤ[X]), Pr (algebraMap (𝓞 L) L u) → aeval u f = 0 →
      aeval u (derivative f) ∈ I)
    (x t : L) (hPx : Pr x) (hPt : Pr t) (F G : ℤ[X]) (hFm : F.Monic) (hGm : G.Monic)
    (hx : aeval (algebraMap L Ω x) F = 0) (ht : aeval (algebraMap L Ω t) G = 0)
    (q : ℕ) (hq : 3 ≤ q) (P Q D U : ℤ) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : D ≠ 0)
    (hcop : IsCoprime Q U)
    (h₁ : aeval (algebraMap L Ω x) (derivative F) ^ 2 *
        (4 * (Q : Ω) ^ 2 - algebraMap L Ω x ^ 2) =
      -((q : Ω) ^ 2 * (Q : Ω) ^ (2 * q - 2) * (P : Ω) ^ 2 * (D : Ω)))
    (h₂ : aeval (algebraMap L Ω t) (derivative G) ^ 2 * (4 * (Q : Ω) - algebraMap L Ω t ^ 2) =
      -((q : Ω) ^ 2 * (Q : Ω) ^ 2 * (D : Ω) * (U : Ω) ^ 2)) :
    absNorm I ≤ ((Q ^ 2 * P ^ 2 * D).natAbs * q ^ 2) ^ Module.finrank ℚ L := by
  let ι : 𝓞 L →ₐ[ℤ] Ω := ((algebraMap L Ω).comp (algebraMap (𝓞 L) L)).toIntAlgHom
  have hι : Function.Injective ι :=
    (algebraMap L Ω).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  have hxi : IsIntegral ℤ x :=
    IsIntegral.tower_bot_of_field (B := Ω) ⟨F, hFm, by rw [← aeval_def]; exact hx⟩
  have hti : IsIntegral ℤ t :=
    IsIntegral.tower_bot_of_field (B := Ω) ⟨G, hGm, by rw [← aeval_def]; exact ht⟩
  let u : 𝓞 L := ⟨x, hxi⟩
  let v : 𝓞 L := ⟨t, hti⟩
  have hιu : ι u = algebraMap L Ω x := rfl
  have hιv : ι v = algebraMap L Ω t := rfl
  have hu0 : aeval u F = 0 := hι (by rw [← aeval_algHom_apply, map_zero, hιu]; exact hx)
  have hv0 : aeval v G = 0 := hι (by rw [← aeval_algHom_apply, map_zero, hιv]; exact ht)
  have hu := hI u F hPx hu0
  have hv := hI v G hPt hv0
  have m₁ : (q : 𝓞 L) ^ 2 * (Q : 𝓞 L) ^ (2 * q - 2) * (P : 𝓞 L) ^ 2 * (D : 𝓞 L) ∈ I := by
    have e : aeval u (derivative F) ^ 2 * (4 * (Q : 𝓞 L) ^ 2 - u ^ 2) =
        -((q : 𝓞 L) ^ 2 * (Q : 𝓞 L) ^ (2 * q - 2) * (P : 𝓞 L) ^ 2 * (D : 𝓞 L)) := by
      apply hι
      simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat, map_natCast, map_intCast]
      rw [← aeval_algHom_apply, hιu]; exact h₁
    have hm : -((q : 𝓞 L) ^ 2 * (Q : 𝓞 L) ^ (2 * q - 2) * (P : 𝓞 L) ^ 2 * (D : 𝓞 L)) ∈ I := by
      rw [← e, pow_two, mul_assoc]
      exact I.mul_mem_right _ hu
    exact neg_mem_iff.mp hm
  have m₂ : (q : 𝓞 L) ^ 2 * (Q : 𝓞 L) ^ 2 * (D : 𝓞 L) * (U : 𝓞 L) ^ 2 ∈ I := by
    have e : aeval v (derivative G) ^ 2 * (4 * (Q : 𝓞 L) - v ^ 2) =
        -((q : 𝓞 L) ^ 2 * (Q : 𝓞 L) ^ 2 * (D : 𝓞 L) * (U : 𝓞 L) ^ 2) := by
      apply hι
      simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat, map_natCast, map_intCast]
      rw [← aeval_algHom_apply, hιv]; exact h₂
    have hm : -((q : 𝓞 L) ^ 2 * (Q : 𝓞 L) ^ 2 * (D : 𝓞 L) * (U : 𝓞 L) ^ 2) ∈ I := by
      rw [← e, pow_two, mul_assoc]
      exact I.mul_mem_right _ hv
    exact neg_mem_iff.mp hm
  have hmem := LDISC_bezout I q hq P Q D U hcop m₁ m₂
  have hq0 : (q : ℤ) ≠ 0 := by
    have : 0 < q := by omega
    exact_mod_cast this.ne'
  have hz : Q ^ 2 * P ^ 2 * D * (q : ℤ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hP)) hD)
      (pow_ne_zero _ hq0)
  have hfin := Artin.KDISC1.absNorm_le_of_intCast_mem I hz hmem
  rwa [Int.natAbs_mul, Int.natAbs_pow (q : ℤ), Int.natAbs_natCast] at hfin

/-- `t = tOf P Q q x` lies in every field containing `x`. -/
lemma LDISC_tOf_mem (P Q : ℤ) (q : ℕ) (T : IntermediateField ℚ (TorusField P Q q))
    {x : TorusField P Q q} (hx : x ∈ T) : tOf P Q q x ∈ T := by
  unfold tOf dOf
  exact div_mem (sub_mem (mul_mem (intCast_mem T P) hx)
    (div_mem (mul_mem (mul_mem (intCast_mem T _) (intCast_mem T _)) (pow_mem (intCast_mem T _) _))
      (CircleArtin.CDISC_aeval_mem T hx _))) (mul_mem (ofNat_mem T 2) (intCast_mem T _))

/-- `x` lies in every field containing `t = tOf P Q q x`. -/
lemma LDISC_x_mem (P Q : ℤ) (q : ℕ) (T : IntermediateField ℚ (TorusField P Q q))
    {x : TorusField P Q q} (hc : TorusCalcAt P Q q x) (ht : tOf P Q q x ∈ T) : x ∈ T := by
  have h := hc.x_eq
  have hmem : ((P : TorusField P Q q) * tOf P Q q x -
      (Q : TorusField P Q q) * (disc P Q : TorusField P Q q) *
        ((lucasU P Q (q - 2) : ℤ) : TorusField P Q q) /
        aeval (tOf P Q q x) (dickson 2 (Q : ℚ) (q - 1))) / 2 ∈ T :=
    div_mem (sub_mem (mul_mem (intCast_mem T P) ht)
      (div_mem (mul_mem (mul_mem (intCast_mem T _) (intCast_mem T _)) (intCast_mem T _))
        (CircleArtin.CDISC_aeval_mem T ht _))) (ofNat_mem T 2)
  rw [← h] at hmem
  exact hmem

/-! ### Monic polynomials -/

lemma LDISC_divPolyZ_monic (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (divPolyZ P Q k).Monic ∧ (divPolyZ P Q k).natDegree = k :=
  CircleArtin.CDISC_dickson_sub_C_monic (Q ^ 2) (vv P Q * Q ^ (k - 1)) hk

lemma LDISC_auxPolyZ_monic (P Q : ℤ) {q : ℕ} (hq : q ≠ 0) :
    (auxPolyZ P Q q).Monic ∧ (auxPolyZ P Q q).natDegree = q :=
  CircleArtin.CDISC_dickson_sub_C_monic Q (Q * lucasV P Q (q - 2)) hq

/-! ### Roots of `divPolyZ P Q k` in `TorusField P Q k` -/

lemma LDISC_splits (P Q : ℤ) (k : ℕ) :
    ((divPolyZ P Q k).map (algebraMap ℤ (TorusField P Q k))).Splits := by
  have h : (((divPolyZ P Q k).map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (TorusField P Q k))).Splits :=
    IsSplittingField.splits (TorusField P Q k) (divPoly P Q k)
  rw [Polynomial.map_map] at h
  have e : (algebraMap ℚ (TorusField P Q k)).comp (Int.castRingHom ℚ) =
      algebraMap ℤ (TorusField P Q k) := RingHom.ext_int _ _
  rwa [e] at h

lemma LDISC_of_mem_rootSet (P Q : ℤ) (k : ℕ) {r : TorusField P Q k}
    (hr : r ∈ (divPoly P Q k).rootSet (TorusField P Q k)) : aeval r (divPolyZ P Q k) = 0 := by
  have h : aeval r ((divPolyZ P Q k).map (algebraMap ℤ ℚ)) = 0 := (mem_rootSet.mp hr).2
  rwa [aeval_map_algebraMap] at h

lemma LDISC_exists_root (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ x : TorusField P Q k, aeval x (divPolyZ P Q k) = 0 := by
  obtain ⟨hFm, hFd⟩ := LDISC_divPolyZ_monic P Q hk
  obtain ⟨x, hx⟩ := (LDISC_splits P Q k).exists_eval_eq_zero (by
    rw [degree_eq_natDegree (hFm.map _).ne_zero, hFm.natDegree_map, hFd]
    exact_mod_cast hk)
  rw [eval_map, ← aeval_def] at hx
  exact ⟨x, hx⟩

/-- For an odd prime `q`, `divPolyZ P Q q` has two distinct roots in `TorusField P Q q`: it
splits, has degree `q`, and has no multiple root by `deriv_sq` (`q Q P D ≠ 0`). -/
lemma LDISC_two_roots (P Q : ℤ) (h : NonDeg P Q) (hC : TorusCalc P Q) (q : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    ∃ x x' : TorusField P Q q, aeval x (divPolyZ P Q q) = 0 ∧
      aeval x' (divPolyZ P Q q) = 0 ∧ x' ≠ x := by
  classical
  obtain ⟨hat, -⟩ := hC q hq hq2
  obtain ⟨hFm, hFd⟩ := LDISC_divPolyZ_monic P Q hq.ne_zero
  have hPm : ((divPolyZ P Q q).map (algebraMap ℤ (TorusField P Q q))).Monic := hFm.map _
  have hsplit := LDISC_splits P Q q
  have hroot : ∀ r, r ∈ ((divPolyZ P Q q).map (algebraMap ℤ (TorusField P Q q))).roots ↔
      aeval r (divPolyZ P Q q) = 0 := by
    intro r
    rw [mem_roots hPm.ne_zero, IsRoot.def, eval_map, ← aeval_def]
  have hQ0 : (0 : ℤ) < Q := by
    have h1 := h.1
    have h2 := sq_nonneg P
    linarith
  have hD0 : disc P Q < 0 := by
    have h1 := h.1
    unfold disc
    linarith
  have hnodup : ((divPolyZ P Q q).map (algebraMap ℤ (TorusField P Q q))).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hcon
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero] at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hr : aeval r (divPolyZ P Q q) = 0 := (hroot r).mp ((mem_roots hPm.ne_zero).mpr h0)
    have hd : aeval r (derivative (divPolyZ P Q q)) = 0 := by
      rw [IsRoot.def, derivative_map, eval_map, ← aeval_def] at h1
      exact h1
    have hds := (hat r hr).deriv_sq
    rw [hd] at hds
    have hne : (q : TorusField P Q q) ^ 2 * (Q : TorusField P Q q) ^ (2 * q - 2) *
        (P : TorusField P Q q) ^ 2 * (disc P Q : TorusField P Q q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero))
        (pow_ne_zero _ (Int.cast_ne_zero.mpr hQ0.ne'))) (pow_ne_zero _ (Int.cast_ne_zero.mpr h.2.1)))
        (Int.cast_ne_zero.mpr hD0.ne)
    apply hne
    linear_combination hds
  have hcard : ((divPolyZ P Q q).map (algebraMap ℤ (TorusField P Q q))).roots.card = q := by
    rw [← hsplit.natDegree_eq_card_roots, hFm.natDegree_map, hFd]
  have h1 : 1 < ((divPolyZ P Q q).map (algebraMap ℤ (TorusField P Q q))).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
    exact hq.one_lt
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp h1
  exact ⟨x, x', (hroot x).mp (Multiset.mem_toFinset.mp hx),
    (hroot x').mp (Multiset.mem_toFinset.mp hx'), hne.symm⟩

/-! ### `q = 2` -/

/-- `divPolyZ P Q 2 = X² - Q P²` (`2Q² + VQ = Q P²`). -/
lemma LDISC_divPolyZ_two (P Q : ℤ) : divPolyZ P Q 2 = X ^ 2 - C (Q * P ^ 2) := by
  rw [divPolyZ, dickson_two]
  have h2 : (3 - ((1 : ℕ) : ℤ[X])) = C 2 := by norm_num
  have e : Q ^ 2 * 2 + vv P Q * Q ^ (2 - 1) = Q * P ^ 2 := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; unfold vv; ring
  rw [h2, ← C_mul, sub_sub, ← C_add, e]

/-- The roots of `divPolyZ P Q 2` in a ring are the square roots of `Q P²`. -/
lemma LDISC_two_root_iff (P Q : ℤ) {S : Type*} [CommRing S] (r : S) :
    aeval r (divPolyZ P Q 2) = 0 ↔ r ^ 2 = (Q : S) * (P : S) ^ 2 := by
  rw [LDISC_divPolyZ_two, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, eq_intCast]
  push_cast
  rfl

end LucasArtin

#print axioms LucasArtin.LDISC_core
#print axioms LucasArtin.LDISC_two_roots
