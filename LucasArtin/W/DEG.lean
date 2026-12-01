/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LDEG (1 December 2026).  Port of PiArtin/W/DEG.lean (PDEG, 30 November 2026, itself a port of
CircleArtin/W/CDEG.lean) to the parameters (P, Q) with NonDeg P Q:
[M_q : ℚ] ≥ q (q - 1)/2 for the torus division fields M_q = TorusField P Q q, q an odd prime with
Q < 2^q, from the root calculus TorusCalc P Q.
Changed on 1 December 2026: (m, n) ↦ (P, Q); the q-part uses the Kummer argument LDEG_q_dvd_omega
(no Eisenstein polynomial: Q is not prime); the cyclotomic part gives (q - 1)/2 (the element is
ζ + ζ⁻¹); q = 2 and the primes with 2^q ≤ Q are absorbed in the constant of torusDegreeLower.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.DEGA
import LucasArtin.W.DEGB

open Polynomial

namespace LucasArtin

/-- divPoly P Q q over M_q. -/
noncomputable def LDEG_fL (P Q : ℤ) (q : ℕ) : (TorusField P Q q)[X] :=
  (divPoly P Q q).map (algebraMap ℚ (TorusField P Q q))

theorem LDEG_fL_eq (P Q : ℤ) (q : ℕ) :
    LDEG_fL P Q q = (divPolyZ P Q q).map (algebraMap ℤ (TorusField P Q q)) := by
  show ((divPolyZ P Q q).map (Int.castRingHom ℚ)).map (algebraMap ℚ (TorusField P Q q)) = _
  rw [Polynomial.map_map]
  congr 1

theorem LDEG_divPolyZ_monic (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (divPolyZ P Q k).Monic ∧ (divPolyZ P Q k).natDegree = k :=
  CircleArtin.CDEG_sub_C_monic (Q ^ 2) (vv P Q * Q ^ (k - 1)) hk

theorem LDEG_fL_monic (P Q : ℤ) {q : ℕ} (hq0 : q ≠ 0) :
    (LDEG_fL P Q q).Monic ∧ (LDEG_fL P Q q).natDegree = q := by
  obtain ⟨hm, hd⟩ := LDEG_divPolyZ_monic P Q hq0
  rw [LDEG_fL_eq]
  exact ⟨hm.map _, by rw [hm.natDegree_map]; exact hd⟩

theorem LDEG_fL_eval (P Q : ℤ) (q : ℕ) (r : TorusField P Q q) :
    (LDEG_fL P Q q).eval r = aeval r (divPolyZ P Q q) := by
  rw [LDEG_fL_eq, eval_map_algebraMap]

theorem LDEG_fL_deriv_eval (P Q : ℤ) (q : ℕ) (r : TorusField P Q q) :
    (derivative (LDEG_fL P Q q)).eval r = aeval r (derivative (divPolyZ P Q q)) := by
  rw [LDEG_fL_eq, derivative_map, eval_map_algebraMap]

theorem LDEG_fL_card (P Q : ℤ) {q : ℕ} (hq0 : q ≠ 0) : (LDEG_fL P Q q).roots.card = q := by
  have hs : (LDEG_fL P Q q).Splits := SplittingField.splits (divPoly P Q q)
  rw [splits_iff_card_roots.mp hs, (LDEG_fL_monic P Q hq0).2]

theorem LDEG_mem_roots (P Q : ℤ) {q : ℕ} (hq0 : q ≠ 0) (r : TorusField P Q q) :
    r ∈ (LDEG_fL P Q q).roots ↔ aeval r (divPolyZ P Q q) = 0 := by
  rw [mem_roots (LDEG_fL_monic P Q hq0).1.ne_zero, IsRoot.def, LDEG_fL_eval]

theorem LDEG_exists_root (P Q : ℤ) {q : ℕ} (hq0 : q ≠ 0) :
    ∃ x : TorusField P Q q, aeval x (divPolyZ P Q q) = 0 := by
  have h : 0 < (LDEG_fL P Q q).roots.card := by rw [LDEG_fL_card P Q hq0]; omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨x, (LDEG_mem_roots P Q hq0 x).mp hx⟩

/-- Two distinct roots of divPolyZ P Q q in M_q (the roots are simple by deriv_sq). -/
theorem LDEG_two_roots (P Q : ℤ) (h : NonDeg P Q) (hC : TorusCalc P Q) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) :
    ∃ x x' : TorusField P Q q, aeval x (divPolyZ P Q q) = 0 ∧
      aeval x' (divPolyZ P Q q) = 0 ∧ x' ≠ x := by
  classical
  obtain ⟨hcalc, -⟩ := hC q hq hq2
  have hf0 := (LDEG_fL_monic P Q hq.ne_zero).1.ne_zero
  have hnodup : (LDEG_fL P Q q).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hlt
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hf0] at hlt
    obtain ⟨h1, h2⟩ := hlt
    rw [IsRoot.def, LDEG_fL_eval] at h1
    rw [IsRoot.def, LDEG_fL_deriv_eval] at h2
    have hd := (hcalc r h1).deriv_sq
    rw [h2] at hd
    have hP : ((P : ℤ) : TorusField P Q q) ≠ 0 := Int.cast_ne_zero.mpr h.2.1
    have hQ : ((Q : ℤ) : TorusField P Q q) ≠ 0 := Int.cast_ne_zero.mpr (LDEG_Q_ne_zero P Q h)
    have hD : ((disc P Q : ℤ) : TorusField P Q q) ≠ 0 :=
      Int.cast_ne_zero.mpr (LDEG_disc_ne_zero P Q h)
    have hne : (q : TorusField P Q q) ^ 2 * ((Q : ℤ) : TorusField P Q q) ^ (2 * q - 2) *
        ((P : ℤ) : TorusField P Q q) ^ 2 * ((disc P Q : ℤ) : TorusField P Q q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero))
        (pow_ne_zero _ hQ)) (pow_ne_zero _ hP)) hD
    apply hne
    linear_combination hd
  have hcard : 1 < (LDEG_fL P Q q).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, LDEG_fL_card P Q hq.ne_zero]; exact hq.one_lt
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp hcard
  rw [Multiset.mem_toFinset, LDEG_mem_roots P Q hq.ne_zero] at hx hx'
  exact ⟨x, x', hx, hx', hne.symm⟩

/-- The image in an algebraic closure of a root of divPolyZ P Q q. -/
theorem LDEG_key (P Q : ℤ) (q : ℕ) (y : TorusField P Q q) (hy : aeval y (divPolyZ P Q q) = 0) :
    (dickson 1 (((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2) q).eval
      (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) y) =
      ((vv P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) *
        ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ (q - 1) := by
  have h1 : aeval (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) y)
      (divPolyZ P Q q) = 0 := by
    rw [aeval_algebraMap_apply, hy, map_zero]
  rw [divPolyZ, map_sub, aeval_C, sub_eq_zero, CircleArtin.CDEG_aeval_dickson] at h1
  simpa using h1

/-- (i) q ∣ [M_q : ℚ] for an odd prime q with Q < 2^q (Kummer argument, no root calculus). -/
theorem LDEG_q_dvd (P Q : ℤ) (h : NonDeg P Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hQq : Q < 2 ^ q) : q ∣ Module.finrank ℚ (TorusField P Q q) := by
  obtain ⟨x, hx⟩ := LDEG_exists_root P Q hq.ne_zero
  have hφ : Function.Injective
      (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q))) :=
    (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q))).injective
  have hint : IsIntegral ℚ
      (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) x) :=
    (IsIntegral.of_finite ℚ x).algebraMap
  have h1 := LDEG_q_dvd_omega (Ω := AlgebraicClosure (TorusField P Q q)) P Q h hq hq2 hQq hint
    (LDEG_key P Q q x hx)
  rw [minpoly.algebraMap_eq hφ] at h1
  exact h1.trans (minpoly.degree_dvd (IsIntegral.of_finite ℚ _))

/-- (ii) (q - 1)/2 ∣ [M_q : ℚ]: S = (d d'/D - x x')/(4Q²) satisfies ζ + ζ⁻¹ = -2 S for a
primitive q-th root of unity ζ. -/
theorem LDEG_half_dvd (P Q : ℤ) (h : NonDeg P Q) (hC : TorusCalc P Q) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) : (q - 1) / 2 ∣ Module.finrank ℚ (TorusField P Q q) := by
  obtain ⟨x, x', hx, hx', hne⟩ := LDEG_two_roots P Q h hC hq hq2
  have hφ : Function.Injective
      (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q))) :=
    (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q))).injective
  have hL : ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ≠ 0 :=
    Int.cast_ne_zero.mpr (LDEG_Q_ne_zero P Q h)
  have hP : ((P : ℤ) : AlgebraicClosure (TorusField P Q q)) ≠ 0 := Int.cast_ne_zero.mpr h.2.1
  have hD : ((disc P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ≠ 0 :=
    Int.cast_ne_zero.mpr (LDEG_disc_ne_zero P Q h)
  have hV : ((vv P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2 -
      ((P : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2 *
        ((disc P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) =
      4 * ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → AlgebraicClosure (TorusField P Q q)) (LDEG_vv_sq P Q)
  have hd : ∀ y : TorusField P Q q,
      algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) (dOf P Q q y) =
        ((P : ℤ) : AlgebraicClosure (TorusField P Q q)) *
          ((disc P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) *
          ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ (q - 1) /
        (dickson 2 (((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2) (q - 1)).eval
          (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) y) := by
    intro y
    rw [dOf, map_div₀, ← aeval_algebraMap_apply, CircleArtin.CDEG_aeval_dickson]
    simp only [map_mul, map_pow, map_intCast]
  have hmain := LDEG_omega_main (Ω := AlgebraicClosure (TorusField P Q q)) hL hP hD hV hq hq2
    (LDEG_key P Q q x hx) (LDEG_key P Q q x' hx') (fun he => hne (hφ he))
  have hs : algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q))
      ((dOf P Q q x * dOf P Q q x' / ((disc P Q : ℤ) : TorusField P Q q) - x * x') /
        (4 * ((Q : ℤ) : TorusField P Q q) ^ 2)) =
      (((P : ℤ) : AlgebraicClosure (TorusField P Q q)) *
          ((disc P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) *
          ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ (q - 1) /
        (dickson 2 (((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2) (q - 1)).eval
          (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) x) *
        (((P : ℤ) : AlgebraicClosure (TorusField P Q q)) *
          ((disc P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) *
          ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ (q - 1) /
        (dickson 2 (((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2) (q - 1)).eval
          (algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) x')) /
        ((disc P Q : ℤ) : AlgebraicClosure (TorusField P Q q)) -
        algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) x *
          algebraMap (TorusField P Q q) (AlgebraicClosure (TorusField P Q q)) x') /
        (4 * ((Q : ℤ) : AlgebraicClosure (TorusField P Q q)) ^ 2) := by
    rw [map_div₀, map_sub, map_div₀, map_mul, map_mul, hd, hd, map_mul, map_pow, map_ofNat,
      map_intCast, map_intCast]
  rw [← hs, minpoly.algebraMap_eq hφ] at hmain
  exact hmain.trans (minpoly.degree_dvd (IsIntegral.of_finite ℚ _))

/-- The explicit lower bound: q (q - 1) ≤ 2 [M_q : ℚ] for the odd primes q with Q < 2^q. -/
theorem torusDegreeExplicit (P Q : ℤ) (h : NonDeg P Q) :
    TorusCalc P Q → TorusDegreeExplicit P Q := by
  intro hC q hq hq2 hQq
  have hpos : 0 < Module.finrank ℚ (TorusField P Q q) := Module.finrank_pos
  have h1 := LDEG_q_dvd P Q h hq hq2 hQq
  have h2 := LDEG_half_dvd P Q h hC hq hq2
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have h2le := hq.two_le
  have hco : Nat.Coprime q ((q - 1) / 2) :=
    Nat.coprime_of_lt_prime (by omega) (by omega) hq
  have h3 := Nat.le_of_dvd hpos (hco.mul_dvd_of_dvd_of_dvd h1 h2)
  have hm : q - 1 = 2 * ((q - 1) / 2) := by omega
  have h4 : q * (q - 1) = q * (2 * ((q - 1) / 2)) := congrArg (fun z => q * z) hm
  rw [h4, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 2 h3

/-- [M_q : ℚ] ≫ q², with the constant c = 2 + (|Q| + 2)². -/
theorem torusDegreeLower (P Q : ℤ) (h : NonDeg P Q) :
    TorusCalc P Q → TorusDegreeLower P Q := by
  intro hC
  refine ⟨2 + (Q.natAbs + 2) ^ 2, by positivity, ?_⟩
  intro q hq
  have hpos : 0 < Module.finrank ℚ (TorusField P Q q) := Module.finrank_pos
  by_cases hc : q ≠ 2 ∧ Q < 2 ^ q
  · have h1 := torusDegreeExplicit P Q h hC q hq hc.1 hc.2
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have hle : q ≤ Q.natAbs + 2 := by
      by_contra hlt
      apply hc
      refine ⟨by omega, ?_⟩
      have h2 : q < 2 ^ q := Nat.lt_two_pow_self
      have h3 : Q ≤ (Q.natAbs : ℤ) := Int.le_natAbs
      have h4 : ((Q.natAbs : ℕ) : ℤ) < ((2 ^ q : ℕ) : ℤ) := by
        exact_mod_cast (by omega : Q.natAbs < 2 ^ q)
      have h5 : ((2 ^ q : ℕ) : ℤ) = 2 ^ q := by push_cast; rfl
      rw [h5] at h4
      exact lt_of_le_of_lt h3 h4
    calc q * (q - 1) ≤ (Q.natAbs + 2) * (Q.natAbs + 2) :=
          Nat.mul_le_mul hle (le_trans (Nat.sub_le _ _) hle)
      _ = (Q.natAbs + 2) ^ 2 := (sq _).symm
      _ ≤ 2 + (Q.natAbs + 2) ^ 2 := Nat.le_add_left _ _
      _ = (2 + (Q.natAbs + 2) ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2 + (Q.natAbs + 2) ^ 2) * Module.finrank ℚ (TorusField P Q q) :=
          Nat.mul_le_mul_left _ hpos

end LucasArtin

#print axioms LucasArtin.torusDegreeExplicit
#print axioms LucasArtin.torusDegreeLower
