/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
PDEG (port of `CircleArtin/W/CDEG.lean` to `π = m + n i`, 30 November 2026):
`[M_q : ℚ] ≥ q (q - 1)` for the circle division fields of `P = (A/ℓ, B/ℓ)`, from the root calculus
`CircleCalc m n`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.DEGA
import PiArtin.W.DEGB

open Polynomial

namespace PiArtin

/-- `divPoly m n q` over `M_q`. -/
noncomputable def PDEG_fL (m n : ℤ) (q : ℕ) : (CircleField m n q)[X] :=
  (divPoly m n q).map (algebraMap ℚ (CircleField m n q))

theorem PDEG_fL_eq (m n : ℤ) (q : ℕ) :
    PDEG_fL m n q = (divPolyZ m n q).map (algebraMap ℤ (CircleField m n q)) := by
  show ((divPolyZ m n q).map (Int.castRingHom ℚ)).map (algebraMap ℚ (CircleField m n q)) = _
  rw [Polynomial.map_map]
  congr 1

theorem PDEG_fL_monic (m n : ℤ) {q : ℕ} (hq0 : q ≠ 0) :
    (PDEG_fL m n q).Monic ∧ (PDEG_fL m n q).natDegree = q := by
  obtain ⟨hm, hd⟩ := PDEG_divPolyZ_monic m n hq0
  rw [PDEG_fL_eq]
  exact ⟨hm.map _, by rw [hm.natDegree_map]; exact hd⟩

theorem PDEG_fL_eval (m n : ℤ) (q : ℕ) (r : CircleField m n q) :
    (PDEG_fL m n q).eval r = aeval r (divPolyZ m n q) := by
  rw [PDEG_fL_eq, eval_map_algebraMap]

theorem PDEG_fL_deriv_eval (m n : ℤ) (q : ℕ) (r : CircleField m n q) :
    (derivative (PDEG_fL m n q)).eval r = aeval r (derivative (divPolyZ m n q)) := by
  rw [PDEG_fL_eq, derivative_map, eval_map_algebraMap]

theorem PDEG_fL_card (m n : ℤ) {q : ℕ} (hq0 : q ≠ 0) : (PDEG_fL m n q).roots.card = q := by
  have hs : (PDEG_fL m n q).Splits := SplittingField.splits (divPoly m n q)
  rw [splits_iff_card_roots.mp hs, (PDEG_fL_monic m n hq0).2]

theorem PDEG_mem_roots (m n : ℤ) {q : ℕ} (hq0 : q ≠ 0) (r : CircleField m n q) :
    r ∈ (PDEG_fL m n q).roots ↔ aeval r (divPolyZ m n q) = 0 := by
  rw [mem_roots (PDEG_fL_monic m n hq0).1.ne_zero, IsRoot.def, PDEG_fL_eval]

theorem PDEG_exists_root (m n : ℤ) {q : ℕ} (hq0 : q ≠ 0) :
    ∃ x : CircleField m n q, aeval x (divPolyZ m n q) = 0 := by
  have h : 0 < (PDEG_fL m n q).roots.card := by rw [PDEG_fL_card m n hq0]; omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨x, (PDEG_mem_roots m n hq0 x).mp hx⟩

/-- Two distinct roots of `divPolyZ m n q` in `M_q` (the roots are simple by `deriv_sq`). -/
theorem PDEG_two_roots (m n : ℤ) (h : Good m n) (hC : CircleCalc m n) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) :
    ∃ x x' : CircleField m n q, aeval x (divPolyZ m n q) = 0 ∧
      aeval x' (divPolyZ m n q) = 0 ∧ x' ≠ x := by
  classical
  obtain ⟨-, -, hcalc, -⟩ := hC q hq hq2
  have hf0 := (PDEG_fL_monic m n hq.ne_zero).1.ne_zero
  have hnodup : (PDEG_fL m n q).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hlt
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hf0] at hlt
    obtain ⟨h1, h2⟩ := hlt
    rw [IsRoot.def, PDEG_fL_eval] at h1
    rw [IsRoot.def, PDEG_fL_deriv_eval] at h2
    have hd := (hcalc r h1).deriv_sq
    rw [h2] at hd
    have hB : (imB m n : CircleField m n q) ≠ 0 := Int.cast_ne_zero.mpr (PDEG_imB_ne_zero m n h)
    have hl : (ell m n : CircleField m n q) ≠ 0 := Int.cast_ne_zero.mpr (PDEG_ell_ne_zero m n h)
    have hne : 4 * (imB m n : CircleField m n q) ^ 2 * (q : CircleField m n q) ^ 2 *
        (ell m n : CircleField m n q) ^ (2 * q - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hB))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero))) (pow_ne_zero _ hl)
    apply hne
    rw [← hd]; ring
  have hcard : 1 < (PDEG_fL m n q).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, PDEG_fL_card m n hq.ne_zero]; exact hq.one_lt
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp hcard
  rw [Multiset.mem_toFinset, PDEG_mem_roots m n hq.ne_zero] at hx hx'
  exact ⟨x, x', hx, hx', hne.symm⟩

/-- (i) `q ∣ [M_q : ℚ]`: `tOf m n q x` is a root of the Eisenstein polynomial `auxPolyZ m n q`. -/
theorem PDEG_q_dvd (m n : ℤ) (h : Good m n) (hC : CircleCalc m n) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) : q ∣ Module.finrank ℚ (CircleField m n q) := by
  obtain ⟨hA, -, hcalc, -⟩ := hC q hq hq2
  obtain ⟨x, hx⟩ := PDEG_exists_root m n hq.ne_zero
  have hdeg := PDEG_aux_minpoly m n h hq hq2 hA (tOf m n q x) (hcalc x hx).aux_root
  have hdvd := minpoly.degree_dvd (K := ℚ) (L := CircleField m n q) (x := tOf m n q x)
    (IsIntegral.of_finite ℚ _)
  rwa [hdeg] at hdvd

/-- (ii) `(q - 1) ∣ [M_q : ℚ]`: `s = (x' d - d' x)/(4ℓ²)` generates a field of index `≤ 2` in
`ℚ(η)`, `η` a primitive `4q`-th root of unity. -/
theorem PDEG_pred_dvd (m n : ℤ) (h : Good m n) (hC : CircleCalc m n) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) : (q - 1) ∣ Module.finrank ℚ (CircleField m n q) := by
  obtain ⟨x, x', hx, hx', hne⟩ := PDEG_two_roots m n h hC hq hq2
  have hφ : Function.Injective
      (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q))) :=
    (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q))).injective
  have hL : ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ≠ 0 :=
    Int.cast_ne_zero.mpr (PDEG_ell_ne_zero m n h)
  have hB : ((imB m n : ℤ) : AlgebraicClosure (CircleField m n q)) ≠ 0 :=
    Int.cast_ne_zero.mpr (PDEG_imB_ne_zero m n h)
  have hAB : ((reA m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2 +
      ((imB m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2 =
      ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → AlgebraicClosure (CircleField m n q))
      (PDEG_sq_add_sq m n)
  have key : ∀ y : CircleField m n q, aeval y (divPolyZ m n q) = 0 →
      (dickson 1 (((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2) q).eval
        (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) y) =
        2 * ((reA m n : ℤ) : AlgebraicClosure (CircleField m n q)) *
          ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ (q - 1) := by
    intro y hy
    have h1 : aeval (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) y)
        (divPolyZ m n q) = 0 := by
      rw [aeval_algebraMap_apply, hy, map_zero]
    rw [divPolyZ, map_sub, aeval_C, sub_eq_zero, CircleArtin.CDEG_aeval_dickson] at h1
    simpa using h1
  have hd : ∀ y : CircleField m n q,
      algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) (dOf m n q y) =
        -(2 * ((imB m n : ℤ) : AlgebraicClosure (CircleField m n q)) *
          ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ (q - 1)) /
        (dickson 2 (((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2) (q - 1)).eval
          (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) y) := by
    intro y
    rw [dOf, map_div₀, ← aeval_algebraMap_apply, CircleArtin.CDEG_aeval_dickson]
    simp only [map_neg, map_mul, map_pow, map_ofNat, map_intCast]
  have hmain := PDEG_omega_main (Ω := AlgebraicClosure (CircleField m n q)) hL hB hAB hq hq2
    (key x hx) (key x' hx') (fun he => hne (hφ he))
  have hs : algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q))
      ((x' * dOf m n q x - dOf m n q x' * x) / (4 * (ell m n : CircleField m n q) ^ 2)) =
      (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) x' *
        (-(2 * ((imB m n : ℤ) : AlgebraicClosure (CircleField m n q)) *
          ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ (q - 1)) /
          (dickson 2 (((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2) (q - 1)).eval
            (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) x)) -
        -(2 * ((imB m n : ℤ) : AlgebraicClosure (CircleField m n q)) *
          ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ (q - 1)) /
          (dickson 2 (((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2) (q - 1)).eval
            (algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) x') *
          algebraMap (CircleField m n q) (AlgebraicClosure (CircleField m n q)) x) /
        (4 * ((ell m n : ℤ) : AlgebraicClosure (CircleField m n q)) ^ 2) := by
    rw [map_div₀, map_sub, map_mul, map_mul, hd, hd, map_mul, map_pow, map_ofNat, map_intCast]
  rw [← hs, minpoly.algebraMap_eq hφ] at hmain
  exact hmain.trans (minpoly.degree_dvd (IsIntegral.of_finite ℚ _))

/-- `q = 2`: `divPolyZ m n 2 = X² - 4m²ℓ` has no rational root. -/
theorem PDEG_two (m n : ℤ) (h : Good m n) : 2 ≤ Module.finrank ℚ (CircleField m n 2) := by
  obtain ⟨x, hx⟩ := PDEG_exists_root m n (q := 2) (by norm_num)
  have hx2 : x ^ 2 = 4 * (m : CircleField m n 2) ^ 2 * (ell m n : CircleField m n 2) :=
    (PDEG_two_root_iff m n x).mp hx
  by_contra hlt
  have hint : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  have h1 : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ (CircleField m n 2) :=
    minpoly.natDegree_le x
  have h0 := minpoly.natDegree_pos hint
  have hd1 : (minpoly ℚ x).natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd1
  rw [← hr] at hx2
  have hr2 : r ^ 2 = 4 * (m : ℚ) ^ 2 * (ell m n : ℚ) := by
    apply (algebraMap ℚ (CircleField m n 2)).injective
    rw [map_pow, hx2]
    simp only [map_mul, map_pow, map_ofNat, map_intCast]
  have hm : (2 * (m : ℚ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (PDEG_m_ne_zero m n h)))
  have hsq : IsSquare ((ell m n : ℤ) : ℚ) := by
    refine ⟨r / (2 * (m : ℚ)), ?_⟩
    rw [← sq, div_pow, eq_div_iff hm]
    linear_combination -hr2
  rw [Rat.isSquare_intCast_iff] at hsq
  exact (PDEG_ell_prime m n h).not_isSquare hsq

theorem circleDegreeFromCalc (m n : ℤ) (h : Good m n) :
    CircleCalc m n → CircleDegreeLower m n := by
  intro hC q hq
  have hpos : 0 < Module.finrank ℚ (CircleField m n q) := Module.finrank_pos
  by_cases hq2 : q = 2
  · subst hq2
    exact PDEG_two m n h
  · have h1 := PDEG_q_dvd m n h hC hq hq2
    have h2 := PDEG_pred_dvd m n h hC hq hq2
    have hco : Nat.Coprime q (q - 1) :=
      Nat.coprime_of_lt_prime (by have := hq.two_le; omega) (by have := hq.pos; omega) hq
    exact Nat.le_of_dvd hpos (hco.mul_dvd_of_dvd_of_dvd h1 h2)

end PiArtin

#print axioms PiArtin.circleDegreeFromCalc
