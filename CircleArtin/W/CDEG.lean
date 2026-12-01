/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CDEG: `[M_q : ℚ] ≥ q (q - 1)` for the circle division fields, from the root calculus `CircleCalc`.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CDEGA
import CircleArtin.W.CDEGB

open Polynomial

namespace CircleArtin

/-- `divPoly q` over `M_q`. -/
noncomputable def CDEG_fL (q : ℕ) : (CircleField q)[X] :=
  (divPoly q).map (algebraMap ℚ (CircleField q))

theorem CDEG_fL_eq (q : ℕ) :
    CDEG_fL q = (divPolyZ q).map (algebraMap ℤ (CircleField q)) := by
  show ((divPolyZ q).map (Int.castRingHom ℚ)).map (algebraMap ℚ (CircleField q)) = _
  rw [Polynomial.map_map]
  congr 1

theorem CDEG_fL_monic {q : ℕ} (hq0 : q ≠ 0) : (CDEG_fL q).Monic ∧ (CDEG_fL q).natDegree = q := by
  obtain ⟨hm, hd⟩ := CDEG_sub_C_monic (25 : ℤ) (6 * 5 ^ (q - 1)) hq0
  have hm' : (divPolyZ q).Monic := hm
  rw [CDEG_fL_eq]
  exact ⟨hm'.map _, by rw [hm'.natDegree_map]; exact hd⟩

theorem CDEG_fL_eval (q : ℕ) (r : CircleField q) :
    (CDEG_fL q).eval r = aeval r (divPolyZ q) := by
  rw [CDEG_fL_eq, eval_map_algebraMap]

theorem CDEG_fL_deriv_eval (q : ℕ) (r : CircleField q) :
    (derivative (CDEG_fL q)).eval r = aeval r (derivative (divPolyZ q)) := by
  rw [CDEG_fL_eq, derivative_map, eval_map_algebraMap]

theorem CDEG_fL_card {q : ℕ} (hq0 : q ≠ 0) : (CDEG_fL q).roots.card = q := by
  have hs : (CDEG_fL q).Splits := SplittingField.splits (divPoly q)
  rw [splits_iff_card_roots.mp hs, (CDEG_fL_monic hq0).2]

theorem CDEG_mem_roots {q : ℕ} (hq0 : q ≠ 0) (r : CircleField q) :
    r ∈ (CDEG_fL q).roots ↔ aeval r (divPolyZ q) = 0 := by
  rw [mem_roots (CDEG_fL_monic hq0).1.ne_zero, IsRoot.def, CDEG_fL_eval]

theorem CDEG_exists_root {q : ℕ} (hq0 : q ≠ 0) :
    ∃ x : CircleField q, aeval x (divPolyZ q) = 0 := by
  have h : 0 < (CDEG_fL q).roots.card := by rw [CDEG_fL_card hq0]; omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨x, (CDEG_mem_roots hq0 x).mp hx⟩

/-- Two distinct roots of `divPolyZ q` in `M_q` (the roots are simple by `deriv_sq`). -/
theorem CDEG_two_roots (hC : CircleCalc) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ x x' : CircleField q, aeval x (divPolyZ q) = 0 ∧ aeval x' (divPolyZ q) = 0 ∧ x' ≠ x := by
  classical
  obtain ⟨-, -, hcalc, -⟩ := hC q hq hq2
  have hf0 := (CDEG_fL_monic hq.ne_zero).1.ne_zero
  have hnodup : (CDEG_fL q).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hlt
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hf0] at hlt
    obtain ⟨h1, h2⟩ := hlt
    rw [IsRoot.def, CDEG_fL_eval] at h1
    rw [IsRoot.def, CDEG_fL_deriv_eval] at h2
    have h := (hcalc r h1).deriv_sq
    rw [h2] at h
    have hne : (64 : CircleField q) * (q : CircleField q) ^ 2 * 5 ^ (2 * q - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)))
        (pow_ne_zero _ (by norm_num))
    apply hne
    rw [← h]; ring
  have hcard : 1 < (CDEG_fL q).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, CDEG_fL_card hq.ne_zero]; exact hq.one_lt
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp hcard
  rw [Multiset.mem_toFinset, CDEG_mem_roots hq.ne_zero] at hx hx'
  exact ⟨x, x', hx, hx', hne.symm⟩

/-- (i) `q ∣ [M_q : ℚ]`: `tOf q x` is a root of the Eisenstein polynomial `auxPolyZ q`. -/
theorem CDEG_q_dvd (hC : CircleCalc) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q ∣ Module.finrank ℚ (CircleField q) := by
  obtain ⟨hA, -, hcalc, -⟩ := hC q hq hq2
  obtain ⟨x, hx⟩ := CDEG_exists_root hq.ne_zero
  have hdeg := CDEG_aux_minpoly hq hq2 hA (tOf q x) (hcalc x hx).aux_root
  have h := minpoly.degree_dvd (K := ℚ) (L := CircleField q) (x := tOf q x)
    (IsIntegral.of_finite ℚ _)
  rwa [hdeg] at h

/-- (ii) `(q - 1) ∣ [M_q : ℚ]`: `s = (x' d - d' x)/100` generates a field of index `≤ 2` in
`ℚ(η)`, `η` a primitive `4q`-th root of unity. -/
theorem CDEG_pred_dvd (hC : CircleCalc) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (q - 1) ∣ Module.finrank ℚ (CircleField q) := by
  obtain ⟨x, x', hx, hx', hne⟩ := CDEG_two_roots hC hq hq2
  have hφ : Function.Injective (algebraMap (CircleField q) (AlgebraicClosure (CircleField q))) :=
    (algebraMap (CircleField q) (AlgebraicClosure (CircleField q))).injective
  have key : ∀ y : CircleField q, aeval y (divPolyZ q) = 0 →
      (dickson 1 (25 : AlgebraicClosure (CircleField q)) q).eval
        (algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) y) = 6 * 5 ^ (q - 1) := by
    intro y hy
    have h1 : aeval (algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) y)
        (divPolyZ q) = 0 := by
      rw [aeval_algebraMap_apply, hy, map_zero]
    rw [divPolyZ, map_sub, aeval_C, sub_eq_zero, CDEG_aeval_dickson] at h1
    simpa using h1
  have hd : ∀ y : CircleField q,
      algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) (dOf q y) =
        -(8 * 5 ^ (q - 1)) / (dickson 2 (25 : AlgebraicClosure (CircleField q)) (q - 1)).eval
          (algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) y) := by
    intro y
    rw [dOf, map_div₀, ← aeval_algebraMap_apply, CDEG_aeval_dickson, map_neg, map_mul, map_pow,
      map_ofNat, map_ofNat, map_ofNat]
  have hmain := CDEG_omega_main (Ω := AlgebraicClosure (CircleField q)) hq hq2 (key x hx)
    (key x' hx') (fun h => hne (hφ h))
  have hs : algebraMap (CircleField q) (AlgebraicClosure (CircleField q))
      ((x' * dOf q x - dOf q x' * x) / 100) =
      (algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) x' *
        (-(8 * 5 ^ (q - 1)) / (dickson 2 (25 : AlgebraicClosure (CircleField q)) (q - 1)).eval
          (algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) x)) -
        -(8 * 5 ^ (q - 1)) / (dickson 2 (25 : AlgebraicClosure (CircleField q)) (q - 1)).eval
          (algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) x') *
          algebraMap (CircleField q) (AlgebraicClosure (CircleField q)) x) / 100 := by
    rw [map_div₀, map_sub, map_mul, map_mul, hd, hd, map_ofNat]
  rw [← hs, minpoly.algebraMap_eq hφ] at hmain
  exact hmain.trans (minpoly.degree_dvd (IsIntegral.of_finite ℚ _))

/-- `q = 2`: `divPolyZ 2 = X² - 80` has no rational root. -/
theorem CDEG_two : 2 ≤ Module.finrank ℚ (CircleField 2) := by
  obtain ⟨x, hx⟩ := CDEG_exists_root (q := 2) (by norm_num)
  have hx2 : x ^ 2 = 80 := by
    rw [divPolyZ, dickson_two] at hx
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_natCast] at hx
    norm_num at hx
    linear_combination hx
  by_contra hlt
  have hint : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  have h1 : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ (CircleField 2) := minpoly.natDegree_le x
  have h0 := minpoly.natDegree_pos hint
  have hd1 : (minpoly ℚ x).natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd1
  rw [← hr] at hx2
  have hr2 : r ^ 2 = 80 := by
    apply (algebraMap ℚ (CircleField 2)).injective
    rw [map_pow, hx2, map_ofNat]
  have hsq : IsSquare ((80 : ℕ) : ℚ) := ⟨r, by rw [← sq, hr2]; norm_num⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  obtain ⟨n, hn⟩ := hsq
  have hn9 : n < 9 := by nlinarith
  interval_cases n <;> omega

theorem circleDegreeFromCalc : CircleDegreeFromCalc := by
  intro hC q hq
  have hpos : 0 < Module.finrank ℚ (CircleField q) := Module.finrank_pos
  by_cases hq2 : q = 2
  · subst hq2
    exact CDEG_two
  · have h1 := CDEG_q_dvd hC hq hq2
    have h2 := CDEG_pred_dvd hC hq hq2
    have hco : Nat.Coprime q (q - 1) :=
      Nat.coprime_of_lt_prime (by have := hq.two_le; omega) (by have := hq.pos; omega) hq
    exact Nat.le_of_dvd hpos (hco.mul_dvd_of_dvd_of_dvd h1 h2)

end CircleArtin

#print axioms CircleArtin.circleDegreeFromCalc
