/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LTRANS (NEW, 1 December 2026): `LucasArtin.sqPairGood : SqPairGood P Q`.

`g = gcd(P², Q) > 0`, `P² = g u`, `Q = g w`, `u, w` coprime, `0 < u < 4w`.
`sqP P Q = u - 2w`, `sqQ P Q = w²`.  `(u - 2w)² - 4w² = u (u - 4w) < 0`; `u ≠ 2w`;
`(u - 2w)² - w² = (u - 3w)(u - w) ≠ 0`; `u - 2w` and `w` are coprime, so `(u - 2w)² = c w²`
forces `w = 1` and `(u - 2)² = c`, impossible for `c = 2, 3`.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic

namespace LucasArtin

/-- `P² = g u`, `Q = g w` with `g = gcd(P², Q) > 0` and `u, w` coprime. -/
theorem LTRANS_sq_decomp (P Q : ℤ) (h : NonDeg P Q) :
    ∃ g u w : ℤ, 0 < g ∧ P ^ 2 = g * u ∧ Q = g * w ∧ IsCoprime u w ∧
      sqP P Q = u - 2 * w ∧ sqQ P Q = w ^ 2 := by
  have hQ := h.Q_pos
  have hg0 : 0 < Int.gcd (P ^ 2) Q := Int.gcd_pos_iff.mpr (Or.inr hQ.ne')
  have hg : (0 : ℤ) < (Int.gcd (P ^ 2) Q : ℤ) := by exact_mod_cast hg0
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left (P ^ 2) Q
  obtain ⟨w, hw⟩ := Int.gcd_dvd_right (P ^ 2) Q
  have e1 : P ^ 2 / (Int.gcd (P ^ 2) Q : ℤ) = u := Int.ediv_eq_of_eq_mul_right hg.ne' hu
  have e2 : Q / (Int.gcd (P ^ 2) Q : ℤ) = w := Int.ediv_eq_of_eq_mul_right hg.ne' hw
  refine ⟨_, u, w, hg, hu, hw, ?_, ?_, ?_⟩
  · have hc := Int.gcd_div_gcd_div_gcd hg0
    rw [e1, e2] at hc
    exact Int.isCoprime_iff_gcd_eq_one.mpr hc
  · unfold sqP
    apply Int.ediv_eq_of_eq_mul_right hg.ne'
    linear_combination hu - 2 * hw
  · unfold sqQ
    rw [e2]

theorem LTRANS_sq_ne_two (x : ℤ) : x ^ 2 ≠ 2 := by
  intro h
  have h1 : x < 2 := by nlinarith
  have h2 : -2 < x := by nlinarith
  interval_cases x <;> norm_num at h

theorem LTRANS_sq_ne_three (x : ℤ) : x ^ 2 ≠ 3 := by
  intro h
  have h1 : x < 2 := by nlinarith
  have h2 : -2 < x := by nlinarith
  interval_cases x <;> norm_num at h

/-- If `x, w` are coprime, `w > 0` and `x² = c w²`, then `x² = c`. -/
theorem LTRANS_coprime_sq {x w c : ℤ} (hc : IsCoprime x w) (hw : 0 < w)
    (h : x ^ 2 = c * w ^ 2) : x ^ 2 = c := by
  have hdvd : w ∣ x ^ 2 := ⟨c * w, by rw [h]; ring⟩
  have hu : IsUnit w := (hc.symm.pow_right (n := 2)).isUnit_of_dvd' (dvd_refl w) hdvd
  have hw1 : w = 1 := by
    rcases Int.isUnit_iff.mp hu with e | e
    · exact e
    · omega
  rw [h, hw1]
  ring

theorem LTRANS_sq_core (P Q g u w : ℤ) (h : NonDeg P Q) (hg : 0 < g) (hu : P ^ 2 = g * u)
    (hw : Q = g * w) (hc : IsCoprime u w) :
    NonDeg (u - 2 * w) (w ^ 2) ∧ IsCoprime (u - 2 * w) (w ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hP2 : 0 < P ^ 2 := by positivity
  have hupos : 0 < u := by
    have h0 : 0 < g * u := by rw [← hu]; exact hP2
    exact (mul_pos_iff_of_pos_left hg).mp h0
  have hu4 : u < 4 * w := by
    have h0 : g * u < g * (4 * w) := by
      rw [← hu]
      linarith
    exact lt_of_mul_lt_mul_left h0 hg.le
  have hwpos : 0 < w := by linarith
  have hcop : IsCoprime (u - 2 * w) w := by
    obtain ⟨a, b, hab⟩ := hc
    exact ⟨a, b + 2 * a, by linear_combination hab⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hcop.pow_right⟩
  · nlinarith [mul_pos hupos (sub_pos.mpr hu4)]
  · intro h0
    apply h4
    rw [hu, hw]
    linear_combination g * h0
  · intro h0
    have h6 : (u - 3 * w) * (u - w) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h6 with e | e
    · apply h5
      rw [hu, hw]
      linear_combination g * e
    · apply h3
      rw [hu, hw]
      linear_combination g * e
  · intro h0
    exact LTRANS_sq_ne_two _ (LTRANS_coprime_sq hcop hwpos h0)
  · intro h0
    exact LTRANS_sq_ne_three _ (LTRANS_coprime_sq hcop hwpos h0)

theorem sqPairGood (P Q : ℤ) (h : NonDeg P Q) : SqPairGood P Q := by
  obtain ⟨g, u, w, hg, hu, hw, hc, e1, e2⟩ := LTRANS_sq_decomp P Q h
  unfold SqPairGood
  rw [e1, e2]
  exact LTRANS_sq_core P Q g u w h hg hu hw hc

/-- `g · sqP = V` and `g² · sqQ = Q²` for a divisor `g` of `Q`. -/
theorem LTRANS_sq_ids (P Q : ℤ) (h : NonDeg P Q) :
    ∃ g : ℤ, g ∣ Q ∧ g * sqP P Q = vv P Q ∧ g ^ 2 * sqQ P Q = Q ^ 2 := by
  obtain ⟨g, u, w, hg, hu, hw, hc, e1, e2⟩ := LTRANS_sq_decomp P Q h
  refine ⟨g, ⟨w, hw⟩, ?_, ?_⟩
  · rw [e1, vv_def]
    linear_combination -hu + 2 * hw
  · rw [e2]
    linear_combination (-(g * w) - Q) * hw

/-- `tcard P Q p` is `p - 1` or `p + 1`. -/
theorem LTRANS_tcard_cases (P Q : ℤ) (p : ℕ) :
    (IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tcard P Q p = p - 1) ∨
    (¬ IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tcard P Q p = p + 1) := by
  unfold tcard
  split_ifs with hsq
  · exact Or.inl ⟨hsq, rfl⟩
  · exact Or.inr ⟨hsq, rfl⟩

end LucasArtin

#print axioms LucasArtin.sqPairGood
