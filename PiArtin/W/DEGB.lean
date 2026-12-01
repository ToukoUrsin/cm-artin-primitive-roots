/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
PDEG, part B (port of `CircleArtin/W/CDEGB.lean` to `π = m + n i`, 30 November 2026): the root
calculus in an algebraically closed field `Ω` of characteristic zero, for elements `L, A, B` of
`Ω` with `A² + B² = L²`, `L ≠ 0`, `B ≠ 0` (in the application `L = ℓ`, `A = m² - n²`, `B = 2mn`).
The lemmas on roots of unity (`CDEG_primitive`, `CDEG_minpoly_eta`, `CDEG_tower`) are imported.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.CDEGB
import PiArtin.W.DEGA

open Polynomial

namespace PiArtin

section omega

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- (1) A root `x` of `D_q(X, L²) - 2 A L^(q-1)` is `L (w + w⁻¹)` with `w^q = (A + Bι)/L`. -/
theorem PDEG_exists_w [IsAlgClosed Ω] {ι x L A B : Ω} (hι : ι ^ 2 = -1) (hL : L ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = L ^ 2) {q : ℕ} (hq : q ≠ 0)
    (hx : (dickson 1 (L ^ 2) q).eval x = 2 * A * L ^ (q - 1)) :
    ∃ w : Ω, w ≠ 0 ∧ L * (w + w⁻¹) = x ∧ w ^ q = (A + B * ι) / L := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x / L) ^ 2 - 4) (n := 2) two_pos
  obtain ⟨w, hwdef⟩ : ∃ w : Ω, w = (x / L + r) / 2 := ⟨_, rfl⟩
  have hw : w ^ 2 - (x / L) * w + 1 = 0 := by rw [hwdef]; linear_combination (1 / 4) * hr
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hinv : w⁻¹ = x / L - w := inv_eq_of_mul_eq_one_right (by linear_combination -hw)
  have hsum : L * (w + w⁻¹) = x := by rw [hinv]; field_simp; ring
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hD := CircleArtin.CDEG_dickson_one_eval (L ^ 2) (L * w) (L * w⁻¹)
    (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0]; ring) (k + 1)
  obtain ⟨v, hv⟩ : ∃ v : Ω, v = w ^ (k + 1) := ⟨_, rfl⟩
  rw [show L * w + L * w⁻¹ = x by rw [← hsum]; ring, hx, mul_pow, mul_pow, inv_pow, ← hv,
    Nat.add_sub_cancel] at hD
  have hv0 : v ≠ 0 := by rw [hv]; exact pow_ne_zero _ hw0
  have hLk : L ^ k ≠ 0 := pow_ne_zero _ hL
  have h3 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0
  have h1 : L * (v + v⁻¹) = 2 * A := by
    apply mul_left_cancel₀ hLk
    linear_combination -hD
  have hq' : L * v ^ 2 - 2 * A * v + L = 0 := by
    linear_combination v * h1 - L * h3
  have hfac : (L * v - A - B * ι) * (L * v - A + B * ι) = 0 := by
    linear_combination L * hq' + hAB - B ^ 2 * hι
  rcases mul_eq_zero.mp hfac with h | h
  · refine ⟨w, hw0, hsum, ?_⟩
    rw [← hv, eq_div_iff hL]
    linear_combination h
  · refine ⟨w⁻¹, inv_ne_zero hw0, by rw [inv_inv, add_comm]; exact hsum, ?_⟩
    rw [inv_pow, ← hv, eq_div_iff hL]
    apply mul_left_cancel₀ (mul_ne_zero hL hv0)
    linear_combination L ^ 2 * h3 - (A + B * ι) * h - hAB + B ^ 2 * hι

/-- `w⁻¹^q = (A - Bι)/L`, in the form without division. -/
theorem PDEG_inv_pow {ι w L A B : Ω} (hι : ι ^ 2 = -1) (hL : L ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = L ^ 2) (hw0 : w ≠ 0) {q : ℕ}
    (hwq : w ^ q = (A + B * ι) / L) :
    L * w ^ q = A + B * ι ∧ L * w⁻¹ ^ q = A - B * ι := by
  have h1 : L * w ^ q = A + B * ι := by rw [hwq]; field_simp
  have h3 : w ^ q * w⁻¹ ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  refine ⟨h1, ?_⟩
  have hne : L * w ^ q ≠ 0 := mul_ne_zero hL (pow_ne_zero _ hw0)
  apply mul_left_cancel₀ hne
  linear_combination L ^ 2 * h3 - (A - B * ι) * h1 - hAB + B ^ 2 * hι

/-- (2) `d = Lι (w - w⁻¹)` satisfies `d · E_(q-1)(x, L²) = -2 B L^(q-1)`. -/
theorem PDEG_d {ι w L A B : Ω} (hι : ι ^ 2 = -1) (hL : L ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = L ^ 2) (hw0 : w ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hwq : w ^ q = (A + B * ι) / L) :
    (dickson 2 (L ^ 2) (q - 1)).eval (L * (w + w⁻¹)) * (L * ι * (w - w⁻¹)) =
      -(2 * B * L ^ (q - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := CircleArtin.CDEG_dickson_two_eval (L ^ 2) (L * w) (L * w⁻¹)
    (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0]; ring) k
  obtain ⟨h1, h2⟩ := PDEG_inv_pow hι hL hAB hw0 hwq
  rw [show L * w + L * w⁻¹ = L * (w + w⁻¹) by ring, mul_pow, mul_pow] at h
  linear_combination ι * h + ι * L ^ k * h1 - ι * L ^ k * h2 + 2 * B * L ^ k * hι

theorem PDEG_d_eq {ι w L A B : Ω} (hι : ι ^ 2 = -1) (hL : L ≠ 0) (hB : B ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = L ^ 2) (hw0 : w ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hwq : w ^ q = (A + B * ι) / L) :
    -(2 * B * L ^ (q - 1)) / (dickson 2 (L ^ 2) (q - 1)).eval (L * (w + w⁻¹)) =
      L * ι * (w - w⁻¹) := by
  have h := PDEG_d hι hL hAB hw0 hq hwq
  have hE : (dickson 2 (L ^ 2) (q - 1)).eval (L * (w + w⁻¹)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    have h8 : 2 * B * L ^ (q - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hB) (pow_ne_zero _ hL)
    exact h8 (neg_eq_zero.mp h.symm)
  rw [div_eq_iff hE, ← h]; ring

/-- (7) `η = ι w' w⁻¹` satisfies `η + η⁻¹ = -2 s`, `s = (x' d - d' x)/(4L²)`. -/
theorem PDEG_eta {ι w w' L : Ω} (hι : ι ^ 2 = -1) (hL : L ≠ 0) :
    ι * (w' * w⁻¹) + (ι * (w' * w⁻¹))⁻¹ =
      -2 * ((L * (w' + w'⁻¹) * (L * ι * (w - w⁻¹)) - L * ι * (w' - w'⁻¹) * (L * (w + w⁻¹))) /
        (4 * L ^ 2)) := by
  have hιinv : ι⁻¹ = -ι := inv_eq_of_mul_eq_one_right (by linear_combination -hι)
  have hL2 : 4 * L ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hL)
  rw [mul_inv, mul_inv, inv_inv, hιinv, mul_div_assoc', eq_div_iff hL2]
  ring

/-- The degree of `s = (x' d - d' x)/(4L²)` over `ℚ` is divisible by `q - 1`. -/
theorem PDEG_omega_main [IsAlgClosed Ω] [Algebra ℚ Ω] {L A B : Ω} (hL : L ≠ 0) (hB : B ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = L ^ 2) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {x x' : Ω} (hx : (dickson 1 (L ^ 2) q).eval x = 2 * A * L ^ (q - 1))
    (hx' : (dickson 1 (L ^ 2) q).eval x' = 2 * A * L ^ (q - 1)) (hne : x' ≠ x) :
    (q - 1) ∣ (minpoly ℚ ((x' * (-(2 * B * L ^ (q - 1)) / (dickson 2 (L ^ 2) (q - 1)).eval x) -
      -(2 * B * L ^ (q - 1)) / (dickson 2 (L ^ 2) (q - 1)).eval x' * x) /
        (4 * L ^ 2))).natDegree := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) two_pos
  obtain ⟨w, hw0, rfl, hwq⟩ := PDEG_exists_w hι hL hAB hq.ne_zero hx
  obtain ⟨w', hw0', rfl, hwq'⟩ := PDEG_exists_w hι hL hAB hq.ne_zero hx'
  rw [PDEG_d_eq hι hL hB hAB hw0 hq.ne_zero hwq, PDEG_d_eq hι hL hB hAB hw0' hq.ne_zero hwq']
  have hζq : (w' * w⁻¹) ^ q = 1 := by
    rw [mul_pow, inv_pow, hwq, hwq', mul_inv_cancel₀]
    rw [← hwq]; exact pow_ne_zero _ hw0
  have hζ1 : w' * w⁻¹ ≠ 1 := by
    intro h
    rw [mul_inv_eq_one₀ hw0] at h
    exact hne (by rw [h])
  have hprim := CircleArtin.CDEG_primitive hι hq hq2 hζq hζ1
  have h4q : 0 < 4 * q := by have := hq.pos; omega
  have hη0 : ι * (w' * w⁻¹) ≠ 0 := hprim.ne_zero h4q.ne'
  have hint : IsIntegral ℚ (ι * (w' * w⁻¹)) := (hprim.isIntegral h4q).tower_top
  obtain ⟨d, hd, hmul⟩ := CircleArtin.CDEG_tower hint hη0 (PDEG_eta (w := w) (w' := w') hι hL)
  rw [CircleArtin.CDEG_minpoly_eta hq hq2 hprim] at hmul
  rcases hd with rfl | rfl
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩

end omega

end PiArtin
