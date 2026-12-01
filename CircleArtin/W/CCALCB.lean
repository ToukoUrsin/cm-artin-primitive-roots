/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CCALC, part B: the root calculus over a field `K` of characteristic zero (`q = m + 2`).

For `x = 5 (w + w⁻¹)`, `w^q = (3 + 4ι)/5`, `ι² = -1` (`CCALC_Pt`): the six statements `CCALC_At`
about `d = -8·5^(q-1)/E_(q-1)(x, 25)` and `t = (2x - d)/5`.  Every root `x` of
`D_q(X, 25) - 6·5^(q-1)` in an algebraically closed field has such a `w`; the statements descend
along any field embedding.
-/
import CircleArtin.W.CCALCA

open Polynomial

namespace CircleArtin

section field

variable {K : Type*} [Field K]

/-- `d = 5ι (w - w⁻¹)` as a function of `x` (`q = m + 2`). -/
noncomputable def CCALC_d (m : ℕ) (x : K) : K :=
  -(8 * 5 ^ (m + 1)) / eval x (dickson 2 (25 : K) (m + 1))

/-- `t = (2 - ι) w + (2 + ι) w⁻¹` as a function of `x`. -/
noncomputable def CCALC_t (m : ℕ) (x : K) : K := (2 * x - CCALC_d m x) / 5

/-- The statements of `CircleCalcAt` (`q = m + 2`) with `eval` in an arbitrary field. -/
structure CCALC_At (m : ℕ) (x : K) : Prop where
  den_ne : eval x (dickson 2 (25 : K) (m + 1)) ≠ 0
  aux_root : eval (CCALC_t m x) (dickson 1 (5 : K) (m + 2)) = 10 * ((gaussPow m).1 : K)
  den_ne' : eval (CCALC_t m x) (dickson 2 (5 : K) (m + 1)) ≠ 0
  x_eq : x = 2 * CCALC_t m x +
    10 * ((gaussPow m).2 : K) / eval (CCALC_t m x) (dickson 2 (5 : K) (m + 1))
  deriv_sq : eval x (dickson 2 (25 : K) (m + 1)) ^ 2 * (100 - x ^ 2) = 64 * 5 ^ (2 * m + 2)
  deriv_sq' : eval (CCALC_t m x) (dickson 2 (5 : K) (m + 1)) ^ 2 * (20 - CCALC_t m x ^ 2) =
    100 * ((gaussPow m).2 : K) ^ 2

/-- `x = 5 (w + w⁻¹)` with `w^(m+2) = (3 + 4ι)/5`. -/
structure CCALC_Pt (m : ℕ) (ι x w : K) : Prop where
  hι : ι ^ 2 = -1
  hw : w ≠ 0
  hx : x = 5 * (w + w⁻¹)
  hwq : w ^ (m + 2) = (3 + 4 * ι) / 5

theorem CCALC_eval_dickson_map {K' : Type*} [Field K'] (φ : K →+* K') (k n : ℕ) (c x : K) :
    φ (eval x (dickson k c n)) = eval (φ x) (dickson k (φ c) n) := by
  rw [← map_dickson, eval_map_apply]

theorem CCALC_d_map {K' : Type*} [Field K'] (φ : K →+* K') (m : ℕ) (x : K) :
    φ (CCALC_d m x) = CCALC_d m (φ x) := by
  simp only [CCALC_d, map_div₀, map_neg, map_mul, map_pow, map_ofNat, CCALC_eval_dickson_map]

theorem CCALC_t_map {K' : Type*} [Field K'] (φ : K →+* K') (m : ℕ) (x : K) :
    φ (CCALC_t m x) = CCALC_t m (φ x) := by
  simp only [CCALC_t, map_div₀, map_sub, map_mul, map_ofNat, CCALC_d_map]

/-- The statements descend along a field embedding. -/
theorem CCALC_At.of_map {K' : Type*} [Field K'] (φ : K →+* K') (m : ℕ) (x : K)
    (h : CCALC_At m (φ x)) : CCALC_At m x where
  den_ne := fun h0 => h.den_ne (by
    have := congrArg φ h0
    simpa only [CCALC_eval_dickson_map, map_ofNat, map_zero] using this)
  aux_root := by
    apply φ.injective
    simp only [CCALC_eval_dickson_map, CCALC_t_map, map_ofNat, map_mul, map_intCast]
    exact h.aux_root
  den_ne' := fun h0 => h.den_ne' (by
    have := congrArg φ h0
    simpa only [CCALC_eval_dickson_map, CCALC_t_map, map_ofNat, map_zero] using this)
  x_eq := by
    apply φ.injective
    simp only [CCALC_eval_dickson_map, CCALC_t_map, map_ofNat, map_mul, map_intCast, map_add,
      map_div₀]
    exact h.x_eq
  deriv_sq := by
    apply φ.injective
    simp only [CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_sub]
    exact h.deriv_sq
  deriv_sq' := by
    apply φ.injective
    simp only [CCALC_eval_dickson_map, CCALC_t_map, map_ofNat, map_mul, map_pow, map_sub,
      map_intCast]
    exact h.deriv_sq'

variable [CharZero K] {m : ℕ} {ι x w : K}

theorem CCALC_Pt.inv_pow (h : CCALC_Pt m ι x w) : w⁻¹ ^ (m + 2) = (3 - 4 * ι) / 5 := by
  rw [_root_.inv_pow, h.hwq]
  apply inv_eq_of_mul_eq_one_right
  linear_combination (-16 / 25 : K) * h.hι

omit [CharZero K] in
theorem CCALC_Pt.mul_inv (h : CCALC_Pt m ι x w) : w * w⁻¹ = 1 := mul_inv_cancel₀ h.hw

/-- `E_(q-1)(x, 25) · 5 (w - w⁻¹) = 8 ι 5^(q-1)`. -/
theorem CCALC_Pt.key (h : CCALC_Pt m ι x w) :
    eval (5 * w + 5 * w⁻¹) (dickson 2 (25 : K) (m + 1)) * (5 * (w - w⁻¹)) =
      8 * ι * 5 ^ (m + 1) := by
  have hww := h.mul_inv
  have h1 : eval (5 * w + 5 * w⁻¹) (dickson 2 (25 : K) (m + 1)) * (5 * w - 5 * w⁻¹) =
      (5 * w) ^ (m + 2) - (5 * w⁻¹) ^ (m + 2) :=
    CCALC_dickson_two_eval (25 : K) (5 * w) (5 * w⁻¹) (by linear_combination 25 * hww) (m + 1)
  rw [mul_pow, mul_pow, h.hwq, h.inv_pow] at h1
  linear_combination h1

theorem CCALC_Pt.beta_mul (h : CCALC_Pt m ι x w) : (2 - ι) * w * ((2 + ι) * w⁻¹) = 5 := by
  linear_combination (4 - ι ^ 2) * h.mul_inv - h.hι

theorem CCALC_Pt.beta_one_pow (h : CCALC_Pt m ι x w) :
    ((2 - ι) * w) ^ (m + 2) = 5 * (((gaussPow m).1 : K) - ((gaussPow m).2 : K) * ι) := by
  rw [mul_pow, h.hwq, pow_add, CCALC_gaussPow_sub ι h.hι m]
  linear_combination
    ((((gaussPow m).1 : K) - ((gaussPow m).2 : K) * ι) * (4 * ι - 13) / 5) * h.hι

theorem CCALC_Pt.beta_two_pow (h : CCALC_Pt m ι x w) :
    ((2 + ι) * w⁻¹) ^ (m + 2) = 5 * (((gaussPow m).1 : K) + ((gaussPow m).2 : K) * ι) := by
  rw [mul_pow, h.inv_pow, pow_add, CCALC_gaussPow_add ι h.hι m]
  linear_combination
    ((((gaussPow m).1 : K) + ((gaussPow m).2 : K) * ι) * (-4 * ι - 13) / 5) * h.hι

/-- `D_q(t, 5) = 10 A_(q-2)`. -/
theorem CCALC_Pt.aux (h : CCALC_Pt m ι x w) :
    eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 1 (5 : K) (m + 2)) =
      10 * ((gaussPow m).1 : K) := by
  rw [CCALC_dickson_one_eval (5 : K) _ _ h.beta_mul (m + 2), h.beta_one_pow, h.beta_two_pow]
  ring

/-- `E_(q-1)(t, 5) (β₁ - β₂) = -10 B_(q-2) ι`. -/
theorem CCALC_Pt.key' (h : CCALC_Pt m ι x w) :
    eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 2 (5 : K) (m + 1)) *
      ((2 - ι) * w - (2 + ι) * w⁻¹) = -(10 * ((gaussPow m).2 : K) * ι) := by
  have h1 : eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 2 (5 : K) (m + 1)) *
      ((2 - ι) * w - (2 + ι) * w⁻¹) = ((2 - ι) * w) ^ (m + 2) - ((2 + ι) * w⁻¹) ^ (m + 2) :=
    CCALC_dickson_two_eval (5 : K) _ _ h.beta_mul (m + 1)
  rw [h1, h.beta_one_pow, h.beta_two_pow]
  ring

theorem CCALC_Pt.iota_ne (h : CCALC_Pt m ι x w) : ι ≠ 0 := by
  intro h0
  have := h.hι
  rw [h0] at this
  norm_num at this

theorem CCALC_Pt.den_ne (h : CCALC_Pt m ι x w) :
    eval (5 * w + 5 * w⁻¹) (dickson 2 (25 : K) (m + 1)) ≠ 0 := by
  intro h0
  have h1 := h.key
  rw [h0, zero_mul] at h1
  have h5 : (5 : K) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h8 : (8 : K) * ι ≠ 0 := mul_ne_zero (by norm_num) h.iota_ne
  exact mul_ne_zero h8 h5 h1.symm

/-- `d = 5ι (w - w⁻¹)`. -/
theorem CCALC_Pt.d_eq (h : CCALC_Pt m ι x w) : CCALC_d m x = 5 * ι * (w - w⁻¹) := by
  have hx : x = 5 * w + 5 * w⁻¹ := by rw [h.hx]; ring
  subst hx
  rw [CCALC_d, div_eq_iff h.den_ne]
  linear_combination (-ι) * h.key - 8 * 5 ^ (m + 1) * h.hι

/-- `t = (2 - ι) w + (2 + ι) w⁻¹`. -/
theorem CCALC_Pt.t_eq (h : CCALC_Pt m ι x w) :
    CCALC_t m x = (2 - ι) * w + (2 + ι) * w⁻¹ := by
  rw [CCALC_t, h.d_eq, h.hx]
  ring

/-- The root calculus at a point `x = 5 (w + w⁻¹)`, `w^q = (3 + 4ι)/5`. -/
theorem CCALC_Pt.at (h : CCALC_Pt m ι x w) (hB : (gaussPow m).2 ≠ 0) : CCALC_At m x := by
  have ht := h.t_eq
  have hx : x = 5 * w + 5 * w⁻¹ := by rw [h.hx]; ring
  have hww := h.mul_inv
  have hι := h.hι
  have hk := h.key
  have hk' := h.key'
  have hBK : ((gaussPow m).2 : K) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hE' : eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 2 (5 : K) (m + 1)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk'
    have h10 : (10 : K) * ((gaussPow m).2 : K) * ι ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hBK) h.iota_ne
    exact h10 (neg_eq_zero.mp hk'.symm)
  refine ⟨hx ▸ h.den_ne, ht ▸ h.aux, ht ▸ hE', ?_, ?_, ?_⟩
  · rw [ht]
    have h1 : 10 * ((gaussPow m).2 : K) /
        eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 2 (5 : K) (m + 1)) =
        ι * ((2 - ι) * w - (2 + ι) * w⁻¹) := by
      rw [div_eq_iff hE']
      linear_combination (-ι) * hk' + 10 * ((gaussPow m).2 : K) * hι
    rw [h1, hx]
    linear_combination (w + w⁻¹) * hι
  · rw [hx]
    have hX : 100 - (5 * w + 5 * w⁻¹) ^ 2 = -(5 * (w - w⁻¹)) ^ 2 := by
      linear_combination (-100) * hww
    rw [hX]
    have h2 : eval (5 * w + 5 * w⁻¹) (dickson 2 (25 : K) (m + 1)) ^ 2 * -(5 * (w - w⁻¹)) ^ 2 =
        -(eval (5 * w + 5 * w⁻¹) (dickson 2 (25 : K) (m + 1)) * (5 * (w - w⁻¹))) ^ 2 := by
      ring
    rw [h2, hk]
    linear_combination (-64 * 5 ^ (2 * m + 2)) * hι
  · rw [ht]
    have hT : 20 - ((2 - ι) * w + (2 + ι) * w⁻¹) ^ 2 = -((2 - ι) * w - (2 + ι) * w⁻¹) ^ 2 := by
      linear_combination (-20) * hww + 4 * w * w⁻¹ * hι
    rw [hT]
    have h2 : eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 2 (5 : K) (m + 1)) ^ 2 *
        -((2 - ι) * w - (2 + ι) * w⁻¹) ^ 2 =
        -(eval ((2 - ι) * w + (2 + ι) * w⁻¹) (dickson 2 (5 : K) (m + 1)) *
          ((2 - ι) * w - (2 + ι) * w⁻¹)) ^ 2 := by
      ring
    rw [h2, hk']
    linear_combination (-100 * ((gaussPow m).2 : K) ^ 2) * hι

/-- Every root of `D_q(X, 25) - 6·5^(q-1)` in an algebraically closed field is `5 (w + w⁻¹)`
with `w^q = (3 + 4ι)/5`. -/
theorem CCALC_exists_pt [IsAlgClosed K] (ι : K) (hι : ι ^ 2 = -1) (m : ℕ) (x : K)
    (hx : eval x (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1)) : ∃ w, CCALC_Pt m ι x w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((x / 5) ^ 2 - 4) (n := 2) two_pos
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : K, w₀ = (x / 5 + s) / 2 := ⟨_, rfl⟩
  have h1 : w₀ * (x / 5 - w₀) = 1 := by
    rw [hw₀]
    linear_combination (-1 / 4 : K) * hs
  have hw0 : w₀ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hinv : w₀⁻¹ = x / 5 - w₀ := inv_eq_of_mul_eq_one_right h1
  have hx' : x = 5 * (w₀ + w₀⁻¹) := by rw [hinv]; ring
  have hww : w₀ * w₀⁻¹ = 1 := mul_inv_cancel₀ hw0
  have h2 := CCALC_dickson_one_eval (25 : K) (5 * w₀) (5 * w₀⁻¹)
    (by linear_combination 25 * hww) (m + 2)
  rw [← mul_add, ← hx', hx, mul_pow, mul_pow, _root_.inv_pow] at h2
  obtain ⟨z, hz⟩ : ∃ z : K, z = w₀ ^ (m + 2) := ⟨_, rfl⟩
  rw [← hz] at h2
  have hz0 : z ≠ 0 := hz ▸ pow_ne_zero _ hw0
  have h5 : (5 : K) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : 5 * (z + z⁻¹) = 6 := by
    apply mul_left_cancel₀ h5
    linear_combination -h2
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have h4 : (z - (3 + 4 * ι) / 5) * (z - (3 - 4 * ι) / 5) = 0 := by
    linear_combination (z / 5) * h3 - hzz - (16 / 25 : K) * hι
  rcases mul_eq_zero.mp h4 with h | h
  · exact ⟨w₀, hι, hw0, hx', by rw [← hz]; exact sub_eq_zero.mp h⟩
  · refine ⟨w₀⁻¹, hι, inv_ne_zero hw0, by rw [inv_inv, hx']; ring, ?_⟩
    rw [_root_.inv_pow, ← hz, sub_eq_zero.mp h]
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-16 / 25 : K) * hι

theorem CCALC_at_of_isAlgClosed [IsAlgClosed K] (m : ℕ) (hB : (gaussPow m).2 ≠ 0) (x : K)
    (hx : eval x (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1)) : CCALC_At m x := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) two_pos
  obtain ⟨w, hw⟩ := CCALC_exists_pt ι hι m x hx
  exact hw.at hB

/-- The root calculus at a root `x` of `D_q(X, 25) - 6·5^(q-1)` in any field of characteristic
zero (`q = m + 2`, `B_(q-2) ≠ 0`). -/
theorem CCALC_at (m : ℕ) (hB : (gaussPow m).2 ≠ 0) (x : K)
    (hx : eval x (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1)) : CCALC_At m x := by
  apply CCALC_At.of_map (algebraMap K (AlgebraicClosure K))
  apply CCALC_at_of_isAlgClosed m hB
  have := congrArg (algebraMap K (AlgebraicClosure K)) hx
  simpa only [CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow] using this

end field

end CircleArtin
