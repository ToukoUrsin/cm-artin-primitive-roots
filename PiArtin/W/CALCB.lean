/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
PCALC, part B (port of `CircleArtin/W/CCALCB.lean` to `π = m + n i`, 30 November 2026): the root
calculus over a field `K` of characteristic zero (`q = k + 2`).

Notation in the comments: `M, N` the images of `m, n` in `K`, `L = M² + N²`, `A = M² - N²`,
`B = 2MN`.  For `x = L (w + w⁻¹)`, `L w^q = A + B ι`, `ι² = -1` (`PCALC_Pt`): the six statements
`PCALC_At` about `d = -2 B L^(q-1)/E_(q-1)(x, L²)` and `t = (M x - N d)/L`.  Every root `x` of
`D_q(X, L²) - 2 A L^(q-1)` in an algebraically closed field has such a `w`; the statements descend
along any field embedding.
-/
import PiArtin.W.CALCA

set_option linter.unusedSimpArgs false

open Polynomial

namespace PiArtin

section field

variable {K : Type*} [Field K]

/-- `d = L ι (w - w⁻¹)` as a function of `x` (`q = k + 2`). -/
noncomputable def PCALC_d (m n : ℤ) (k : ℕ) (x : K) : K :=
  -(2 * (2 * (m : K) * (n : K)) * ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1)) /
    eval x (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1))

/-- `t = (M - N ι) w + (M + N ι) w⁻¹` as a function of `x`. -/
noncomputable def PCALC_t (m n : ℤ) (k : ℕ) (x : K) : K :=
  ((m : K) * x - (n : K) * PCALC_d m n k x) / ((m : K) ^ 2 + (n : K) ^ 2)

/-- The statements of `CircleCalcAt` (`q = k + 2`) with `eval` in an arbitrary field. -/
structure PCALC_At (m n : ℤ) (k : ℕ) (x : K) : Prop where
  den_ne : eval x (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1)) ≠ 0
  aux_root : eval (PCALC_t m n k x) (dickson 1 ((m : K) ^ 2 + (n : K) ^ 2) (k + 2)) =
    2 * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).1 : K)
  den_ne' : eval (PCALC_t m n k x) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) ≠ 0
  x_eq : x = (m : K) * PCALC_t m n k x +
    2 * (n : K) * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).2 : K) /
      eval (PCALC_t m n k x) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1))
  deriv_sq : eval x (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1)) ^ 2 *
      (4 * ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 - x ^ 2) =
    4 * (2 * (m : K) * (n : K)) ^ 2 * ((m : K) ^ 2 + (n : K) ^ 2) ^ (2 * k + 2)
  deriv_sq' : eval (PCALC_t m n k x) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) ^ 2 *
      (4 * ((m : K) ^ 2 + (n : K) ^ 2) - PCALC_t m n k x ^ 2) =
    4 * ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 * ((gaussPow m n k).2 : K) ^ 2

/-- `x = L (w + w⁻¹)` with `L w^(k+2) = A + B ι`. -/
structure PCALC_Pt (m n : ℤ) (k : ℕ) (ι x w : K) : Prop where
  hι : ι ^ 2 = -1
  hw : w ≠ 0
  hM : (m : K) ≠ 0
  hN : (n : K) ≠ 0
  hL : ((m : K) ^ 2 + (n : K) ^ 2) ≠ 0
  hx : x = ((m : K) ^ 2 + (n : K) ^ 2) * (w + w⁻¹)
  hwq : ((m : K) ^ 2 + (n : K) ^ 2) * w ^ (k + 2) = ((m : K) ^ 2 - (n : K) ^ 2) + (2 * (m : K) * (n : K)) * ι

theorem PCALC_d_map {K' : Type*} [Field K'] (φ : K →+* K') (m n : ℤ) (k : ℕ) (x : K) :
    φ (PCALC_d m n k x) = PCALC_d m n k (φ x) := by
  simp only [PCALC_d, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]

theorem PCALC_t_map {K' : Type*} [Field K'] (φ : K →+* K') (m n : ℤ) (k : ℕ) (x : K) :
    φ (PCALC_t m n k x) = PCALC_t m n k (φ x) := by
  simp only [PCALC_t, PCALC_d_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]

/-- The statements descend along a field embedding. -/
theorem PCALC_At.of_map {K' : Type*} [Field K'] (φ : K →+* K') (m n : ℤ) (k : ℕ) (x : K)
    (h : PCALC_At m n k (φ x)) : PCALC_At m n k x where
  den_ne := fun h0 => h.den_ne (by
    have := congrArg φ h0
    simpa only [CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero] using this)
  aux_root := by
    apply φ.injective
    simp only [PCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.aux_root
  den_ne' := fun h0 => h.den_ne' (by
    have := congrArg φ h0
    simpa only [PCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero] using this)
  x_eq := by
    apply φ.injective
    simp only [PCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.x_eq
  deriv_sq := by
    apply φ.injective
    simp only [CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.deriv_sq
  deriv_sq' := by
    apply φ.injective
    simp only [PCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.deriv_sq'

variable [CharZero K] {m n : ℤ} {k : ℕ} {ι x w : K}

omit [CharZero K] in
theorem PCALC_Pt.mul_inv (h : PCALC_Pt m n k ι x w) : w * w⁻¹ = 1 := mul_inv_cancel₀ h.hw

omit [CharZero K] in
/-- `L w⁻¹^q = A - B ι`. -/
theorem PCALC_Pt.inv_pow (h : PCALC_Pt m n k ι x w) :
    ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹ ^ (k + 2) = ((m : K) ^ 2 - (n : K) ^ 2) - (2 * (m : K) * (n : K)) * ι := by
  have hne : ((m : K) ^ 2 + (n : K) ^ 2) * w ^ (k + 2) ≠ 0 := mul_ne_zero h.hL (pow_ne_zero _ h.hw)
  have h1 : w ^ (k + 2) * w⁻¹ ^ (k + 2) = 1 := by rw [← mul_pow, h.mul_inv, one_pow]
  apply mul_left_cancel₀ hne
  linear_combination ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 * h1 -
    (((m : K) ^ 2 - (n : K) ^ 2) - (2 * (m : K) * (n : K)) * ι) * h.hwq + (2 * (m : K) * (n : K)) ^ 2 * h.hι

omit [CharZero K] in
/-- `E_(q-1)(x, L²) · L (w - w⁻¹) = 2 B ι L^(q-1)`. -/
theorem PCALC_Pt.key (h : PCALC_Pt m n k ι x w) :
    eval (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1)) *
      (((m : K) ^ 2 + (n : K) ^ 2) * (w - w⁻¹)) = 2 * (2 * (m : K) * (n : K)) * ι * ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1) := by
  have hww := h.mul_inv
  have h1 := CircleArtin.CCALC_dickson_two_eval (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (((m : K) ^ 2 + (n : K) ^ 2) * w)
    (((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) (by linear_combination ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 * hww) (k + 1)
  rw [mul_pow ((m : K) ^ 2 + (n : K) ^ 2) w, mul_pow ((m : K) ^ 2 + (n : K) ^ 2) w⁻¹] at h1
  linear_combination h1 + ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1) * h.hwq - ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1) * h.inv_pow

omit [CharZero K] in
theorem PCALC_Pt.beta_mul (h : PCALC_Pt m n k ι x w) :
    ((m : K) - (n : K) * ι) * w * (((m : K) + (n : K) * ι) * w⁻¹) = ((m : K) ^ 2 + (n : K) ^ 2) := by
  linear_combination ((m : K) ^ 2 - (n : K) ^ 2 * ι ^ 2) * h.mul_inv - (n : K) ^ 2 * h.hι

omit [CharZero K] in
theorem PCALC_Pt.beta_one_pow (h : PCALC_Pt m n k ι x w) :
    (((m : K) - (n : K) * ι) * w) ^ (k + 2) = ((m : K) ^ 2 + (n : K) ^ 2) * (((gaussPow m n k).1 : K) - ((gaussPow m n k).2 : K) * ι) := by
  have h0 : ((m : K) - (n : K) * ι) ^ 2 * w ^ (k + 2) = ((m : K) ^ 2 + (n : K) ^ 2) := by
    apply mul_left_cancel₀ h.hL
    linear_combination ((m : K) - (n : K) * ι) ^ 2 * h.hwq +
      ((n : K) ^ 2 * (((m : K) ^ 2 - (n : K) ^ 2) + (2 * (m : K) * (n : K)) * ι) - (2 * (m : K) * (n : K)) ^ 2) * h.hι
  have e : (((m : K) - (n : K) * ι) * w) ^ (k + 2) =
      ((m : K) - (n : K) * ι) ^ k * (((m : K) - (n : K) * ι) ^ 2 * w ^ (k + 2)) := by
    rw [mul_pow, pow_add ((m : K) - (n : K) * ι) k 2, mul_assoc]
  rw [e, h0, PCALC_gaussPow_sub m n ι h.hι k]
  ring

omit [CharZero K] in
theorem PCALC_Pt.beta_two_pow (h : PCALC_Pt m n k ι x w) :
    (((m : K) + (n : K) * ι) * w⁻¹) ^ (k + 2) = ((m : K) ^ 2 + (n : K) ^ 2) * (((gaussPow m n k).1 : K) + ((gaussPow m n k).2 : K) * ι) := by
  have h0 : ((m : K) + (n : K) * ι) ^ 2 * w⁻¹ ^ (k + 2) = ((m : K) ^ 2 + (n : K) ^ 2) := by
    apply mul_left_cancel₀ h.hL
    linear_combination ((m : K) + (n : K) * ι) ^ 2 * h.inv_pow +
      ((n : K) ^ 2 * (((m : K) ^ 2 - (n : K) ^ 2) - (2 * (m : K) * (n : K)) * ι) - (2 * (m : K) * (n : K)) ^ 2) * h.hι
  have e : (((m : K) + (n : K) * ι) * w⁻¹) ^ (k + 2) =
      ((m : K) + (n : K) * ι) ^ k * (((m : K) + (n : K) * ι) ^ 2 * w⁻¹ ^ (k + 2)) := by
    rw [mul_pow, pow_add ((m : K) + (n : K) * ι) k 2, mul_assoc]
  rw [e, h0, PCALC_gaussPow_add m n ι h.hι k]
  ring

omit [CharZero K] in
/-- `D_q(t, L) = 2 L A_(q-2)`. -/
theorem PCALC_Pt.aux (h : PCALC_Pt m n k ι x w) :
    eval (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) (dickson 1 ((m : K) ^ 2 + (n : K) ^ 2) (k + 2)) =
      2 * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).1 : K) := by
  rw [CircleArtin.CCALC_dickson_one_eval ((m : K) ^ 2 + (n : K) ^ 2) _ _ h.beta_mul (k + 2), h.beta_one_pow,
    h.beta_two_pow]
  ring

omit [CharZero K] in
/-- `E_(q-1)(t, L) (β₁ - β₂) = -2 L B_(q-2) ι`. -/
theorem PCALC_Pt.key' (h : PCALC_Pt m n k ι x w) :
    eval (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) *
      (((m : K) - (n : K) * ι) * w - ((m : K) + (n : K) * ι) * w⁻¹) = -(2 * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).2 : K) * ι) := by
  have h1 := CircleArtin.CCALC_dickson_two_eval ((m : K) ^ 2 + (n : K) ^ 2) _ _ h.beta_mul (k + 1)
  rw [h1, h.beta_one_pow, h.beta_two_pow]
  ring

omit [CharZero K] in
theorem PCALC_Pt.iota_ne (h : PCALC_Pt m n k ι x w) : ι ≠ 0 := by
  intro h0
  have := h.hι
  rw [h0] at this
  norm_num at this

theorem PCALC_Pt.den_ne (h : PCALC_Pt m n k ι x w) :
    eval (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1)) ≠ 0 := by
  intro h0
  have h1 := h.key
  rw [h0, zero_mul] at h1
  have h5 : ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ h.hL
  have h8 : 2 * (2 * (m : K) * (n : K)) * ι ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.hM) h.hN))
      h.iota_ne
  exact mul_ne_zero h8 h5 h1.symm

/-- `d = L ι (w - w⁻¹)`. -/
theorem PCALC_Pt.d_eq (h : PCALC_Pt m n k ι x w) :
    PCALC_d m n k x = ((m : K) ^ 2 + (n : K) ^ 2) * ι * (w - w⁻¹) := by
  have hx : x = (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) := by rw [h.hx]; ring
  subst hx
  rw [PCALC_d, div_eq_iff h.den_ne]
  linear_combination (-ι) * h.key - 2 * (2 * (m : K) * (n : K)) * ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1) * h.hι

/-- `t = (M - N ι) w + (M + N ι) w⁻¹`. -/
theorem PCALC_Pt.t_eq (h : PCALC_Pt m n k ι x w) :
    PCALC_t m n k x = ((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹ := by
  rw [PCALC_t, h.d_eq, h.hx, div_eq_iff h.hL]
  ring

/-- The root calculus at a point `x = L (w + w⁻¹)`, `L w^q = A + B ι`. -/
theorem PCALC_Pt.at (h : PCALC_Pt m n k ι x w) (hB : (gaussPow m n k).2 ≠ 0) :
    PCALC_At m n k x := by
  have ht := h.t_eq
  have hx : x = (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) := by rw [h.hx]; ring
  have hww := h.mul_inv
  have hι := h.hι
  have hk := h.key
  have hk' := h.key'
  have hBK : ((gaussPow m n k).2 : K) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hE' : eval (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk'
    have h10 : 2 * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).2 : K) * ι ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.hL) hBK) h.iota_ne
    exact h10 (neg_eq_zero.mp hk'.symm)
  refine ⟨hx ▸ h.den_ne, ht ▸ h.aux, ht ▸ hE', ?_, ?_, ?_⟩
  · rw [ht]
    have h1 : 2 * (n : K) * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).2 : K) /
        eval (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) =
        (n : K) * ι * (((m : K) - (n : K) * ι) * w - ((m : K) + (n : K) * ι) * w⁻¹) := by
      rw [div_eq_iff hE']
      linear_combination (-(n : K) * ι) * hk' + 2 * (n : K) * ((m : K) ^ 2 + (n : K) ^ 2) * ((gaussPow m n k).2 : K) * hι
    rw [h1, hx]
    linear_combination (n : K) ^ 2 * (w + w⁻¹) * hι
  · rw [hx]
    have hX : 4 * ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 - (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) ^ 2 = -(((m : K) ^ 2 + (n : K) ^ 2) * (w - w⁻¹)) ^ 2 := by
      linear_combination (-4 * ((m : K) ^ 2 + (n : K) ^ 2) ^ 2) * hww
    rw [hX]
    have h2 : eval (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1)) ^ 2 *
        -(((m : K) ^ 2 + (n : K) ^ 2) * (w - w⁻¹)) ^ 2 =
        -(eval (((m : K) ^ 2 + (n : K) ^ 2) * w + ((m : K) ^ 2 + (n : K) ^ 2) * w⁻¹) (dickson 2 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 1)) *
          (((m : K) ^ 2 + (n : K) ^ 2) * (w - w⁻¹))) ^ 2 := by
      ring
    rw [h2, hk]
    linear_combination (-4 * (2 * (m : K) * (n : K)) ^ 2 * ((m : K) ^ 2 + (n : K) ^ 2) ^ (2 * k + 2)) * hι
  · rw [ht]
    have hT : 4 * ((m : K) ^ 2 + (n : K) ^ 2) - (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) ^ 2 =
        -(((m : K) - (n : K) * ι) * w - ((m : K) + (n : K) * ι) * w⁻¹) ^ 2 := by
      linear_combination (-4 * ((m : K) ^ 2 - (n : K) ^ 2 * ι ^ 2)) * hww + 4 * (n : K) ^ 2 * hι
    rw [hT]
    have h2 : eval (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) ^ 2 *
        -(((m : K) - (n : K) * ι) * w - ((m : K) + (n : K) * ι) * w⁻¹) ^ 2 =
        -(eval (((m : K) - (n : K) * ι) * w + ((m : K) + (n : K) * ι) * w⁻¹) (dickson 2 ((m : K) ^ 2 + (n : K) ^ 2) (k + 1)) *
          (((m : K) - (n : K) * ι) * w - ((m : K) + (n : K) * ι) * w⁻¹)) ^ 2 := by
      ring
    rw [h2, hk']
    linear_combination (-4 * ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 * ((gaussPow m n k).2 : K) ^ 2) * hι

/-- Every root of `D_q(X, L²) - 2 A L^(q-1)` in an algebraically closed field is `L (w + w⁻¹)`
with `L w^q = A + B ι`. -/
theorem PCALC_exists_pt [IsAlgClosed K] (m n : ℤ) (hM : (m : K) ≠ 0) (hN : (n : K) ≠ 0)
    (hL : ((m : K) ^ 2 + (n : K) ^ 2) ≠ 0) (ι : K) (hι : ι ^ 2 = -1) (k : ℕ) (x : K)
    (hx : eval x (dickson 1 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 2)) = 2 * ((m : K) ^ 2 - (n : K) ^ 2) * ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1)) :
    ∃ w, PCALC_Pt m n k ι x w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((x / ((m : K) ^ 2 + (n : K) ^ 2)) ^ 2 - 4) (n := 2) two_pos
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : K, w₀ = (x / ((m : K) ^ 2 + (n : K) ^ 2) + s) / 2 := ⟨_, rfl⟩
  have h1 : w₀ * (x / ((m : K) ^ 2 + (n : K) ^ 2) - w₀) = 1 := by
    rw [hw₀]
    linear_combination (-1 / 4 : K) * hs
  have hw0 : w₀ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hinv : w₀⁻¹ = x / ((m : K) ^ 2 + (n : K) ^ 2) - w₀ := inv_eq_of_mul_eq_one_right h1
  have hxL : ((m : K) ^ 2 + (n : K) ^ 2) * (x / ((m : K) ^ 2 + (n : K) ^ 2)) = x := by field_simp
  have hx' : x = ((m : K) ^ 2 + (n : K) ^ 2) * (w₀ + w₀⁻¹) := by
    rw [hinv]
    linear_combination -hxL
  have hww : w₀ * w₀⁻¹ = 1 := mul_inv_cancel₀ hw0
  have h2 := CircleArtin.CCALC_dickson_one_eval (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (((m : K) ^ 2 + (n : K) ^ 2) * w₀) (((m : K) ^ 2 + (n : K) ^ 2) * w₀⁻¹)
    (by linear_combination ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 * hww) (k + 2)
  rw [← mul_add, ← hx', hx, mul_pow, mul_pow, _root_.inv_pow] at h2
  obtain ⟨z, hz⟩ : ∃ z : K, z = w₀ ^ (k + 2) := ⟨_, rfl⟩
  rw [← hz] at h2
  have hz0 : z ≠ 0 := hz ▸ pow_ne_zero _ hw0
  have h5 : ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ hL
  have h3 : ((m : K) ^ 2 + (n : K) ^ 2) * (z + z⁻¹) = 2 * ((m : K) ^ 2 - (n : K) ^ 2) := by
    apply mul_left_cancel₀ h5
    linear_combination -h2
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have h4 : (((m : K) ^ 2 + (n : K) ^ 2) * z - (((m : K) ^ 2 - (n : K) ^ 2) + (2 * (m : K) * (n : K)) * ι)) * (((m : K) ^ 2 + (n : K) ^ 2) * z - (((m : K) ^ 2 - (n : K) ^ 2) - (2 * (m : K) * (n : K)) * ι)) = 0 := by
    linear_combination (((m : K) ^ 2 + (n : K) ^ 2) * z) * h3 - ((m : K) ^ 2 + (n : K) ^ 2) ^ 2 * hzz - (2 * (m : K) * (n : K)) ^ 2 * hι
  rcases mul_eq_zero.mp h4 with h | h
  · exact ⟨w₀, hι, hw0, hM, hN, hL, hx', by rw [← hz]; exact sub_eq_zero.mp h⟩
  · refine ⟨w₀⁻¹, hι, inv_ne_zero hw0, hM, hN, hL, by rw [inv_inv, hx']; ring, ?_⟩
    rw [_root_.inv_pow, ← hz]
    linear_combination h3 - sub_eq_zero.mp h

theorem PCALC_at_of_isAlgClosed [IsAlgClosed K] (m n : ℤ) (hM : (m : K) ≠ 0) (hN : (n : K) ≠ 0)
    (hL : ((m : K) ^ 2 + (n : K) ^ 2) ≠ 0) (k : ℕ) (hB : (gaussPow m n k).2 ≠ 0) (x : K)
    (hx : eval x (dickson 1 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 2)) = 2 * ((m : K) ^ 2 - (n : K) ^ 2) * ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1)) :
    PCALC_At m n k x := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) two_pos
  obtain ⟨w, hw⟩ := PCALC_exists_pt m n hM hN hL ι hι k x hx
  exact hw.at hB

/-- The root calculus at a root `x` of `D_q(X, L²) - 2 A L^(q-1)` in any field of characteristic
zero (`q = k + 2`, `B_(q-2) ≠ 0`). -/
theorem PCALC_at (h : Good m n) (k : ℕ) (hB : (gaussPow m n k).2 ≠ 0) (x : K)
    (hx : eval x (dickson 1 (((m : K) ^ 2 + (n : K) ^ 2) ^ 2) (k + 2)) = 2 * ((m : K) ^ 2 - (n : K) ^ 2) * ((m : K) ^ 2 + (n : K) ^ 2) ^ (k + 1)) :
    PCALC_At m n k x := by
  apply PCALC_At.of_map (algebraMap K (AlgebraicClosure K))
  apply PCALC_at_of_isAlgClosed m n (h.m_cast_ne_zero _) (h.n_cast_ne_zero _)
    (PCALC_L_ne h _) k hB
  have := congrArg (algebraMap K (AlgebraicClosure K)) hx
  simpa only [CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero] using this

end field

end PiArtin

#print axioms PiArtin.PCALC_at
