/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LCALC, part B (port of `PiArtin/W/CALCB.lean` to the parameters `(P, Q)`, 1 December 2026): the root
calculus over a field `K` of characteristic zero (`q = k + 2`).

Notation in the comments: `P, Q` also for their images in `K`, `D = P² - 4Q`, `V = P² - 2Q`,
`s² = D`, `α = (P + s)/2`, `β = (P - s)/2`.  For `x = Q (w + w⁻¹)`, `2 Q w^q = V + P s`
(`LCALC_Pt`): the six statements `LCALC_At` about `d = P D Q^(q-1)/E_(q-1)(x, Q²)` and
`t = (P x - d)/(2Q)`.  Every root `x` of `D_q(X, Q²) - V Q^(q-1)` in an algebraically closed field
has such a `w`; the statements descend along any field embedding.

Differences from the special case `P = 2m`, `Q = ℓ`, `s = 2nι`: `ι² = -1` becomes `s² = D`;
`(m ± nι)^j = A_j ± B_j ι` becomes `α^j + β^j = V_j`, `α^j - β^j = s U_j`; the hypothesis
`B_(q-2) ≠ 0` becomes `U_(q-2) ≠ 0`.
-/
import LucasArtin.W.CALCA

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial

namespace LucasArtin

section field

variable {K : Type*} [Field K]

/-- `d = Q s (w - w⁻¹)` as a function of `x` (`q = k + 2`). -/
noncomputable def LCALC_d (P Q : ℤ) (k : ℕ) (x : K) : K :=
  ((P : K) * ((P : K) ^ 2 - 4 * (Q : K)) * (Q : K) ^ (k + 1)) / eval x (dickson 2 ((Q : K) ^ 2) (k + 1))

/-- `t = β w + α w⁻¹` as a function of `x`. -/
noncomputable def LCALC_t (P Q : ℤ) (k : ℕ) (x : K) : K :=
  ((P : K) * x - LCALC_d P Q k x) / (2 * (Q : K))

/-- The statements of `TorusCalcAt` (`q = k + 2`) with `eval` in an arbitrary field. -/
structure LCALC_At (P Q : ℤ) (k : ℕ) (x : K) : Prop where
  den_ne : eval x (dickson 2 ((Q : K) ^ 2) (k + 1)) ≠ 0
  aux_root : eval (LCALC_t P Q k x) (dickson 1 (Q : K) (k + 2)) = (Q : K) * ((lucasV P Q k : ℤ) : K)
  den_ne' : eval (LCALC_t P Q k x) (dickson 2 (Q : K) (k + 1)) ≠ 0
  x_eq : x = ((P : K) * LCALC_t P Q k x -
    (Q : K) * ((P : K) ^ 2 - 4 * (Q : K)) * ((lucasU P Q k : ℤ) : K) / eval (LCALC_t P Q k x) (dickson 2 (Q : K) (k + 1))) / 2
  deriv_sq : eval x (dickson 2 ((Q : K) ^ 2) (k + 1)) ^ 2 * (4 * (Q : K) ^ 2 - x ^ 2) =
    -((Q : K) ^ (2 * k + 2) * (P : K) ^ 2 * ((P : K) ^ 2 - 4 * (Q : K)))
  deriv_sq' : eval (LCALC_t P Q k x) (dickson 2 (Q : K) (k + 1)) ^ 2 * (4 * (Q : K) - LCALC_t P Q k x ^ 2) =
    -((Q : K) ^ 2 * ((P : K) ^ 2 - 4 * (Q : K)) * ((lucasU P Q k : ℤ) : K) ^ 2)

/-- `x = Q (w + w⁻¹)` with `2 Q w^(k+2) = V + P s`, `s² = D`. -/
structure LCALC_Pt (P Q : ℤ) (k : ℕ) (s x w : K) : Prop where
  hs : s ^ 2 = ((P : K) ^ 2 - 4 * (Q : K))
  hw : w ≠ 0
  hP : (P : K) ≠ 0
  hQ : (Q : K) ≠ 0
  hD : ((P : K) ^ 2 - 4 * (Q : K)) ≠ 0
  hx : x = (Q : K) * (w + w⁻¹)
  hwq : 2 * (Q : K) * w ^ (k + 2) = ((P : K) ^ 2 - 2 * (Q : K)) + (P : K) * s

theorem LCALC_d_map {K' : Type*} [Field K'] (φ : K →+* K') (P Q : ℤ) (k : ℕ) (x : K) :
    φ (LCALC_d P Q k x) = LCALC_d P Q k (φ x) := by
  simp only [LCALC_d, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]

theorem LCALC_t_map {K' : Type*} [Field K'] (φ : K →+* K') (P Q : ℤ) (k : ℕ) (x : K) :
    φ (LCALC_t P Q k x) = LCALC_t P Q k (φ x) := by
  simp only [LCALC_t, LCALC_d_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]

/-- The statements descend along a field embedding. -/
theorem LCALC_At.of_map {K' : Type*} [Field K'] (φ : K →+* K') (P Q : ℤ) (k : ℕ) (x : K)
    (h : LCALC_At P Q k (φ x)) : LCALC_At P Q k x where
  den_ne := fun h0 => h.den_ne (by
    have := congrArg φ h0
    simpa only [CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero] using this)
  aux_root := by
    apply φ.injective
    simp only [LCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.aux_root
  den_ne' := fun h0 => h.den_ne' (by
    have := congrArg φ h0
    simpa only [LCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero] using this)
  x_eq := by
    apply φ.injective
    simp only [LCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.x_eq
  deriv_sq := by
    apply φ.injective
    simp only [CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.deriv_sq
  deriv_sq' := by
    apply φ.injective
    simp only [LCALC_t_map, CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero]
    exact h.deriv_sq'

variable [CharZero K] {P Q : ℤ} {k : ℕ} {s x w : K}

theorem LCALC_Pt.mul_inv (h : LCALC_Pt P Q k s x w) : w * w⁻¹ = 1 := mul_inv_cancel₀ h.hw

theorem LCALC_Pt.two_Q_ne (h : LCALC_Pt P Q k s x w) : 2 * (Q : K) ≠ 0 :=
  mul_ne_zero two_ne_zero h.hQ

/-- `α + β = P`. -/
theorem LCALC_Pt.alpha_add (_h : LCALC_Pt P Q k s x w) : (((P : K) + s) / 2) + (((P : K) - s) / 2) = (P : K) := by
  ring

/-- `α β = Q`. -/
theorem LCALC_Pt.alpha_mul (h : LCALC_Pt P Q k s x w) : (((P : K) + s) / 2) * (((P : K) - s) / 2) = (Q : K) := by
  linear_combination (-1 / 4 : K) * h.hs

/-- `2 Q w⁻¹^q = V - P s`. -/
theorem LCALC_Pt.inv_pow (h : LCALC_Pt P Q k s x w) :
    2 * (Q : K) * w⁻¹ ^ (k + 2) = ((P : K) ^ 2 - 2 * (Q : K)) - (P : K) * s := by
  have hne : 2 * (Q : K) * w ^ (k + 2) ≠ 0 := mul_ne_zero h.two_Q_ne (pow_ne_zero _ h.hw)
  have h1 : w ^ (k + 2) * w⁻¹ ^ (k + 2) = 1 := by rw [← mul_pow, h.mul_inv, one_pow]
  apply mul_left_cancel₀ hne
  linear_combination (4 * (Q : K) ^ 2) * h1 -
    (((P : K) ^ 2 - 2 * (Q : K)) - (P : K) * s) * h.hwq + (P : K) ^ 2 * h.hs

/-- `E_(q-1)(x, Q²) · Q (w - w⁻¹) = P s Q^(q-1)`. -/
theorem LCALC_Pt.key (h : LCALC_Pt P Q k s x w) :
    eval ((Q : K) * w + (Q : K) * w⁻¹) (dickson 2 ((Q : K) ^ 2) (k + 1)) *
      ((Q : K) * (w - w⁻¹)) = (P : K) * s * (Q : K) ^ (k + 1) := by
  have hww := h.mul_inv
  have h1 := CircleArtin.CCALC_dickson_two_eval ((Q : K) ^ 2) ((Q : K) * w)
    ((Q : K) * w⁻¹) (by linear_combination (Q : K) ^ 2 * hww) (k + 1)
  rw [mul_pow (Q : K) w, mul_pow (Q : K) w⁻¹] at h1
  linear_combination h1 + ((Q : K) ^ (k + 1) / 2) * h.hwq - ((Q : K) ^ (k + 1) / 2) * h.inv_pow

theorem LCALC_Pt.beta_mul (h : LCALC_Pt P Q k s x w) :
    (((P : K) - s) / 2) * w * ((((P : K) + s) / 2) * w⁻¹) = (Q : K) := by
  linear_combination (((P : K) ^ 2 - s ^ 2) / 4) * h.mul_inv - (1 / 4 : K) * h.hs

/-- `(β w)^q = Q β^(q-2)`. -/
theorem LCALC_Pt.beta_one_pow (h : LCALC_Pt P Q k s x w) :
    ((((P : K) - s) / 2) * w) ^ (k + 2) = (Q : K) * (((P : K) - s) / 2) ^ k := by
  have h0 : (((P : K) - s) / 2) ^ 2 * w ^ (k + 2) = (Q : K) := by
    apply mul_left_cancel₀ h.two_Q_ne
    linear_combination (((P : K) - s) / 2) ^ 2 * h.hwq +
      ((((P : K) ^ 2 - 2 * (Q : K)) + (P : K) * s) / 4 - (P : K) ^ 2 / 2) * h.hs
  have e : ((((P : K) - s) / 2) * w) ^ (k + 2) = (((P : K) - s) / 2) ^ k * ((((P : K) - s) / 2) ^ 2 * w ^ (k + 2)) := by
    rw [mul_pow, pow_add (((P : K) - s) / 2) k 2, mul_assoc]
  rw [e, h0]
  ring

/-- `(α w⁻¹)^q = Q α^(q-2)`. -/
theorem LCALC_Pt.beta_two_pow (h : LCALC_Pt P Q k s x w) :
    ((((P : K) + s) / 2) * w⁻¹) ^ (k + 2) = (Q : K) * (((P : K) + s) / 2) ^ k := by
  have h0 : (((P : K) + s) / 2) ^ 2 * w⁻¹ ^ (k + 2) = (Q : K) := by
    apply mul_left_cancel₀ h.two_Q_ne
    linear_combination (((P : K) + s) / 2) ^ 2 * h.inv_pow +
      ((((P : K) ^ 2 - 2 * (Q : K)) - (P : K) * s) / 4 - (P : K) ^ 2 / 2) * h.hs
  have e : ((((P : K) + s) / 2) * w⁻¹) ^ (k + 2) = (((P : K) + s) / 2) ^ k * ((((P : K) + s) / 2) ^ 2 * w⁻¹ ^ (k + 2)) := by
    rw [mul_pow, pow_add (((P : K) + s) / 2) k 2, mul_assoc]
  rw [e, h0]
  ring

/-- `D_q(t, Q) = Q V_(q-2)`. -/
theorem LCALC_Pt.aux (h : LCALC_Pt P Q k s x w) :
    eval ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) (dickson 1 (Q : K) (k + 2)) = (Q : K) * ((lucasV P Q k : ℤ) : K) := by
  rw [CircleArtin.CCALC_dickson_one_eval (Q : K) _ _ h.beta_mul (k + 2), h.beta_one_pow,
    h.beta_two_pow]
  have hV := LCALC_lucasV_eq P Q (((P : K) + s) / 2) (((P : K) - s) / 2) h.alpha_add h.alpha_mul k
  linear_combination (Q : K) * hV

/-- `E_(q-1)(t, Q) (β w - α w⁻¹) = -Q U_(q-2) s`. -/
theorem LCALC_Pt.key' (h : LCALC_Pt P Q k s x w) :
    eval ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) (dickson 2 (Q : K) (k + 1)) * ((((P : K) - s) / 2) * w - (((P : K) + s) / 2) * w⁻¹) = -((Q : K) * ((lucasU P Q k : ℤ) : K) * s) := by
  have h1 := CircleArtin.CCALC_dickson_two_eval (Q : K) _ _ h.beta_mul (k + 1)
  rw [h1, h.beta_one_pow, h.beta_two_pow]
  have hU := LCALC_lucasU_eq P Q (((P : K) + s) / 2) (((P : K) - s) / 2) h.alpha_add h.alpha_mul k
  linear_combination (-(Q : K)) * hU

theorem LCALC_Pt.s_ne (h : LCALC_Pt P Q k s x w) : s ≠ 0 := by
  intro h0
  have := h.hs
  rw [h0] at this
  exact h.hD (by rw [← this]; ring)

theorem LCALC_Pt.den_ne (h : LCALC_Pt P Q k s x w) :
    eval ((Q : K) * w + (Q : K) * w⁻¹) (dickson 2 ((Q : K) ^ 2) (k + 1)) ≠ 0 := by
  intro h0
  have h1 := h.key
  rw [h0, zero_mul] at h1
  exact mul_ne_zero (mul_ne_zero h.hP h.s_ne) (pow_ne_zero _ h.hQ) h1.symm

/-- `d = Q s (w - w⁻¹)`. -/
theorem LCALC_Pt.d_eq (h : LCALC_Pt P Q k s x w) :
    LCALC_d P Q k x = (Q : K) * s * (w - w⁻¹) := by
  have hx : x = ((Q : K) * w + (Q : K) * w⁻¹) := by rw [h.hx]; ring
  subst hx
  rw [LCALC_d, div_eq_iff h.den_ne]
  linear_combination (-s) * h.key - ((P : K) * (Q : K) ^ (k + 1)) * h.hs

/-- `t = β w + α w⁻¹`. -/
theorem LCALC_Pt.t_eq (h : LCALC_Pt P Q k s x w) :
    LCALC_t P Q k x = ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) := by
  rw [LCALC_t, h.d_eq, h.hx, div_eq_iff h.two_Q_ne]
  ring

/-- The root calculus at a point `x = Q (w + w⁻¹)`, `2 Q w^q = V + P s`. -/
theorem LCALC_Pt.at (h : LCALC_Pt P Q k s x w) (hU : lucasU P Q k ≠ 0) :
    LCALC_At P Q k x := by
  have ht := h.t_eq
  have hx : x = ((Q : K) * w + (Q : K) * w⁻¹) := by rw [h.hx]; ring
  have hww := h.mul_inv
  have hs := h.hs
  have hk := h.key
  have hk' := h.key'
  have hUK : ((lucasU P Q k : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hU
  have hE' : eval ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) (dickson 2 (Q : K) (k + 1)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk'
    exact mul_ne_zero (mul_ne_zero h.hQ hUK) h.s_ne (neg_eq_zero.mp hk'.symm)
  refine ⟨hx ▸ h.den_ne, ht ▸ h.aux, ht ▸ hE', ?_, ?_, ?_⟩
  · rw [ht]
    have h1 : (Q : K) * ((P : K) ^ 2 - 4 * (Q : K)) * ((lucasU P Q k : ℤ) : K) /
        eval ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) (dickson 2 (Q : K) (k + 1)) =
        -(s * ((((P : K) - s) / 2) * w - (((P : K) + s) / 2) * w⁻¹)) := by
      rw [div_eq_iff hE']
      linear_combination s * hk' - ((Q : K) * ((lucasU P Q k : ℤ) : K)) * hs
    rw [h1, hx]
    linear_combination ((w + w⁻¹) / 4) * hs
  · rw [hx]
    have hX : 4 * (Q : K) ^ 2 - ((Q : K) * w + (Q : K) * w⁻¹) ^ 2 = -((Q : K) * (w - w⁻¹)) ^ 2 := by
      linear_combination (-4 * (Q : K) ^ 2) * hww
    rw [hX]
    have h2 : eval ((Q : K) * w + (Q : K) * w⁻¹) (dickson 2 ((Q : K) ^ 2) (k + 1)) ^ 2 *
        -((Q : K) * (w - w⁻¹)) ^ 2 =
        -(eval ((Q : K) * w + (Q : K) * w⁻¹) (dickson 2 ((Q : K) ^ 2) (k + 1)) *
          ((Q : K) * (w - w⁻¹))) ^ 2 := by
      ring
    rw [h2, hk]
    linear_combination (-((P : K) ^ 2 * (Q : K) ^ (2 * k + 2))) * hs
  · rw [ht]
    have hT : 4 * (Q : K) - ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) ^ 2 = -((((P : K) - s) / 2) * w - (((P : K) + s) / 2) * w⁻¹) ^ 2 := by
      linear_combination (-((P : K) ^ 2 - s ^ 2)) * hww + hs
    rw [hT]
    have h2 : eval ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) (dickson 2 (Q : K) (k + 1)) ^ 2 * -((((P : K) - s) / 2) * w - (((P : K) + s) / 2) * w⁻¹) ^ 2 =
        -(eval ((((P : K) - s) / 2) * w + (((P : K) + s) / 2) * w⁻¹) (dickson 2 (Q : K) (k + 1)) * ((((P : K) - s) / 2) * w - (((P : K) + s) / 2) * w⁻¹)) ^ 2 := by
      ring
    rw [h2, hk']
    linear_combination (-((Q : K) ^ 2 * ((lucasU P Q k : ℤ) : K) ^ 2)) * hs

/-- Every root of `D_q(X, Q²) - V Q^(q-1)` in an algebraically closed field is `Q (w + w⁻¹)`
with `2 Q w^q = V + P s`. -/
theorem LCALC_exists_pt [IsAlgClosed K] (P Q : ℤ) (hP : (P : K) ≠ 0) (hQ : (Q : K) ≠ 0)
    (hD : ((P : K) ^ 2 - 4 * (Q : K)) ≠ 0) (s : K) (hs : s ^ 2 = ((P : K) ^ 2 - 4 * (Q : K))) (k : ℕ) (x : K)
    (hx : eval x (dickson 1 ((Q : K) ^ 2) (k + 2)) = ((P : K) ^ 2 - 2 * (Q : K)) * (Q : K) ^ (k + 1)) :
    ∃ w, LCALC_Pt P Q k s x w := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ((x / (Q : K)) ^ 2 - 4) (n := 2) two_pos
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : K, w₀ = (x / (Q : K) + σ) / 2 := ⟨_, rfl⟩
  have h1 : w₀ * (x / (Q : K) - w₀) = 1 := by
    rw [hw₀]
    linear_combination (-1 / 4 : K) * hσ
  have hw0 : w₀ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hinv : w₀⁻¹ = x / (Q : K) - w₀ := inv_eq_of_mul_eq_one_right h1
  have hxL : (Q : K) * (x / (Q : K)) = x := by field_simp
  have hx' : x = (Q : K) * (w₀ + w₀⁻¹) := by
    rw [hinv]
    linear_combination -hxL
  have hww : w₀ * w₀⁻¹ = 1 := mul_inv_cancel₀ hw0
  have h2 := CircleArtin.CCALC_dickson_one_eval ((Q : K) ^ 2) ((Q : K) * w₀) ((Q : K) * w₀⁻¹)
    (by linear_combination (Q : K) ^ 2 * hww) (k + 2)
  rw [← mul_add, ← hx', hx, mul_pow, mul_pow, _root_.inv_pow] at h2
  obtain ⟨z, hz⟩ : ∃ z : K, z = w₀ ^ (k + 2) := ⟨_, rfl⟩
  rw [← hz] at h2
  have hz0 : z ≠ 0 := hz ▸ pow_ne_zero _ hw0
  have h5 : (Q : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ hQ
  have h3 : (Q : K) * (z + z⁻¹) = ((P : K) ^ 2 - 2 * (Q : K)) := by
    apply mul_left_cancel₀ h5
    linear_combination -h2
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have h4 : (2 * (Q : K) * z - (((P : K) ^ 2 - 2 * (Q : K)) + (P : K) * s)) * (2 * (Q : K) * z - (((P : K) ^ 2 - 2 * (Q : K)) - (P : K) * s)) = 0 := by
    linear_combination (4 * (Q : K) * z) * h3 - (4 * (Q : K) ^ 2) * hzz - (P : K) ^ 2 * hs
  rcases mul_eq_zero.mp h4 with h | h
  · exact ⟨w₀, hs, hw0, hP, hQ, hD, hx', by rw [← hz]; exact sub_eq_zero.mp h⟩
  · refine ⟨w₀⁻¹, hs, inv_ne_zero hw0, hP, hQ, hD, by rw [inv_inv, hx']; ring, ?_⟩
    rw [_root_.inv_pow, ← hz]
    linear_combination 2 * h3 - sub_eq_zero.mp h

theorem LCALC_at_of_isAlgClosed [IsAlgClosed K] (P Q : ℤ) (hP : (P : K) ≠ 0) (hQ : (Q : K) ≠ 0)
    (hD : ((P : K) ^ 2 - 4 * (Q : K)) ≠ 0) (k : ℕ) (hU : lucasU P Q k ≠ 0) (x : K)
    (hx : eval x (dickson 1 ((Q : K) ^ 2) (k + 2)) = ((P : K) ^ 2 - 2 * (Q : K)) * (Q : K) ^ (k + 1)) :
    LCALC_At P Q k x := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((P : K) ^ 2 - 4 * (Q : K)) (n := 2) two_pos
  obtain ⟨w, hw⟩ := LCALC_exists_pt P Q hP hQ hD s hs k x hx
  exact hw.at hU

/-- The root calculus at a root `x` of `D_q(X, Q²) - V Q^(q-1)` in any field of characteristic
zero (`q = k + 2`, `U_(q-2) ≠ 0`). -/
theorem LCALC_at (h : NonDeg P Q) (k : ℕ) (hU : lucasU P Q k ≠ 0) (x : K)
    (hx : eval x (dickson 1 ((Q : K) ^ 2) (k + 2)) = ((P : K) ^ 2 - 2 * (Q : K)) * (Q : K) ^ (k + 1)) :
    LCALC_At P Q k x := by
  apply LCALC_At.of_map (algebraMap K (AlgebraicClosure K))
  apply LCALC_at_of_isAlgClosed P Q (LCALC_P_ne h _) (LCALC_Q_ne h _) (LCALC_D_ne h _) k hU
  have := congrArg (algebraMap K (AlgebraicClosure K)) hx
  simpa only [CircleArtin.CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow, map_add, map_sub, map_neg,
      map_intCast, map_div₀, map_zero] using this

end field

end LucasArtin

#print axioms LucasArtin.LCALC_at
