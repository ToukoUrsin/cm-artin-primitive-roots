/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LSPLIT, step 0 (NEW, 1 December 2026): the Lucas number U_n is not zero for n ≥ 1, and
a = (P + s)/(P - s) (s² = D) is not a root of unity, for a non-degenerate pair (P, Q).

Proof.  If aⁿ = 1 then a and a⁻¹ are integral over ℤ, so a + a⁻¹ = V/Q is a rational number that is
integral over ℤ, hence an integer c, V = cQ.  V² - 4Q² = P²D < 0 gives c ∈ {-1, 0, 1}, so
P² = V + 2Q = (c + 2)Q ∈ {Q, 2Q, 3Q}, which NonDeg excludes.  For U_n: in ℂ take s with s² = D,
α = (P + s)/2, β = (P - s)/2; αⁿ - βⁿ = U_n (α - β), so U_n = 0 gives (α/β)ⁿ = 1.
-/
import Mathlib
import LucasArtin.Interfaces

namespace LucasArtin

theorem LSPLIT_lucasU_add_two (P Q : ℤ) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl

/-- In any ring: a root A of X² - P X + Q satisfies the Lucas recurrence. -/
theorem LSPLIT_pow_rec {R : Type*} [Ring R] (P Q : ℤ) (A : R)
    (hA : A * A = (P : R) * A - (Q : R)) (n : ℕ) :
    A ^ (n + 2) = (P : R) * A ^ (n + 1) - (Q : R) * A ^ n := by
  calc A ^ (n + 2) = A ^ n * (A * A) := by rw [pow_succ, pow_succ, mul_assoc]
    _ = A ^ n * (P : R) * A - A ^ n * (Q : R) := by rw [hA, mul_sub, mul_assoc]
    _ = (P : R) * A ^ (n + 1) - (Q : R) * A ^ n := by
        rw [(Int.commute_cast (A ^ n) P).eq, (Int.commute_cast (A ^ n) Q).eq, mul_assoc,
          ← pow_succ]

/-- In any ring: Aⁿ - Bⁿ = U_n (A - B) for two roots A, B of X² - P X + Q. -/
theorem LSPLIT_pow_sub_pow {R : Type*} [Ring R] (P Q : ℤ) (A B : R)
    (hA : A * A = (P : R) * A - (Q : R)) (hB : B * B = (P : R) * B - (Q : R)) (n : ℕ) :
    A ^ n - B ^ n = (lucasU P Q n : R) * (A - B) ∧
      A ^ (n + 1) - B ^ (n + 1) = (lucasU P Q (n + 1) : R) * (A - B) := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show A ^ (n + 2) - B ^ (n + 2) = (lucasU P Q (n + 2) : R) * (A - B)
    rw [LSPLIT_pow_rec P Q A hA n, LSPLIT_pow_rec P Q B hB n, LSPLIT_lucasU_add_two]
    push_cast
    calc (P : R) * A ^ (n + 1) - (Q : R) * A ^ n - ((P : R) * B ^ (n + 1) - (Q : R) * B ^ n)
        = (P : R) * (A ^ (n + 1) - B ^ (n + 1)) - (Q : R) * (A ^ n - B ^ n) := by
          rw [mul_sub, mul_sub]; abel
      _ = ((P : R) * (lucasU P Q (n + 1) : R) - (Q : R) * (lucasU P Q n : R)) * (A - B) := by
          rw [ih.1, ih.2, sub_mul, mul_assoc, mul_assoc]

theorem LSPLIT_Q_pos {P Q : ℤ} (h : NonDeg P Q) : 0 < Q := by
  have := h.1
  nlinarith [sq_nonneg P]

theorem LSPLIT_vv_sq_lt {P Q : ℤ} (h : NonDeg P Q) : vv P Q ^ 2 < 4 * Q ^ 2 := by
  have hP2 : 0 < P ^ 2 := lt_of_le_of_ne (sq_nonneg P) (pow_ne_zero 2 h.2.1).symm
  have h1 := mul_pos hP2 (sub_pos.2 h.1)
  have h2 : vv P Q ^ 2 - 4 * Q ^ 2 = -(P ^ 2 * (4 * Q - P ^ 2)) := by unfold vv; ring
  linarith

/-- V/Q is not an integer. -/
theorem LSPLIT_vv_ne_mul {P Q : ℤ} (h : NonDeg P Q) (c : ℤ) : vv P Q ≠ c * Q := by
  intro hV
  have hQ := LSPLIT_Q_pos h
  have hlt := LSPLIT_vv_sq_lt h
  rw [hV] at hlt
  have hc2 : c ^ 2 < 2 ^ 2 := by
    by_contra hge
    have hge := not_lt.1 hge
    nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg Q)]
  obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' hc2 (by norm_num)
  obtain ⟨-, -, hPQ, hP2Q, hP3Q⟩ := h
  unfold vv at hV
  interval_cases c
  · exact hPQ (by linarith)
  · exact hP2Q (by linarith)
  · exact hP3Q (by linarith)

/-- a = (P + s)/(P - s), s² = D, is not a root of unity. -/
theorem pow_ne_one_of_nonDeg (P Q : ℤ) (h : NonDeg P Q) {L : Type*} [Field L] [CharZero L]
    (s : L) (hs : s ^ 2 = (disc P Q : L)) {n : ℕ} (hn : n ≠ 0) :
    (((P : L) + s) * ((P : L) - s)⁻¹) ^ n ≠ 1 := by
  intro h1
  have hQL : (Q : L) ≠ 0 := by exact_mod_cast (LSPLIT_Q_pos h).ne'
  have hs' : s ^ 2 = (P : L) ^ 2 - 4 * (Q : L) := by rw [hs, disc]; push_cast; ring
  have hmul : ((P : L) - s) * ((P : L) + s) = 4 * (Q : L) := by linear_combination -hs'
  have h4Q : (4 : L) * (Q : L) ≠ 0 := mul_ne_zero (by norm_num) hQL
  have hw : (P : L) - s ≠ 0 := left_ne_zero_of_mul (hmul ▸ h4Q)
  have hu : (P : L) + s ≠ 0 := right_ne_zero_of_mul (hmul ▸ h4Q)
  obtain ⟨a, ha⟩ : ∃ a : L, a = ((P : L) + s) * ((P : L) - s)⁻¹ := ⟨_, rfl⟩
  rw [← ha] at h1
  have hint : IsIntegral ℤ a := IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (h1 ▸ isIntegral_one)
  have hinv : a ^ (n - 1) = a⁻¹ := by
    have : a ^ (n - 1) * a = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), h1]
    exact eq_inv_of_mul_eq_one_left this
  have hint' : IsIntegral ℤ a⁻¹ := hinv ▸ hint.pow _
  have e1 : a * ((P : L) - s) = (P : L) + s := by rw [ha, inv_mul_cancel_right₀ hw]
  have e2 : a⁻¹ * ((P : L) + s) = (P : L) - s := by
    rw [ha, mul_inv, inv_inv, mul_comm ((P : L) + s)⁻¹, inv_mul_cancel_right₀ hu]
  have key4 : 4 * ((a + a⁻¹) * (Q : L)) = 4 * (vv P Q : L) := by
    rw [vv]; push_cast
    linear_combination -(a + a⁻¹) * hmul + ((P : L) + s) * e1 + ((P : L) - s) * e2 + 2 * hs'
  have key : a + a⁻¹ = (vv P Q : L) / (Q : L) :=
    eq_div_of_mul_eq hQL (mul_left_cancel₀ (by norm_num : (4 : L) ≠ 0) key4)
  have hint2 : IsIntegral ℤ (algebraMap ℚ L ((vv P Q : ℚ) / (Q : ℚ))) := by
    rw [map_div₀, map_intCast, map_intCast, ← key]
    exact hint.add hint'
  have hint3 : IsIntegral ℤ ((vv P Q : ℚ) / (Q : ℚ)) :=
    isIntegral_algebraMap_iff.1 hint2
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint3
  have hQq : (Q : ℚ) ≠ 0 := by exact_mod_cast (LSPLIT_Q_pos h).ne'
  refine LSPLIT_vv_ne_mul h c ?_
  have : (vv P Q : ℚ) = (c : ℚ) * (Q : ℚ) := by
    rw [eq_div_iff hQq] at hc
    rw [← hc]; simp
  exact_mod_cast this

/-- The Lucas numbers U_n, n ≥ 1, of a non-degenerate pair are not zero. -/
theorem lucasU_ne_zero (P Q : ℤ) (h : NonDeg P Q) {n : ℕ} (hn : n ≠ 0) : lucasU P Q n ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((disc P Q : ℤ) : ℂ) (by norm_num : 0 < 2)
  have hQL : (Q : ℂ) ≠ 0 := by exact_mod_cast (LSPLIT_Q_pos h).ne'
  have hs' : s ^ 2 = (P : ℂ) ^ 2 - 4 * (Q : ℂ) := by rw [hs, disc]; push_cast; ring
  have hA : (((P : ℂ) + s) / 2) * (((P : ℂ) + s) / 2) = (P : ℂ) * (((P : ℂ) + s) / 2) - (Q : ℂ) := by
    linear_combination (1 / 4 : ℂ) * hs'
  have hB : (((P : ℂ) - s) / 2) * (((P : ℂ) - s) / 2) = (P : ℂ) * (((P : ℂ) - s) / 2) - (Q : ℂ) := by
    linear_combination (1 / 4 : ℂ) * hs'
  have hβ : ((P : ℂ) - s) / 2 ≠ 0 := by
    intro hz
    rw [hz] at hB
    apply hQL
    linear_combination hB
  have hpow := (LSPLIT_pow_sub_pow P Q _ _ hA hB n).1
  rw [h0, Int.cast_zero, zero_mul, sub_eq_zero] at hpow
  have hw : (P : ℂ) - s ≠ 0 := fun hz => hβ (by rw [hz, zero_div])
  have e : ((P : ℂ) + s) * ((P : ℂ) - s)⁻¹ = (((P : ℂ) + s) / 2) / (((P : ℂ) - s) / 2) := by
    field_simp
  refine pow_ne_one_of_nonDeg P Q h s hs hn ?_
  rw [e, div_pow, hpow, div_self (pow_ne_zero n hβ)]

end LucasArtin

#print axioms LucasArtin.lucasU_ne_zero
#print axioms LucasArtin.pow_ne_one_of_nonDeg
