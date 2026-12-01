/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Elementary facts about the parameters of `LucasArtin/Interfaces.lean`: integers P, Q,
D = disc P Q = P² - 4Q, V = vv P Q = P² - 2Q, bad P Q = |2 P Q D|, the hypothesis NonDeg P Q, and the
Lucas sequences U_n = lucasU P Q n, V_n = lucasV P Q n.

Conventions: the lemmas LucasArtin.NonDeg.foo take h : NonDeg P Q as their first explicit argument
(P Q implicit), so that h.foo works.  Lemmas that need no hypothesis are in the namespace LucasArtin
with P Q explicit.  No primality and no coprimality of P, Q is assumed (except coprime_lucasU).
(Part LFIELD, 1 December 2026; modelled on PiArtin/Basic.lean.)
-/
import Mathlib
import LucasArtin.Interfaces

namespace LucasArtin

/-! ## Identities (no hypothesis) -/

theorem disc_def (P Q : ℤ) : disc P Q = P ^ 2 - 4 * Q := rfl
theorem vv_def (P Q : ℤ) : vv P Q = P ^ 2 - 2 * Q := rfl

/-- V² - P² D = 4 Q². -/
theorem vv_sq_sub (P Q : ℤ) : vv P Q ^ 2 - P ^ 2 * disc P Q = 4 * Q ^ 2 := by
  unfold vv disc; ring

/-- V + 2Q = P². -/
theorem vv_add (P Q : ℤ) : vv P Q + 2 * Q = P ^ 2 := by unfold vv; ring

/-- V - 2Q = D. -/
theorem vv_sub (P Q : ℤ) : vv P Q - 2 * Q = disc P Q := by unfold vv disc; ring

/-- bad P Q = |2 P Q D|. -/
theorem bad_eq (P Q : ℤ) : bad P Q = (2 * P * Q * disc P Q).natAbs := rfl

/-- A natural number divides bad P Q iff it divides 2 P Q D in ℤ. -/
theorem natCast_dvd_iff_dvd_bad (P Q : ℤ) (p : ℕ) :
    (p : ℤ) ∣ 2 * P * Q * disc P Q ↔ p ∣ bad P Q := by
  rw [bad_eq, Int.natCast_dvd]

/-- Every divisor of 2 P Q D is non-zero in a ring of characteristic p ∤ bad P Q. -/
theorem cast_ne_zero_of_dvd (P Q : ℤ) {L : Type*} [Ring L] {p : ℕ} [CharP L p]
    (hbad : ¬ p ∣ bad P Q) {x : ℤ} (hx : x ∣ 2 * P * Q * disc P Q) : (x : L) ≠ 0 := by
  intro h0
  rw [CharP.intCast_eq_zero_iff L p] at h0
  exact hbad ((natCast_dvd_iff_dvd_bad P Q p).mp (h0.trans hx))

theorem two_dvd_bad (P Q : ℤ) : 2 ∣ bad P Q := by
  have : ((2 : ℕ) : ℤ) ∣ 2 * P * Q * disc P Q := ⟨P * Q * disc P Q, by push_cast; ring⟩
  exact (natCast_dvd_iff_dvd_bad P Q 2).mp this

theorem P_natAbs_dvd_bad (P Q : ℤ) : P.natAbs ∣ bad P Q := by
  rw [bad_eq]; exact Int.natAbs_dvd_natAbs.mpr ⟨2 * Q * disc P Q, by ring⟩

theorem Q_natAbs_dvd_bad (P Q : ℤ) : Q.natAbs ∣ bad P Q := by
  rw [bad_eq]; exact Int.natAbs_dvd_natAbs.mpr ⟨2 * P * disc P Q, by ring⟩

theorem disc_natAbs_dvd_bad (P Q : ℤ) : (disc P Q).natAbs ∣ bad P Q := by
  rw [bad_eq]; exact Int.natAbs_dvd_natAbs.mpr ⟨2 * P * Q, by ring⟩

/-- A number p ∤ bad P Q is not 2 (no hypothesis on P, Q, p). -/
theorem ne_two_of_not_dvd_bad (P Q : ℤ) {p : ℕ} (hbad : ¬ p ∣ bad P Q) : p ≠ 2 := by
  rintro rfl; exact hbad (two_dvd_bad P Q)

/-- The four non-vanishing facts in a ring of characteristic p ∤ bad P Q (no hypothesis on P, Q). -/
theorem cast_ne_zero_of_not_dvd_bad (P Q : ℤ) {L : Type*} [Ring L] {p : ℕ} [CharP L p]
    (hbad : ¬ p ∣ bad P Q) :
    (2 : L) ≠ 0 ∧ ((P : ℤ) : L) ≠ 0 ∧ ((Q : ℤ) : L) ≠ 0 ∧ ((disc P Q : ℤ) : L) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := cast_ne_zero_of_dvd P Q (L := L) hbad (x := 2) ⟨P * Q * disc P Q, by ring⟩
    simpa using this
  · exact cast_ne_zero_of_dvd P Q hbad ⟨2 * Q * disc P Q, by ring⟩
  · exact cast_ne_zero_of_dvd P Q hbad ⟨2 * P * disc P Q, by ring⟩
  · exact cast_ne_zero_of_dvd P Q hbad ⟨2 * P * Q, by ring⟩

/-! ## The Lucas sequences -/

@[simp] theorem lucasU_zero (P Q : ℤ) : lucasU P Q 0 = 0 := rfl
@[simp] theorem lucasU_one (P Q : ℤ) : lucasU P Q 1 = 1 := rfl
theorem lucasU_add_two (P Q : ℤ) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl
theorem lucasU_two (P Q : ℤ) : lucasU P Q 2 = P := by
  rw [lucasU_add_two, zero_add, lucasU_one, lucasU_zero]; ring

@[simp] theorem lucasV_zero (P Q : ℤ) : lucasV P Q 0 = 2 := rfl
@[simp] theorem lucasV_one (P Q : ℤ) : lucasV P Q 1 = P := rfl
theorem lucasV_add_two (P Q : ℤ) (n : ℕ) :
    lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl
theorem lucasV_two (P Q : ℤ) : lucasV P Q 2 = vv P Q := by
  rw [lucasV_add_two, zero_add, lucasV_one, lucasV_zero, vv_def]; ring

/-- a^n - b^n = (a - b) U_n in every commutative ring, for a + b = P, a b = Q. -/
theorem lucasU_spec {R : Type*} [CommRing R] (P Q : ℤ) (a b : R) (hs : a + b = (P : R))
    (hp : a * b = (Q : R)) :
    ∀ n : ℕ, a ^ n - b ^ n = (a - b) * ((lucasU P Q n : ℤ) : R)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have h1 := lucasU_spec P Q a b hs hp (n + 1)
    have h0 := lucasU_spec P Q a b hs hp n
    rw [lucasU_add_two]
    push_cast
    rw [← hs, ← hp]
    linear_combination (a + b) * h1 - a * b * h0

/-- a^n + b^n = V_n in every commutative ring, for a + b = P, a b = Q. -/
theorem lucasV_spec {R : Type*} [CommRing R] (P Q : ℤ) (a b : R) (hs : a + b = (P : R))
    (hp : a * b = (Q : R)) :
    ∀ n : ℕ, a ^ n + b ^ n = ((lucasV P Q n : ℤ) : R)
  | 0 => by simp; norm_num
  | 1 => by simp [hs]
  | n + 2 => by
    have h1 := lucasV_spec P Q a b hs hp (n + 1)
    have h0 := lucasV_spec P Q a b hs hp n
    rw [lucasV_add_two]
    push_cast
    rw [← hs, ← hp]
    linear_combination (a + b) * h1 - a * b * h0

/-- Q ∣ U_(n+1) - P^n. -/
theorem lucasU_sub_pow_dvd (P Q : ℤ) (n : ℕ) : Q ∣ lucasU P Q (n + 1) - P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨P * c - lucasU P Q n, by rw [lucasU_add_two]; linear_combination P * hc⟩

/-- U_(n+1) ≡ P^n mod Q. -/
theorem lucasU_mod (P Q : ℤ) (n : ℕ) : lucasU P Q (n + 1) ≡ P ^ n [ZMOD Q] :=
  (Int.modEq_iff_dvd.mpr (lucasU_sub_pow_dvd P Q n)).symm

/-- Q ∣ V_(n+1) - P^(n+1). -/
theorem lucasV_sub_pow_dvd (P Q : ℤ) (n : ℕ) : Q ∣ lucasV P Q (n + 1) - P ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨P * c - lucasV P Q n, by rw [lucasV_add_two]; linear_combination P * hc⟩

/-- V_(n+1) ≡ P^(n+1) mod Q. -/
theorem lucasV_mod (P Q : ℤ) (n : ℕ) : lucasV P Q (n + 1) ≡ P ^ (n + 1) [ZMOD Q] :=
  (Int.modEq_iff_dvd.mpr (lucasV_sub_pow_dvd P Q n)).symm

/-- If P, Q are coprime then Q and U_(n+1) are coprime. -/
theorem coprime_lucasU (P Q : ℤ) (hc : IsCoprime P Q) (n : ℕ) :
    IsCoprime Q (lucasU P Q (n + 1)) := by
  obtain ⟨c, hc'⟩ := lucasU_sub_pow_dvd P Q n
  have h1 : lucasU P Q (n + 1) = P ^ n + Q * c := by linear_combination hc'
  rw [h1]
  exact (hc.symm.pow_right).add_mul_left_right c

/-- If P, Q are coprime then Q and V_(n+1) are coprime. -/
theorem coprime_lucasV (P Q : ℤ) (hc : IsCoprime P Q) (n : ℕ) :
    IsCoprime Q (lucasV P Q (n + 1)) := by
  obtain ⟨c, hc'⟩ := lucasV_sub_pow_dvd P Q n
  have h1 : lucasV P Q (n + 1) = P ^ (n + 1) + Q * c := by linear_combination hc'
  rw [h1]
  exact (hc.symm.pow_right).add_mul_left_right c

namespace NonDeg

variable {P Q : ℤ}

/-! ## Signs and non-vanishing -/

theorem sq_lt (h : NonDeg P Q) : P ^ 2 < 4 * Q := h.1

theorem P_ne_zero (h : NonDeg P Q) : P ≠ 0 := h.2.1

theorem sq_ne (h : NonDeg P Q) : P ^ 2 ≠ Q := h.2.2.1

theorem sq_ne_two (h : NonDeg P Q) : P ^ 2 ≠ 2 * Q := h.2.2.2.1

theorem sq_ne_three (h : NonDeg P Q) : P ^ 2 ≠ 3 * Q := h.2.2.2.2

theorem Q_pos (h : NonDeg P Q) : 0 < Q := by
  have h1 := h.1
  have h2 := sq_nonneg P
  linarith

theorem Q_ne_zero (h : NonDeg P Q) : Q ≠ 0 := h.Q_pos.ne'

theorem disc_neg (h : NonDeg P Q) : disc P Q < 0 := by
  have h1 := h.1
  rw [disc_def]
  linarith

theorem disc_ne_zero (h : NonDeg P Q) : disc P Q ≠ 0 := h.disc_neg.ne

theorem P_sq_pos (h : NonDeg P Q) : 0 < P ^ 2 := by
  have := h.P_ne_zero
  positivity

/-- P² D < 0. -/
theorem P_sq_mul_disc_neg (h : NonDeg P Q) : P ^ 2 * disc P Q < 0 :=
  mul_neg_of_pos_of_neg h.P_sq_pos h.disc_neg

/-- V² < 4 Q² (so |V/Q| < 2: a = α/β is not real). -/
theorem vv_sq_lt (h : NonDeg P Q) : vv P Q ^ 2 < 4 * Q ^ 2 := by
  have h1 := vv_sq_sub P Q
  have h2 := h.P_sq_mul_disc_neg
  linarith

/-- V ≠ 0 (P² ≠ 2Q: a is not of order 4). -/
theorem vv_ne_zero (h : NonDeg P Q) : vv P Q ≠ 0 := by
  intro h0
  apply h.sq_ne_two
  rw [vv_def] at h0
  linarith

theorem natAbs_Q (h : NonDeg P Q) : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg h.Q_pos.le

/-! ## bad P Q -/

theorem bad_pos (h : NonDeg P Q) : 0 < bad P Q := by
  rw [bad_eq]
  exact Int.natAbs_pos.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.P_ne_zero) h.Q_ne_zero) h.disc_ne_zero)

theorem bad_ne_zero (h : NonDeg P Q) : bad P Q ≠ 0 := h.bad_pos.ne'

/-- A number p > bad P Q does not divide bad P Q. -/
theorem not_dvd_bad_of_lt (h : NonDeg P Q) {p : ℕ} (hlt : bad P Q < p) : ¬ p ∣ bad P Q :=
  Nat.not_dvd_of_pos_of_lt h.bad_pos hlt

/-- Q ≤ bad P Q (so bad P Q < p gives Q < p). -/
theorem Q_natAbs_le_bad (h : NonDeg P Q) : Q.natAbs ≤ bad P Q :=
  Nat.le_of_dvd h.bad_pos (Q_natAbs_dvd_bad P Q)

theorem ne_two (_h : NonDeg P Q) {p : ℕ} (_hp : p.Prime) (hbad : ¬ p ∣ bad P Q) : p ≠ 2 :=
  ne_two_of_not_dvd_bad P Q hbad

/-! ## Non-vanishing in characteristic p ∤ bad P Q and in characteristic 0 -/

/-- In a field (or ring) of characteristic p ∤ bad P Q: 2, P, Q, D ≠ 0. -/
theorem cast_ne_zero (_h : NonDeg P Q) {L : Type*} [Ring L] {p : ℕ} [CharP L p] (_hp : p.Prime)
    (hbad : ¬ p ∣ bad P Q) :
    (2 : L) ≠ 0 ∧ ((P : ℤ) : L) ≠ 0 ∧ ((Q : ℤ) : L) ≠ 0 ∧ ((disc P Q : ℤ) : L) ≠ 0 :=
  cast_ne_zero_of_not_dvd_bad P Q hbad

/-- The same for ZMod p. -/
theorem cast_ne_zero_zmod (_h : NonDeg P Q) {p : ℕ} (_hp : p.Prime) (hbad : ¬ p ∣ bad P Q) :
    (2 : ZMod p) ≠ 0 ∧ ((P : ℤ) : ZMod p) ≠ 0 ∧ ((Q : ℤ) : ZMod p) ≠ 0 ∧
      ((disc P Q : ℤ) : ZMod p) ≠ 0 :=
  cast_ne_zero_of_not_dvd_bad P Q hbad

/-- In characteristic 0: 2, P, Q, D ≠ 0. -/
theorem cast_ne_zero' (h : NonDeg P Q) {L : Type*} [Ring L] [CharZero L] :
    (2 : L) ≠ 0 ∧ ((P : ℤ) : L) ≠ 0 ∧ ((Q : ℤ) : L) ≠ 0 ∧ ((disc P Q : ℤ) : L) ≠ 0 :=
  ⟨two_ne_zero, Int.cast_ne_zero.mpr h.P_ne_zero, Int.cast_ne_zero.mpr h.Q_ne_zero,
    Int.cast_ne_zero.mpr h.disc_ne_zero⟩

/-- In characteristic 0: V ≠ 0. -/
theorem vv_cast_ne_zero (h : NonDeg P Q) {L : Type*} [Ring L] [CharZero L] :
    ((vv P Q : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr h.vv_ne_zero

end NonDeg

end LucasArtin

#print axioms LucasArtin.NonDeg.cast_ne_zero
#print axioms LucasArtin.NonDeg.cast_ne_zero'
#print axioms LucasArtin.NonDeg.vv_sq_lt
#print axioms LucasArtin.NonDeg.bad_pos
#print axioms LucasArtin.lucasU_spec
#print axioms LucasArtin.lucasV_spec
#print axioms LucasArtin.lucasU_mod
#print axioms LucasArtin.coprime_lucasU
