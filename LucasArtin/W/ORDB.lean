/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LSPLIT, helper file B (NEW in this form, 1 December 2026; replaces PiArtin/W/ORDB.lean).

A = (P + J)/2 and B = (P - J)/2 are the matrices of multiplication by α and β in the basis (1, s).
Both are roots of X² - P X + Q, so Aʲ - Bʲ = U_j (A - B) = U_j J (LSPLIT_pow_sub_pow in UNZ.lean), and
rot · B = B · rot = A.  Hence rot^j = 1 gives Aʲ = Bʲ, U_j J = 0, and p ∣ U_j (the entry (1, 0) of J
is 1).  U_j ≠ 0 for j ≥ 1 (lucasU_ne_zero) and |U_j| ≤ (|P| + |Q| + 1)^j, so U_j has at most
(|P| + |Q| + 1) j prime factors.
What differs from the special case: there the integers b_j with (A + B i)^j = a_j + b_j i were
used, and b_j ≠ 0 was proved modulo the prime ℓ.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.UNZ
import LucasArtin.W.ORDA
import ArtinPrimitiveRoots.W.ORD

namespace LucasArtin

/-- Multiplication by α = (P + s)/2 in the basis (1, s). -/
def LSPLIT_A (P Q : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(P : ZMod p) * 2⁻¹, (disc P Q : ZMod p) * 2⁻¹; 2⁻¹, (P : ZMod p) * 2⁻¹]

/-- Multiplication by β = (P - s)/2 in the basis (1, s). -/
def LSPLIT_B (P Q : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(P : ZMod p) * 2⁻¹, -((disc P Q : ZMod p) * 2⁻¹); -2⁻¹, (P : ZMod p) * 2⁻¹]

lemma LSPLIT_intCast_mul_mat {p : ℕ} (z : ℤ) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (z : Matrix (Fin 2) (Fin 2) (ZMod p)) * M = (z : ZMod p) • M := by
  rw [← zsmul_eq_mul, Int.cast_smul_eq_zsmul]

lemma LSPLIT_intCast_mat {p : ℕ} (z : ℤ) :
    (z : Matrix (Fin 2) (Fin 2) (ZMod p)) = (z : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [← LSPLIT_intCast_mul_mat, mul_one]

lemma LSPLIT_A_sq {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    LSPLIT_A P Q p * LSPLIT_A P Q p =
      (P : Matrix (Fin 2) (Fin 2) (ZMod p)) * LSPLIT_A P Q p -
        (Q : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  rw [LSPLIT_intCast_mul_mat, LSPLIT_intCast_mat Q]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LSPLIT_A, Matrix.mul_apply, Fin.sum_univ_two, disc] <;> field_simp <;> ring

lemma LSPLIT_B_sq {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    LSPLIT_B P Q p * LSPLIT_B P Q p =
      (P : Matrix (Fin 2) (Fin 2) (ZMod p)) * LSPLIT_B P Q p -
        (Q : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  rw [LSPLIT_intCast_mul_mat, LSPLIT_intCast_mat Q]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LSPLIT_B, Matrix.mul_apply, Fin.sum_univ_two, disc] <;> field_simp <;> ring

lemma LSPLIT_A_sub_B {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    LSPLIT_A P Q p - LSPLIT_B P Q p = LSPLIT_J P Q p := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LSPLIT_A, LSPLIT_B, LSPLIT_J] <;> field_simp <;> ring

lemma LSPLIT_rot_mul_B {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    rot P Q p * LSPLIT_B P Q p = LSPLIT_A P Q p := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  have hQ := LSPLIT_Q_ne_zero hpb
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, LSPLIT_A, LSPLIT_B, Matrix.mul_apply, Fin.sum_univ_two, vv, disc] <;>
    field_simp <;> ring

lemma LSPLIT_B_mul_rot {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    LSPLIT_B P Q p * rot P Q p = LSPLIT_A P Q p := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  have hQ := LSPLIT_Q_ne_zero hpb
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, LSPLIT_A, LSPLIT_B, Matrix.mul_apply, Fin.sum_univ_two, vv, disc] <;>
    field_simp <;> ring

/-- rot P Q p ^ j = 1 forces p ∣ U_j. -/
theorem LSPLIT_dvd_U {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) (j : ℕ)
    (h : rot P Q p ^ j = 1) : (p : ℤ) ∣ lucasU P Q j := by
  have hc : Commute (rot P Q p) (LSPLIT_B P Q p) :=
    (LSPLIT_rot_mul_B hp hpb).trans (LSPLIT_B_mul_rot hp hpb).symm
  have hAj : LSPLIT_A P Q p ^ j = LSPLIT_B P Q p ^ j := by
    rw [← LSPLIT_rot_mul_B hp hpb, hc.mul_pow, h, one_mul]
  have hpow := (LSPLIT_pow_sub_pow P Q _ _ (LSPLIT_A_sq hp hpb) (LSPLIT_B_sq hp hpb) j).1
  rw [hAj, sub_self, LSPLIT_intCast_mul_mat, LSPLIT_A_sub_B hp hpb] at hpow
  have h10 := congrFun (congrFun hpow 1) 0
  simp [LSPLIT_J] at h10
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h10.symm

/-! ### The size of U_j -/

lemma LSPLIT_U_natAbs_le (P Q : ℤ) (n : ℕ) :
    (lucasU P Q n).natAbs ≤ (P.natAbs + Q.natAbs + 1) ^ n ∧
      (lucasU P Q (n + 1)).natAbs ≤ (P.natAbs + Q.natAbs + 1) ^ (n + 1) := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show (lucasU P Q (n + 2)).natAbs ≤ (P.natAbs + Q.natAbs + 1) ^ (n + 2)
    rw [LSPLIT_lucasU_add_two]
    have h1 : (P * lucasU P Q (n + 1) - Q * lucasU P Q n).natAbs ≤
        P.natAbs * (lucasU P Q (n + 1)).natAbs + Q.natAbs * (lucasU P Q n).natAbs := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
    have h2 : (P.natAbs + Q.natAbs + 1) ^ n ≤ (P.natAbs + Q.natAbs + 1) ^ (n + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
    have h3 := Nat.mul_le_mul_left P.natAbs ih.2
    have h4 := Nat.mul_le_mul_left Q.natAbs (ih.1.trans h2)
    have h5 : (P.natAbs + Q.natAbs + 1) ^ (n + 2) =
        P.natAbs * (P.natAbs + Q.natAbs + 1) ^ (n + 1) +
          Q.natAbs * (P.natAbs + Q.natAbs + 1) ^ (n + 1) + (P.natAbs + Q.natAbs + 1) ^ (n + 1) := by
      ring
    omega

/-- U_j has at most (|P| + |Q| + 1) j prime factors (j ≥ 1). -/
lemma LSPLIT_U_card {P Q : ℤ} (h : NonDeg P Q) (j : ℕ) (hj : 1 ≤ j) :
    (lucasU P Q j).natAbs.primeFactors.card ≤ (P.natAbs + Q.natAbs + 1) * j := by
  have h0 : (lucasU P Q j).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (lucasU_ne_zero P Q h (by omega))
  have h1 := Artin.ORD_two_pow_card_primeFactors_le h0
  have h2 : (P.natAbs + Q.natAbs + 1) ^ j ≤ 2 ^ ((P.natAbs + Q.natAbs + 1) * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1
    (h1.trans (((LSPLIT_U_natAbs_le P Q j).1).trans h2))

end LucasArtin

#print axioms LucasArtin.LSPLIT_dvd_U
#print axioms LucasArtin.LSPLIT_U_card
