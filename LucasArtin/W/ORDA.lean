/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LSPLIT, helper file A (port of PiArtin/W/ORDA.lean to the parameters (P, Q), 1 December 2026).

* the facts from NonDeg P Q used by this part (prefix LSPLIT_);
* rot P Q p ^ tcard P Q p = 1 for the primes p ∤ bad P Q.

rot P Q p = c + e J with c = V/(2Q), e = P/(2Q), J = !![0, D; 1, 0], J² = D.  In characteristic p:
(c + e J)^p = c + e J^p and J^p = D^((p-1)/2) J = ±J by Euler's criterion.  The conjugate c - e J
is the inverse of c + e J because c² - D e² = (V² - P² D)/(4Q²) = 1.
What differs from the special case: there J² = -1 and the sign was read off p mod 4.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.UNZ

namespace LucasArtin

/-! ### Integer facts -/

lemma LSPLIT_bad_pos {P Q : ℤ} (h : NonDeg P Q) : 0 < bad P Q := by
  unfold bad
  refine Int.natAbs_pos.2 ?_
  have hD : P ^ 2 - 4 * Q ≠ 0 := (sub_neg.2 h.1).ne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.2.1) (LSPLIT_Q_pos h).ne') hD

lemma LSPLIT_not_dvd_bad_of_lt {P Q : ℤ} (h : NonDeg P Q) {p : ℕ} (hp : bad P Q < p) :
    ¬ p ∣ bad P Q := fun hd => absurd (Nat.le_of_dvd (LSPLIT_bad_pos h) hd) (by omega)

/-! ### Reduction modulo a good prime -/

/-- A divisor of 2 P Q D is not zero modulo a prime p ∤ bad P Q. -/
lemma LSPLIT_cast_ne_zero {P Q : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad P Q) (x : ℤ)
    (hx : x ∣ 2 * P * Q * (P ^ 2 - 4 * Q)) : (x : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hpb (Int.natCast_dvd.1 (h0.trans hx))

lemma LSPLIT_Q_ne_zero {P Q : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad P Q) : (Q : ZMod p) ≠ 0 :=
  LSPLIT_cast_ne_zero hpb _ ⟨2 * P * (P ^ 2 - 4 * Q), by ring⟩

lemma LSPLIT_P_ne_zero {P Q : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad P Q) : (P : ZMod p) ≠ 0 :=
  LSPLIT_cast_ne_zero hpb _ ⟨2 * Q * (P ^ 2 - 4 * Q), by ring⟩

lemma LSPLIT_disc_ne_zero {P Q : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad P Q) :
    ((disc P Q : ℤ) : ZMod p) ≠ 0 :=
  LSPLIT_cast_ne_zero hpb _ (Dvd.intro_left _ rfl)

lemma LSPLIT_two_ne_zero {P Q : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad P Q) : (2 : ZMod p) ≠ 0 := by
  have := LSPLIT_cast_ne_zero hpb 2 ⟨P * Q * (P ^ 2 - 4 * Q), by ring⟩
  exact_mod_cast this

lemma LSPLIT_ne_two {P Q : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad P Q) : p ≠ 2 := by
  rintro rfl
  exact LSPLIT_two_ne_zero hpb (by decide)

/-! ### The matrix of multiplication by a -/

/-- J = !![0, D; 1, 0], multiplication by s in the basis (1, s); J² = D. -/
def LSPLIT_J (P Q : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![0, (disc P Q : ZMod p); 1, 0]

/-- The conjugate of rot P Q p (its inverse). -/
def LSPLIT_rotT (P Q : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹,
      -((P : ZMod p) * (disc P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹);
     -((P : ZMod p) * (2 * (Q : ZMod p))⁻¹), (vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹]

lemma LSPLIT_J_sq (P Q : ℤ) (p : ℕ) :
    LSPLIT_J P Q p ^ 2 = (disc P Q : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [pow_two, LSPLIT_J, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma LSPLIT_J_pow_odd (P Q : ℤ) (p k : ℕ) :
    LSPLIT_J P Q p ^ (2 * k + 1) = (disc P Q : ZMod p) ^ k • LSPLIT_J P Q p := by
  rw [pow_succ, pow_mul, LSPLIT_J_sq, smul_pow, one_pow, smul_mul_assoc, one_mul]

lemma LSPLIT_rot_eq (P Q : ℤ) (p : ℕ) :
    rot P Q p = ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) • LSPLIT_J P Q p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, LSPLIT_J] <;> ring

lemma LSPLIT_rotT_eq (P Q : ℤ) (p : ℕ) :
    LSPLIT_rotT P Q p = ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) • (-LSPLIT_J P Q p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LSPLIT_rotT, LSPLIT_J] <;> ring

lemma LSPLIT_rot_mul_rotT {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    rot P Q p * LSPLIT_rotT P Q p = 1 := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  have hQ := LSPLIT_Q_ne_zero hpb
  rw [rot, LSPLIT_rotT, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vv, disc] <;> field_simp <;> ring

lemma LSPLIT_rotT_mul_rot {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    LSPLIT_rotT P Q p * rot P Q p = 1 := by
  have := Fact.mk hp
  have h2 := LSPLIT_two_ne_zero hpb
  have hQ := LSPLIT_Q_ne_zero hpb
  rw [rot, LSPLIT_rotT, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vv, disc] <;> field_simp <;> ring

/-- Frobenius on c + e J. -/
lemma LSPLIT_rot_pow_p (P Q : ℤ) {p : ℕ} (hp : p.Prime) :
    rot P Q p ^ p = ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) • LSPLIT_J P Q p ^ p := by
  have := Fact.mk hp
  have hc : Commute (((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) • LSPLIT_J P Q p) :=
    (Commute.one_left _).smul_left _
  rw [LSPLIT_rot_eq, add_pow_char_of_commute p hc, smul_pow, smul_pow, one_pow, ZMod.pow_card,
    ZMod.pow_card]

lemma LSPLIT_tcard_pos (P Q : ℤ) {p : ℕ} (hp : p.Prime) : 0 < tcard P Q p := by
  have := hp.two_le
  unfold tcard
  split_ifs <;> omega

/-- rot P Q p has order dividing p - 1 (D a square modulo p) resp. p + 1 (D not a square). -/
theorem LSPLIT_rot_pow_tcard {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    rot P Q p ^ tcard P Q p = 1 := by
  have := Fact.mk hp
  have hodd : p = 2 * (p / 2) + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h (LSPLIT_ne_two hpb)
    · omega
  have hD : ((disc P Q : ℤ) : ZMod p) ≠ 0 := LSPLIT_disc_ne_zero hpb
  have hJ : LSPLIT_J P Q p ^ p = ((disc P Q : ℤ) : ZMod p) ^ (p / 2) • LSPLIT_J P Q p :=
    (congrArg (fun n => LSPLIT_J P Q p ^ n) hodd).trans (LSPLIT_J_pow_odd P Q p (p / 2))
  have hp1 := hp.one_lt
  by_cases hsq : IsSquare ((disc P Q : ℤ) : ZMod p)
  · have hcc : tcard P Q p = p - 1 := if_pos hsq
    have hpow : rot P Q p ^ p = rot P Q p := by
      rw [LSPLIT_rot_pow_p P Q hp, hJ, (ZMod.euler_criterion p hD).1 hsq, one_smul, ← LSPLIT_rot_eq]
    rw [hcc]
    calc rot P Q p ^ (p - 1) = rot P Q p ^ (p - 1) * (rot P Q p * LSPLIT_rotT P Q p) := by
          rw [LSPLIT_rot_mul_rotT hp hpb, mul_one]
      _ = rot P Q p ^ (p - 1 + 1) * LSPLIT_rotT P Q p := by rw [pow_succ, mul_assoc]
      _ = 1 := by rw [Nat.sub_add_cancel hp1.le, hpow, LSPLIT_rot_mul_rotT hp hpb]
  · have hcc : tcard P Q p = p + 1 := if_neg hsq
    have h1 : ((disc P Q : ℤ) : ZMod p) ^ (p / 2) ≠ 1 :=
      fun h => hsq ((ZMod.euler_criterion p hD).2 h)
    have hm1 : ((disc P Q : ℤ) : ZMod p) ^ (p / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one p hD).resolve_left h1
    have hpow : rot P Q p ^ p = LSPLIT_rotT P Q p := by
      rw [LSPLIT_rot_pow_p P Q hp, hJ, hm1, neg_one_smul, ← LSPLIT_rotT_eq]
    rw [hcc, pow_succ, hpow, LSPLIT_rotT_mul_rot hp hpb]

end LucasArtin

#print axioms LucasArtin.LSPLIT_rot_pow_tcard
