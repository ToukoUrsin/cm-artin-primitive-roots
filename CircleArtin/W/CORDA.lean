/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part CORD, helper file A: \`rot p ^ circleCard p = 1\` for primes \`p ≠ 2, 5\`.

\`rot p = c + s J\` with \`c = 3/5\`, \`s = 4/5\`, \`J² = -1\`.  In characteristic \`p\`:
\`(c + s J)^p = c + s J^p\`, and \`J^p = J\` (\`p ≡ 1 mod 4\`), \`J^p = -J\` (\`p ≡ 3 mod 4\`).
-/
import Mathlib
import CircleArtin.Interfaces

namespace CircleArtin

/-- \`J = !![0, -1; 1, 0]\`, with \`J² = -1\`. -/
def CORD_J (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

/-- The transpose of \`rot p\` (its inverse). -/
def CORD_rotT (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![3 * (5 : ZMod p)⁻¹, 4 * (5 : ZMod p)⁻¹; -(4 * (5 : ZMod p)⁻¹), 3 * (5 : ZMod p)⁻¹]

lemma CORD_J_sq (p : ℕ) : CORD_J p ^ 2 = -1 := by
  rw [pow_two, CORD_J, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma CORD_J_pow_four (p : ℕ) : CORD_J p ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, CORD_J_sq]
  simp

lemma CORD_J_pow_one (p n : ℕ) (h : n % 4 = 1) : CORD_J p ^ n = CORD_J p := by
  conv_lhs => rw [← Nat.div_add_mod n 4, h]
  rw [pow_add, pow_mul, CORD_J_pow_four, one_pow, one_mul, pow_one]

lemma CORD_J_pow_three (p n : ℕ) (h : n % 4 = 3) : CORD_J p ^ n = -CORD_J p := by
  conv_lhs => rw [← Nat.div_add_mod n 4, h]
  rw [pow_add, pow_mul, CORD_J_pow_four, one_pow, one_mul, show 3 = 2 + 1 from rfl, pow_add,
    CORD_J_sq, pow_one, neg_one_mul]

lemma CORD_rot_eq (p : ℕ) :
    rot p = (3 * (5 : ZMod p)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      (4 * (5 : ZMod p)⁻¹) • CORD_J p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, CORD_J]

lemma CORD_rotT_eq (p : ℕ) :
    CORD_rotT p = (3 * (5 : ZMod p)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      (4 * (5 : ZMod p)⁻¹) • (-CORD_J p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CORD_rotT, CORD_J]

lemma CORD_five_ne_zero {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : (5 : ZMod p) ≠ 0 := by
  have h : ((5 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 hd)
  exact_mod_cast h

lemma CORD_sq_add_sq {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) :
    (3 * (5 : ZMod p)⁻¹) * (3 * (5 : ZMod p)⁻¹) + (4 * (5 : ZMod p)⁻¹) * (4 * (5 : ZMod p)⁻¹) = 1 := by
  have := Fact.mk hp
  have h := CORD_five_ne_zero hp h5
  field_simp
  norm_num

lemma CORD_rot_mul_rotT {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : rot p * CORD_rotT p = 1 := by
  have h := CORD_sq_add_sq hp h5
  rw [rot, CORD_rotT, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | ring

lemma CORD_rotT_mul_rot {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : CORD_rotT p * rot p = 1 := by
  have h := CORD_sq_add_sq hp h5
  rw [rot, CORD_rotT, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | ring

/-- Frobenius on \`c + s J\`. -/
lemma CORD_rot_pow_p {p : ℕ} (hp : p.Prime) :
    rot p ^ p = (3 * (5 : ZMod p)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      (4 * (5 : ZMod p)⁻¹) • CORD_J p ^ p := by
  have := Fact.mk hp
  have hc : Commute ((3 * (5 : ZMod p)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
      ((4 * (5 : ZMod p)⁻¹) • CORD_J p) := (Commute.one_left _).smul_left _
  rw [CORD_rot_eq, add_pow_char_of_commute p hc, smul_pow, smul_pow, one_pow, ZMod.pow_card,
    ZMod.pow_card]

/-- \`rot p\` has order dividing \`p - 1\` (\`p ≡ 1 mod 4\`) resp. \`p + 1\` (\`p ≡ 3 mod 4\`). -/
theorem CORD_rot_pow_circleCard {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    rot p ^ circleCard p = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hp1 := hp.one_lt
  rcases hmod with h | h
  · have hpow : rot p ^ p = rot p := by
      rw [CORD_rot_pow_p hp, CORD_J_pow_one p p h, ← CORD_rot_eq]
    have hcc : circleCard p = p - 1 := by simp [circleCard, h]
    rw [hcc]
    calc rot p ^ (p - 1) = rot p ^ (p - 1) * (rot p * CORD_rotT p) := by
          rw [CORD_rot_mul_rotT hp h5, mul_one]
      _ = rot p ^ (p - 1 + 1) * CORD_rotT p := by rw [pow_succ, mul_assoc]
      _ = 1 := by rw [Nat.sub_add_cancel hp1.le, hpow, CORD_rot_mul_rotT hp h5]
  · have hpow : rot p ^ p = CORD_rotT p := by
      rw [CORD_rot_pow_p hp, CORD_J_pow_three p p h, ← CORD_rotT_eq]
    have hcc : circleCard p = p + 1 := by simp [circleCard, h]
    rw [hcc, pow_succ, hpow, CORD_rotT_mul_rot hp h5]

lemma CORD_circleCard_pos {p : ℕ} (hp : p.Prime) : 0 < circleCard p := by
  have := hp.two_le
  unfold circleCard
  split_ifs <;> omega

end CircleArtin
