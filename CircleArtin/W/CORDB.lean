/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part CORD, helper file B: the integers \`(3 + 4i)^m = a_m + b_m i\`.  \`b_m ≠ 0\` for \`m ≥ 1\`,
\`|b_m| ≤ 5^m\`, and \`rot p ^ m = 1\` forces \`p ∣ b_m\`.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CORDA
import ArtinPrimitiveRoots.W.ORD

namespace CircleArtin

/-- \`(3 + 4i)^m = (CORD_ab m).1 + (CORD_ab m).2 i\`. -/
def CORD_ab : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => (3 * (CORD_ab m).1 - 4 * (CORD_ab m).2, 4 * (CORD_ab m).1 + 3 * (CORD_ab m).2)

lemma CORD_ab_zero : CORD_ab 0 = (1, 0) := rfl

lemma CORD_ab_succ (m : ℕ) : CORD_ab (m + 1) =
    (3 * (CORD_ab m).1 - 4 * (CORD_ab m).2, 4 * (CORD_ab m).1 + 3 * (CORD_ab m).2) := rfl

/-- \`(a_m, b_m) ≡ (3, 4) mod 5\` for \`m ≥ 1\`. -/
lemma CORD_ab_mod (m : ℕ) : (CORD_ab (m + 1)).1 % 5 = 3 ∧ (CORD_ab (m + 1)).2 % 5 = 4 := by
  induction m with
  | zero => rw [CORD_ab_succ, CORD_ab_zero]; decide
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [CORD_ab_succ (m + 1)]
    constructor
    · show (3 * (CORD_ab (m + 1)).1 - 4 * (CORD_ab (m + 1)).2) % 5 = 3
      omega
    · show (4 * (CORD_ab (m + 1)).1 + 3 * (CORD_ab (m + 1)).2) % 5 = 4
      omega

lemma CORD_ab_norm (m : ℕ) : (CORD_ab m).1 ^ 2 + (CORD_ab m).2 ^ 2 = 25 ^ m := by
  induction m with
  | zero => rw [CORD_ab_zero]; norm_num
  | succ m ih =>
    rw [CORD_ab_succ]
    show (3 * (CORD_ab m).1 - 4 * (CORD_ab m).2) ^ 2 + (4 * (CORD_ab m).1 + 3 * (CORD_ab m).2) ^ 2 =
      25 ^ (m + 1)
    rw [pow_succ]
    linear_combination 25 * ih

lemma CORD_b_ne_zero (m : ℕ) (hm : 1 ≤ m) : (CORD_ab m).2 ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := (CORD_ab_mod k).2
  omega

lemma CORD_b_natAbs_le (m : ℕ) : (CORD_ab m).2.natAbs ≤ 5 ^ m := by
  have h := CORD_ab_norm m
  have h1 : (CORD_ab m).2 ^ 2 ≤ ((5 : ℤ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    nlinarith [sq_nonneg (CORD_ab m).1]
  have h2 : |(CORD_ab m).2| ≤ (5 : ℤ) ^ m := abs_le_of_sq_le_sq h1 (by positivity)
  rw [Int.abs_eq_natAbs] at h2
  exact_mod_cast h2

/-- \`b_m\` has at most \`3 m\` prime factors (\`m ≥ 1\`). -/
lemma CORD_b_card (m : ℕ) (hm : 1 ≤ m) : (CORD_ab m).2.natAbs.primeFactors.card ≤ 3 * m := by
  have h0 : (CORD_ab m).2.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (CORD_b_ne_zero m hm)
  have h1 := Artin.ORD_two_pow_card_primeFactors_le h0
  have h2 : (5 : ℕ) ^ m ≤ 2 ^ (3 * m) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans ((CORD_b_natAbs_le m).trans h2))

lemma CORD_mat_pow (p m : ℕ) :
    (!![3, -4; 4, 3] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ m =
      !![((CORD_ab m).1 : ZMod p), -((CORD_ab m).2 : ZMod p);
         ((CORD_ab m).2 : ZMod p), ((CORD_ab m).1 : ZMod p)] := by
  induction m with
  | zero =>
    rw [pow_zero, Matrix.one_fin_two, CORD_ab_zero]
    simp
  | succ m ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two, CORD_ab_succ]
    push_cast
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- \`rot p ^ m = 1\` forces \`p ∣ b_m\`. -/
lemma CORD_dvd_b {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (m : ℕ) (h : rot p ^ m = 1) :
    (p : ℤ) ∣ (CORD_ab m).2 := by
  have := Fact.mk hp
  have h5' := CORD_five_ne_zero hp h5
  have k : ∀ x : ZMod p, 5 * (x * 5⁻¹) = x := fun x => by field_simp
  have e : (!![3, -4; 4, 3] : Matrix (Fin 2) (Fin 2) (ZMod p)) = (5 : ZMod p) • rot p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, k]
  have h1 := CORD_mat_pow p m
  rw [e, smul_pow, h] at h1
  have h10 := congrFun (congrFun h1 1) 0
  simp at h10
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h10.symm

end CircleArtin
