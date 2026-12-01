/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PSPLIT, helper file B (port of CircleArtin/W/CORDB.lean with parameters, 30 November 2026):
the integers `(A + B i)^j = a_j + b_j i`.  `b_j ≠ 0` for `j ≥ 1` (modulo `ℓ`:
`(a_j, b_j) ≡ (2A)^(j-1) (A, B)` and `ℓ ∤ 2AB`), `|b_j| ≤ ℓ^j`, and `rot m n p ^ j = 1` forces
`p ∣ b_j`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.ORDA
import ArtinPrimitiveRoots.W.ORD

namespace PiArtin

/-- `(A + B i)^j = (PSPLIT_ab m n j).1 + (PSPLIT_ab m n j).2 i`. -/
def PSPLIT_ab (m n : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (reA m n * (PSPLIT_ab m n j).1 - imB m n * (PSPLIT_ab m n j).2,
      imB m n * (PSPLIT_ab m n j).1 + reA m n * (PSPLIT_ab m n j).2)

lemma PSPLIT_ab_zero (m n : ℤ) : PSPLIT_ab m n 0 = (1, 0) := rfl

lemma PSPLIT_ab_succ (m n : ℤ) (j : ℕ) : PSPLIT_ab m n (j + 1) =
    (reA m n * (PSPLIT_ab m n j).1 - imB m n * (PSPLIT_ab m n j).2,
      imB m n * (PSPLIT_ab m n j).1 + reA m n * (PSPLIT_ab m n j).2) := rfl

/-- `(a_j, b_j) ≡ (2A)^(j-1) (A, B) mod ℓ` for `j ≥ 1`. -/
lemma PSPLIT_ab_mod (m n : ℤ) (j : ℕ) :
    ell m n ∣ (PSPLIT_ab m n (j + 1)).1 - (2 * reA m n) ^ j * reA m n ∧
    ell m n ∣ (PSPLIT_ab m n (j + 1)).2 - (2 * reA m n) ^ j * imB m n := by
  induction j with
  | zero =>
    rw [PSPLIT_ab_succ, PSPLIT_ab_zero]
    constructor
    · exact ⟨0, by ring⟩
    · exact ⟨0, by ring⟩
  | succ j ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    have hAB := PSPLIT_sq_add_sq m n
    rw [PSPLIT_ab_succ m n (j + 1)]
    constructor
    · refine ⟨reA m n * u - imB m n * v - (2 * reA m n) ^ j * ell m n, ?_⟩
      show reA m n * (PSPLIT_ab m n (j + 1)).1 - imB m n * (PSPLIT_ab m n (j + 1)).2 -
        (2 * reA m n) ^ (j + 1) * reA m n = _
      rw [pow_succ]
      linear_combination reA m n * hu - imB m n * hv - (2 * reA m n) ^ j * hAB
    · refine ⟨imB m n * u + reA m n * v, ?_⟩
      show imB m n * (PSPLIT_ab m n (j + 1)).1 + reA m n * (PSPLIT_ab m n (j + 1)).2 -
        (2 * reA m n) ^ (j + 1) * imB m n = _
      rw [pow_succ]
      linear_combination imB m n * hu + reA m n * hv

lemma PSPLIT_ab_norm (m n : ℤ) (j : ℕ) :
    (PSPLIT_ab m n j).1 ^ 2 + (PSPLIT_ab m n j).2 ^ 2 = (ell m n ^ 2) ^ j := by
  induction j with
  | zero => rw [PSPLIT_ab_zero]; norm_num
  | succ j ih =>
    rw [PSPLIT_ab_succ]
    show (reA m n * (PSPLIT_ab m n j).1 - imB m n * (PSPLIT_ab m n j).2) ^ 2 +
      (imB m n * (PSPLIT_ab m n j).1 + reA m n * (PSPLIT_ab m n j).2) ^ 2 = (ell m n ^ 2) ^ (j + 1)
    rw [pow_succ]
    linear_combination (reA m n ^ 2 + imB m n ^ 2) * ih + (ell m n ^ 2) ^ j * PSPLIT_sq_add_sq m n

lemma PSPLIT_b_ne_zero {m n : ℤ} (h : Good m n) (j : ℕ) (hj : 1 ≤ j) :
    (PSPLIT_ab m n j).2 ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  intro h0
  have hl := PSPLIT_prime_ell h
  have h1 := (PSPLIT_ab_mod m n k).2
  rw [h0, zero_sub, dvd_neg] at h1
  rcases hl.dvd_or_dvd h1 with h2 | h2
  · rcases hl.dvd_or_dvd (hl.dvd_of_dvd_pow h2) with h3 | h3
    · exact PSPLIT_not_dvd_two h h3
    · exact PSPLIT_not_dvd_A h h3
  · exact PSPLIT_not_dvd_B h h2

lemma PSPLIT_b_natAbs_le (m n : ℤ) (j : ℕ) :
    (PSPLIT_ab m n j).2.natAbs ≤ (ell m n).natAbs ^ j := by
  have h := PSPLIT_ab_norm m n j
  have h1 : (PSPLIT_ab m n j).2 ^ 2 ≤ (ell m n ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [sq_nonneg (PSPLIT_ab m n j).1]
  have h2 : |(PSPLIT_ab m n j).2| ≤ ell m n ^ j :=
    abs_le_of_sq_le_sq h1 (pow_nonneg (PSPLIT_ell_nonneg m n) j)
  rw [Int.abs_eq_natAbs, ← PSPLIT_ell_natAbs m n] at h2
  exact_mod_cast h2

/-- `b_j` has at most `ℓ j` prime factors (`j ≥ 1`). -/
lemma PSPLIT_b_card {m n : ℤ} (h : Good m n) (j : ℕ) (hj : 1 ≤ j) :
    (PSPLIT_ab m n j).2.natAbs.primeFactors.card ≤ (ell m n).natAbs * j := by
  have h0 : (PSPLIT_ab m n j).2.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (PSPLIT_b_ne_zero h j hj)
  have h1 := Artin.ORD_two_pow_card_primeFactors_le h0
  have h2 : (ell m n).natAbs ^ j ≤ 2 ^ ((ell m n).natAbs * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans ((PSPLIT_b_natAbs_le m n j).trans h2))

lemma PSPLIT_mat_pow (m n : ℤ) (p j : ℕ) :
    (!![(reA m n : ZMod p), -(imB m n : ZMod p); (imB m n : ZMod p), (reA m n : ZMod p)] :
        Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j =
      !![((PSPLIT_ab m n j).1 : ZMod p), -((PSPLIT_ab m n j).2 : ZMod p);
         ((PSPLIT_ab m n j).2 : ZMod p), ((PSPLIT_ab m n j).1 : ZMod p)] := by
  induction j with
  | zero =>
    rw [pow_zero, Matrix.one_fin_two, PSPLIT_ab_zero]
    simp
  | succ j ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two, PSPLIT_ab_succ]
    push_cast
    ext i k
    fin_cases i <;> fin_cases k <;> simp <;> ring

/-- `rot m n p ^ j = 1` forces `p ∣ b_j`. -/
lemma PSPLIT_dvd_b {m n : ℤ} {p : ℕ} (hp : p.Prime) (hl : (ell m n : ZMod p) ≠ 0) (j : ℕ)
    (h : rot m n p ^ j = 1) : (p : ℤ) ∣ (PSPLIT_ab m n j).2 := by
  have := Fact.mk hp
  have k : ∀ x : ZMod p, (ell m n : ZMod p) * (x * (ell m n : ZMod p)⁻¹) = x := fun x => by
    field_simp
  have e : (!![(reA m n : ZMod p), -(imB m n : ZMod p); (imB m n : ZMod p), (reA m n : ZMod p)] :
      Matrix (Fin 2) (Fin 2) (ZMod p)) = (ell m n : ZMod p) • rot m n p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, k]
  have h1 := PSPLIT_mat_pow m n p j
  rw [e, smul_pow, h] at h1
  have h10 := congrFun (congrFun h1 1) 0
  simp at h10
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h10.symm

end PiArtin
