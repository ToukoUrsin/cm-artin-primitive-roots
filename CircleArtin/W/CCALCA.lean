/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CCALC, part A: Dickson polynomial identities and the integers `gaussPow`.

* `D_n(u + b, a) = u^n + b^n` and `E_n(u + b, a) (u - b) = u^(n+1) - b^(n+1)` for `u b = a`
  (`D = dickson 1`, `E = dickson 2`);
* `D_(n+1)' = (n+1) E_n`;
* `(2 ± ι)^m = A_m ± B_m ι` for `ι² = -1`, `(A_m, B_m) = gaussPow m`, and `5 ∤ A_m, B_m` (`m ≥ 1`).
-/
import CircleArtin.Interfaces

open Polynomial

namespace CircleArtin

section ring

variable {R : Type*} [CommRing R]

/-- `D_n(u + b, a) = u^n + b^n` when `u b = a`. -/
theorem CCALC_dickson_one_eval (a u b : R) (h : u * b = a) :
    ∀ n, (dickson 1 a n).eval (u + b) = u ^ n + b ^ n
  | 0 => by
    simp only [dickson_zero, eval_sub, eval_ofNat, Nat.cast_one, pow_zero]
    norm_num
  | 1 => by simp
  | n + 2 => by
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C,
      CCALC_dickson_one_eval a u b h n, CCALC_dickson_one_eval a u b h (n + 1)]
    subst h
    ring

/-- `E_n(u + b, a) (u - b) = u^(n+1) - b^(n+1)` when `u b = a`. -/
theorem CCALC_dickson_two_eval (a u b : R) (h : u * b = a) :
    ∀ n, (dickson 2 a n).eval (u + b) * (u - b) = u ^ (n + 1) - b ^ (n + 1)
  | 0 => by
    simp only [dickson_zero, eval_sub, eval_ofNat, Nat.cast_ofNat]
    ring
  | 1 => by
    simp only [dickson_one, eval_X]
    ring
  | n + 2 => by
    have h1 := CCALC_dickson_two_eval a u b h n
    have h2 := CCALC_dickson_two_eval a u b h (n + 1)
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C]
    subst h
    linear_combination (u + b) * h2 - (u * b) * h1

/-- `D_(n+2) = E_(n+2) - a E_n`. -/
theorem CCALC_dickson_one_eq (a : R) :
    ∀ n, dickson 1 a (n + 2) = dickson 2 a (n + 2) - C a * dickson 2 a n
  | 0 => by
    simp only [dickson_add_two, dickson_zero, dickson_one, zero_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  | 1 => by
    simp only [dickson_add_two, dickson_zero, dickson_one, zero_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  | n + 2 => by
    have h1 := CCALC_dickson_one_eq a n
    have h2 := CCALC_dickson_one_eq a (n + 1)
    rw [dickson_add_two 1 a (n + 2), h1, show n + 2 + 1 = n + 1 + 2 from rfl, h2,
      dickson_add_two 2 a (n + 2), show n + 2 + 1 = n + 1 + 2 from rfl, dickson_add_two 2 a n]
    ring

/-- `D_(n+1)' = (n+1) E_n`. -/
theorem CCALC_derivative_dickson_one (a : R) :
    ∀ n, derivative (dickson 1 a (n + 1)) = ((n + 1 : ℕ) : R[X]) * dickson 2 a n
  | 0 => by
    simp only [zero_add, dickson_one, derivative_X, dickson_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  | 1 => by
    simp only [dickson_add_two, dickson_zero, dickson_one, zero_add, Nat.cast_one,
      derivative_sub, derivative_mul, derivative_X, derivative_C,
      derivative_ofNat, derivative_one, sub_self, mul_zero, zero_mul, add_zero, sub_zero]
    ring
  | n + 2 => by
    have h1 := CCALC_derivative_dickson_one a n
    have h2 := CCALC_derivative_dickson_one a (n + 1)
    have h3 := CCALC_dickson_one_eq a n
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, dickson_add_two 1 a (n + 1), derivative_sub,
      derivative_mul, derivative_mul, derivative_X, derivative_C, h1, h2, h3,
      dickson_add_two 2 a n]
    push_cast
    ring

/-- `aeval` of a Dickson polynomial as `eval` of the Dickson polynomial over the target. -/
theorem CCALC_aeval_dickson {S : Type*} [CommRing S] [Algebra R S] (k n : ℕ) (c : R) (x : S) :
    aeval x (dickson k c n) = eval x (dickson k (algebraMap R S c) n) := by
  rw [← map_dickson, eval_map_algebraMap]

/-- `(2 + ι)^m = A_m + B_m ι`. -/
theorem CCALC_gaussPow_add (ι : R) (hι : ι ^ 2 = -1) :
    ∀ m, (2 + ι) ^ m = ((gaussPow m).1 : R) + ((gaussPow m).2 : R) * ι
  | 0 => by simp [gaussPow]
  | m + 1 => by
    rw [pow_succ, CCALC_gaussPow_add ι hι m]
    simp only [gaussPow]
    push_cast
    linear_combination ((gaussPow m).2 : R) * hι

/-- `(2 - ι)^m = A_m - B_m ι`. -/
theorem CCALC_gaussPow_sub (ι : R) (hι : ι ^ 2 = -1) :
    ∀ m, (2 - ι) ^ m = ((gaussPow m).1 : R) - ((gaussPow m).2 : R) * ι
  | 0 => by simp [gaussPow]
  | m + 1 => by
    rw [pow_succ, CCALC_gaussPow_sub ι hι m]
    simp only [gaussPow]
    push_cast
    linear_combination ((gaussPow m).2 : R) * hι

end ring

theorem CCALC_gaussPow_succ (m : ℕ) :
    gaussPow (m + 1) =
      (2 * (gaussPow m).1 - (gaussPow m).2, (gaussPow m).1 + 2 * (gaussPow m).2) := by
  rw [gaussPow]

/-- Modulo `5` the pair `gaussPow m` is `(2, 1)` or `(3, 4)` for `m ≥ 1`. -/
theorem CCALC_gaussPow_mod5 :
    ∀ m, ((gaussPow (m + 1)).1 % 5 = 2 ∧ (gaussPow (m + 1)).2 % 5 = 1) ∨
      ((gaussPow (m + 1)).1 % 5 = 3 ∧ (gaussPow (m + 1)).2 % 5 = 4)
  | 0 => by
    left
    simp [gaussPow]
  | m + 1 => by
    have h := CCALC_gaussPow_mod5 m
    rw [CCALC_gaussPow_succ (m + 1)]
    dsimp only
    omega

theorem CCALC_gaussPow_not_dvd (m : ℕ) (hm : 1 ≤ m) :
    ¬ (5 : ℤ) ∣ (gaussPow m).1 ∧ ¬ (5 : ℤ) ∣ (gaussPow m).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := CCALC_gaussPow_mod5 k
  constructor <;> omega

end CircleArtin
