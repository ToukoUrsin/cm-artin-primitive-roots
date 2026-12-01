/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LCALC, part A (port of `PiArtin/W/CALCA.lean` to the parameters `(P, Q)`, 1 December 2026): casts of
`D = disc P Q`, `V = vv P Q`, the non-vanishing facts from `NonDeg P Q` in characteristic zero, the
Lucas sequences as power sums, and the powers of `c + s e` for `s² = D`.

* `α^n + β^n = V_n` and `α^n - β^n = (α - β) U_n` for `α + β = P`, `α β = Q` in any commutative
  ring (`LCALC_lucasV_eq`, `LCALC_lucasU_eq`); this replaces `gaussPow` of the special case;
* `(c ± s e)^j = c_j ± s e_j` for `s² = D`, `(c_j, e_j) = LCALC_cs D c e j` (the special case used
  `CircleArtin.CCALC_cs`, which is the case `D = -1`).

The clauses `ℓ ∤ A_j, B_j` of the special case are gone (no Eisenstein argument any more).
The Dickson identities are those of `CircleArtin/W/CCALCA.lean` (they have no parameters).
-/
import LucasArtin.Interfaces
import CircleArtin.W.CCALCC

open Polynomial

namespace LucasArtin

section ring

variable {R : Type*} [CommRing R]

theorem LCALC_cast_disc (P Q : ℤ) : ((disc P Q : ℤ) : R) = (P : R) ^ 2 - 4 * (Q : R) := by
  simp [disc]

theorem LCALC_cast_vv (P Q : ℤ) : ((vv P Q : ℤ) : R) = (P : R) ^ 2 - 2 * (Q : R) := by
  simp [vv]

theorem LCALC_lucasU_add_two (P Q : ℤ) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := by
  rw [lucasU]

theorem LCALC_lucasV_add_two (P Q : ℤ) (n : ℕ) :
    lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := by
  rw [lucasV]

/-- `α^n + β^n = V_n` and `α^n - β^n = (α - β) U_n`, for `n` and `n + 1`. -/
theorem LCALC_lucas_pow (P Q : ℤ) (α β : R) (hs : α + β = (P : R)) (hp : α * β = (Q : R)) :
    ∀ n, (α ^ n + β ^ n = ((lucasV P Q n : ℤ) : R) ∧
        α ^ n - β ^ n = (α - β) * ((lucasU P Q n : ℤ) : R)) ∧
      (α ^ (n + 1) + β ^ (n + 1) = ((lucasV P Q (n + 1) : ℤ) : R) ∧
        α ^ (n + 1) - β ^ (n + 1) = (α - β) * ((lucasU P Q (n + 1) : ℤ) : R))
  | 0 => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [lucasV, pow_zero, Int.cast_ofNat]; norm_num
    · simp only [lucasU, pow_zero, sub_self, Int.cast_zero, mul_zero]
    · simp only [lucasV, zero_add, pow_one, hs]
    · simp only [lucasU, zero_add, pow_one, Int.cast_one, mul_one]
  | n + 1 => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := LCALC_lucas_pow P Q α β hs hp n
    refine ⟨⟨h3, h4⟩, ?_, ?_⟩
    · rw [LCALC_lucasV_add_two]
      push_cast
      linear_combination (α + β) * h3 - (α * β) * h1 + ((lucasV P Q (n + 1) : ℤ) : R) * hs -
        ((lucasV P Q n : ℤ) : R) * hp
    · rw [LCALC_lucasU_add_two]
      push_cast
      linear_combination (α + β) * h4 - (α * β) * h2 +
        (α - β) * ((lucasU P Q (n + 1) : ℤ) : R) * hs - (α - β) * ((lucasU P Q n : ℤ) : R) * hp

theorem LCALC_lucasV_eq (P Q : ℤ) (α β : R) (hs : α + β = (P : R)) (hp : α * β = (Q : R)) (n : ℕ) :
    α ^ n + β ^ n = ((lucasV P Q n : ℤ) : R) := (LCALC_lucas_pow P Q α β hs hp n).1.1

theorem LCALC_lucasU_eq (P Q : ℤ) (α β : R) (hs : α + β = (P : R)) (hp : α * β = (Q : R)) (n : ℕ) :
    α ^ n - β ^ n = (α - β) * ((lucasU P Q n : ℤ) : R) := (LCALC_lucas_pow P Q α β hs hp n).1.2

end ring

/-! ## Non-vanishing in characteristic zero -/

theorem LCALC_Q_pos {P Q : ℤ} (h : NonDeg P Q) : 0 < Q := by
  have h1 := h.1
  nlinarith [sq_nonneg P]

theorem LCALC_P_ne {P Q : ℤ} (h : NonDeg P Q) (K : Type*) [Field K] [CharZero K] : (P : K) ≠ 0 :=
  Int.cast_ne_zero.mpr h.2.1

theorem LCALC_Q_ne {P Q : ℤ} (h : NonDeg P Q) (K : Type*) [Field K] [CharZero K] : (Q : K) ≠ 0 :=
  Int.cast_ne_zero.mpr (LCALC_Q_pos h).ne'

theorem LCALC_D_ne {P Q : ℤ} (h : NonDeg P Q) (K : Type*) [Field K] [CharZero K] :
    (P : K) ^ 2 - 4 * (Q : K) ≠ 0 := by
  have h1 : P ^ 2 - 4 * Q ≠ 0 := by
    have := h.1
    intro h0
    linarith
  have h2 := (Int.cast_ne_zero (α := K)).mpr h1
  push_cast at h2
  exact h2

section field

variable {K : Type*} [Field K]

/-- `(c_j, e_j)` with `(c + s e)^j = c_j + s e_j` for `s² = D`. -/
def LCALC_cs (D c e : K) : ℕ → K × K
  | 0 => (1, 0)
  | j + 1 => ((LCALC_cs D c e j).1 * c + D * (LCALC_cs D c e j).2 * e,
      (LCALC_cs D c e j).1 * e + (LCALC_cs D c e j).2 * c)

theorem LCALC_cs_succ (D c e : K) (j : ℕ) :
    LCALC_cs D c e (j + 1) = ((LCALC_cs D c e j).1 * c + D * (LCALC_cs D c e j).2 * e,
      (LCALC_cs D c e j).1 * e + (LCALC_cs D c e j).2 * c) := by
  rw [LCALC_cs]

theorem LCALC_cs_add (s D c e : K) (hs : s ^ 2 = D) :
    ∀ j, (c + s * e) ^ j = (LCALC_cs D c e j).1 + s * (LCALC_cs D c e j).2
  | 0 => by simp [LCALC_cs]
  | j + 1 => by
    rw [pow_succ, LCALC_cs_add s D c e hs j, LCALC_cs_succ]
    dsimp only
    linear_combination ((LCALC_cs D c e j).2 * e) * hs

theorem LCALC_cs_sub (s D c e : K) (hs : s ^ 2 = D) :
    ∀ j, (c - s * e) ^ j = (LCALC_cs D c e j).1 - s * (LCALC_cs D c e j).2
  | 0 => by simp [LCALC_cs]
  | j + 1 => by
    rw [pow_succ, LCALC_cs_sub s D c e hs j, LCALC_cs_succ]
    dsimp only
    linear_combination ((LCALC_cs D c e j).2 * e) * hs

theorem LCALC_cs_map {K' : Type*} [Field K'] (φ : K →+* K') (D c e : K) :
    ∀ j, (LCALC_cs (φ D) (φ c) (φ e) j).1 = φ (LCALC_cs D c e j).1 ∧
      (LCALC_cs (φ D) (φ c) (φ e) j).2 = φ (LCALC_cs D c e j).2
  | 0 => by simp [LCALC_cs]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := LCALC_cs_map φ D c e j
    rw [LCALC_cs_succ, LCALC_cs_succ]
    dsimp only
    rw [h1, h2]
    simp only [map_add, map_mul, and_self]

theorem LCALC_cs_mem (S : Subfield K) (D c e : K) (hD : D ∈ S) (hc : c ∈ S) (he : e ∈ S) :
    ∀ j, (LCALC_cs D c e j).1 ∈ S ∧ (LCALC_cs D c e j).2 ∈ S
  | 0 => by
    simp only [LCALC_cs]
    exact ⟨S.one_mem, S.zero_mem⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := LCALC_cs_mem S D c e hD hc he j
    rw [LCALC_cs_succ]
    exact ⟨S.add_mem (S.mul_mem h1 hc) (S.mul_mem (S.mul_mem hD h2) he),
      S.add_mem (S.mul_mem h1 he) (S.mul_mem h2 hc)⟩

end field

end LucasArtin

#print axioms LucasArtin.LCALC_lucas_pow
#print axioms LucasArtin.LCALC_cs_mem
