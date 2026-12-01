/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
PCALC, part A (port of `CircleArtin/W/CCALCA.lean` to `π = m + n i`, 30 November 2026): casts of
`ℓ, A, B` and the integers `gaussPow m n j`.

* `(m ± n ι)^j = A_j ± B_j ι` for `ι² = -1`, `(A_j, B_j) = gaussPow m n j`;
* `gaussPow m n (j+1) ≡ (2m)^j (m, n)` modulo `ℓ = m² + n²`, hence `ℓ ∤ A_j, B_j` (`j ≥ 1`).

The Dickson identities are those of `CircleArtin/W/CCALCA.lean` (they have no parameters).
-/
import PiArtin.Basic
import CircleArtin.W.CCALCC

open Polynomial

namespace PiArtin

section ring

variable {R : Type*} [CommRing R]

theorem PCALC_cast_ell (m n : ℤ) : ((ell m n : ℤ) : R) = (m : R) ^ 2 + (n : R) ^ 2 := by
  simp [ell]

theorem PCALC_cast_reA (m n : ℤ) : ((reA m n : ℤ) : R) = (m : R) ^ 2 - (n : R) ^ 2 := by
  simp [reA]

theorem PCALC_cast_imB (m n : ℤ) : ((imB m n : ℤ) : R) = 2 * (m : R) * (n : R) := by
  simp [imB]

theorem PCALC_L_ne {m n : ℤ} (h : Good m n) (R : Type*) [CommRing R] [CharZero R] :
    (m : R) ^ 2 + (n : R) ^ 2 ≠ 0 := by
  have := h.ell_cast_ne_zero R
  rwa [PCALC_cast_ell] at this

theorem PCALC_gaussPow_succ (m n : ℤ) (j : ℕ) :
    gaussPow m n (j + 1) = (m * (gaussPow m n j).1 - n * (gaussPow m n j).2,
      n * (gaussPow m n j).1 + m * (gaussPow m n j).2) := by
  rw [gaussPow]

/-- `(m + n ι)^j = A_j + B_j ι`. -/
theorem PCALC_gaussPow_add (m n : ℤ) (ι : R) (hι : ι ^ 2 = -1) :
    ∀ j, ((m : R) + (n : R) * ι) ^ j =
      ((gaussPow m n j).1 : R) + ((gaussPow m n j).2 : R) * ι
  | 0 => by simp [gaussPow]
  | j + 1 => by
    rw [pow_succ, PCALC_gaussPow_add m n ι hι j, PCALC_gaussPow_succ]
    push_cast
    linear_combination ((gaussPow m n j).2 : R) * (n : R) * hι

/-- `(m - n ι)^j = A_j - B_j ι`. -/
theorem PCALC_gaussPow_sub (m n : ℤ) (ι : R) (hι : ι ^ 2 = -1) :
    ∀ j, ((m : R) - (n : R) * ι) ^ j =
      ((gaussPow m n j).1 : R) - ((gaussPow m n j).2 : R) * ι
  | 0 => by simp [gaussPow]
  | j + 1 => by
    rw [pow_succ, PCALC_gaussPow_sub m n ι hι j, PCALC_gaussPow_succ]
    push_cast
    linear_combination ((gaussPow m n j).2 : R) * (n : R) * hι

end ring

/-- Modulo `ℓ`: `gaussPow m n (j+1) ≡ (2m)^j (m, n)` (as `π² = 2m π - ℓ`). -/
theorem PCALC_gaussPow_mod (m n : ℤ) :
    ∀ j, ell m n ∣ (gaussPow m n (j + 1)).1 - (2 * m) ^ j * m ∧
      ell m n ∣ (gaussPow m n (j + 1)).2 - (2 * m) ^ j * n
  | 0 => by simp [gaussPow]
  | j + 1 => by
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := PCALC_gaussPow_mod m n j
    rw [PCALC_gaussPow_succ m n (j + 1)]
    dsimp only
    rw [ell_def] at hc hd ⊢
    refine ⟨⟨m * c - n * d - (2 * m) ^ j, ?_⟩, ⟨n * c + m * d, ?_⟩⟩
    · linear_combination m * hc - n * hd
    · linear_combination n * hc + m * hd

/-- `ℓ ∤ A_j, B_j` for `j ≥ 1`. -/
theorem PCALC_gaussPow_not_dvd {m n : ℤ} (h : Good m n) (j : ℕ) (hj : 1 ≤ j) :
    ¬ ell m n ∣ (gaussPow m n j).1 ∧ ¬ ell m n ∣ (gaussPow m n j).2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := PCALC_gaussPow_mod m n i
  have hp := h.ell_prime
  have h2m : ¬ ell m n ∣ (2 * m) ^ i := fun hdv =>
    (hp.dvd_or_dvd (hp.dvd_of_dvd_pow hdv)).elim h.ell_not_dvd_two h.ell_not_dvd_m
  constructor
  · rintro ⟨e, he⟩
    have h1 : ell m n ∣ (2 * m) ^ i * m := ⟨e - c, by linear_combination he - hc⟩
    exact (hp.dvd_or_dvd h1).elim h2m h.ell_not_dvd_m
  · rintro ⟨e, he⟩
    have h1 : ell m n ∣ (2 * m) ^ i * n := ⟨e - d, by linear_combination he - hd⟩
    exact (hp.dvd_or_dvd h1).elim h2m h.ell_not_dvd_n

end PiArtin

#print axioms PiArtin.PCALC_gaussPow_not_dvd
