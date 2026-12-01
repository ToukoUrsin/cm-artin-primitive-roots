/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

EUL (part DEUL, 1 December 2026): the Euler-product side of the closed form of the PiArtin densities.
`PiClosed.hooleyValue`: `Artin.hooleyDensity 1 ℓ = A (1 + 1/(ℓ² - ℓ - 1))`;
`PiClosed.circleLevelLimit`, `PiClosed.gaussLevelLimit`: under the exact degrees the level sums of
`PiArtin.CircleArtinStatement` / `GaussArtinStatement` are those of `Artin.eulerLimit` at `h = 1`,
`s = ℓ` (resp. half of them); `PiClosed.circleClosed`, `PiClosed.gaussClosed`: uniqueness of limits.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.EUID
import ArtinPrimitiveRoots.W.EULIM
import ArtinPrimitiveRoots.W.KSIEVE
import PiArtin.Interfaces
import PiArtin.W.DEGA
import PiClosed.Interfaces

open Filter Finset
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace PiClosed

open PiArtin

/-! ### Facts about `ℓ` -/

/-- An odd prime sum of two squares is `1` modulo `4`. -/
theorem DEUL_ell_modEq (m n : ℤ) (h : Good m n) : ell m n ≡ 1 [ZMOD 4] := by
  have hpos := PDEG_ell_pos m n h
  have hne : ell m n ≠ 2 := h.2
  have hpr : (ell m n).natAbs.Prime := h.1
  have heven : ∀ c : ℤ, ell m n = 2 * c → False := by
    intro c hc
    have hd : 2 ∣ (ell m n).natAbs := by
      rw [hc, Int.natAbs_mul]; exact Dvd.intro _ rfl
    have h2 : (ell m n).natAbs = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).1 hd).symm
    omega
  rw [Int.modEq_iff_dvd]
  rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩ <;> rcases Int.even_or_odd' n with ⟨b, rfl | rfl⟩
  · exact (heven (2 * a ^ 2 + 2 * b ^ 2) (by unfold ell; ring)).elim
  · exact ⟨-(a ^ 2 + b ^ 2 + b), by unfold ell; ring⟩
  · exact ⟨-(a ^ 2 + a + b ^ 2), by unfold ell; ring⟩
  · exact (heven (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1) (by unfold ell; ring)).elim

theorem DEUL_ell_squarefree (m n : ℤ) (h : Good m n) : Squarefree (ell m n) :=
  (PDEG_ell_prime m n h).squarefree

theorem DEUL_ell_ne_one (m n : ℤ) (h : Good m n) : ell m n ≠ 1 := by
  intro h1
  exact (PDEG_ell_prime m n h).not_isUnit (by rw [h1]; exact isUnit_one)

theorem DEUL_ell_cast (m n : ℤ) (h : Good m n) : (((ell m n).natAbs : ℕ) : ℝ) = (ell m n : ℝ) := by
  rw [Nat.cast_natAbs, abs_of_pos (PDEG_ell_pos m n h)]

theorem DEUL_two_le (m n : ℤ) (h : Good m n) : (2 : ℝ) ≤ (ell m n : ℝ) := by
  rw [← DEUL_ell_cast m n h]
  exact_mod_cast (h.1 : (ell m n).natAbs.Prime).two_le

/-! ### The value of the Euler product -/

theorem hooleyValue (m n : ℤ) (h : Good m n) : HooleyValue m n := by
  unfold HooleyValue Artin.hooleyDensity closedDensity
  have hx := DEUL_two_le m n h
  have hA : ∏' q : Nat.Primes, (1 - Artin.localFactor 1 q) = ArtinConstant := by
    rw [Artin.EUID_tprod 1 one_ne_zero]
    simp [powCorrectionFactor]
  have hpr : (ell m n).natAbs.Prime := h.1
  rw [if_pos (DEUL_ell_modEq m n h), hA, hpr.primeFactors, Finset.prod_singleton]
  unfold Artin.localFactor
  rw [Nat.gcd_one_right, Nat.cast_one, DEUL_ell_cast m n h, Artin.EUID_algD _ hx]
  rw [show 1 + (ell m n : ℝ) - (ell m n : ℝ) ^ 2 = -((ell m n : ℝ) ^ 2 - (ell m n : ℝ) - 1) by ring,
    div_neg, sub_neg_eq_add]

/-! ### The level sums -/

/-- Under the exact degree, `1/[M_k : ℚ]` is the Kummer weight at `h = 1`, `s = ℓ`. -/
theorem DEUL_circle_weight (m n : ℤ) (hD : CircleDegreeExact m n) (k : ℕ) (hk : Squarefree k) :
    ((Module.finrank ℚ (CircleField m n k) : ℕ) : ℝ)⁻¹ = Artin.kummerWeight 1 (ell m n) k := by
  have e := hD k hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
  have hpos : 0 < k * Nat.totient k := Nat.mul_pos hk0 (Nat.totient_pos.2 hk0)
  have hR : (0 : ℝ) < (k : ℝ) * (Nat.totient k : ℝ) := by exact_mod_cast hpos
  unfold Artin.kummerWeight
  rw [Nat.gcd_one_right, Nat.cast_one, one_mul]
  by_cases hent : Artin.entangled (ell m n) k
  · rw [if_pos hent] at e ⊢
    have eR : ((Module.finrank ℚ (CircleField m n k) : ℕ) : ℝ) * 2 =
        (k : ℝ) * (Nat.totient k : ℝ) := by exact_mod_cast e
    have hf : ((Module.finrank ℚ (CircleField m n k) : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at eR; exact hR.ne eR
    rw [← eR]
    field_simp
  · rw [if_neg hent] at e ⊢
    have eR : ((Module.finrank ℚ (CircleField m n k) : ℕ) : ℝ) * 1 =
        (k : ℝ) * (Nat.totient k : ℝ) := by exact_mod_cast e
    rw [← eR, mul_one, one_div]

/-- Under the exact degree, `1/[K_k : ℚ]` is half the Kummer weight at `h = 1`, `s = ℓ`. -/
theorem DEUL_gauss_weight (m n : ℤ) (hD : GaussDegreeExact m n) (k : ℕ) (hk : Squarefree k) :
    ((Module.finrank ℚ (GaussField m n k) : ℕ) : ℝ)⁻¹ = Artin.kummerWeight 1 (ell m n) k / 2 := by
  have e := hD k hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
  have hpos : 0 < k * Nat.totient k := Nat.mul_pos hk0 (Nat.totient_pos.2 hk0)
  have hR : (0 : ℝ) < (k : ℝ) * (Nat.totient k : ℝ) := by exact_mod_cast hpos
  unfold Artin.kummerWeight
  rw [Nat.gcd_one_right, Nat.cast_one, one_mul]
  by_cases hent : Artin.entangled (ell m n) k
  · rw [if_pos hent] at e ⊢
    have eR : ((Module.finrank ℚ (GaussField m n k) : ℕ) : ℝ) * 2 =
        2 * ((k : ℝ) * (Nat.totient k : ℝ)) := by exact_mod_cast e
    have eR' : ((Module.finrank ℚ (GaussField m n k) : ℕ) : ℝ) =
        (k : ℝ) * (Nat.totient k : ℝ) := by linarith
    rw [eR']
    field_simp
  · rw [if_neg hent] at e ⊢
    have eR : ((Module.finrank ℚ (GaussField m n k) : ℕ) : ℝ) * 1 =
        2 * ((k : ℝ) * (Nat.totient k : ℝ)) := by exact_mod_cast e
    rw [mul_one] at eR
    rw [eR]
    field_simp

theorem circleLevelLimit (m n : ℤ) (h : Good m n) : CircleLevelLimit m n := by
  intro hD
  have hlim := Artin.eulerLimit 1 (ell m n) odd_one (DEUL_ell_squarefree m n h)
    (DEUL_ell_ne_one m n h)
  rw [hooleyValue m n h] at hlim
  refine hlim.congr fun y => ?_
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
    (Nat.mem_primesBelow.1 (Finset.mem_powerset.1 hT hq)).2
  rw [div_eq_mul_inv, DEUL_circle_weight m n hD _ (Artin.KSIEVE_sqfree T hTp)]

theorem gaussLevelLimit (m n : ℤ) (h : Good m n) : GaussLevelLimit m n := by
  intro hD
  have hlim := Artin.eulerLimit 1 (ell m n) odd_one (DEUL_ell_squarefree m n h)
    (DEUL_ell_ne_one m n h)
  rw [hooleyValue m n h] at hlim
  refine (hlim.div_const 2).congr fun y => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
    (Nat.mem_primesBelow.1 (Finset.mem_powerset.1 hT hq)).2
  rw [div_eq_mul_inv ((-1 : ℝ) ^ #T), DEUL_gauss_weight m n hD _ (Artin.KSIEVE_sqfree T hTp),
    mul_div_assoc]

/-! ### The closed forms -/

theorem circleClosed (m n : ℤ) (h : Good m n) : CircleClosed m n := by
  rintro hD ⟨δ, -, hlim, hdens⟩
  have e : δ = closedDensity m n := tendsto_nhds_unique hlim (circleLevelLimit m n h hD)
  rwa [e] at hdens

theorem gaussClosed (m n : ℤ) (h : Good m n) : GaussClosed m n := by
  rintro hD ⟨δ, -, hlim, hdens⟩
  have e : δ = closedDensity m n / 2 := tendsto_nhds_unique hlim (gaussLevelLimit m n h hD)
  rwa [e] at hdens

end PiClosed

#print axioms PiClosed.hooleyValue
#print axioms PiClosed.circleLevelLimit
#print axioms PiClosed.gaussLevelLimit
#print axioms PiClosed.circleClosed
#print axioms PiClosed.gaussClosed
