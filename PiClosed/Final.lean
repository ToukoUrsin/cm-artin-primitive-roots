/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Part LFINAL (NEW, 1 December 2026): the closed form of the densities of PiArtin, every piece of
PiClosed/ plugged in.

For integers m, n with ℓ = m² + n² an odd prime, a = (m + n i)/(m - n i):
* the rational point ((m² - n²)/ℓ, 2mn/ℓ) of the circle generates the group of 𝔽_p-points of the
  circle for a set of primes p of density A (1 + 1/(ℓ² - ℓ - 1));
* a is a primitive root modulo p for a set of primes p of density A (1 + 1/(ℓ² - ℓ - 1))/2;
A = ∏_q (1 - 1/(q (q - 1))) Artin's constant (`ArtinPrimitiveRootsConjecture.ArtinConstant`).
For (m, n) = (2, 1): the point (3/5, 4/5) has density (20/19) A and (3 + 4i)/5 density (10/19) A.

Axioms: as PiArtin/Final.lean (the circle theorems use only
LiteratureERH.totallyReal_poleRemovedZeta, the primitive root theorems only
LiteratureERH.centralConj_poleRemovedZeta).
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import PiArtin.Final
import PiClosed.Interfaces
import PiClosed.W.NOPOW
import PiClosed.W.SQRT
import PiClosed.W.KUM
import PiClosed.W.TWICE
import PiClosed.W.EUL

open Filter Finset Polynomial
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace PiClosed

open PiArtin

noncomputable section
open scoped Classical

/-! ## The exact degrees -/

theorem gaussDegreeExact (m n : ℤ) (h : PiArtin.Good m n) : GaussDegreeExact m n :=
  gaussDegreeAssembly m n h (noOddRoot m n h) (sqrtIff m n h)

theorem circleDegreeExact (m n : ℤ) (h : PiArtin.Good m n) : CircleDegreeExact m n := by
  intro k hk
  have h1 := gaussDegreeExact m n h k hk
  rw [gaussDegreeTwice m n h k hk.ne_zero, mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1

/-! ## The closed forms -/

/-- **The density of `PiArtin.pi_circle_artin` in closed form.**  Let m, n be integers with
ℓ = m² + n² an odd prime.  `PiArtin.CircleSet m n` is the set of the primes p for which the rotation
by the rational point ((m² - n²)/ℓ, 2mn/ℓ) of the circle x² + y² = 1, as a matrix over 𝔽_p, has order
p - (-1/p) (p - 1 if p ≡ 1 mod 4, else p + 1: the number of 𝔽_p-points of the circle), i.e. the point
generates the group of 𝔽_p-points of the circle (see `pi_circle_closed'` for the set written out).
Its natural density in the primes is A (1 + 1/(ℓ² - ℓ - 1)), where
A = `ArtinConstant` = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) is Artin's constant. -/
theorem pi_circle_closed (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    (PiArtin.CircleSet m n).HasDensity
      (ArtinConstant *
        (1 + 1 / (((m ^ 2 + n ^ 2 : ℤ) : ℝ) ^ 2 - ((m ^ 2 + n ^ 2 : ℤ) : ℝ) - 1)))
      {p | p.Prime} :=
  circleClosed m n ⟨hℓ, h2⟩ (circleDegreeExact m n ⟨hℓ, h2⟩)
    (circleMain m n ⟨hℓ, h2⟩ (circlePieces m n ⟨hℓ, h2⟩))

/-- `pi_circle_closed` with the set written out (as in `PiArtin.pi_circle_artin`): the primes p such
that every point (x, y) of the circle over 𝔽_p, as the rotation matrix [x, -y; y, x], is a power of
the rotation by ((m² - n²)/ℓ, 2mn/ℓ), ℓ = m² + n² an odd prime, have the natural density
A (1 + 1/(ℓ² - ℓ - 1)) in the primes, A = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) Artin's
constant. -/
theorem pi_circle_closed' (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ,
        (!![((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            -(((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹);
            ((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            ((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ).HasDensity
      (ArtinConstant *
        (1 + 1 / (((m ^ 2 + n ^ 2 : ℤ) : ℝ) ^ 2 - ((m ^ 2 + n ^ 2 : ℤ) : ℝ) - 1)))
      {p | p.Prime} := by
  have hset : ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ,
        (!![((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            -(((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹);
            ((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            ((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ) = CircleSet m n := by
    ext p
    exact (circleSetIff m n ⟨hℓ, h2⟩ p).symm
  rw [hset]
  exact pi_circle_closed m n hℓ h2

/-- **The density of `PiArtin.pi_artin` in closed form.**  Let m, n be integers with ℓ = m² + n² an
odd prime.  `PiArtin.GaussSet m n` is the set of the primes p such that (m + n ι)/(m - n ι) is a
primitive root modulo p for a square root ι of -1 modulo p (see `pi_gauss_closed'` for the set
written out).  Its natural density in the primes is A (1 + 1/(ℓ² - ℓ - 1))/2, where
A = `ArtinConstant` = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) is Artin's constant. -/
theorem pi_gauss_closed (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    (PiArtin.GaussSet m n).HasDensity
      (ArtinConstant *
        (1 + 1 / (((m ^ 2 + n ^ 2 : ℤ) : ℝ) ^ 2 - ((m ^ 2 + n ^ 2 : ℤ) : ℝ) - 1)) / 2)
      {p | p.Prime} :=
  gaussClosed m n ⟨hℓ, h2⟩ (gaussDegreeExact m n ⟨hℓ, h2⟩)
    (gaussMain m n ⟨hℓ, h2⟩ (gaussPieces m n ⟨hℓ, h2⟩))

/-- `pi_gauss_closed` with the set written out (as in `PiArtin.pi_artin`): for ℓ = m² + n² an odd
prime, the primes p such that (m + n ι)/(m - n ι) is a primitive root modulo p, for a square root ι
of -1 modulo p, have the natural density A (1 + 1/(ℓ² - ℓ - 1))/2 in the primes,
A = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) Artin's constant. -/
theorem pi_gauss_closed' (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf (((m : ZMod p) + (n : ZMod p) * ι) * ((m : ZMod p) - (n : ZMod p) * ι)⁻¹) = p - 1} :
        Set ℕ).HasDensity
      (ArtinConstant *
        (1 + 1 / (((m ^ 2 + n ^ 2 : ℤ) : ℝ) ^ 2 - ((m ^ 2 + n ^ 2 : ℤ) : ℝ) - 1)) / 2)
      {p | p.Prime} :=
  pi_gauss_closed m n hℓ h2

/-! ## The case (m, n) = (2, 1): the point (3/5, 4/5) and the number (3 + 4i)/5 -/

theorem LFINAL_good_two_one : PiArtin.Good 2 1 := by
  refine ⟨?_, by norm_num⟩
  norm_num

theorem LFINAL_closedDensity_two_one : closedDensity 2 1 = 20 / 19 * ArtinConstant := by
  unfold closedDensity PiArtin.ell
  norm_num
  ring

theorem LFINAL_rot_two_one (p : ℕ) : PiArtin.rot 2 1 p = CircleArtin.rot p := by
  unfold PiArtin.rot CircleArtin.rot PiArtin.reA PiArtin.imB PiArtin.ell
  norm_num

theorem LFINAL_circleSet_two_one : PiArtin.CircleSet 2 1 = CircleArtin.CircleSet := by
  ext p
  show (p.Prime ∧ orderOf (PiArtin.rot 2 1 p) = CircleArtin.circleCard p) ↔
    (p.Prime ∧ orderOf (CircleArtin.rot p) = CircleArtin.circleCard p)
  rw [LFINAL_rot_two_one]

/-- **The point (3/5, 4/5) generates the circle modulo p for a set of primes of density (20/19) A**,
A = `ArtinConstant` = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) Artin's constant.
`CircleArtin.CircleSet` is the set of the primes p for which the rotation by (3/5, 4/5), as a matrix
over 𝔽_p, has order p - (-1/p), the number of 𝔽_p-points of the circle x² + y² = 1 (the set of
`CircleArtin.circle_artin`; written out in `circle_three_five_closed'`). -/
theorem circle_three_five_closed :
    CircleArtin.CircleSet.HasDensity (20 / 19 * ArtinConstant) {p | p.Prime} := by
  have h := circleClosed 2 1 LFINAL_good_two_one (circleDegreeExact 2 1 LFINAL_good_two_one)
    (circleMain 2 1 LFINAL_good_two_one (circlePieces 2 1 LFINAL_good_two_one))
  rwa [LFINAL_closedDensity_two_one, LFINAL_circleSet_two_one] at h

/-- `circle_three_five_closed` with the set written out (the set of `CircleArtin.circle_artin'`):
the primes p such that every solution (x, y) of x² + y² = 1 in 𝔽_p is a multiple of the point
(3/5, 4/5) (its rotation matrix is a power of the rotation by (3/5, 4/5)) have the natural density
(20/19) A in the primes, A = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) Artin's constant. -/
theorem circle_three_five_closed' :
    ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 →
        ∃ j : ℕ, (!![3 * (5 : ZMod p)⁻¹, -(4 * (5 : ZMod p)⁻¹);
          4 * (5 : ZMod p)⁻¹, 3 * (5 : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ).HasDensity
      (20 / 19 * ArtinConstant) {p | p.Prime} := by
  have hset : ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 →
        ∃ j : ℕ, (!![3 * (5 : ZMod p)⁻¹, -(4 * (5 : ZMod p)⁻¹);
          4 * (5 : ZMod p)⁻¹, 3 * (5 : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ) =
      CircleArtin.CircleSet := by
    ext p
    exact (CircleArtin.circleSet_iff CircleArtin.circleCardSpec p).symm
  rw [hset]
  exact circle_three_five_closed

/-- **(3 + 4i)/5 = (2 + i)/(2 - i) is a primitive root modulo p for a set of primes of density
(10/19) A**, A = `ArtinConstant` = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) Artin's constant: the
primes p such that (2 + ι)/(2 - ι) is a primitive root modulo p, for a square root ι of -1 modulo p,
have the natural density (10/19) A in the primes. -/
theorem gauss_two_one_closed :
    ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf ((2 + ι) * (2 - ι)⁻¹) = p - 1} : Set ℕ).HasDensity
      (10 / 19 * ArtinConstant) {p | p.Prime} := by
  have h := gaussClosed 2 1 LFINAL_good_two_one (gaussDegreeExact 2 1 LFINAL_good_two_one)
    (gaussMain 2 1 LFINAL_good_two_one (gaussPieces 2 1 LFINAL_good_two_one))
  have e : closedDensity 2 1 / 2 = 10 / 19 * ArtinConstant := by
    rw [LFINAL_closedDensity_two_one]
    ring
  rw [e] at h
  have hset : ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf ((2 + ι) * (2 - ι)⁻¹) = p - 1} : Set ℕ) = PiArtin.GaussSet 2 1 := by
    ext p
    show (p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧ orderOf ((2 + ι) * (2 - ι)⁻¹) = p - 1) ↔
      (p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf ((((2 : ℤ) : ZMod p) + ((1 : ℤ) : ZMod p) * ι) *
          (((2 : ℤ) : ZMod p) - ((1 : ℤ) : ZMod p) * ι)⁻¹) = p - 1)
    simp only [Int.cast_ofNat, Int.cast_one, one_mul]
  rw [hset]
  exact h

/-- The same for the set of `CircleArtin.gauss_artin`: the primes p such that (3 + 4ι)/5 is a
primitive root modulo p, for a square root ι of -1 modulo p, have the natural density (10/19) A in
the primes, A = ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1))) Artin's constant.  (For p > 5 and ι² = -1,
(2 + ι)/(2 - ι) = (3 + 4ι)/5 in 𝔽_p.) -/
theorem gauss_three_five_closed :
    ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) = p - 1} : Set ℕ).HasDensity
      (10 / 19 * ArtinConstant) {p | p.Prime} := by
  have h := gauss_two_one_closed
  have key : ∀ p : ℕ, p.Prime → 5 < p → ∀ ι : ZMod p, ι ^ 2 = -1 →
      (2 + ι) * (2 - ι)⁻¹ = (3 + 4 * ι) * (5 : ZMod p)⁻¹ := by
    intro p hp h5 ι hι
    have : Fact p.Prime := ⟨hp⟩
    have h5' : (5 : ZMod p) ≠ 0 := by
      intro h0
      have h1 : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at h1
      exact absurd (Nat.le_of_dvd (by norm_num) h1) (not_le.mpr h5)
    have hprod : (2 - ι) * (2 + ι) = 5 := by linear_combination -hι
    have hne : (2 - ι) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact h5' hprod.symm
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hne h5']
    linear_combination 4 * hι
  rw [PiArtin.PSPLIT_density_iff _ (fun p => ∃ ι : ZMod p, ι ^ 2 = -1 ∧
    orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) = p - 1) 5 ?_] at h
  · rw [PiArtin.PSPLIT_density_iff _ (fun p => ∃ ι : ZMod p, ι ^ 2 = -1 ∧
      orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) = p - 1) 0 ?_]
    · exact h
    · intro p hp _
      exact ⟨fun H => H.2, fun H => ⟨hp, H⟩⟩
  · intro p hp h5
    constructor
    · rintro ⟨-, ι, hι, ho⟩
      exact ⟨ι, hι, by rw [← key p hp h5 ι hι]; exact ho⟩
    · rintro ⟨ι, hι, ho⟩
      exact ⟨hp, ι, hι, by rw [key p hp h5 ι hι]; exact ho⟩

end

end PiClosed

#print axioms PiClosed.circleDegreeExact
#print axioms PiClosed.pi_circle_closed
#print axioms PiClosed.pi_circle_closed'
#print axioms PiClosed.pi_gauss_closed
#print axioms PiClosed.pi_gauss_closed'
#print axioms PiClosed.circle_three_five_closed
#print axioms PiClosed.circle_three_five_closed'
#print axioms PiClosed.gauss_two_one_closed
#print axioms PiClosed.gauss_three_five_closed
