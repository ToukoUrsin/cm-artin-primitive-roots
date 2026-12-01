/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

PiClosed: the closed form (Euler product with correction factor) of the densities of PiArtin.
Definitions and the named statements (as `Prop`s) of every piece.  For `m² + n² = ℓ` an odd prime,
`a = (m + n i)/(m - n i)`, `K_k = ℚ(i, ζ_k, a^(1/k))` (`PiArtin.GaussField m n k`), `M_k` its maximal
real subfield (`PiArtin.CircleField m n k`) and squarefree `k`:
  `[K_k : ℚ] = 2 k φ(k) / ε`,  `[M_k : ℚ] = k φ(k) / ε`,  `ε = 2` if `2ℓ ∣ k`, else `1`,
because `a` is not a `q`-th power in `ℚ(i, ζ_k)` for odd primes `q`, and `√a = ±(m + n i)/√ℓ` lies in
`ℚ(i, ζ_k)` iff `ℓ ∣ k`.  Hence the densities are `A (1 + 1/(ℓ² - ℓ - 1))` (circle) and half of it
(primitive roots), `A` Artin's constant.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import PiArtin.Interfaces

open Filter Finset Polynomial
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace PiClosed

open PiArtin

noncomputable section
open scoped Classical

/-! ## Cyclotomic facts about `a = (m + n i)/(m - n i)` -/

/-- `a` is not a `q`-th power in any cyclotomic field containing `i` (`q` an odd prime).
`I` is either square root of `-1`; the equation says `y ^ q = (m + n I)/(m - n I)`. -/
def NoOddRoot (m n : ℤ) : Prop :=
  ∀ (q N : ℕ), q.Prime → q ≠ 2 → N ≠ 0 →
    ∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {N} ℚ K] (I : K), I ^ 2 = -1 →
      ¬ ∃ y : K, y ^ q * ((m : K) - (n : K) * I) = (m : K) + (n : K) * I

/-- `a` is a square in `ℚ(i, ζ_k) = ℚ(ζ_lcm(4,k))`, `k` squarefree, iff `ℓ ∣ k`. -/
def SqrtIff (m n : ℤ) : Prop :=
  ∀ (k : ℕ), Squarefree k →
    ∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {Nat.lcm 4 k} ℚ K] (I : K), I ^ 2 = -1 →
      ((∃ y : K, y ^ 2 * ((m : K) - (n : K) * I) = (m : K) + (n : K) * I) ↔ ell m n ∣ (k : ℤ))

/-! ## Exact degrees -/

/-- `[K_k : ℚ] ε = 2 k φ(k)` for squarefree `k`, `ε = 2` iff `2 ∣ k` and `ℓ ∣ k`
(`Artin.entangled ℓ k` is `2 ∣ k ∧ ℓ ≡ 1 [ZMOD 4] ∧ ℓ ∣ k`, and `ℓ ≡ 1 mod 4` always here). -/
def GaussDegreeExact (m n : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    Module.finrank ℚ (GaussField m n k) * (if Artin.entangled (ell m n) k then 2 else 1) =
      2 * (k * Nat.totient k)

def GaussDegreeAssembly (m n : ℤ) : Prop := NoOddRoot m n → SqrtIff m n → GaussDegreeExact m n

/-- `K_k = M_k(i)` and `M_k` is real: `[K_k : ℚ] = 2 [M_k : ℚ]`, every `k ≠ 0`. -/
def GaussDegreeTwice (m n : ℤ) : Prop :=
  ∀ k : ℕ, k ≠ 0 →
    Module.finrank ℚ (GaussField m n k) = 2 * Module.finrank ℚ (CircleField m n k)

def CircleDegreeExact (m n : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    Module.finrank ℚ (CircleField m n k) * (if Artin.entangled (ell m n) k then 2 else 1) =
      k * Nat.totient k

/-! ## The closed form -/

/-- `A (1 + 1/(ℓ² - ℓ - 1))`, `A` Artin's constant. -/
def closedDensity (m n : ℤ) : ℝ :=
  ArtinConstant * (1 + 1 / ((ell m n : ℝ) ^ 2 - (ell m n : ℝ) - 1))

/-- The value of the library's Euler product at `h = 1`, `s = ℓ`. -/
def HooleyValue (m n : ℤ) : Prop := Artin.hooleyDensity 1 (ell m n) = closedDensity m n

/-- The level sums of `PiArtin.CircleArtinStatement` converge to the Euler product. -/
def CircleLevelLimit (m n : ℤ) : Prop :=
  CircleDegreeExact m n →
    Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
      (-1 : ℝ) ^ #T / (Module.finrank ℚ (CircleField m n (∏ q ∈ T, q)) : ℝ)) atTop
      (𝓝 (closedDensity m n))

def GaussLevelLimit (m n : ℤ) : Prop :=
  GaussDegreeExact m n →
    Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
      (-1 : ℝ) ^ #T / (Module.finrank ℚ (GaussField m n (∏ q ∈ T, q)) : ℝ)) atTop
      (𝓝 (closedDensity m n / 2))

/-- Closed form of the density of `PiArtin.pi_circle_artin`. -/
def CircleClosed (m n : ℤ) : Prop :=
  CircleDegreeExact m n → CircleArtinStatement m n →
    (CircleSet m n).HasDensity (closedDensity m n) {p | p.Prime}

/-- Closed form of the density of `PiArtin.pi_artin`. -/
def GaussClosed (m n : ℤ) : Prop :=
  GaussDegreeExact m n → GaussArtinStatement m n →
    (GaussSet m n).HasDensity (closedDensity m n / 2) {p | p.Prime}

end

end PiClosed
