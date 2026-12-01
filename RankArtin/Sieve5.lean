/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
The sieve in its general form, used for both theorems of this project.

`i p` is the index of a subgroup of a group of order `n p` attached to the prime `p`
(`n p = p - 1` for the multiplicative group, `n p = p ∓ 1` for the circle).  Inputs: densities for
fixed finite sets of primes (`dens`), a uniform upper bound for single primes `q` with error
`N^θ` (`single`), an order bound with exponent `ρ` (`ord`), where `θ ρ ≤ 1` and `ρ > 1`, and the
middle range `(N^(1-θ) / log⁵ N, N^(1-θ) log N]` (`middle`, from Brun–Titchmarsh).
Hooley's case is `θ = 1/2`, `ρ = 2`; the rank-`r` case is `θ = r/(r+1)`, `ρ = 1 + 1/r`.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2

open Filter Finset
open scoped Topology
open Artin

namespace RankArtin

noncomputable section
open scoped Classical

/-- The primes `p < N` such that `n p` has a prime factor in `(N^(1-θ) / log⁵ N, N^(1-θ) log N]`
have density `0` among the primes. -/
def MiddleRange (θ : ℝ) (n : ℕ → ℕ) : Prop :=
  Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - θ) / Real.log N ^ 5 < q ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 - θ) * Real.log N ∧ q ∣ n p} : ℝ) / (Nat.primeCounting' N : ℝ))
    atTop (𝓝 0)

/-- Brun–Titchmarsh (weak form) for the primes `p ≡ -1 mod q`; the companion of
`Artin.WeakBrunTitchmarsh`, which is about `p ≡ 1 mod q`. -/
def WeakBrunTitchmarshNeg : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime → (q : ℝ) ≤ √(N : ℝ) * Real.log N →
    (#{p ∈ N.primesBelow | q ∣ p + 1} : ℝ) ≤ C * N / (q * Real.log N ^ (1 / 4 : ℝ))

/-- The middle range from Brun–Titchmarsh, for `1/2 ≤ θ < 1` and `n p ∈ {p - 1, p + 1}`. -/
def MiddleFromBT5 : Prop :=
  WeakBrunTitchmarsh → WeakBrunTitchmarshNeg → ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 →
    ∀ n : ℕ → ℕ, (∀ p : ℕ, n p = p - 1 ∨ n p = p + 1) → MiddleRange θ n

structure IndexSieve5 where
  i : ℕ → ℕ
  n : ℕ → ℕ
  B : ℕ
  w : Finset ℕ → ℝ
  u : ℕ → ℝ
  A : ℝ
  C : ℝ
  c : ℝ
  N₀ : ℕ
  θ : ℝ
  ρ : ℝ
  θ_pos : 0 < θ
  one_lt_ρ : 1 < ρ
  θ_mul_ρ : θ * ρ ≤ 1
  n_le : ∀ p : ℕ, n p ≤ p + 1
  n_pos : ∀ p : ℕ, p.Prime → B < p → 0 < n p
  i_dvd : ∀ p : ℕ, p.Prime → B < p → i p ∣ n p
  dens : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (w T))
  single : ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
    (#{p ∈ N.primesBelow | q ∣ i p} : ℝ) * Real.log N ≤
      A * N * u q + C * (N : ℝ) ^ θ * Real.log N ^ 3
  u_nonneg : ∀ q : ℕ, 0 ≤ u q
  summable : Summable fun q : Nat.Primes => u q
  ord : ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | B < p ∧ n p ≤ z * i p} : ℝ) ≤ c * ((z : ℝ) ^ ρ + 1)
  middle : MiddleRange θ n

namespace IndexSieve5

variable (S : IndexSieve5)

/-- The inclusion–exclusion main term at level `y`. -/
def level (y : ℕ) : ℝ := ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * S.w T

/-- The primes with `i p = 1` have a density `D`, the limit of the inclusion–exclusion sums, and
`D ≥ 1 - ∑_q w {q}`. -/
def DensityStatement : Prop :=
  ∃ D : ℝ, Tendsto S.level atTop (𝓝 D) ∧
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | S.i p = 1} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) ∧
    Summable (fun q : Nat.Primes => S.w {(q : ℕ)}) ∧
    1 - ∑' q : Nat.Primes, S.w {(q : ℕ)} ≤ D

end IndexSieve5

def SieveDensity5 : Prop := ∀ S : IndexSieve5, S.DensityStatement

end

end RankArtin
