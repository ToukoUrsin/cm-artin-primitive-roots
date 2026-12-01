/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Artin's primitive root conjecture for the Gaussian number `a = (3 + 4i)/5`: definitions and the
named statements of the pieces (as in `CircleArtin/Interfaces.lean`, which this file extends).

Mathematics.  `a` has norm `1`.  For a prime `p ≡ 1 mod 4` and a square root `ι` of `-1` in `𝔽_p`,
`a` reduces to `(3 + 4ι)/5 ∈ 𝔽_p^×`, and its order is the order of the rotation `rot p`.  The Kummer
field `K_k = ℚ(i, ζ_k, a^(1/k))` is the splitting field of `Y^(2k) - 6·5^(k-1) Y^k + 25^k` (roots
`5w`, `w^k = (3 ± 4i)/5`).  All roots have absolute value `5` under every complex embedding, so
complex conjugation is `y ↦ 25/y` under every embedding: `K_k` (`k ≥ 1`) is a CM field, not abelian
over `ℚ` when `k` has an odd prime factor, and the Riemann hypothesis for `ζ_{K_k}` is a theorem of AxiomMath/erh-totally-real
(`LiteratureERH.centralConj_poleRemovedZeta`).  For `p ∤ 10k`: `p` splits completely in `K_k` iff
`p ≡ 1 mod 4` and `k` divides the index of `⟨a⟩` in `𝔽_p^×`.
-/
import Mathlib
import CircleArtin.Interfaces
import RankArtin.Main

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

/-! ## The objects -/

/-- `Y^(2k) - 6·5^(k-1) Y^k + 25^k` over `ℤ`: monic of degree `2k`, with roots `5w`,
`w^k = (3 ± 4i)/5`. -/
def kumPolyZ (k : ℕ) : ℤ[X] := X ^ (2 * k) - C ((6 : ℤ) * 5 ^ (k - 1)) * X ^ k + C ((25 : ℤ) ^ k)

/-- The same polynomial over `ℚ`. -/
def kumPoly (k : ℕ) : ℚ[X] := (kumPolyZ k).map (Int.castRingHom ℚ)

/-- The Kummer field `ℚ(i, ζ_k, ((3 + 4i)/5)^(1/k))`. -/
abbrev GaussField (k : ℕ) : Type := (kumPoly k).SplittingField

instance instNumberFieldGaussField (k : ℕ) : NumberField (GaussField k) :=
  NumberField.of_module_finite ℚ _

/-- The index of `⟨a⟩` in `𝔽_p^×` for `p ≡ 1 mod 4`, and `1` for the other primes. -/
def gaussIndex (p : ℕ) : ℕ := if p % 4 = 1 then cindex p else 1

/-- The primes `p` such that `(3 + 4i)/5` is a primitive root modulo `p`, for a square root `i` of
`-1` modulo `p` (then for both: the other one gives the inverse). -/
def GaussSet : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧ orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) = p - 1}

/-! ## Pieces -/

/-- Fields on which complex conjugation is the same automorphism under all embeddings have
zero-free zeta functions on `Re s > 1/2` (from the upstream axiom
`LiteratureERH.centralConj_poleRemovedZeta`). -/
def CentralConjZeroFree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) → RankArtin.ZetaZeroFree (1 / 2) K

def GaussGalois : Prop := ∀ k : ℕ, IsGalois ℚ (GaussField k)

/-- Complex conjugation on `K_k` does not depend on the embedding. -/
def GaussCentralConj : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∀ x : GaussField k, ∃ y : GaussField k,
    ∀ φ : GaussField k →+* ℂ, φ y = star (φ x)

/-- Splitting criterion in `K_k` for `p ∤ 10k`. -/
def GaussSplitting : Prop :=
  ∀ k p : ℕ, k ≠ 0 → p.Prime → ¬ p ∣ 10 * k →
    (SplitsCompletely (GaussField k) p ↔
      p % 4 = 1 ∧ k ∣ circleCard p ∧ rot p ^ (circleCard p / k) = 1)

/-- `[K_q : ℚ] ≥ 2 q (q - 1)`: `K_q` contains the totally real field `M_q` and `i`. -/
def GaussDegreeLower : Prop :=
  CircleDegreeLower → CircleTotallyReal →
    ∀ q : ℕ, q.Prime → 2 * (q * (q - 1)) ≤ Module.finrank ℚ (GaussField q)

/-- `K_1 = ℚ(i)`. -/
def GaussFieldOne : Prop := Module.finrank ℚ (GaussField 1) = 2

/-- For each squarefree `k` the primes `p ≡ 1 mod 4` with `k ∣ cindex p` have density
`1 / [K_k : ℚ]`. -/
def GaussDensity : Prop :=
  ∀ k : ℕ, Squarefree k →
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 ((Module.finrank ℚ (GaussField k) : ℝ)⁻¹))

def GaussBridgeDensity : Prop :=
  RankArtin.SplitThetaAsympQ (1 / 2) → CentralConjZeroFree → GaussGalois →
    GaussCentralConj → GaussSplitting → CIndexLemmas → GaussDensity

/-- `GaussSet` has density `D` in the primes iff
`#{p < N : p ≡ 1 mod 4, cindex p = 1} / π'(N) → D`. -/
def GaussSetTranslation : Prop :=
  CIndexLemmas → ∀ D : ℝ, GaussSet.HasDensity D {p | p.Prime} ↔
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D)

/-- The composition (see `CircleArtin/W/GMAIN.lean` for the theorem it is used in). -/
structure GaussPieces : Prop where
  series : RankArtin.PrimeSeriesBound
  bt : WeakBrunTitchmarsh
  btNeg : RankArtin.WeakBrunTitchmarshNeg
  middle : RankArtin.MiddleFromBT5
  sieve : RankArtin.SieveDensity5
  cidx : CIndexLemmas
  ord : CircleOrderBound
  single : CircleSingleUpper
  dens : GaussDensity
  one : GaussFieldOne
  degree : ∀ q : ℕ, q.Prime → 2 * (q * (q - 1)) ≤ Module.finrank ℚ (GaussField q)
  trans : GaussSetTranslation

/-- The statement of the theorem: the primes `p` such that `(3 + 4i)/5` is a primitive root modulo
`p` have the natural density `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [K_k : ℚ]` (`k = ∏ T`) in the
primes, and `δ ≥ 1/24`. -/
def GaussArtinStatement : Prop :=
  ∃ δ : ℝ, 1 / 24 ≤ δ ∧
    Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
      (-1 : ℝ) ^ #T / (Module.finrank ℚ (GaussField (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
    GaussSet.HasDensity δ {p | p.Prime}

def GaussMain : Prop := GaussPieces → GaussArtinStatement

end

end CircleArtin
