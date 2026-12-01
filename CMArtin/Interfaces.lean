/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin: Artin's primitive root conjecture for a norm-one element `a` of an arbitrary CM field `F`,
counted over the prime ideals of `F` of degree one.  Definitions and the named statements (as
`Prop`s) of every piece.

A prime ideal `𝔭` of `F` of degree one above `p` is a ring homomorphism `ρ : 𝓞 F →+* ZMod p`
(`𝔭 = ker ρ`).  `res F a p ρ` is the residue of `a` in `𝔽_p` (`0` if `a` is not `𝔭`-integral), and
`idx F a p ρ` the index of the subgroup it generates in `𝔽_p^×`.  The Kummer fields are
`Kum F a k = F(ζ_k, a^(1/k))`, Galois over `F` but in general not over `ℚ`; if `F` is CM and
`|φ(a)| = 1` for all embeddings `φ`, every `Kum F a k` is CM (or totally real), so its zeta function
satisfies the Riemann hypothesis by the upstream theorem.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import RankArtin.Interfaces
import RankArtin.Sieve5
import CircleArtin.InterfacesG

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

/-! ## The abstract sieve over pairs (prime, slot) -/

/-- Data for Hooley's sieve when several indices sit above each prime: `idx p` is the multiset of
the indices of the slots above `p` (at most `m` of them).  The same as `RankArtin.IndexSieve5` with
each count of primes replaced by a count of pairs (prime, slot). -/
structure PairSieve where
  idx : ℕ → Multiset ℕ
  n : ℕ → ℕ
  m : ℕ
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
  card_le : ∀ p : ℕ, Multiset.card (idx p) ≤ m
  n_le : ∀ p : ℕ, n p ≤ p + 1
  n_pos : ∀ p : ℕ, p.Prime → B < p → 0 < n p
  i_dvd : ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ idx p, i ∣ n p
  dens : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) (idx p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (w T))
  single : ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
    ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => q ∣ i) (idx p) : ℕ) : ℝ) * Real.log N ≤
      A * N * u q + C * (N : ℝ) ^ θ * Real.log N ^ 3
  u_nonneg : ∀ q : ℕ, 0 ≤ u q
  summable : Summable fun q : Nat.Primes => u q
  ord : ∀ z N : ℕ,
    ((∑ p ∈ N.primesBelow with B < p,
      Multiset.countP (fun i => n p ≤ z * i) (idx p) : ℕ) : ℝ) ≤ c * ((z : ℝ) ^ ρ + 1)
  middle : RankArtin.MiddleRange θ n

namespace PairSieve

variable (S : PairSieve)

/-- The inclusion–exclusion main term at level `y`. -/
def level (y : ℕ) : ℝ := ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * S.w T

/-- The pairs with index `1` have a density `D` (relative to the number of primes), the limit of
the inclusion–exclusion sums, and `D ≥ w ∅ - ∑_q w {q}`. -/
def DensityStatement : Prop :=
  ∃ D : ℝ, Tendsto S.level atTop (𝓝 D) ∧
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => i = 1) (S.idx p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) ∧
    Summable (fun q : Nat.Primes => S.w {(q : ℕ)}) ∧
    S.w ∅ - ∑' q : Nat.Primes, S.w {(q : ℕ)} ≤ D

end PairSieve

def PairSieveDensity : Prop := ∀ S : PairSieve, S.DensityStatement

/-! ## Analytic input: counting ring homomorphisms `𝓞 K →+* 𝔽_p` (prime ideals of degree one) -/

/-- `∑_(p < N) #Hom(𝓞 K, 𝔽_p) log p`: the `θ`-function of the prime ideals of degree one. -/
def homTheta (K : Type*) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  ∑ p ∈ N.primesBelow, (Nat.card (𝓞 K →+* ZMod p) : ℝ) * Real.log p

/-- The prime ideals of norm `p` are the ring homomorphisms to `𝔽_p` (`L0.qh K p` is the sum of
`log N𝔭` over the prime powers `𝔭^j` of norm `p`). -/
def HomQh : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ), p.Prime →
    L0.qh K p = (Nat.card (𝓞 K →+* ZMod p) : ℝ) * Real.log p

def HomFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ), p.Prime → Finite (𝓞 K →+* ZMod p)

def HomCardLe : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ), p.Prime →
    Nat.card (𝓞 K →+* ZMod p) ≤ Module.finrank ℚ K

/-- The prime ideal theorem for the prime ideals of degree one, any `K` with zero-free zeta. -/
def HomThetaAsymp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], RankArtin.ZetaZeroFree (1 / 2) K →
    Tendsto (fun N : ℕ => homTheta K N / (N : ℝ)) atTop (𝓝 1)

/-- `θ_hom(N) ≤ A N + C √N log² N (log |d_K| + [K:ℚ])`, constants independent of `K`. -/
def HomThetaUpper : Prop :=
  ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [NumberField K], RankArtin.ZetaZeroFree (1 / 2) K →
    ∀ N : ℕ, N₀ ≤ N →
      homTheta K N ≤ A * N + C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 2 *
        (Real.log ((NumberField.discr K).natAbs : ℝ) + Module.finrank ℚ K)

/-! ## The objects -/

variable (F : Type) [Field F] [NumberField F] (a : F)

/-- The Kummer field `F(ζ_k, a^(1/k))`: the splitting field of `X^k - a` over `F`. -/
abbrev Kum (k : ℕ) : Type := (X ^ k - C a : F[X]).SplittingField

instance instNumberFieldKum (k : ℕ) : NumberField (Kum F a k) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (Kum F a k)).injective
  to_finiteDimensional := Module.Finite.trans F (Kum F a k)

/-- `c` clears the denominators of `a` and `a⁻¹`. -/
def Clears (c : ℕ) : Prop :=
  c ≠ 0 ∧ IsIntegral ℤ ((c : F) * a) ∧ IsIntegral ℤ ((c : F) * a⁻¹)

/-- The residue of `a` under `ρ`: `ρ u / ρ v` for `a = u/v` with `ρ v ≠ 0`; `0` if there is no such
representation (it does not depend on the representation: `ResSpec`). -/
def res (p : ℕ) (ρ : 𝓞 F →+* ZMod p) : ZMod p :=
  if h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 then
    ρ h.choose * (ρ h.choose_spec.choose)⁻¹ else 0

/-- The index of the subgroup generated by the residue of `a` in `𝔽_p^×`. -/
def idx (p : ℕ) (ρ : 𝓞 F →+* ZMod p) : ℕ := (p - 1) / orderOf (res F a p ρ)

/-- The number of pairs `(p, ρ)`, `p < N` prime, `ρ : 𝓞 F →+* 𝔽_p`, whose index satisfies `P p`. -/
def pairCount (P : ℕ → ℕ → Prop) (N : ℕ) : ℕ :=
  ∑ p ∈ N.primesBelow, Nat.card {ρ : 𝓞 F →+* ZMod p // P p (idx F a p ρ)}

/-! ## Pieces: residues and indices -/

def ResSpec : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ρ : 𝓞 F →+* ZMod p) (u v : 𝓞 F), (v : F) * a = (u : F) → ρ v ≠ 0 →
    res F a p ρ = ρ u * (ρ v)⁻¹

def ClearsExists : Prop := a ≠ 0 → ∃ c : ℕ, Clears F a c

def IdxLemmas (c : ℕ) : Prop :=
  ∀ (p : ℕ), p.Prime → ¬ p ∣ c → ∀ ρ : 𝓞 F →+* ZMod p,
    res F a p ρ ≠ 0 ∧ idx F a p ρ ∣ p - 1 ∧
      ∀ k : ℕ, k ≠ 0 → (k ∣ idx F a p ρ ↔ k ∣ p - 1 ∧ res F a p ρ ^ ((p - 1) / k) = 1)

/-! ## Pieces: the Kummer fields -/

def KumGalois : Prop := ∀ k : ℕ, k ≠ 0 → IsGalois F (Kum F a k)

/-- `Kum F a k = F(w, ζ)`, `w^k = a`, `ζ` a primitive `k`-th root of unity. -/
def KumRoots : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∃ w ζ : Kum F a k, w ^ k = algebraMap F (Kum F a k) a ∧ IsPrimitiveRoot ζ k ∧
    IntermediateField.adjoin F {w, ζ} = ⊤

/-- Complex conjugation on `Kum F a k` does not depend on the embedding (`F` CM or totally real,
`a` of absolute value `1` at every embedding). -/
def KumCentralConj : Prop :=
  (∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x)) → (∀ φ : F →+* ℂ, ‖φ a‖ = 1) →
    ∀ k : ℕ, k ≠ 0 → ∀ x : Kum F a k, ∃ y : Kum F a k,
      ∀ φ : Kum F a k →+* ℂ, φ y = star (φ x)

/-- `[F(ζ_q, a^(1/q)) : F] ≥ q (q - 1) / c` (`a` not a root of unity, of absolute value `1`). -/
def KumDegreeLower : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ q : ℕ, q.Prime → q * (q - 1) ≤ c * Module.finrank F (Kum F a q)

/-- `q² c₀` lies in the different of `K_q` over `ℤ`, for a `c₀` independent of `q`. -/
def KumDifferent : Prop :=
  ∃ c₀ : ℕ, c₀ ≠ 0 ∧ ∀ q : ℕ, q.Prime →
    ((q ^ 2 * c₀ : ℕ) : 𝓞 (Kum F a q)) ∈ differentIdeal ℤ (𝓞 (Kum F a q))

/-- The denominator ideals of `a` and `a⁻¹` are coprime. -/
def DenomCoprime : Prop :=
  ∃ x y : 𝓞 F, x + y = 1 ∧ IsIntegral ℤ ((x : F) * a) ∧ IsIntegral ℤ ((y : F) * a⁻¹)

/-- `log |d_(K_q)| ≤ C [K_q : ℚ] log q`. -/
def KumDiscBound : Prop :=
  ∃ C : ℝ, ∀ q : ℕ, q.Prime →
    Real.log ((NumberField.discr (Kum F a q)).natAbs : ℝ) ≤
      C * Module.finrank ℚ (Kum F a q) * Real.log q

/-! ## Pieces: the splitting criterion as a fibre count -/

/-- The prime ideals of degree one of `K_k` above a prime ideal `ρ` of degree one of `F`: none, or
`[K_k : F]` of them, the latter iff `k ∣ p - 1` and the residue of `a` is a `k`-th power. -/
def FibreCount (c : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → ¬ p ∣ c * k → ∀ ρ : 𝓞 F →+* ZMod p,
    Nat.card {ρ' : 𝓞 (Kum F a k) →+* ZMod p //
        ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))) = ρ} =
      if k ∣ p - 1 ∧ res F a p ρ ^ ((p - 1) / k) = 1 then Module.finrank F (Kum F a k) else 0

/-- If the fibre is non-empty it is a torsor under `Gal(K_k/F)`. -/
def FibreTorsor (c : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → ¬ p ∣ c * k → ∀ ρ : 𝓞 F →+* ZMod p,
    Nonempty {ρ' : 𝓞 (Kum F a k) →+* ZMod p //
        ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))) = ρ} →
    Nat.card {ρ' : 𝓞 (Kum F a k) →+* ZMod p //
        ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))) = ρ} = Module.finrank F (Kum F a k)

/-- The fibre is non-empty iff `k ∣ p - 1` and the residue of `a` is a `k`-th power. -/
def FibreNonempty (c : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → ¬ p ∣ c * k → ∀ ρ : 𝓞 F →+* ZMod p,
    (Nonempty {ρ' : 𝓞 (Kum F a k) →+* ZMod p //
        ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))) = ρ} ↔
      k ∣ p - 1 ∧ res F a p ρ ^ ((p - 1) / k) = 1)

/-- `#Hom(𝓞 K_k, 𝔽_p) = [K_k : F] · #{ρ : k ∣ idx ρ}`. -/
def HomCountKum (c : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → ¬ p ∣ c * k →
    Nat.card (𝓞 (Kum F a k) →+* ZMod p) =
      Module.finrank F (Kum F a k) * Nat.card {ρ : 𝓞 F →+* ZMod p // k ∣ idx F a p ρ}

/-! ## Pieces: counting -/

def PairDensity : Prop :=
  ∀ k : ℕ, Squarefree k →
    Tendsto (fun N : ℕ => (pairCount F a (fun _ i => k ∣ i) N : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 ((Module.finrank F (Kum F a k) : ℝ)⁻¹))

def PairSingleUpper : Prop :=
  ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
    (pairCount F a (fun _ i => q ∣ i) N : ℝ) * Real.log N ≤
      A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3

/-- The pairs with residue of order at most `z`: at most `c (z² + 1)` of them. -/
def PairOrderBound (B : ℕ) : Prop :=
  ∃ c : ℝ, ∀ z N : ℕ,
    (pairCount F a (fun p i => B < p ∧ p - 1 ≤ z * i) N : ℝ) ≤ c * ((z : ℝ) ^ (2 : ℝ) + 1)

def PairBridgeDensity (c : ℕ) : Prop :=
  HomThetaAsymp → HomFinite → CircleArtin.CentralConjZeroFree →
    (∀ k : ℕ, k ≠ 0 → ∀ x : Kum F a k, ∃ y : Kum F a k,
      ∀ φ : Kum F a k →+* ℂ, φ y = star (φ x)) →
    HomCountKum F a c → PairDensity F a

def PairBridgeUpper (c : ℕ) : Prop :=
  HomThetaUpper → HomFinite → HomCardLe → CircleArtin.CentralConjZeroFree →
    (∀ k : ℕ, k ≠ 0 → ∀ x : Kum F a k, ∃ y : Kum F a k,
      ∀ φ : Kum F a k →+* ℂ, φ y = star (φ x)) →
    HomCountKum F a c → KumDiscBound F a → KumDegreeLower F a → PairSingleUpper F a

/-! ## The theorem -/

/-- Everything the theorem is composed from. -/
structure Pieces (c : ℕ) : Prop where
  bt : Artin.WeakBrunTitchmarsh
  btNeg : RankArtin.WeakBrunTitchmarshNeg
  middle : RankArtin.MiddleFromBT5
  sieve : PairSieveDensity
  finite : HomFinite
  cardLe : HomCardLe
  idx : IdxLemmas F a c
  ord : PairOrderBound F a c
  single : PairSingleUpper F a
  dens : PairDensity F a

/-- The density of the prime ideals `𝔭` of degree one of `F` (pairs `(p, ρ)`) for which `a`
generates `(𝓞 F/𝔭)^×` exists (relative to the number of primes `p`; the number of all pairs is
asymptotic to it), and is the limit of the inclusion–exclusion sums over the degrees
`[F(ζ_k, a^(1/k)) : F]`; it is at least `1 - ∑_q 1/[F(ζ_q, a^(1/q)) : F]`. -/
def Statement : Prop :=
  ∃ δ : ℝ,
    Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
      (-1 : ℝ) ^ #T / (Module.finrank F (Kum F a (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
    Summable (fun q : Nat.Primes => ((Module.finrank F (Kum F a q) : ℝ))⁻¹) ∧
    1 - ∑' q : Nat.Primes, ((Module.finrank F (Kum F a q) : ℝ))⁻¹ ≤ δ ∧
    Tendsto (fun N : ℕ => (pairCount F a (fun _ i => i = 1) N : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ)

def Main (c : ℕ) : Prop := Pieces F a c → Statement F a

/-- The number of all pairs `(p, ρ)` with `p < N` is asymptotic to the number of primes. -/
def PairTotal : Prop :=
  Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F →+* ZMod p) : ℕ) : ℝ) /
    (Nat.primeCounting' N : ℝ)) atTop (𝓝 1)

/-! ## Polynomial form -/

/-- The number of pairs `(p, r)`, `p < N` prime, `r` a root of `f` modulo `p` that is a primitive
root modulo `p`. -/
def rootCount (f : ℤ[X]) (N : ℕ) : ℕ :=
  ∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
    (f.map (Int.castRingHom (ZMod p))).IsRoot r ∧ orderOf r = p - 1}

/-- For large `p`: the homomorphisms `𝓞 F →+* 𝔽_p` are the roots of `f` modulo `p`, the root being
the residue of `a`. -/
def PolyHomRoots (f : ℤ[X]) : Prop :=
  (aeval a f = 0) → (Algebra.adjoin ℚ {a} = ⊤) → Irreducible f →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∃ e : (𝓞 F →+* ZMod p) ≃ {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r},
        ∀ ρ, ((e ρ : ZMod p)) = res F a p ρ

/-- `F = ℚ(a)` with `a` a root of `f`, all of whose complex roots have absolute value `1`, has a
central complex conjugation, and `a` has absolute value `1` at every embedding. -/
def PolyField (f : ℤ[X]) : Prop :=
  (aeval a f = 0) → (Algebra.adjoin ℚ {a} = ⊤) → f ≠ 0 →
    (∀ z : ℂ, aeval z f = 0 → ‖z‖ = 1) →
    (∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x)) ∧ (∀ φ : F →+* ℂ, ‖φ a‖ = 1)

end

end CMArtin
