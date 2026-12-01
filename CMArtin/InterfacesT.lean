/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form: `F` a CM field, `F0` its maximal totally real subfield, `a ∈ F` of absolute value
`1` at every embedding, not a root of unity.  For a prime `𝔭` of `F0` of degree one (a ring
homomorphism `ρ0 : 𝓞 F0 →+* ZMod p`) the residue of `a` in `𝓞 F/𝔭𝓞 F` lies in the group of norm-one
elements, cyclic of order `p - 1` if `𝔭` splits in `F` and `p + 1` if `𝔭` is inert (the `𝔽_𝔭`-points of
the norm-one torus of `F/F0`).  Definitions and the named statements (as `Prop`s) of every piece of
the theorem "the primes `𝔭` for which `a` generates that group have density `δ`".

The inert primes are counted through the totally real fields `M_k = MKum F0 F a k`, the fixed field
of complex conjugation in `Kum F a k = F(ζ_k, a^(1/k))`: `[M_k : F0] = [Kum F a k : F]`, `M_k/F0` is
Galois, and a prime `𝔭` of degree one of `F0` has a prime of degree one of `M_k` above it iff
(`𝔭` splits in `F` and `k` divides the index of `a` at a prime above `𝔭`) or (`𝔭` is inert in `F` and
`k` divides the index `tidx` of `a` in the group of order `p + 1`).
-/
import Mathlib
import CMArtin.Interfaces

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

variable (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F] (a : F)

/-- The hypotheses of the torus form: `F/F0` quadratic, `F0` real at every embedding, complex
conjugation on `F` independent of the embedding, `|φ(a)| = 1`, `a` not a root of unity. -/
structure CMData : Prop where
  deg : Module.finrank F0 F = 2
  real : ∀ (φ : F →+* ℂ) (x : F0), star (φ (algebraMap F0 F x)) = φ (algebraMap F0 F x)
  conj : ∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x)
  norm : ∀ φ : F →+* ℂ, ‖φ a‖ = 1
  nu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1

/-- The prime `ker ρ0` of `F0` has a prime of degree one of `F` above it. -/
def SplitsAt (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : Prop :=
  ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0

/-- `𝓞 F/𝔭𝓞 F` for `𝔭 = ker ρ0`. -/
abbrev Quo (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : Type :=
  𝓞 F ⧸ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))

/-- The residue of `a` in `𝓞 F/𝔭𝓞 F`: `u/v` for `a = u/v` with `v` a unit mod `𝔭𝓞 F`; `0` if there is
no such representation. -/
def resQ (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : Quo F0 F p ρ0 :=
  if h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) then
    Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) h.choose *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))
        h.choose_spec.choose)
  else 0

/-- The index of `a` in the group of order `p + 1` (used at inert primes). -/
def tidx (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : ℕ := (p + 1) / orderOf (resQ F0 F a p ρ0)

/-- The number of pairs `(p, ρ0)`, `p < N`, `ρ0` not split in `F`, whose index `tidx` satisfies `P`. -/
def inertCount (P : ℕ → ℕ → Prop) (N : ℕ) : ℕ :=
  ∑ p ∈ N.primesBelow,
    Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0 ∧ P p (tidx F0 F a p ρ0)}

/-- The number of pairs `(p, ρ0)`, `p < N`, for which the residue of `a` in `𝓞 F/𝔭𝓞 F` has order `p - 1`
(`𝔭` split) resp. `p + 1` (`𝔭` not split). -/
def torusCount (N : ℕ) : ℕ :=
  ∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
    orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1}

/-- The maximal real subfield of `Kum F a k` (generated over `F0` by the elements that are real at
every embedding; under `CMData` these already form a field containing `F0`). -/
def MKum (k : ℕ) : IntermediateField F0 (Kum F a k) :=
  IntermediateField.adjoin F0 {x : Kum F a k | ∀ φ : Kum F a k →+* ℂ, star (φ x) = φ x}

instance instNumberFieldMKum (k : ℕ) : NumberField (MKum F0 F a k) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    Module.Finite.of_injective ((MKum F0 F a k).val.toLinearMap.restrictScalars ℚ)
      (MKum F0 F a k).val.injective

/-! ## Pieces: the fields -/

/-- Complex conjugation of `F` as an automorphism over `F0`. -/
def ConjF : Prop :=
  IsGalois F0 F ∧ ∃ c : F ≃ₐ[F0] F, (∀ (x : F) (φ : F →+* ℂ), φ (c x) = star (φ x)) ∧ c ≠ 1 ∧
    c a = a⁻¹ ∧ ∀ σ : F ≃ₐ[F0] F, σ = 1 ∨ σ = c

/-- `Kum F a k` is Galois over `F0`, complex conjugation is a central element `c ≠ 1` of its group and
`MKum` is its fixed field. -/
def KumConj0 : Prop :=
  ∀ k : ℕ, k ≠ 0 → IsGalois F0 (Kum F a k) ∧
    ∃ c : Kum F a k ≃ₐ[F0] Kum F a k,
      (∀ (x : Kum F a k) (φ : Kum F a k →+* ℂ), φ (c x) = star (φ x)) ∧
      (∀ σ : Kum F a k ≃ₐ[F0] Kum F a k, σ * c = c * σ) ∧ c ≠ 1 ∧
      ∀ x : Kum F a k, x ∈ MKum F0 F a k ↔ c x = x

def MKumFacts : Prop :=
  ∀ k : ℕ, k ≠ 0 → IsGalois F0 (MKum F0 F a k) ∧
    Module.finrank F0 (MKum F0 F a k) = Module.finrank F (Kum F a k) ∧
    (∀ x : MKum F0 F a k, ∃ y : MKum F0 F a k,
      ∀ φ : MKum F0 F a k →+* ℂ, φ y = star (φ x)) ∧
    (NumberField.discr (MKum F0 F a k)).natAbs ≤ (NumberField.discr (Kum F a k)).natAbs

/-! ## Pieces: residues at inert and at split primes -/

/-- At an inert prime `p > B`: `𝓞 F/𝔭𝓞 F` is a field in which the `p`-th power is complex conjugation;
so the residue of `a` has order dividing `p + 1`. -/
def InertLemmas (B : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → ∀ ρ0 : 𝓞 F0 →+* ZMod p, ¬ SplitsAt F0 F p ρ0 →
    IsField (Quo F0 F p ρ0) ∧
    (∀ x y : 𝓞 F, (∀ φ : F →+* ℂ, φ (y : F) = star (φ (x : F))) →
      Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) y =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) x ^ p) ∧
    resQ F0 F a p ρ0 ^ (p + 1) = 1 ∧ tidx F0 F a p ρ0 ∣ p + 1 ∧
    ∀ k : ℕ, k ≠ 0 →
      (k ∣ tidx F0 F a p ρ0 ↔ k ∣ p + 1 ∧ resQ F0 F a p ρ0 ^ ((p + 1) / k) = 1)

/-- At a split prime `p > B`: exactly two primes of `F` above `𝔭`, with the same index. -/
def SplitLemmas (B : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → ∀ ρ : 𝓞 F →+* ZMod p,
    ∃ ρ' : 𝓞 F →+* ZMod p, ρ' ≠ ρ ∧
      ρ'.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) ∧
      (∀ ρ'' : 𝓞 F →+* ZMod p,
        ρ''.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) → ρ'' = ρ ∨ ρ'' = ρ') ∧
      idx F a p ρ' = idx F a p ρ

/-- At a split prime `p > B` the order of the residue of `a` in `𝓞 F/𝔭𝓞 F` (`≅ 𝔽_p × 𝔽_p`) is the order
of its residue at either prime above `𝔭`. -/
def SplitOrder (B : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → ∀ ρ : 𝓞 F →+* ZMod p,
    orderOf (resQ F0 F a p (ρ.comp (algebraMap (𝓞 F0) (𝓞 F)))) = orderOf (res F a p ρ)

/-- Two primes of `F` above each split prime of `F0`, with the same index. -/
def SplitHalf (B : ℕ) : Prop :=
  ∀ (P : ℕ → Prop) (p : ℕ), p.Prime → B < p →
    2 * Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ P (idx F a p ρ)} =
      Nat.card {ρ : 𝓞 F →+* ZMod p // P (idx F a p ρ)}

/-! ## Pieces: primes of degree one of `M_k` -/

/-- The criterion, direction "if". -/
def FibreMIf (B : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → B < p → ¬ p ∣ k → ∀ ρ0 : 𝓞 F0 →+* ZMod p,
    ((∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ k ∣ idx F a p ρ) ∨
      (¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0)) →
    Nonempty {ρM : 𝓞 (MKum F0 F a k) →+* ZMod p //
      ρM.comp (algebraMap (𝓞 F0) (𝓞 (MKum F0 F a k))) = ρ0}

/-- The criterion, direction "only if". -/
def FibreMOnlyIf (B : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → B < p → ¬ p ∣ k → ∀ ρ0 : 𝓞 F0 →+* ZMod p,
    Nonempty {ρM : 𝓞 (MKum F0 F a k) →+* ZMod p //
      ρM.comp (algebraMap (𝓞 F0) (𝓞 (MKum F0 F a k))) = ρ0} →
    ((∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ k ∣ idx F a p ρ) ∨
      (¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0))

/-- No ramification in `M_k/F0` at a prime of degree one of `M_k` above `p > B`, `p ∤ k`: the group
`Gal(M_k/F0)` acts freely on the primes of degree one. -/
def MFree (B : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → B < p → ¬ p ∣ k →
    ∀ (ρM : 𝓞 (MKum F0 F a k) →+* ZMod p) (g : MKum F0 F a k ≃ₐ[F0] MKum F0 F a k),
      (∀ x : 𝓞 (MKum F0 F a k), ρM (g • x) = ρM x) → g = 1

/-- `#Hom(𝓞 M_k, 𝔽_p) = [M_k : F0] (#{split 𝔭 : k ∣ idx} + #{inert 𝔭 : k ∣ tidx})`. -/
def HomCountM (B : ℕ) : Prop :=
  ∀ (k p : ℕ), k ≠ 0 → p.Prime → B < p → ¬ p ∣ k →
    Nat.card (𝓞 (MKum F0 F a k) →+* ZMod p) =
      Module.finrank F0 (MKum F0 F a k) *
        (Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
            ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ k ∣ idx F a p ρ} +
          Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0 ∧ k ∣ tidx F0 F a p ρ0})

/-! ## Pieces: counting -/

def InertDensity : Prop :=
  ∀ k : ℕ, Squarefree k →
    Tendsto (fun N : ℕ => (inertCount F0 F a (fun _ i => k ∣ i) N : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (1 / (2 * (Module.finrank F (Kum F a k) : ℝ))))

def InertSingleUpper : Prop :=
  ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
    (inertCount F0 F a (fun _ i => q ∣ i) N : ℝ) * Real.log N ≤
      A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3

def InertOrderBound (B : ℕ) : Prop :=
  ∃ c : ℝ, ∀ z N : ℕ,
    (inertCount F0 F a (fun p i => B < p ∧ p + 1 ≤ z * i) N : ℝ) ≤ c * ((z : ℝ) ^ (2 : ℝ) + 1)

def InertBridgeDensity (B : ℕ) : Prop :=
  HomThetaAsymp → HomFinite → HomCardLe → CircleArtin.CentralConjZeroFree → MKumFacts F0 F a →
    HomCountM F0 F a B → SplitHalf F0 F a B → PairDensity F a → InertDensity F0 F a

def InertBridgeUpper (B : ℕ) : Prop :=
  HomThetaUpper → HomFinite → HomCardLe → CircleArtin.CentralConjZeroFree → MKumFacts F0 F a →
    HomCountM F0 F a B → KumDiscBound F a → KumDegreeLower F a → InertLemmas F0 F a B →
    InertSingleUpper F0 F a

/-- All primes of degree one of `F0`, counted relative to the primes, have density `1`. -/
def HomTotal (K : Type) [Field K] [NumberField K] : Prop :=
  Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 K →+* ZMod p) : ℕ) : ℝ) /
    (Nat.primeCounting' N : ℝ)) atTop (𝓝 1)

/-! ## The inert sieve -/

structure InertPieces (B : ℕ) : Prop where
  bt : Artin.WeakBrunTitchmarsh
  btNeg : RankArtin.WeakBrunTitchmarshNeg
  middle : RankArtin.MiddleFromBT5
  sieve : PairSieveDensity
  finite : HomFinite
  cardLe : HomCardLe
  idx : InertLemmas F0 F a B
  ord : InertOrderBound F0 F a B
  single : InertSingleUpper F0 F a
  dens : InertDensity F0 F a

/-- The inert primes with `tidx = 1` have density `δ/2`, `δ` the limit of the inclusion–exclusion
sums of `CMArtin.Statement`. -/
def InertStatement : Prop :=
  ∀ δ : ℝ,
    Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
      (-1 : ℝ) ^ #T / (Module.finrank F (Kum F a (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) →
    Tendsto (fun N : ℕ => (inertCount F0 F a (fun _ i => i = 1) N : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (δ / 2))

def InertMain (B : ℕ) : Prop := InertPieces F0 F a B → InertStatement F0 F a

end

end CMArtin
