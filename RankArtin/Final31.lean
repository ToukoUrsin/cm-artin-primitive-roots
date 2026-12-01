/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
The rank-`r` Artin primitive root theorem for `r ≥ 31`, and its general form from a zero-free
half-plane.  All pieces are proved; the only axiom is the upstream theorem
`RankArtin.Upstream.dedekindZeta_ne_zero` (Cureton–Thorner, AxiomMath/DedekindZetaZeroFree), and the
general form `artin_rank_of_zeroFree` uses no axiom beyond Lean's three.
-/
import Mathlib
import RankArtin.Main31
import RankArtin.Final
import ArtinPrimitiveRoots.W.BT3
import RankArtin.W.CBT
import RankArtin.W.CBTM
import RankArtin.W.SV5

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section
open scoped Classical

theorem pieces31 : Pieces31 where
  smoothed := quasiSmoothed
  upper := quasiUpper
  asymp := quasiAsympFromSmoothed
  galois := radicalGalois
  splitting := radicalSplitting
  degree := radicalDegreeLower
  gidx := gIndexLemmas
  ord := rankOrderBound
  trans := genDensityTranslation
  bt := weakBrunTitchmarsh
  btNeg := weakBrunTitchmarshNeg
  middle := middleFromBT5
  sieve := sieveDensity5
  bdens := radicalBridgeDensity
  bupper := radicalBridgeUpper
  series := primeSeriesBound

/-- **Rank-`r` Artin from a zero-free half-plane** (Gupta–Murty, Pappalardi; no axiom).  If every
Dedekind zeta function is zero-free on `Re s > σ`, `1/2 ≤ σ < 1`, and `S` is a non-empty set of `r`
primes with `σ (1 + 1/r) ≤ 1`, then the primes `p` such that `S` generates `(ℤ/p)^×` have the
natural density `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [ℚ(ζ_k, S^{1/k}) : ℚ]` (`k = ∏ T`) in the
primes, and `δ ≥ 1/12`.  (`σ = 1/2`, `r = 1`: the conclusion of Hooley's theorem for a prime `a`, here
from the Riemann hypothesis for all Dedekind zeta functions, which is more than Hooley assumes.) -/
theorem artin_rank_of_zeroFree (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ < 1) (hZ : ZeroFreeAll σ)
    (S : Finset ℕ) (hne : S.Nonempty) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hr : σ * (1 + 1 / (S.card : ℝ)) ≤ 1) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} :=
  artin_rank_of_zeroFree_of_pieces pieces31 σ hσ hσ1 hZ S hne hS hr

/-- **Rank-`31` Artin, unconditionally** (given the upstream zero-free half-plane `Re s > 31/32`).
For every set `S` of at least `31` primes, the primes `p` such that `S` generates `(ℤ/p)^×` have the
natural density `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [ℚ(ζ_k, S^{1/k}) : ℚ]` (`k = ∏ T`) in the
primes, and `δ ≥ 1/12`. -/
theorem artin_rank31 (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hr : 31 ≤ S.card) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} :=
  artin_rank31_of_pieces pieces31 zeroFreeAll S hS hr

end

end RankArtin

#print axioms RankArtin.artin_rank_of_zeroFree
#print axioms RankArtin.artin_rank31
