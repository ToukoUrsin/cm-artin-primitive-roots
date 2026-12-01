/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
The rank-`r` Artin theorem, `r ≥ 32`, with every piece plugged in (the version without
Brun–Titchmarsh; `RankArtin/Final31.lean` has `r ≥ 31`).
-/
import RankArtin.Main
import RankArtin.W.ZF
import RankArtin.W.QSTU
import RankArtin.W.QSTA
import RankArtin.W.RAD
import RankArtin.W.GIDX
import RankArtin.W.RORD
import RankArtin.W.GDT
import RankArtin.W.SV3
import RankArtin.W.RBD
import RankArtin.W.RBU
import RankArtin.W.SER

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

theorem pieces : Pieces where
  zeroFree := zeroFreeAll
  smoothed := quasiSmoothed
  upper := quasiUpper
  asymp := quasiAsympFromSmoothed
  galois := radicalGalois
  splitting := radicalSplitting
  degree := radicalDegreeLower
  gidx := gIndexLemmas
  ord := rankOrderBound
  trans := genDensityTranslation
  sieve := sieveDensity3
  bdens := radicalBridgeDensity
  bupper := radicalBridgeUpper
  series := primeSeriesBound

/-- For a set `S` of at least `32` primes, the primes `p` such that `S` generates `(ℤ/p)^×` have
a natural density `δ` in the primes, `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [ℚ(ζ_k, S^{1/k}) : ℚ]`
(`k = ∏ T`), and `δ ≥ 1/12`. -/
theorem artin_rank32 (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hr : 32 ≤ S.card) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} :=
  artin_rank_of_pieces pieces S hS hr

end RankArtin

#print axioms RankArtin.artin_rank32
