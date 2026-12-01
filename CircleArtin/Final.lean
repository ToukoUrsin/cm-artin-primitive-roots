/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Artin's primitive root conjecture on the circle, for the point `P = (3/5, 4/5)`: every piece plugged
in.  The only axiom is the upstream theorem `LiteratureERH.totallyReal_poleRemovedZeta`
(AxiomMath/erh-totally-real: the Riemann hypothesis for Dedekind zeta functions of totally real
fields; it rests there on three literature axioms).
-/
import Mathlib
import CircleArtin.Main
import CircleArtin.W.TRRH
import RankArtin.W.QSTU
import RankArtin.W.QSTA
import CircleArtin.W.CFIELD
import CircleArtin.W.CFIELDC
import CircleArtin.W.CSPLIT
import CircleArtin.W.CROOTS
import CircleArtin.W.CCALC
import CircleArtin.W.CDEG
import CircleArtin.W.CDISC
import CircleArtin.W.CORD
import ArtinPrimitiveRoots.W.BT3
import RankArtin.W.CBT
import RankArtin.W.CBTM
import RankArtin.W.SV5
import CircleArtin.W.CBD
import CircleArtin.W.CBU
import RankArtin.W.SER
import CircleArtin.W.SAN

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

theorem pieces : Pieces where
  zeroFree := totallyRealZeroFree
  smoothed := RankArtin.quasiSmoothed
  upper := RankArtin.quasiUpper
  asymp := RankArtin.quasiAsympFromSmoothed
  galois := circleGalois
  totallyReal := circleTotallyReal
  splitting := circleSplittingOf divPolySeparableMod circleRootsMod
  degree := circleDegreeFromCalc circleCalc
  disc := circleDiscFromCalc circleCalc
  cidx := cIndexLemmas
  ord := circleOrderBound
  trans := circleDensityTranslation
  bt := weakBrunTitchmarsh
  btNeg := RankArtin.weakBrunTitchmarshNeg
  middle := RankArtin.middleFromBT5
  sieve := RankArtin.sieveDensity5
  bdens := circleBridgeDensity
  bupper := circleBridgeUpper
  series := RankArtin.primeSeriesBound

/-- **Artin's conjecture on the circle, for `P = (3/5, 4/5)`.**  The primes `p` such that `P`
generates the group of `𝔽_p`-points of the circle `x² + y² = 1` (`CircleSet`; see `circle_artin'`
for the same statement without the auxiliary definitions) have a natural density `δ` in the primes;
`δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ]`, `k = ∏ T`, `M_k` the splitting field of
`D_k(X, 25) - 6·5^(k-1)` (the field of the `k`-division points of `P`, a totally real field), and
`δ ≥ 1/12`. -/
theorem circle_artin :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (CircleField (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      CircleSet.HasDensity δ {p | p.Prime} :=
  circle_artin_of_pieces pieces

/-- The same theorem with the set of primes written out: the primes `p` such that every solution
`(x, y)` of `x² + y² = 1` in `𝔽_p` is a multiple of `P`, i.e. its rotation matrix is a power of the
rotation by `P`. -/
theorem circle_artin' :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (CircleField (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 →
        ∃ m : ℕ, (!![3 * (5 : ZMod p)⁻¹, -(4 * (5 : ZMod p)⁻¹); 4 * (5 : ZMod p)⁻¹, 3 * (5 : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ m = !![x, -y; y, x]} : Set ℕ).HasDensity δ
        {p | p.Prime} := by
  obtain ⟨δ, h1, h2, h3⟩ := circle_artin
  refine ⟨δ, h1, h2, ?_⟩
  have hset : ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 →
        ∃ m : ℕ, (!![3 * (5 : ZMod p)⁻¹, -(4 * (5 : ZMod p)⁻¹); 4 * (5 : ZMod p)⁻¹, 3 * (5 : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ m = !![x, -y; y, x]} : Set ℕ) = CircleSet := by
    ext p
    exact (circleSet_iff circleCardSpec p).symm
  rw [hset]
  exact h3

end

end CircleArtin

#print axioms CircleArtin.circle_artin
#print axioms CircleArtin.circle_artin'
