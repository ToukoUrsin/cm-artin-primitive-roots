/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Artin's primitive root conjecture for the Gaussian number `(3 + 4i)/5`: every piece plugged in.

The only axiom is the upstream theorem `LiteratureERH.centralConj_poleRemovedZeta`
(AxiomMath/erh-totally-real: the Riemann hypothesis for the Dedekind zeta function of every number
field on which complex conjugation does not depend on the embedding, i.e. of the totally real and
the CM fields; it rests there on three literature axioms).  It is used for the Kummer fields
`K_k = ℚ(i, ζ_k, ((3 + 4i)/5)^(1/k))`, which are CM (and not abelian over `ℚ` when `k` has an odd
prime factor, so for every squarefree `k ≥ 3`; `K_1`, `K_2`, `K_4` are abelian), and for
their totally real subfields `M_q`, in the upper bound for the primes with `q` dividing the index.
-/
import Mathlib
import CircleArtin.Final
import CircleArtin.InterfacesG
import CircleArtin.W.GZF
import CircleArtin.W.GFIELD
import CircleArtin.W.GSPLIT
import CircleArtin.W.GDEG
import CircleArtin.W.GBD
import CircleArtin.W.GDT
import CircleArtin.W.GMAIN

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

/-- Totally real fields satisfy the conjugation condition (with `y = x`), so their zeta functions are
covered by `centralConjZeroFree` as well. -/
theorem totallyRealZeroFree_of_centralConj : TotallyRealZeroFree := by
  intro K _ _ _
  refine centralConjZeroFree K (fun x => ⟨x, fun φ => ?_⟩)
  have hr := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp
    (IsTotallyReal.complexEmbedding_isReal φ)) x
  rw [ComplexEmbedding.conjugate_coe_eq] at hr
  exact hr.symm

theorem gaussPieces : GaussPieces := by
  have hA : RankArtin.SplitThetaAsympQ (1 / 2) :=
    RankArtin.quasiAsympFromSmoothed _ (RankArtin.quasiSmoothed _ (by norm_num) (by norm_num))
  have hU : RankArtin.SplitThetaUpperQ (1 / 2) (1 / 2) :=
    RankArtin.quasiUpper _ (by norm_num) (by norm_num)
  have hsplit : CircleSplitting := circleSplittingOf divPolySeparableMod circleRootsMod
  exact
    { series := RankArtin.primeSeriesBound
      bt := weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := RankArtin.sieveDensity5
      cidx := cIndexLemmas
      ord := circleOrderBound
      single := circleBridgeUpper hU totallyRealZeroFree_of_centralConj circleTotallyReal hsplit
        (circleDiscFromCalc circleCalc) (circleDegreeFromCalc circleCalc) cIndexLemmas
      dens := gaussBridgeDensity hA centralConjZeroFree gaussGalois gaussCentralConj gaussSplitting
        cIndexLemmas
      one := gaussFieldOne
      degree := gaussDegreeLower (circleDegreeFromCalc circleCalc) circleTotallyReal
      trans := gaussSetTranslation }

/-- **Artin's primitive root conjecture for the Gaussian number `(3 + 4i)/5`.**  The primes `p` such
that `(3 + 4ι)/5` is a primitive root modulo `p`, for a square root `ι` of `-1` modulo `p`, have a
natural density `δ` in the primes; `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [K_k : ℚ]`, `k = ∏ T`,
`K_k = ℚ(i, ζ_k, ((3 + 4i)/5)^(1/k))` the splitting field of `Y^(2k) - 6·5^(k-1) Y^k + 25^k`, and
`δ ≥ 1/24`. -/
theorem gauss_artin :
    ∃ δ : ℝ, 1 / 24 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (GaussField (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) = p - 1} : Set ℕ).HasDensity δ {p | p.Prime} :=
  gaussMain gaussPieces

end

end CircleArtin

#print axioms CircleArtin.gauss_artin
