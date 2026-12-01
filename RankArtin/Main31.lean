/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Composition of the pieces of the rank-`r` Artin theorem from a zero-free half-plane `Re s > σ` of
all Dedekind zeta functions, for `σ (1 + 1/r) ≤ 1` (Gupta–Murty, Pappalardi): as
`RankArtin/Main.lean`, with the borderline case `σ (1 + 1/r) = 1` handled by the sieve with a
middle range (Brun–Titchmarsh).  `σ = 31/32` gives `r ≥ 31`; `σ = 1/2` is Hooley's case `r ≥ 1`.
-/
import Mathlib
import RankArtin.Main
import RankArtin.Sieve5

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section
open scoped Classical

structure Pieces31 : Prop where
  smoothed : QuasiSmoothed
  upper : QuasiUpper
  asymp : QuasiAsympFromSmoothed
  galois : RadicalGalois
  splitting : RadicalSplitting
  degree : RadicalDegreeLower
  gidx : GIndexLemmas
  ord : RankOrderBound
  trans : GenDensityTranslation
  bt : WeakBrunTitchmarsh
  btNeg : WeakBrunTitchmarshNeg
  middle : MiddleFromBT5
  sieve : SieveDensity5
  bdens : RadicalBridgeDensity
  bupper : RadicalBridgeUpper
  series : PrimeSeriesBound

/-- The rank-`r` Artin theorem from the pieces and a zero-free half-plane `Re s > σ`: for a
non-empty set `S` of `r` primes with `σ (1 + 1/r) ≤ 1`, the primes `p` such that `S` generates
`(ℤ/p)^×` have density `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [ℚ(ζ_k, S^{1/k}) : ℚ]`
(`k = ∏ T`), and `δ ≥ 1/12`. -/
theorem artin_rank_of_zeroFree_of_pieces (P : Pieces31) (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ < 1)
    (hZ : ZeroFreeAll σ) (S : Finset ℕ) (hne : S.Nonempty) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hr : σ * (1 + 1 / (S.card : ℝ)) ≤ 1) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} := by
  have hA : SplitThetaAsympQ σ := P.asymp _ (P.smoothed _ hσ hσ1)
  have hU : SplitThetaUpperQ σ σ := P.upper _ hσ hσ1
  have hD : RadicalDensity S := P.bdens _ hA hZ P.galois P.splitting P.gidx S hne hS
  obtain ⟨A, C, N₀, hSU⟩ := P.bupper _ _ (by linarith) hU hZ P.gidx S hne hS
  obtain ⟨c, hc⟩ := P.ord S hne hS
  have hndvd : ∀ p : ℕ, S.sup id < p → ∀ ℓ ∈ S, ¬ p ∣ ℓ := by
    intro p hp ℓ hℓ hd
    have h1 : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
    have h2 := Nat.le_of_dvd (hS ℓ hℓ).pos hd
    omega
  have hinv : (0 : ℝ) < 1 / (S.card : ℝ) := by
    have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    positivity
  let V : IndexSieve5 :=
    { i := gindex S
      n := fun p => p - 1
      B := S.sup id
      w := fun T => ((Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ))⁻¹
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c
      N₀ := N₀
      θ := σ
      ρ := 1 + 1 / (S.card : ℝ)
      θ_pos := by linarith
      one_lt_ρ := by linarith
      θ_mul_ρ := hr
      n_le := fun p => by omega
      n_pos := fun p hp hB => by have := hp.two_le; omega
      i_dvd := fun p hp hB => Dvd.intro_left _ (P.gidx S p hp (hndvd p hB)).1
      dens := fun T hT => by
        have h := hD _ (KSIEVE_sqfree T hT)
        refine h.congr (fun N => ?_)
        simp only [forall_dvd_iff_prod_dvd T hT]
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div]
        exact h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := P.series.1
      ord := hc
      middle := P.middle P.bt P.btNeg σ hσ hσ1 (fun p => p - 1)
        (fun p => Or.inl rfl) }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve V
  refine ⟨D, ?_, ?_, ?_⟩
  · have hw : ∀ q : Nat.Primes,
        V.w {(q : ℕ)} ≤ 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := by
      intro q
      have hdeg := P.degree S q hne hS q.2
      have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
      have hpos : (0 : ℝ) < ((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1) := by nlinarith
      have h2 : (((q : ℕ) * ((q : ℕ) - 1) : ℕ) : ℝ) ≤
          (Module.finrank ℚ (RadicalField S q) : ℝ) := by exact_mod_cast hdeg
      rw [Nat.cast_mul, Nat.cast_sub q.2.one_le, Nat.cast_one] at h2
      have hprod : (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x) = (q : ℕ) := Finset.prod_singleton _ _
      show ((Module.finrank ℚ (RadicalField S (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x)) : ℝ))⁻¹ ≤ _
      rw [hprod, ← one_div]
      exact one_div_le_one_div_of_le hpos h2
    have h3 := hsum.tsum_le_tsum hw P.series.1
    linarith [P.series.2]
  · refine hlev.congr (fun y => ?_)
    unfold IndexSieve5.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · exact (P.trans P.gidx S D (fun h => Nat.not_prime_zero (hS 0 h))).mpr hdens

/-- The case `σ = 31/32`: at least `31` primes. -/
theorem artin_rank31_of_pieces (P : Pieces31) (hZ : ZeroFreeAll (31 / 32)) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime) (hr : 31 ≤ S.card) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine artin_rank_of_zeroFree_of_pieces P (31 / 32) (by norm_num) (by norm_num) hZ S hne hS ?_
  have hcard : (31 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hr
  have h1 : 1 / (S.card : ℝ) ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) hcard
  nlinarith

end

end RankArtin

#print axioms RankArtin.artin_rank_of_zeroFree_of_pieces
#print axioms RankArtin.artin_rank31_of_pieces
