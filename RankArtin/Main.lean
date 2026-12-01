/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Composition of the pieces of the rank-r Artin theorem.  Every piece is a field of `Pieces`;
`RankArtin/Final.lean` fills them with the proved theorems.
-/
import Mathlib
import RankArtin.Interfaces
import ArtinPrimitiveRoots.W.KSIEVE

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section
open scoped Classical

/-- `∑_q 1 / (q (q - 1)) ≤ 11/12`, the sum over all primes `q`. -/
def PrimeSeriesBound : Prop :=
  Summable (fun q : Nat.Primes => 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) ∧
    ∑' q : Nat.Primes, 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) ≤ 11 / 12

structure Pieces : Prop where
  zeroFree : ZeroFreeAll (31 / 32)
  smoothed : QuasiSmoothed
  upper : QuasiUpper
  asymp : QuasiAsympFromSmoothed
  galois : RadicalGalois
  splitting : RadicalSplitting
  degree : RadicalDegreeLower
  gidx : GIndexLemmas
  ord : RankOrderBound
  trans : GenDensityTranslation
  sieve : SieveDensity3
  bdens : RadicalBridgeDensity
  bupper : RadicalBridgeUpper
  series : PrimeSeriesBound

theorem forall_dvd_iff_prod_dvd (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (n : ℕ) :
    (∀ q ∈ T, q ∣ n) ↔ (∏ q ∈ T, q) ∣ n :=
  ⟨fun h => Finset.prod_primes_dvd n (fun q hq => (hT q hq).prime) h,
    fun h q hq => dvd_trans (Finset.dvd_prod_of_mem _ hq) h⟩

/-- The rank-`r` Artin theorem from the pieces: for a set `S` of at least `32` primes, the primes `p`
such that `S` generates `(ℤ/p)^×` have density `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} /
[ℚ(ζ_k, S^{1/k}) : ℚ]` (`k = ∏ T`), and `δ ≥ 1/12`. -/
theorem artin_rank_of_pieces (P : Pieces) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hr : 32 ≤ S.card) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime} := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hA : SplitThetaAsympQ (31 / 32) :=
    P.asymp _ (P.smoothed _ (by norm_num) (by norm_num))
  have hU : SplitThetaUpperQ (31 / 32) (31 / 32) := P.upper _ (by norm_num) (by norm_num)
  have hD : RadicalDensity S := P.bdens _ hA P.zeroFree P.galois P.splitting P.gidx S hne hS
  obtain ⟨A, C, N₀, hSU⟩ := P.bupper _ _ (by norm_num) hU P.zeroFree P.gidx S hne hS
  obtain ⟨c, hc⟩ := P.ord S hne hS
  have hndvd : ∀ p : ℕ, S.sup id < p → ∀ ℓ ∈ S, ¬ p ∣ ℓ := by
    intro p hp ℓ hℓ hd
    have h1 : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
    have h2 := Nat.le_of_dvd (hS ℓ hℓ).pos hd
    omega
  have hcard : (32 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hr
  let V : IndexSieve3 :=
    { i := gindex S
      B := S.sup id
      w := fun T => ((Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ))⁻¹
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c
      N₀ := N₀
      θ := 31 / 32
      ρ := 1 + 1 / (S.card : ℝ)
      θ_pos := by norm_num
      one_le_ρ := by
        have : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
        linarith
      θ_mul_ρ := by
        have h1 : 1 / (S.card : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) hcard
        nlinarith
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
      ord := hc }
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
    unfold IndexSieve3.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · exact (P.trans P.gidx S D (fun h => Nat.not_prime_zero (hS 0 h))).mpr hdens

end

end RankArtin

#print axioms RankArtin.artin_rank_of_pieces
