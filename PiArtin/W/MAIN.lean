/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PMAIN: the composition `CirclePieces m n → CircleArtinStatement m n` (Artin's conjecture for
the point `((m² - n²)/ℓ, 2mn/ℓ)` of the circle, `ℓ = m² + n²` an odd prime).
Port of `CircleArtin/Main.lean` (`circle_artin_of_pieces`) with the parameters `(m, n)`
(30 November 2026): the sieve has `B = bad m n`, and `single`, `dens` are fields of `CirclePieces`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.Basic

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace PiArtin

noncomputable section
open scoped Classical

theorem PMAIN_circleCard (p : ℕ) :
    CircleArtin.circleCard p = p - 1 ∨ CircleArtin.circleCard p = p + 1 := by
  unfold CircleArtin.circleCard
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Artin's conjecture for the point `P = (A/ℓ, B/ℓ)` of the circle, from the pieces: the primes
`p` such that `P` generates the group of `𝔽_p`-points of `x² + y² = 1` have the natural density
`δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ]` (`k = ∏ T`), and `δ ≥ 1/12`. -/
theorem circleMain (m n : ℤ) (h : Good m n) : CircleMain m n := by
  intro P
  obtain ⟨A, C, N₀, hSU⟩ := P.single
  obtain ⟨c, hc⟩ := P.ord
  have hD : CircleDensity m n := P.dens
  have hcc := PMAIN_circleCard
  let V : RankArtin.IndexSieve5 :=
    { i := cindex m n
      n := CircleArtin.circleCard
      B := bad m n
      w := fun T => ((Module.finrank ℚ (CircleField m n (∏ q ∈ T, q)) : ℝ))⁻¹
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c
      N₀ := N₀
      θ := 1 / 2
      ρ := 2
      θ_pos := by norm_num
      one_lt_ρ := by norm_num
      θ_mul_ρ := by norm_num
      n_le := fun p => by
        rcases hcc p with h | h <;> omega
      n_pos := fun p hp hB => by
        have := hp.two_le
        rcases hcc p with h | h <;> omega
      i_dvd := fun p hp hB => Dvd.intro_left _ (P.cidx p hp (h.not_dvd_bad_of_lt hB)).1
      dens := fun T hT => by
        have h := hD _ (KSIEVE_sqfree T hT)
        refine h.congr (fun N => ?_)
        simp only [RankArtin.forall_dvd_iff_prod_dvd T hT]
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
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) CircleArtin.circleCard hcc }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve V
  refine ⟨D, ?_, ?_, ?_⟩
  · have hw : ∀ q : Nat.Primes,
        V.w {(q : ℕ)} ≤ 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := by
      intro q
      have hdeg := P.degree q q.2
      have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
      have hpos : (0 : ℝ) < ((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1) := by nlinarith
      have h2 : (((q : ℕ) * ((q : ℕ) - 1) : ℕ) : ℝ) ≤
          (Module.finrank ℚ (CircleField m n q) : ℝ) := by exact_mod_cast hdeg
      rw [Nat.cast_mul, Nat.cast_sub q.2.one_le, Nat.cast_one] at h2
      have hprod : (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x) = (q : ℕ) := Finset.prod_singleton _ _
      show ((Module.finrank ℚ (CircleField m n (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x)) : ℝ))⁻¹ ≤ _
      rw [hprod, ← one_div]
      exact one_div_le_one_div_of_le hpos h2
    have h3 := hsum.tsum_le_tsum hw P.series.1
    linarith [P.series.2]
  · refine hlev.congr (fun y => ?_)
    unfold RankArtin.IndexSieve5.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · exact (P.trans P.cidx D).mpr hdens

end

end PiArtin

#print axioms PiArtin.circleMain
