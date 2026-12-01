/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PMAIN: the composition `CirclePieces m n → CircleArtinStatement m n` (Artin's conjecture for
the point `((m² - n²)/ℓ, 2mn/ℓ)` of the circle, `ℓ = m² + n²` an odd prime).
Port of `CircleArtin/Main.lean` (`circle_artin_of_pieces`) with the parameters `(m, n)`
(30 November 2026): the sieve has `B = bad m n`, and `single`, `dens` are fields of `CirclePieces`.

Part LMAIN, 1 December 2026: ported from `PiArtin/W/MAIN.lean` to the parameters `(P, Q)`
(`TorusPieces P Q → TorusStatement P Q`): `B = bad P Q`, `i = tindex P Q`, `n = tcard P Q`; the
numerical lower bound `1/12` and the degree hypothesis are gone, the statement carries
`Summable (1/[M_q : ℚ])` and `1 - ∑' q, 1/[M_q : ℚ] ≤ δ` as the sieve gives them.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace LucasArtin

noncomputable section
open scoped Classical

theorem LMAIN_tcard (P Q : ℤ) (p : ℕ) : tcard P Q p = p - 1 ∨ tcard P Q p = p + 1 := by
  unfold tcard
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Artin's conjecture for the norm-one element `a = α/β` on its torus, from the pieces: the primes
`p` such that `a` generates the group of `𝔽_p`-points of `x² - D y² = 1` have the natural density
`δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ]` (`k = ∏ T`), the series `∑_q 1/[M_q : ℚ]`
converges, and `δ ≥ 1 - ∑_q 1/[M_q : ℚ]`. -/
theorem torusMain (P Q : ℤ) (h : NonDeg P Q) : TorusMain P Q := by
  intro S
  obtain ⟨A, C, N₀, hSU⟩ := S.single
  obtain ⟨c, hc⟩ := S.ord
  have hD : TorusDensity P Q := S.dens
  have hcc := LMAIN_tcard P Q
  let V : RankArtin.IndexSieve5 :=
    { i := tindex P Q
      n := tcard P Q
      B := bad P Q
      w := fun T => ((Module.finrank ℚ (TorusField P Q (∏ q ∈ T, q)) : ℝ))⁻¹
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
      i_dvd := fun p hp hB => Dvd.intro_left _ (S.tidx p hp (h.not_dvd_bad_of_lt hB)).1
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
      summable := S.series.1
      ord := hc
      middle := S.middle S.bt S.btNeg (1 / 2) le_rfl (by norm_num) (tcard P Q) hcc }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := S.sieve V
  have hw : ∀ q : Nat.Primes,
      V.w {(q : ℕ)} = ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹ := by
    intro q
    have hprod : (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x) = (q : ℕ) := Finset.prod_singleton _ _
    show ((Module.finrank ℚ (TorusField P Q (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x)) : ℝ))⁻¹ = _
    rw [hprod]
  refine ⟨D, ?_, (summable_congr hw).mp hsum, ?_, ?_⟩
  · refine hlev.congr (fun y => ?_)
    unfold RankArtin.IndexSieve5.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · rw [← tsum_congr hw]
    exact hlow
  · exact (S.trans S.tidx D).mpr hdens

end

end LucasArtin

#print axioms LucasArtin.torusMain
