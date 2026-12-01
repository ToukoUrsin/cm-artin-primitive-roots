/-
SPLIT (part PSPLIT; port of CircleArtin/W/CSPLIT.lean with parameters, 30 November 2026):
`p ∤ bad·k` splits completely in the circle division field `M_k` iff `divPolyZ m n k` has `k`
distinct roots modulo `p` (given that `divPolyZ m n k` is separable modulo `p`).
The general criterion is `CircleArtin.CSPLIT.splitsCompletely_iff_roots` (CSPLITB.lean), adapted from
`Artin.SPLIT2.kummerSplitting_aux` (ArtinPrimitiveRoots/W/SPLIT2.lean, Copyright 2026 Touko Ursin,
Apache License 2.0).  Changed 30 November 2026: applied to the Dickson polynomial
`D_k(X, 25) - 6·5^(k-1)` in place of `X^k - a`.  Changed 30 November 2026 (part PSPLIT):
applied to `D_k(X, ℓ²) - 2A·ℓ^(k-1)`.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.CSPLIT

open Polynomial NumberField

namespace PiArtin

open Artin CircleArtin

theorem PSPLIT_divPolyZ_natDegree_le (m n : ℤ) (k : ℕ) : (divPolyZ m n k).natDegree ≤ k := by
  rw [divPolyZ, natDegree_sub_C]
  exact CSPLIT.dickson_one_natDegree_le _ k

theorem PSPLIT_divPolyZ_coeff (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : (divPolyZ m n k).coeff k = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [divPolyZ, coeff_sub, Nat.succ_eq_add_one, CSPLIT.dickson_one_coeff, coeff_C_succ, sub_zero]

/-- `divPolyZ m n k` is monic (`k ≥ 1`). -/
theorem PSPLIT_divPolyZ_monic (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : (divPolyZ m n k).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one k (PSPLIT_divPolyZ_natDegree_le m n k)
    (PSPLIT_divPolyZ_coeff m n hk)

/-- `divPolyZ m n k` has degree `k` (`k ≥ 1`). -/
theorem PSPLIT_divPolyZ_natDegree (m n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (divPolyZ m n k).natDegree = k :=
  le_antisymm (PSPLIT_divPolyZ_natDegree_le m n k)
    (le_natDegree_of_ne_zero (by rw [PSPLIT_divPolyZ_coeff m n hk]; exact one_ne_zero))

/-- For `p ∤ bad·k`: `p` splits completely in `M_k` iff `divPolyZ m n k` has `k` distinct roots
modulo `p`. -/
theorem PSPLIT_circleSplitsIffRoots (m n : ℤ) (hsepmod : DivPolySeparableMod m n) :
    ∀ k p : ℕ, k ≠ 0 → p.Prime → ¬ p ∣ bad m n * k →
      (SplitsCompletely (CircleField m n k) p ↔ HasAllRootsMod m n k p) := by
  intro k p hk hp hpk
  have hG : IsGalois ℚ (CircleField m n k) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hsplit : ((divPolyZ m n k).map (Int.castRingHom (CircleField m n k))).Splits := by
    have h : ((divPoly m n k).map (algebraMap ℚ (CircleField m n k))).Splits :=
      SplittingField.splits (divPoly m n k)
    have e : ((divPolyZ m n k).map (Int.castRingHom ℚ)).map (algebraMap ℚ (CircleField m n k)) =
        (divPolyZ m n k).map (Int.castRingHom (CircleField m n k)) := by
      rw [Polynomial.map_map]
      congr 1
    exact e ▸ h
  have hgen : Algebra.adjoin ℚ
      (((divPolyZ m n k).map (Int.castRingHom ℚ)).rootSet (CircleField m n k)) = ⊤ :=
    SplittingField.adjoin_rootSet (divPoly m n k)
  have key := CSPLIT.splitsCompletely_iff_roots (K := CircleField m n k) (divPolyZ m n k)
    (PSPLIT_divPolyZ_monic m n hk) p hp (hsepmod k p hk hp hpk) hsplit hgen
  rw [key, PSPLIT_divPolyZ_natDegree m n hk]
  rfl

theorem circleSplittingOf (m n : ℤ) (_h : Good m n) :
    DivPolySeparableMod m n → CircleRootsMod m n → CircleSplitting m n :=
  fun h1 h2 k p hk hp hpk =>
    (PSPLIT_circleSplitsIffRoots m n h1 k p hk hp hpk).trans (h2 k p hk hp hpk)

end PiArtin

#print axioms PiArtin.circleSplittingOf
