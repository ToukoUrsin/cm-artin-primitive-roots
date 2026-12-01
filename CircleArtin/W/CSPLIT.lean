/-
CSPLIT: `p ∤ 10k` splits completely in the circle division field `M_k` iff `divPolyZ k` has `k`
distinct roots modulo `p` (given that `divPolyZ k` is separable modulo `p`).
The general criterion is `CircleArtin.CSPLIT.splitsCompletely_iff_roots` (CSPLITB.lean), adapted from
`Artin.SPLIT2.kummerSplitting_aux` (ArtinPrimitiveRoots/W/SPLIT2.lean, Copyright 2026 Touko Ursin,
Apache License 2.0).  Changed 30 November 2026: applied to the Dickson polynomial
`D_k(X, 25) - 6·5^(k-1)` in place of `X^k - a`.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CSPLITB

open Polynomial NumberField

namespace CircleArtin

open Artin

namespace CSPLIT

theorem dickson_one_natDegree_le (a : ℤ) : ∀ n : ℕ, (dickson 1 a n).natDegree ≤ n
  | 0 => by
    have h : dickson 1 a 0 = C 2 := by
      rw [dickson_zero]; norm_num
    rw [h, natDegree_C]
  | 1 => by rw [dickson_one]; exact natDegree_X_le
  | n + 2 => by
    rw [dickson_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 := dickson_one_natDegree_le a (n + 1)
      have h2 : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    · refine (natDegree_C_mul_le _ _).trans ?_
      have h1 := dickson_one_natDegree_le a n
      omega

theorem dickson_one_coeff (a : ℤ) : ∀ n : ℕ, (dickson 1 a (n + 1)).coeff (n + 1) = 1
  | 0 => by simp
  | n + 1 => by
    show (dickson 1 a (n + 2)).coeff (n + 2) = 1
    rw [dickson_add_two, coeff_sub, coeff_X_mul, coeff_C_mul, dickson_one_coeff a n,
      coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (dickson_one_natDegree_le a n) (by omega))]
    simp

theorem divPolyZ_natDegree_le (k : ℕ) : (divPolyZ k).natDegree ≤ k := by
  rw [divPolyZ, natDegree_sub_C]
  exact dickson_one_natDegree_le _ k

theorem divPolyZ_coeff {k : ℕ} (hk : k ≠ 0) : (divPolyZ k).coeff k = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [divPolyZ, coeff_sub, Nat.succ_eq_add_one, dickson_one_coeff, coeff_C_succ, sub_zero]

/-- `divPolyZ k` is monic (`k ≥ 1`). -/
theorem divPolyZ_monic {k : ℕ} (hk : k ≠ 0) : (divPolyZ k).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one k (divPolyZ_natDegree_le k) (divPolyZ_coeff hk)

/-- `divPolyZ k` has degree `k` (`k ≥ 1`). -/
theorem divPolyZ_natDegree {k : ℕ} (hk : k ≠ 0) : (divPolyZ k).natDegree = k :=
  le_antisymm (divPolyZ_natDegree_le k)
    (le_natDegree_of_ne_zero (by rw [divPolyZ_coeff hk]; exact one_ne_zero))

end CSPLIT

theorem circleSplitsIffRoots : CircleSplitsIffRoots := by
  intro hsepmod k p hk hp hpk
  have hG : IsGalois ℚ (CircleField k) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hsplit : ((divPolyZ k).map (Int.castRingHom (CircleField k))).Splits := by
    have h : ((divPoly k).map (algebraMap ℚ (CircleField k))).Splits :=
      SplittingField.splits (divPoly k)
    have e : ((divPolyZ k).map (Int.castRingHom ℚ)).map (algebraMap ℚ (CircleField k)) =
        (divPolyZ k).map (Int.castRingHom (CircleField k)) := by
      rw [Polynomial.map_map]
      congr 1
    exact e ▸ h
  have hgen : Algebra.adjoin ℚ
      (((divPolyZ k).map (Int.castRingHom ℚ)).rootSet (CircleField k)) = ⊤ :=
    SplittingField.adjoin_rootSet (divPoly k)
  have key := CSPLIT.splitsCompletely_iff_roots (K := CircleField k) (divPolyZ k)
    (CSPLIT.divPolyZ_monic hk) p hp (hsepmod k p hk hp hpk) hsplit hgen
  rw [key, CSPLIT.divPolyZ_natDegree hk]
  rfl

theorem circleSplittingOf : DivPolySeparableMod → CircleRootsMod → CircleSplitting :=
  fun h1 h2 k p hk hp hpk => (circleSplitsIffRoots h1 k p hk hp hpk).trans (h2 k p hk hp hpk)

end CircleArtin

#print axioms CircleArtin.circleSplitsIffRoots
#print axioms CircleArtin.circleSplittingOf
