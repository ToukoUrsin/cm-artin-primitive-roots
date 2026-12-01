/-
SPLIT (part LSPLIT; port of PiArtin/W/SPLIT.lean to the parameters (P, Q), 1 December 2026):
p ∤ bad·k splits completely in the torus division field M_k iff divPolyZ P Q k has k distinct
roots modulo p (given that divPolyZ P Q k is separable modulo p).
The general criterion is CircleArtin.CSPLIT.splitsCompletely_iff_roots (CSPLITB.lean), adapted from
Artin.SPLIT2.kummerSplitting_aux (ArtinPrimitiveRoots/W/SPLIT2.lean, Copyright 2026 Touko Ursin,
Apache License 2.0).  Changed 30 November 2026: applied to the Dickson polynomial
D_k(X, 25) - 6·5^(k-1) in place of X^k - a.  Changed 30 November 2026 (part PSPLIT):
applied to D_k(X, ℓ²) - 2A·ℓ^(k-1).  Changed 1 December 2026 (part LSPLIT): applied to
D_k(X, Q²) - V·Q^(k-1).
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CSPLIT

open Polynomial NumberField

namespace LucasArtin

open Artin

theorem LSPLIT_divPolyZ_natDegree_le (P Q : ℤ) (k : ℕ) : (divPolyZ P Q k).natDegree ≤ k := by
  rw [divPolyZ, natDegree_sub_C]
  exact CircleArtin.CSPLIT.dickson_one_natDegree_le _ k

theorem LSPLIT_divPolyZ_coeff (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) : (divPolyZ P Q k).coeff k = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [divPolyZ, coeff_sub, Nat.succ_eq_add_one, CircleArtin.CSPLIT.dickson_one_coeff, coeff_C_succ,
    sub_zero]

/-- divPolyZ P Q k is monic (k ≥ 1). -/
theorem LSPLIT_divPolyZ_monic (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) : (divPolyZ P Q k).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one k (LSPLIT_divPolyZ_natDegree_le P Q k)
    (LSPLIT_divPolyZ_coeff P Q hk)

/-- divPolyZ P Q k has degree k (k ≥ 1). -/
theorem LSPLIT_divPolyZ_natDegree (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (divPolyZ P Q k).natDegree = k :=
  le_antisymm (LSPLIT_divPolyZ_natDegree_le P Q k)
    (le_natDegree_of_ne_zero (by rw [LSPLIT_divPolyZ_coeff P Q hk]; exact one_ne_zero))

/-- For p ∤ bad·k: p splits completely in M_k iff divPolyZ P Q k has k distinct roots
modulo p. -/
theorem LSPLIT_torusSplitsIffRoots (P Q : ℤ) (hsepmod : DivPolySeparableMod P Q) :
    ∀ k p : ℕ, k ≠ 0 → p.Prime → ¬ p ∣ bad P Q * k →
      (SplitsCompletely (TorusField P Q k) p ↔ HasAllRootsMod P Q k p) := by
  intro k p hk hp hpk
  have hG : IsGalois ℚ (TorusField P Q k) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hsplit : ((divPolyZ P Q k).map (Int.castRingHom (TorusField P Q k))).Splits := by
    have h : ((divPoly P Q k).map (algebraMap ℚ (TorusField P Q k))).Splits :=
      SplittingField.splits (divPoly P Q k)
    have e : ((divPolyZ P Q k).map (Int.castRingHom ℚ)).map (algebraMap ℚ (TorusField P Q k)) =
        (divPolyZ P Q k).map (Int.castRingHom (TorusField P Q k)) := by
      rw [Polynomial.map_map]
      congr 1
    exact e ▸ h
  have hgen : Algebra.adjoin ℚ
      (((divPolyZ P Q k).map (Int.castRingHom ℚ)).rootSet (TorusField P Q k)) = ⊤ :=
    SplittingField.adjoin_rootSet (divPoly P Q k)
  have key := CircleArtin.CSPLIT.splitsCompletely_iff_roots (K := TorusField P Q k) (divPolyZ P Q k)
    (LSPLIT_divPolyZ_monic P Q hk) p hp (hsepmod k p hk hp hpk) hsplit hgen
  rw [key, LSPLIT_divPolyZ_natDegree P Q hk]
  rfl

theorem torusSplittingOf (P Q : ℤ) (_h : NonDeg P Q) :
    DivPolySeparableMod P Q → TorusRootsMod P Q → TorusSplitting P Q :=
  fun h1 h2 k p hk hp hpk =>
    (LSPLIT_torusSplitsIffRoots P Q h1 k p hk hp hpk).trans (h2 k p hk hp hpk)

end LucasArtin

#print axioms LucasArtin.torusSplittingOf
