/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PROOTS (port of CircleArtin/W/GSPLIT.lean to pi = m + n i, 30 November 2026): the piece
GaussSplitting m n.  For p ∤ bad·k: p splits completely in the Kummer field
K_k = splitting field of Y^(2k) - 2A·l^(k-1) Y^k + (l²)^k iff p ≡ 1 mod 4, k ∣ circleCard p and
rot m n p ^ (circleCard p / k) = 1.

Method: the general criterion CSPLIT.splitsCompletely_iff_roots (CircleArtin/W/CSPLITB.lean)
reduces the claim to "kumPolyZ m n k has 2k distinct roots modulo p"; in an algebraic closure L of
F_p with ι² = -1 and a = A/l + ι B/l the roots are y = l w, w^k = a or a⁻¹, and y ∈ F_p iff
w^(p-1) = 1 (GSPLITA.lean).  The link between a and rot m n p is ROOTS_setup /
ROOTS_rot_pow_eq_one_iff (ROOTSA.lean); GSPLIT_pow_iff is used from CircleArtin/W/GSPLIT.lean.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.CSPLITB
import CircleArtin.W.GSPLIT
import PiArtin.W.ROOTSA
import PiArtin.W.GSPLITA

open Polynomial NumberField

namespace PiArtin

open Artin

/-- kumPolyZ m n k has 2k distinct roots modulo p iff p ≡ 1 mod 4, k ∣ circleCard p and
rot m n p ^ (circleCard p / k) = 1 (p ∤ bad·k). -/
theorem GSPLIT_rootsMod (m n : ℤ) (h : Good m n) (k p : ℕ) (hk : k ≠ 0) (hp : p.Prime)
    (hdiv : ¬ p ∣ bad m n * k) :
    ((kumPolyZ m n k).map (Int.castRingHom (ZMod p))).Separable ∧
    ((∃ s : Finset (ZMod p), s.card = 2 * k ∧
        ∀ x ∈ s, ((kumPolyZ m n k).map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      p % 4 = 1 ∧ k ∣ CircleArtin.circleCard p ∧
        rot m n p ^ (CircleArtin.circleCard p / k) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hbad : ¬ p ∣ bad m n := fun h' => hdiv (dvd_mul_of_dvd_left h' k)
  have hpk : ¬ p ∣ k := fun h' => hdiv (dvd_mul_of_dvd_right h' _)
  have hkF : (k : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hpk
  obtain ⟨h2F, -, -, hlF, hBF⟩ := ROOTS_cast_ne (L := ZMod p) m n hbad
  have hsep : ((kumPolyZ m n k).map (Int.castRingHom (ZMod p))).Separable :=
    GSPLIT_separable m n k hk hkF h2F hlF hBF
  refine ⟨hsep, ?_⟩
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, hl, ha0, hmul, haa, h6, hfrob⟩ := ROOTS_setup m n h hbad ι hι
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  have hnat : ((kumPolyZ m n k).map (Int.castRingHom (ZMod p))).natDegree = 2 * k := by
    rw [(GSPLIT_kumPolyZ_monic m n hk).natDegree_map, GSPLIT_kumPolyZ_natDegree m n hk]
  have hmm : ((kumPolyZ m n k).map (Int.castRingHom (ZMod p))).map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) =
      (kumPolyZ m n k).map (Int.castRingHom (AlgebraicClosure (ZMod p))) := by
    rw [Polynomial.map_map]
    congr 1
  have key := CircleArtin.GSPLIT_allRoots_iff (L := AlgebraicClosure (ZMod p)) _ hsep
  rw [hnat, hmm] at key
  simp only [GSPLIT_eval] at key
  rw [key, GSPLIT_rational_iff k hk _ _ hl (ROOTS_intCast_pow _) (ROOTS_a m n p ι) ha0 h6,
    CircleArtin.GSPLIT_pow_iff k hk hkL (ROOTS_a m n p ι) ha0 haa hfrob,
    ROOTS_rot_pow_eq_one_iff m n h h2 ι hι hmul]
  rfl

/-- GaussGalois m n (a splitting field in characteristic zero). -/
theorem GSPLIT_galois (m n : ℤ) (k : ℕ) : IsGalois ℚ (GaussField m n k) :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Splitting criterion in K_k for p ∤ bad·k. -/
theorem gaussSplitting (m n : ℤ) (h : Good m n) : GaussSplitting m n := by
  intro k p hk hp hpk
  have hG : IsGalois ℚ (GaussField m n k) := GSPLIT_galois m n k
  have hsplit : ((kumPolyZ m n k).map (Int.castRingHom (GaussField m n k))).Splits := by
    have h' : ((kumPoly m n k).map (algebraMap ℚ (GaussField m n k))).Splits :=
      SplittingField.splits (kumPoly m n k)
    have e : ((kumPolyZ m n k).map (Int.castRingHom ℚ)).map (algebraMap ℚ (GaussField m n k)) =
        (kumPolyZ m n k).map (Int.castRingHom (GaussField m n k)) := by
      rw [Polynomial.map_map]
      congr 1
    exact e ▸ h'
  have hgen : Algebra.adjoin ℚ
      (((kumPolyZ m n k).map (Int.castRingHom ℚ)).rootSet (GaussField m n k)) = ⊤ :=
    SplittingField.adjoin_rootSet (kumPoly m n k)
  obtain ⟨hsep, hroots⟩ := GSPLIT_rootsMod m n h k p hk hp hpk
  have key := CircleArtin.CSPLIT.splitsCompletely_iff_roots (K := GaussField m n k)
    (kumPolyZ m n k) (GSPLIT_kumPolyZ_monic m n hk) p hp hsep hsplit hgen
  rw [key, GSPLIT_kumPolyZ_natDegree m n hk]
  exact hroots

/-- The piece in the form with the (unused) hypothesis GaussGalois m n. -/
theorem gaussSplittingOf (m n : ℤ) (h : Good m n) : GaussGalois m n → GaussSplitting m n :=
  fun _ => gaussSplitting m n h

end PiArtin

#print axioms PiArtin.gaussSplitting
#print axioms PiArtin.gaussSplittingOf
