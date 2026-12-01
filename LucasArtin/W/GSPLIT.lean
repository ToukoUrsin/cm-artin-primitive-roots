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

Part LROOTS, 1 December 2026: ported from PiArtin/W/GSPLIT.lean to the parameters (P Q : ℤ):
the piece CMSplitting P Q.  For p ∤ bad·k: p splits completely in K_k = splitting field of
kumPolyZ P Q k = Y^(2k) - V·Q^(k-1) Y^k + (Q²)^k iff D = disc P Q is a square modulo p,
k ∣ tcard P Q p and rot P Q p ^ (tcard P Q p / k) = 1.  Changes: "p ≡ 1 mod 4" ↦
"IsSquare (D : ZMod p)", circleCard p ↦ tcard P Q p, a = (V + P s)/(2Q) with s² = D;
GSPLIT_pow_iff is restated here for tcard (it was specific to circleCard).
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CSPLITB
import LucasArtin.W.ROOTSA
import LucasArtin.W.GSPLITA

open Polynomial NumberField

namespace LucasArtin

open Artin

/-- With a^p = a or a⁻¹ according to D being a square modulo p or not: every k-th root w of a or
a⁻¹ has w^(p-1) = 1 iff D is a square modulo p, k ∣ tcard P Q p and a^(tcard P Q p / k) = 1. -/
theorem GSPLIT_pow_iff (P Q : ℤ) {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [IsAlgClosed L]
    (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0) (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1)
    (hfrob : (a ^ p = a ∧ tcard P Q p = p - 1) ∨ (a ^ p = a⁻¹ ∧ tcard P Q p = p + 1)) :
    (∀ w : L, (w ^ k = a ∨ w ^ k = a⁻¹) → w ^ (p - 1) = 1) ↔
      IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tcard P Q p ∧ a ^ (tcard P Q p / k) = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  constructor
  · intro H
    obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq a hk0
    have h3 := H w0 (Or.inl hw0)
    have hap1 : a ^ (p - 1) = 1 := by
      rw [← hw0, ← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hap : a ^ p = a := by
      calc a ^ p = a ^ (p - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = a := by rw [hap1, one_mul]
    rcases hfrob with ⟨-, hn⟩ | ⟨hf, -⟩
    · have h41 : IsSquare ((disc P Q : ℤ) : ZMod p) := by
        unfold tcard at hn
        split_ifs at hn with h
        · exact h
        · omega
      have : NeZero (k : L) := ⟨hkL⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L k
      have h1 : (ζ * w0) ^ k = a := by rw [mul_pow, hζ.pow_eq_one, one_mul, hw0]
      have h4 := H _ (Or.inl h1)
      rw [mul_pow, h3, mul_one] at h4
      have hdvd : k ∣ p - 1 := hζ.dvd_of_pow_eq_one _ h4
      rw [hn]
      refine ⟨h41, hdvd, ?_⟩
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, Nat.mul_div_cancel_left m hk0, ← hw0, ← pow_mul, ← hm]
      exact h3
    · exfalso
      apply haa
      have h1 : a = a⁻¹ := hap.symm.trans hf
      calc a * a = a * a⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ ha
  · rintro ⟨h41, hdvd, h⟩ w hw
    have hn : tcard P Q p = p - 1 := by simp [tcard, h41]
    rw [hn] at hdvd h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_div_cancel_left m hk0] at h
    rcases hw with hw | hw
    · rw [hm, pow_mul, hw, h]
    · rw [hm, pow_mul, hw, inv_pow, h, inv_one]

/-- kumPolyZ P Q k has 2k distinct roots modulo p iff D is a square modulo p, k ∣ tcard P Q p and
rot P Q p ^ (tcard P Q p / k) = 1 (p ∤ bad·k). -/
theorem GSPLIT_rootsMod (P Q : ℤ) (h : NonDeg P Q) (k p : ℕ) (hk : k ≠ 0) (hp : p.Prime)
    (hdiv : ¬ p ∣ bad P Q * k) :
    ((kumPolyZ P Q k).map (Int.castRingHom (ZMod p))).Separable ∧
    ((∃ s : Finset (ZMod p), s.card = 2 * k ∧
        ∀ x ∈ s, ((kumPolyZ P Q k).map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tcard P Q p ∧
        rot P Q p ^ (tcard P Q p / k) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hbad : ¬ p ∣ bad P Q := fun h' => hdiv (dvd_mul_of_dvd_left h' k)
  have hpk : ¬ p ∣ k := fun h' => hdiv (dvd_mul_of_dvd_right h' _)
  have hkF : (k : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hpk
  obtain ⟨-, hPF, hQF, hDF⟩ := ROOTS_cast_ne (L := ZMod p) P Q hbad
  have hsep : ((kumPolyZ P Q k).map (Int.castRingHom (ZMod p))).Separable :=
    GSPLIT_separable P Q k hk hkF hPF hQF hDF
  refine ⟨hsep, ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, hl, ha0, hmul, haa, h6, hfrob⟩ := ROOTS_setup P Q h hbad s hs
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  have hnat : ((kumPolyZ P Q k).map (Int.castRingHom (ZMod p))).natDegree = 2 * k := by
    rw [(GSPLIT_kumPolyZ_monic P Q hk).natDegree_map, GSPLIT_kumPolyZ_natDegree P Q hk]
  have hmm : ((kumPolyZ P Q k).map (Int.castRingHom (ZMod p))).map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) =
      (kumPolyZ P Q k).map (Int.castRingHom (AlgebraicClosure (ZMod p))) := by
    rw [Polynomial.map_map]
    congr 1
  have key := CircleArtin.GSPLIT_allRoots_iff (L := AlgebraicClosure (ZMod p)) _ hsep
  rw [hnat, hmm] at key
  simp only [GSPLIT_eval] at key
  rw [key, GSPLIT_rational_iff k hk _ _ hl (ROOTS_intCast_pow _) (ROOTS_a P Q s) ha0 h6,
    GSPLIT_pow_iff P Q k hk hkL (ROOTS_a P Q s) ha0 haa hfrob,
    ROOTS_rot_pow_eq_one_iff_a P Q h hbad s hs]

/-- CMGalois P Q (a splitting field in characteristic zero). -/
theorem GSPLIT_galois (P Q : ℤ) (k : ℕ) : IsGalois ℚ (CMField P Q k) :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Splitting criterion in K_k for p ∤ bad·k. -/
theorem cmSplitting (P Q : ℤ) (h : NonDeg P Q) : CMSplitting P Q := by
  intro k p hk hp hpk
  have hG : IsGalois ℚ (CMField P Q k) := GSPLIT_galois P Q k
  have hsplit : ((kumPolyZ P Q k).map (Int.castRingHom (CMField P Q k))).Splits := by
    have h' : ((kumPoly P Q k).map (algebraMap ℚ (CMField P Q k))).Splits :=
      SplittingField.splits (kumPoly P Q k)
    have e : ((kumPolyZ P Q k).map (Int.castRingHom ℚ)).map (algebraMap ℚ (CMField P Q k)) =
        (kumPolyZ P Q k).map (Int.castRingHom (CMField P Q k)) := by
      rw [Polynomial.map_map]
      congr 1
    exact e ▸ h'
  have hgen : Algebra.adjoin ℚ
      (((kumPolyZ P Q k).map (Int.castRingHom ℚ)).rootSet (CMField P Q k)) = ⊤ :=
    SplittingField.adjoin_rootSet (kumPoly P Q k)
  obtain ⟨hsep, hroots⟩ := GSPLIT_rootsMod P Q h k p hk hp hpk
  have key := CircleArtin.CSPLIT.splitsCompletely_iff_roots (K := CMField P Q k)
    (kumPolyZ P Q k) (GSPLIT_kumPolyZ_monic P Q hk) p hp hsep hsplit hgen
  rw [key, GSPLIT_kumPolyZ_natDegree P Q hk]
  exact hroots

/-- The piece in the form with the (unused) hypothesis CMGalois P Q. -/
theorem cmSplittingOf (P Q : ℤ) (h : NonDeg P Q) : CMGalois P Q → CMSplitting P Q :=
  fun _ => cmSplitting P Q h

end LucasArtin

#print axioms LucasArtin.cmSplitting
#print axioms LucasArtin.cmSplittingOf
