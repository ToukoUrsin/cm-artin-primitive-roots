/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part GSPLIT: the piece GaussSplitting.  For p ∤ 10k: p splits completely in the Kummer field
K_k = splitting field of Y^(2k) - 6·5^(k-1) Y^k + 25^k iff p ≡ 1 mod 4, k ∣ circleCard p and
rot p ^ (circleCard p / k) = 1.

Method: the general criterion CSPLIT.splitsCompletely_iff_roots (CSPLITB.lean) reduces the claim to
"kumPolyZ k has 2k distinct roots modulo p"; in an algebraic closure L of F_p with ι² = -1 and
a = 3/5 + ι 4/5 the roots are y = 5w, w^k = a or a⁻¹, and y ∈ F_p iff w^(p-1) = 1 (GSPLITA.lean).
The link between a and rot p is CROOTS_setup / CROOTS_rot_pow_eq_one_iff (part CROOTS).
-/
import Mathlib
import CircleArtin.InterfacesG
import CircleArtin.W.CSPLITB
import CircleArtin.W.CROOTS
import CircleArtin.W.GSPLITA

open Polynomial NumberField

namespace CircleArtin

open Artin

/-- With a^p = a or a⁻¹ according to p mod 4: every k-th root w of a or a⁻¹ has w^(p-1) = 1 iff
p ≡ 1 mod 4, k ∣ circleCard p and a^(circleCard p / k) = 1. -/
theorem GSPLIT_pow_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [IsAlgClosed L]
    (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0) (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1)
    (hfrob : (a ^ p = a ∧ circleCard p = p - 1) ∨ (a ^ p = a⁻¹ ∧ circleCard p = p + 1)) :
    (∀ w : L, (w ^ k = a ∨ w ^ k = a⁻¹) → w ^ (p - 1) = 1) ↔
      p % 4 = 1 ∧ k ∣ circleCard p ∧ a ^ (circleCard p / k) = 1 := by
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
    · have h41 : p % 4 = 1 := by
        unfold circleCard at hn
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
    have hn : circleCard p = p - 1 := by simp [circleCard, h41]
    rw [hn] at hdvd h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_div_cancel_left m hk0] at h
    rcases hw with hw | hw
    · rw [hm, pow_mul, hw, h]
    · rw [hm, pow_mul, hw, inv_pow, h, inv_one]

/-- kumPolyZ k has 2k distinct roots modulo p iff p ≡ 1 mod 4, k ∣ circleCard p and
rot p ^ (circleCard p / k) = 1 (p ∤ 10k). -/
theorem GSPLIT_rootsMod (k p : ℕ) (hk : k ≠ 0) (hp : p.Prime) (hdiv : ¬ p ∣ 10 * k) :
    ((kumPolyZ k).map (Int.castRingHom (ZMod p))).Separable ∧
    ((∃ s : Finset (ZMod p), s.card = 2 * k ∧
        ∀ x ∈ s, ((kumPolyZ k).map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      p % 4 = 1 ∧ k ∣ circleCard p ∧ rot p ^ (circleCard p / k) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hdiv (dvd_mul_of_dvd_left (by norm_num) k)
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hdiv (dvd_mul_of_dvd_left (by norm_num) k)
  have hpk : ¬ p ∣ k := fun h => hdiv (dvd_mul_of_dvd_right h 10)
  have hkF : (k : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hpk
  have h2F : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have h5F : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h')
  have hsep : ((kumPolyZ k).map (Int.castRingHom (ZMod p))).Separable :=
    GSPLIT_separable k hk hkF h2F h5F
  refine ⟨hsep, ?_⟩
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, h5, ha0, hmul, haa, h6, hfrob⟩ := CROOTS_setup hp2 hp5 ι hι
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  have hnat : ((kumPolyZ k).map (Int.castRingHom (ZMod p))).natDegree = 2 * k := by
    rw [(GSPLIT_kumPolyZ_monic hk).natDegree_map, GSPLIT_kumPolyZ_natDegree hk]
  have hmm : ((kumPolyZ k).map (Int.castRingHom (ZMod p))).map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) =
      (kumPolyZ k).map (Int.castRingHom (AlgebraicClosure (ZMod p))) := by
    rw [Polynomial.map_map]
    congr 1
  have key := GSPLIT_allRoots_iff (L := AlgebraicClosure (ZMod p)) _ hsep
  rw [hnat, hmm] at key
  simp only [GSPLIT_eval] at key
  rw [key, GSPLIT_rational_iff k hk h5 (CROOTS_a p ι) ha0 h6,
    GSPLIT_pow_iff k hk hkL (CROOTS_a p ι) ha0 haa hfrob,
    CROOTS_rot_pow_eq_one_iff h2 ι hι hmul]
  rfl

/-- GaussGalois (a splitting field in characteristic zero). -/
theorem GSPLIT_galois (k : ℕ) : IsGalois ℚ (GaussField k) :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Splitting criterion in K_k for p ∤ 10k. -/
theorem gaussSplitting : GaussSplitting := by
  intro k p hk hp hpk
  have hG : IsGalois ℚ (GaussField k) := GSPLIT_galois k
  have hsplit : ((kumPolyZ k).map (Int.castRingHom (GaussField k))).Splits := by
    have h : ((kumPoly k).map (algebraMap ℚ (GaussField k))).Splits :=
      SplittingField.splits (kumPoly k)
    have e : ((kumPolyZ k).map (Int.castRingHom ℚ)).map (algebraMap ℚ (GaussField k)) =
        (kumPolyZ k).map (Int.castRingHom (GaussField k)) := by
      rw [Polynomial.map_map]
      congr 1
    exact e ▸ h
  have hgen : Algebra.adjoin ℚ
      (((kumPolyZ k).map (Int.castRingHom ℚ)).rootSet (GaussField k)) = ⊤ :=
    SplittingField.adjoin_rootSet (kumPoly k)
  obtain ⟨hsep, hroots⟩ := GSPLIT_rootsMod k p hk hp hpk
  have key := CSPLIT.splitsCompletely_iff_roots (K := GaussField k) (kumPolyZ k)
    (GSPLIT_kumPolyZ_monic hk) p hp hsep hsplit hgen
  rw [key, GSPLIT_kumPolyZ_natDegree hk]
  exact hroots

/-- The piece in the form with the (unused) hypothesis GaussGalois. -/
theorem gaussSplittingOf : GaussGalois → GaussSplitting := fun _ => gaussSplitting

end CircleArtin

#print axioms CircleArtin.gaussSplitting
#print axioms CircleArtin.gaussSplittingOf
