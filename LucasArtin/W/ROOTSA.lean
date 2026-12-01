/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PROOTS, helper file A (port of CircleArtin/W/CROOTSA.lean and of the setup part of
CircleArtin/W/CROOTS.lean to pi = m + n i, 30 November 2026): the element
a = A/l + iota B/l in a field of characteristic p (p not dividing bad m n), its link with the
rotation matrix rot m n p, the reduction of divPolyZ m n k, and the lemmas other files reuse:
ROOTS_setup, ROOTS_rot_pow_eq_one_iff, ROOTS_rot_pow_circleCard, ROOTS_pi_div.
The generic lemmas (Dickson polynomials, Frobenius, matrix powers) are imported from
CircleArtin/W/CROOTSA.lean.

Part LROOTS, 1 December 2026: ported from PiArtin/W/ROOTSA.lean to the parameters (P Q : ℤ)
(l ↦ Q, 2A ↦ V = vv P Q, ι with ι² = -1 ↦ s with s² = D = disc P Q, a = (V + P s)/(2Q),
circleCard p ↦ tcard P Q p; the case distinction p mod 4 became "D is a square modulo p or not",
by Euler's criterion; the matrix lemma ROOTS_mat_pow is new, for the matrices [c, D y; y, c]).
Lemmas other files reuse: ROOTS_cast_ne, ROOTS_ne_two, ROOTS_mat_pow, ROOTS_setup,
ROOTS_rot_pow_eq_one_iff (and the forms _a, _div), ROOTS_a_div, ROOTS_rot_pow_tcard.
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CROOTSA

open Polynomial

namespace LucasArtin

/-! ### Casts of the parameters -/

/-- V² - P² D = 4 Q² in every commutative ring. -/
theorem ROOTS_VD_sq {R : Type*} [CommRing R] (P Q : ℤ) :
    ((vv P Q : ℤ) : R) ^ 2 - ((P : ℤ) : R) ^ 2 * ((disc P Q : ℤ) : R) =
      4 * ((Q : ℤ) : R) ^ 2 := by
  unfold vv disc
  push_cast
  ring

/-- In a field of characteristic p, p not dividing bad P Q: 2, P, Q, D are nonzero. -/
theorem ROOTS_cast_ne (P Q : ℤ) {p : ℕ} {L : Type*} [Field L] [CharP L p]
    (hbad : ¬ p ∣ bad P Q) :
    (2 : L) ≠ 0 ∧ ((P : ℤ) : L) ≠ 0 ∧ ((Q : ℤ) : L) ≠ 0 ∧ ((disc P Q : ℤ) : L) ≠ 0 := by
  have hne : ((2 * P * Q * (P ^ 2 - 4 * Q) : ℤ) : L) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff L p]
    intro hd
    exact hbad (Int.natCast_dvd.mp hd)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_ofNat] at hne
  simp only [mul_ne_zero_iff] at hne
  obtain ⟨⟨⟨h2, hP⟩, hQ⟩, hD⟩ := hne
  exact ⟨h2, hP, hQ, hD⟩

/-- p does not divide bad P Q: p ≠ 2. -/
theorem ROOTS_ne_two (P Q : ℤ) {p : ℕ} (hbad : ¬ p ∣ bad P Q) : p ≠ 2 := by
  rintro rfl
  apply hbad
  unfold bad
  rw [mul_assoc, mul_assoc, Int.natAbs_mul]
  exact dvd_mul_right _ _

/-- Integers are fixed by Frobenius. -/
theorem ROOTS_intCast_pow {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (z : ℤ) : ((z : ℤ) : L) ^ p = z := by
  calc ((z : ℤ) : L) ^ p = (algebraMap (ZMod p) L (z : ZMod p)) ^ p := by rw [map_intCast]
    _ = algebraMap (ZMod p) L ((z : ZMod p) ^ p) := (map_pow _ _ _).symm
    _ = z := by rw [ZMod.pow_card, map_intCast]

/-! ### The division polynomial -/

/-- The reduction of divPolyZ P Q k in any commutative ring. -/
theorem ROOTS_map_divPolyZ {R : Type*} [CommRing R] (P Q : ℤ) (k : ℕ) :
    (divPolyZ P Q k).map (Int.castRingHom R) =
      dickson 1 (((Q : ℤ) : R) ^ 2) k -
        C (((vv P Q : ℤ) : R) * ((Q : ℤ) : R) ^ (k - 1)) := by
  rw [divPolyZ, Polynomial.map_sub, map_dickson, map_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow]

theorem ROOTS_divPoly_natDegree_le {R : Type*} [CommRing R] (l V : R) (k : ℕ) :
    (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans
    (max_le (CircleArtin.CROOTS_dickson_natDegree_le _ k) (by rw [natDegree_C]; exact Nat.zero_le _))

theorem ROOTS_divPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (l V : R) (k : ℕ)
    (hk : k ≠ 0) : dickson 1 (l ^ 2) k - C (V * l ^ (k - 1)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : R[X] => q.coeff k) h
  simp only [coeff_sub, CircleArtin.CROOTS_dickson_coeff (l ^ 2) k (by omega), coeff_C, hk,
    ↓reduceIte, sub_zero, coeff_zero] at h1
  exact one_ne_zero h1

/-- x = l (w + w⁻¹) is a root when w^k = a and l (a + a⁻¹) = V. -/
theorem ROOTS_eval_root {L : Type*} [Field L] (k : ℕ) (hk : k ≠ 0) (l V : L)
    (a : L) (ha : a ≠ 0) (h6 : l * (a + a⁻¹) = V) (w : L) (hw : w ^ k = a) :
    (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).eval (l * (w + w⁻¹)) = 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hk] at hw
    exact ha hw.symm
  have e : l * (w + w⁻¹) = l * w + l * w⁻¹ := by ring
  have hprod : (l * w) * (l * w⁻¹) = l ^ 2 := by
    have : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    linear_combination l ^ 2 * this
  rw [eval_sub, eval_C, e, CircleArtin.CROOTS_dickson_eval (l ^ 2) (l * w) (l * w⁻¹) hprod k,
    mul_pow, mul_pow, inv_pow, hw]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  linear_combination l ^ j * h6

/-! ### The matrix of multiplication by c + y s in the basis (1, s), s² = d -/

/-- Powers of the matrix [c, d y; y, c] and of the numbers c ± s y, s² = d. -/
theorem ROOTS_mat_pow {F L : Type*} [CommRing F] [CommRing L] (φ : F →+* L) (d : F) (s : L)
    (hs : s ^ 2 = φ d) (c y : F) (m : ℕ) :
    ∃ x z : F, (!![c, d * y; y, c] : Matrix (Fin 2) (Fin 2) F) ^ m = !![x, d * z; z, x] ∧
      φ x + s * φ z = (φ c + s * φ y) ^ m ∧ φ x - s * φ z = (φ c - s * φ y) ^ m := by
  induction m with
  | zero =>
    refine ⟨1, 0, ?_, by simp, by simp⟩
    rw [pow_zero, Matrix.one_fin_two, mul_zero]
  | succ m ih =>
    obtain ⟨x, z, h1, h2, h3⟩ := ih
    refine ⟨x * c + d * z * y, x * y + z * c, ?_, ?_, ?_⟩
    · rw [pow_succ, h1, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · rw [pow_succ, ← h2]
      simp only [map_add, map_mul]
      linear_combination (-(φ z * φ y)) * hs
    · rw [pow_succ, ← h3]
      simp only [map_add, map_mul]
      linear_combination (-(φ z * φ y)) * hs

/-- The element a = (V + P s)/(2Q), for a square root s of D = disc P Q. -/
noncomputable def ROOTS_a (P Q : ℤ) {L : Type*} [Field L] (s : L) : L :=
  (((vv P Q : ℤ) : L) + ((P : ℤ) : L) * s) * (2 * ((Q : ℤ) : L))⁻¹

theorem ROOTS_a_eq (P Q : ℤ) (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (s : L) :
    algebraMap (ZMod p) L ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) +
        s * algebraMap (ZMod p) L ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) = ROOTS_a P Q s := by
  simp only [ROOTS_a, map_mul, map_inv₀, map_intCast, map_ofNat]
  ring

theorem ROOTS_a_eq' (P Q : ℤ) (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (s : L) :
    algebraMap (ZMod p) L ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) -
        s * algebraMap (ZMod p) L ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) = ROOTS_a P Q (-s) := by
  simp only [ROOTS_a, map_mul, map_inv₀, map_intCast, map_ofNat]
  ring

/-- rot P Q p ^ j = 1 iff a ^ j = 1, a = (V + P s)/(2Q) in an extension L of F_p with
s² = D; core form with the needed facts as hypotheses. -/
theorem ROOTS_rot_pow_core (P Q : ℤ) {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [Algebra (ZMod p) L] (h2 : (2 : L) ≠ 0) (s : L)
    (hs : s ^ 2 = ((disc P Q : ℤ) : L)) (hs0 : s ≠ 0)
    (hmul : ROOTS_a P Q s * ROOTS_a P Q (-s) = 1) (j : ℕ) :
    rot P Q p ^ j = 1 ↔ ROOTS_a P Q s ^ j = 1 := by
  have hφd : algebraMap (ZMod p) L ((disc P Q : ℤ) : ZMod p) = ((disc P Q : ℤ) : L) :=
    map_intCast _ _
  obtain ⟨x, z, h1, h3, h4⟩ :=
    ROOTS_mat_pow (algebraMap (ZMod p) L) ((disc P Q : ℤ) : ZMod p) s (hs.trans hφd.symm)
      ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) j
  have hrot : rot P Q p = !![(vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹,
      ((disc P Q : ℤ) : ZMod p) * ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹);
      (P : ZMod p) * (2 * (Q : ZMod p))⁻¹, (vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹] := by
    have e : (P : ZMod p) * ((disc P Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹ =
        ((disc P Q : ℤ) : ZMod p) * ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) := by ring
    rw [rot, e]
  rw [hrot, h1, ← ROOTS_a_eq P Q p s, ← h3]
  have hinj := (algebraMap (ZMod p) L).injective
  constructor
  · intro h
    have hx : x = 1 := by
      have := congrFun (congrFun h 0) 0
      simpa using this
    have hz : z = 0 := by
      have := congrFun (congrFun h 1) 0
      simpa using this
    rw [hx, hz]; simp
  · intro h
    have h' : algebraMap (ZMod p) L x - s * algebraMap (ZMod p) L z = 1 := by
      have := congrArg (fun t => t ^ j) hmul
      simp only [mul_pow, one_pow] at this
      rw [← ROOTS_a_eq P Q p s, ← ROOTS_a_eq' P Q p s, ← h3, h, one_mul, ← h4] at this
      exact this
    have hx1 : algebraMap (ZMod p) L x = 1 := by
      have : (2 : L) * (algebraMap (ZMod p) L x - 1) = 0 := by linear_combination h + h'
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 h2
      · exact sub_eq_zero.mp h0
    have hz0 : algebraMap (ZMod p) L z = 0 := by
      have : s * algebraMap (ZMod p) L z = 0 := by linear_combination h - hx1
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hs0
      · exact h0
    have hx : x = 1 := hinj (by rw [hx1, map_one])
    have hz : z = 0 := hinj (by rw [hz0, map_zero])
    rw [hx, hz, mul_zero, Matrix.one_fin_two]

/-- The algebra behind ROOTS_setup: V² - P² D = 4Q², s² = D, and 2, P, Q, D nonzero. -/
theorem ROOTS_setup_aux {L : Type*} [Field L] (V Pc Qc D s : L)
    (hVD : V ^ 2 - Pc ^ 2 * D = 4 * Qc ^ 2) (hs : s ^ 2 = D) (h2 : (2 : L) ≠ 0)
    (hP : Pc ≠ 0) (hQ : Qc ≠ 0) (hD : D ≠ 0) :
    ((V + Pc * s) * (2 * Qc)⁻¹) * ((V + Pc * -s) * (2 * Qc)⁻¹) = 1 ∧
    ((V + Pc * s) * (2 * Qc)⁻¹) * ((V + Pc * s) * (2 * Qc)⁻¹) ≠ 1 ∧
    Qc * ((V + Pc * s) * (2 * Qc)⁻¹ + ((V + Pc * s) * (2 * Qc)⁻¹)⁻¹) = V := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hD
    rw [← hs]
    ring
  have h2Q : 2 * Qc ≠ 0 := mul_ne_zero h2 hQ
  have el : (2 * Qc) * (2 * Qc)⁻¹ = 1 := mul_inv_cancel₀ h2Q
  have hmul : ((V + Pc * s) * (2 * Qc)⁻¹) * ((V + Pc * -s) * (2 * Qc)⁻¹) = 1 := by
    linear_combination ((2 * Qc)⁻¹ ^ 2) * hVD - (Pc ^ 2 * (2 * Qc)⁻¹ ^ 2) * hs +
      (2 * Qc * (2 * Qc)⁻¹ + 1) * el
  have ha0 : (V + Pc * s) * (2 * Qc)⁻¹ ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : ((V + Pc * s) * (2 * Qc)⁻¹)⁻¹ = (V + Pc * -s) * (2 * Qc)⁻¹ :=
    inv_eq_of_mul_eq_one_right hmul
  refine ⟨hmul, ?_, ?_⟩
  · intro h
    have h1 : (V + Pc * s) * (2 * Qc)⁻¹ = (V + Pc * -s) * (2 * Qc)⁻¹ :=
      mul_left_cancel₀ ha0 (h.trans hmul.symm)
    have h3 : (2 : L) * Pc * s * (2 * Qc)⁻¹ = 0 := by linear_combination h1
    simp [h2, hs0, hQ, hP] at h3
  · rw [hinv]
    linear_combination V * el

/-- The facts on a = (V + P s)/(2Q) in a field of characteristic p, p not dividing bad P Q. -/
theorem ROOTS_setup (P Q : ℤ) (_h : NonDeg P Q) {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad P Q) (s : L)
    (hs : s ^ 2 = ((disc P Q : ℤ) : L)) :
    (2 : L) ≠ 0 ∧ ((Q : ℤ) : L) ≠ 0 ∧ ROOTS_a P Q s ≠ 0 ∧
    ROOTS_a P Q s * ROOTS_a P Q (-s) = 1 ∧
    ROOTS_a P Q s * ROOTS_a P Q s ≠ 1 ∧
    ((Q : ℤ) : L) * (ROOTS_a P Q s + (ROOTS_a P Q s)⁻¹) = ((vv P Q : ℤ) : L) ∧
    ((ROOTS_a P Q s ^ p = ROOTS_a P Q s ∧ tcard P Q p = p - 1) ∨
      (ROOTS_a P Q s ^ p = (ROOTS_a P Q s)⁻¹ ∧ tcard P Q p = p + 1)) := by
  have hpp : p.Prime := Fact.out
  obtain ⟨h2, hP, hQ, hD⟩ := ROOTS_cast_ne (L := L) P Q hbad
  obtain ⟨-, -, -, hDZ⟩ := ROOTS_cast_ne (L := ZMod p) P Q hbad
  have hp2 : p ≠ 2 := ROOTS_ne_two P Q hbad
  obtain ⟨g1, g2, g3⟩ := ROOTS_setup_aux ((vv P Q : ℤ) : L) ((P : ℤ) : L) ((Q : ℤ) : L)
    ((disc P Q : ℤ) : L) s (ROOTS_VD_sq P Q) hs h2 hP hQ hD
  have hmul : ROOTS_a P Q s * ROOTS_a P Q (-s) = 1 := g1
  have ha0 : ROOTS_a P Q s ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : (ROOTS_a P Q s)⁻¹ = ROOTS_a P Q (-s) := inv_eq_of_mul_eq_one_right hmul
  have haa : ROOTS_a P Q s * ROOTS_a P Q s ≠ 1 := g2
  have h6 : ((Q : ℤ) : L) * (ROOTS_a P Q s + (ROOTS_a P Q s)⁻¹) = ((vv P Q : ℤ) : L) := g3
  have h2p : (2 : L) ^ p = 2 := by
    have := ROOTS_intCast_pow (p := p) (L := L) 2
    exact_mod_cast this
  have hap : ROOTS_a P Q s ^ p =
      (((vv P Q : ℤ) : L) + ((P : ℤ) : L) * s ^ p) * (2 * ((Q : ℤ) : L))⁻¹ := by
    rw [ROOTS_a, mul_pow, add_pow_char, mul_pow, inv_pow, mul_pow, ROOTS_intCast_pow,
      ROOTS_intCast_pow, ROOTS_intCast_pow, h2p]
  have hodd : p = 2 * (p / 2) + 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hsp : s ^ p = algebraMap (ZMod p) L (((disc P Q : ℤ) : ZMod p) ^ (p / 2)) * s := by
    rw [map_pow, map_intCast, ← hs, ← pow_mul, ← pow_succ, ← hodd]
  refine ⟨h2, hQ, ha0, hmul, haa, h6, ?_⟩
  by_cases hsq : IsSquare ((disc P Q : ℤ) : ZMod p)
  · left
    refine ⟨?_, by simp [tcard, hsq]⟩
    have he : ((disc P Q : ℤ) : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion (p := p) hDZ).mp hsq
    rw [hap, hsp, he, map_one, one_mul, ROOTS_a]
  · right
    refine ⟨?_, by simp [tcard, hsq]⟩
    have he : ((disc P Q : ℤ) : ZMod p) ^ (p / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) hDZ with h1 | h1
      · exact absurd ((ZMod.euler_criterion (p := p) hDZ).mpr h1) hsq
      · exact h1
    rw [hap, hsp, he, map_neg, map_one, neg_one_mul, hinv, ROOTS_a]

/-- rot P Q p ^ j = 1 iff a ^ j = 1 (a = ROOTS_a P Q s), in a field of characteristic p with
s² = D, p not dividing bad P Q. -/
theorem ROOTS_rot_pow_eq_one_iff_a (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad P Q) (s : L)
    (hs : s ^ 2 = ((disc P Q : ℤ) : L)) (j : ℕ) :
    rot P Q p ^ j = 1 ↔ ROOTS_a P Q s ^ j = 1 := by
  obtain ⟨h2, -, -, hmul, -, -, -⟩ := ROOTS_setup P Q h hbad s hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply (ROOTS_cast_ne (L := L) P Q hbad).2.2.2
    rw [← hs]
    ring
  exact ROOTS_rot_pow_core P Q h2 s hs hs0 hmul j

/-- rot P Q p ^ j = 1 iff ((V + P s)/(2Q)) ^ j = 1, in a field of characteristic p with
s² = D, p not dividing bad P Q. -/
theorem ROOTS_rot_pow_eq_one_iff (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad P Q) (s : L)
    (hs : s ^ 2 = ((disc P Q : ℤ) : L)) (j : ℕ) :
    rot P Q p ^ j = 1 ↔
      ((((vv P Q : ℤ) : L) + ((P : ℤ) : L) * s) * (2 * ((Q : ℤ) : L))⁻¹) ^ j = 1 :=
  ROOTS_rot_pow_eq_one_iff_a P Q h hbad s hs j

/-- (P + s)/(P - s) = (V + P s)/(2Q) when s² = D: (P + s)(P - s) = 4Q and
(P + s)² = 2V + 2P s. -/
theorem ROOTS_a_div {L : Type*} [Field L] (P Q : ℤ) (s : L)
    (hs : s ^ 2 = ((disc P Q : ℤ) : L)) (h2 : (2 : L) ≠ 0) (hQ : ((Q : ℤ) : L) ≠ 0) :
    (((P : ℤ) : L) + s) * (((P : ℤ) : L) - s)⁻¹ =
      (((vv P Q : ℤ) : L) + ((P : ℤ) : L) * s) * (2 * ((Q : ℤ) : L))⁻¹ := by
  have hD : ((disc P Q : ℤ) : L) = ((P : ℤ) : L) ^ 2 - 4 * ((Q : ℤ) : L) := by
    unfold disc
    push_cast
    ring
  have hV : ((vv P Q : ℤ) : L) = ((P : ℤ) : L) ^ 2 - 2 * ((Q : ℤ) : L) := by
    unfold vv
    push_cast
    ring
  have hprod : (((P : ℤ) : L) + s) * (((P : ℤ) : L) - s) = 4 * ((Q : ℤ) : L) := by
    linear_combination -hs - hD
  have hsq : (((P : ℤ) : L) + s) ^ 2 = 2 * (((vv P Q : ℤ) : L) + ((P : ℤ) : L) * s) := by
    linear_combination hs + hD - 2 * hV
  have h4Q : (4 : L) * ((Q : ℤ) : L) ≠ 0 := by
    have e : (4 : L) * ((Q : ℤ) : L) = 2 * (2 * ((Q : ℤ) : L)) := by ring
    rw [e]
    exact mul_ne_zero h2 (mul_ne_zero h2 hQ)
  have hx' : ((P : ℤ) : L) - s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact h4Q hprod.symm
  have e1 : (((P : ℤ) : L) - s) * (((P : ℤ) : L) - s)⁻¹ = 1 := mul_inv_cancel₀ hx'
  have e2 : (2 * ((Q : ℤ) : L)) * (2 * ((Q : ℤ) : L))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero h2 hQ)
  have key : (2 : L) * ((((P : ℤ) : L) + s) * (((P : ℤ) : L) - s)⁻¹ -
      (((vv P Q : ℤ) : L) + ((P : ℤ) : L) * s) * (2 * ((Q : ℤ) : L))⁻¹) = 0 := by
    linear_combination
      (-2 * (((P : ℤ) : L) + s) * (((P : ℤ) : L) - s)⁻¹) * e2 -
      ((((P : ℤ) : L) + s) * (((P : ℤ) : L) - s)⁻¹ * (2 * ((Q : ℤ) : L))⁻¹) * hprod +
      ((((P : ℤ) : L) + s) ^ 2 * (2 * ((Q : ℤ) : L))⁻¹) * e1 +
      ((2 * ((Q : ℤ) : L))⁻¹) * hsq
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 h2
  · exact sub_eq_zero.mp h0

/-- The same with (P + s)/(P - s). -/
theorem ROOTS_rot_pow_eq_one_iff_div (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad P Q) (s : L)
    (hs : s ^ 2 = ((disc P Q : ℤ) : L)) (j : ℕ) :
    rot P Q p ^ j = 1 ↔
      ((((P : ℤ) : L) + s) * (((P : ℤ) : L) - s)⁻¹) ^ j = 1 := by
  obtain ⟨h2, -, hQ, -⟩ := ROOTS_cast_ne (L := L) P Q hbad
  rw [ROOTS_rot_pow_eq_one_iff P Q h hbad s hs j, ROOTS_a_div P Q s hs h2 hQ]

/-- The point (V/(2Q), P/(2Q)) has order dividing tcard P Q p. -/
theorem ROOTS_rot_pow_tcard (P Q : ℤ) (h : NonDeg P Q) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ bad P Q → rot P Q p ^ tcard P Q p = 1 := by
  intro p hp hbad
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, hl, ha0, hmul, haa, h6, hfrob⟩ := ROOTS_setup P Q h hbad s hs
  rw [ROOTS_rot_pow_eq_one_iff_a P Q h hbad s hs]
  rcases hfrob with ⟨hf, hn⟩ | ⟨hf, hn⟩
  · rw [hn]
    have h1 : ROOTS_a P Q s ^ (p - 1) * ROOTS_a P Q s = ROOTS_a P Q s := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      exact hf
    exact mul_right_cancel₀ ha0 (h1.trans (one_mul _).symm)
  · rw [hn, pow_succ, hf]
    exact inv_mul_cancel₀ ha0

end LucasArtin

#print axioms LucasArtin.ROOTS_setup
#print axioms LucasArtin.ROOTS_mat_pow
#print axioms LucasArtin.ROOTS_rot_pow_eq_one_iff_a
#print axioms LucasArtin.ROOTS_rot_pow_eq_one_iff
#print axioms LucasArtin.ROOTS_rot_pow_eq_one_iff_div
#print axioms LucasArtin.ROOTS_rot_pow_tcard
#print axioms LucasArtin.ROOTS_a_div
