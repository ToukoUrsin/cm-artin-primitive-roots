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
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.CROOTSA

open Polynomial

namespace PiArtin

/-! ### Casts of the parameters -/

/-- A² + B² = l² in every commutative ring. -/
theorem ROOTS_AB_sq {R : Type*} [CommRing R] (m n : ℤ) :
    ((reA m n : ℤ) : R) ^ 2 + ((imB m n : ℤ) : R) ^ 2 = ((ell m n : ℤ) : R) ^ 2 := by
  unfold reA imB ell
  push_cast
  ring

/-- In a field of characteristic p, p not dividing bad m n: 2, m, n, l, B are nonzero. -/
theorem ROOTS_cast_ne (m n : ℤ) {p : ℕ} {L : Type*} [Field L] [CharP L p]
    (hbad : ¬ p ∣ bad m n) :
    (2 : L) ≠ 0 ∧ ((m : ℤ) : L) ≠ 0 ∧ ((n : ℤ) : L) ≠ 0 ∧ ((ell m n : ℤ) : L) ≠ 0 ∧
      ((imB m n : ℤ) : L) ≠ 0 := by
  have hne : ((2 * m * n * (m ^ 2 + n ^ 2) : ℤ) : L) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff L p]
    intro hd
    exact hbad (Int.natCast_dvd.mp hd)
  simp only [Int.cast_mul, Int.cast_ofNat, mul_ne_zero_iff] at hne
  obtain ⟨⟨⟨h2, hm⟩, hn⟩, hl⟩ := hne
  refine ⟨h2, hm, hn, hl, ?_⟩
  have e : ((imB m n : ℤ) : L) = 2 * (m : L) * (n : L) := by
    unfold imB
    push_cast
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero h2 hm) hn

/-- p does not divide bad m n: p ≠ 2. -/
theorem ROOTS_ne_two (m n : ℤ) {p : ℕ} (hbad : ¬ p ∣ bad m n) : p ≠ 2 := by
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

/-- The reduction of divPolyZ m n k in any commutative ring. -/
theorem ROOTS_map_divPolyZ {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) :
    (divPolyZ m n k).map (Int.castRingHom R) =
      dickson 1 (((ell m n : ℤ) : R) ^ 2) k -
        C (2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1)) := by
  rw [divPolyZ, Polynomial.map_sub, map_dickson, map_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem ROOTS_divPoly_natDegree_le {R : Type*} [CommRing R] (l A : R) (k : ℕ) :
    (dickson 1 (l ^ 2) k - C (2 * A * l ^ (k - 1))).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans
    (max_le (CircleArtin.CROOTS_dickson_natDegree_le _ k) (by rw [natDegree_C]; exact Nat.zero_le _))

theorem ROOTS_divPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (l A : R) (k : ℕ)
    (hk : k ≠ 0) : dickson 1 (l ^ 2) k - C (2 * A * l ^ (k - 1)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : R[X] => q.coeff k) h
  simp only [coeff_sub, CircleArtin.CROOTS_dickson_coeff (l ^ 2) k (by omega), coeff_C, hk,
    ↓reduceIte, sub_zero, coeff_zero] at h1
  exact one_ne_zero h1

/-- x = l (w + w⁻¹) is a root when w^k = a and l (a + a⁻¹) = 2 A. -/
theorem ROOTS_eval_root {L : Type*} [Field L] (k : ℕ) (hk : k ≠ 0) (l A : L)
    (a : L) (ha : a ≠ 0) (h6 : l * (a + a⁻¹) = 2 * A) (w : L) (hw : w ^ k = a) :
    (dickson 1 (l ^ 2) k - C (2 * A * l ^ (k - 1))).eval (l * (w + w⁻¹)) = 0 := by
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

/-! ### The rotation matrix and a = c + ι s, c = A/l, s = B/l -/

/-- rot m n p ^ j = 1 iff a ^ j = 1, a = c + ι s in an extension L of F_p with ι² = -1. -/
theorem ROOTS_rot_pow_eq_one_iff (m n : ℤ) (_h : Good m n) {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [Algebra (ZMod p) L] (h2 : (2 : L) ≠ 0) (ι : L) (hι : ι ^ 2 = -1)
    (hmul : (algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) +
        ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) *
      (algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) -
        ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) = 1) (j : ℕ) :
    rot m n p ^ j = 1 ↔
      (algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) +
        ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) ^ j = 1 := by
  obtain ⟨x, y, h1, h3, h4⟩ :=
    CircleArtin.CROOTS_mat_pow (algebraMap (ZMod p) L) ι hι
      ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) j
  have hrot : rot m n p = !![(reA m n : ZMod p) * (ell m n : ZMod p)⁻¹,
      -((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹);
      (imB m n : ZMod p) * (ell m n : ZMod p)⁻¹, (reA m n : ZMod p) * (ell m n : ZMod p)⁻¹] := rfl
  rw [hrot, h1, ← h3]
  have hinj := (algebraMap (ZMod p) L).injective
  have hι0 : ι ≠ 0 := by
    rintro rfl
    norm_num at hι
  constructor
  · intro h
    have hx : x = 1 := by
      have := congrFun (congrFun h 0) 0
      simpa using this
    have hy : y = 0 := by
      have := congrFun (congrFun h 1) 0
      simpa using this
    rw [hx, hy]; simp
  · intro h
    have h' : algebraMap (ZMod p) L x - ι * algebraMap (ZMod p) L y = 1 := by
      have := congrArg (fun t => t ^ j) hmul
      simp only [mul_pow, one_pow] at this
      rw [← h3, h, one_mul, ← h4] at this
      exact this
    have hx1 : algebraMap (ZMod p) L x = 1 := by
      have : (2 : L) * (algebraMap (ZMod p) L x - 1) = 0 := by linear_combination h + h'
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 h2
      · exact sub_eq_zero.mp h0
    have hy0 : algebraMap (ZMod p) L y = 0 := by
      have : ι * algebraMap (ZMod p) L y = 0 := by linear_combination h - hx1
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hι0
      · exact h0
    have hx : x = 1 := hinj (by rw [hx1, map_one])
    have hy : y = 0 := hinj (by rw [hy0, map_zero])
    rw [hx, hy, neg_zero, Matrix.one_fin_two]

/-- The element a = A/l + ι B/l. -/
noncomputable def ROOTS_a (m n : ℤ) (p : ℕ) {L : Type*} [Field L] [Algebra (ZMod p) L] (ι : L) :
    L :=
  algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) +
    ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)

theorem ROOTS_a_eq (m n : ℤ) (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (ι : L) :
    ROOTS_a m n p ι =
      (((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * ι) * ((ell m n : ℤ) : L)⁻¹ := by
  rw [ROOTS_a, map_mul, map_mul, map_inv₀, map_intCast, map_intCast, map_intCast]
  ring

/-- The algebra behind ROOTS_setup: A² + B² = l², ι² = -1, and 2, B, l nonzero. -/
theorem ROOTS_setup_aux {L : Type*} [Field L] (A B l ι : L) (hAB : A ^ 2 + B ^ 2 = l ^ 2)
    (hι : ι ^ 2 = -1) (h2 : (2 : L) ≠ 0) (hB : B ≠ 0) (hl : l ≠ 0) :
    (A * l⁻¹ + ι * (B * l⁻¹)) * (A * l⁻¹ - ι * (B * l⁻¹)) = 1 ∧
    (A * l⁻¹ + ι * (B * l⁻¹)) * (A * l⁻¹ + ι * (B * l⁻¹)) ≠ 1 ∧
    l * ((A * l⁻¹ + ι * (B * l⁻¹)) + (A * l⁻¹ + ι * (B * l⁻¹))⁻¹) = 2 * A := by
  have hι0 : ι ≠ 0 := by
    rintro rfl
    norm_num at hι
  have el : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  have hmul : (A * l⁻¹ + ι * (B * l⁻¹)) * (A * l⁻¹ - ι * (B * l⁻¹)) = 1 := by
    linear_combination (-(B ^ 2 * l⁻¹ ^ 2)) * hι + l⁻¹ ^ 2 * hAB + (l * l⁻¹ + 1) * el
  have ha0 : A * l⁻¹ + ι * (B * l⁻¹) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : (A * l⁻¹ + ι * (B * l⁻¹))⁻¹ = A * l⁻¹ - ι * (B * l⁻¹) :=
    inv_eq_of_mul_eq_one_right hmul
  refine ⟨hmul, ?_, ?_⟩
  · intro h
    have h1 : A * l⁻¹ + ι * (B * l⁻¹) = A * l⁻¹ - ι * (B * l⁻¹) :=
      mul_left_cancel₀ ha0 (h.trans hmul.symm)
    have h3 : (2 : L) * ι * B * l⁻¹ = 0 := by linear_combination h1
    simp [h2, hι0, hl, hB] at h3
  · rw [hinv]
    linear_combination (2 * A) * el

/-- The facts on a = A/l + ι B/l in a field of characteristic p, p not dividing bad m n. -/
theorem ROOTS_setup (m n : ℤ) (_h : Good m n) {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad m n) (ι : L) (hι : ι ^ 2 = -1) :
    (2 : L) ≠ 0 ∧ ((ell m n : ℤ) : L) ≠ 0 ∧ ROOTS_a m n p ι ≠ 0 ∧
    ROOTS_a m n p ι *
      (algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) -
        ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) = 1 ∧
    ROOTS_a m n p ι * ROOTS_a m n p ι ≠ 1 ∧
    ((ell m n : ℤ) : L) * (ROOTS_a m n p ι + (ROOTS_a m n p ι)⁻¹) = 2 * ((reA m n : ℤ) : L) ∧
    ((ROOTS_a m n p ι ^ p = ROOTS_a m n p ι ∧ CircleArtin.circleCard p = p - 1) ∨
      (ROOTS_a m n p ι ^ p = (ROOTS_a m n p ι)⁻¹ ∧ CircleArtin.circleCard p = p + 1)) := by
  have hpp : p.Prime := Fact.out
  obtain ⟨h2, -, -, hl, hB⟩ := ROOTS_cast_ne (L := L) m n hbad
  have hp2 : p ≠ 2 := ROOTS_ne_two m n hbad
  have hc : algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) =
      ((reA m n : ℤ) : L) * ((ell m n : ℤ) : L)⁻¹ := by
    rw [map_mul, map_inv₀, map_intCast, map_intCast]
  have hs : algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) =
      ((imB m n : ℤ) : L) * ((ell m n : ℤ) : L)⁻¹ := by
    rw [map_mul, map_inv₀, map_intCast, map_intCast]
  have haeq : ROOTS_a m n p ι = ((reA m n : ℤ) : L) * ((ell m n : ℤ) : L)⁻¹ +
      ι * (((imB m n : ℤ) : L) * ((ell m n : ℤ) : L)⁻¹) := by
    rw [ROOTS_a, hc, hs]
  obtain ⟨g1, g2, g3⟩ := ROOTS_setup_aux ((reA m n : ℤ) : L) ((imB m n : ℤ) : L)
    ((ell m n : ℤ) : L) ι (ROOTS_AB_sq m n) hι h2 hB hl
  have hmul : ROOTS_a m n p ι *
      (algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) -
        ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) = 1 := by
    rw [haeq, hc, hs]
    exact g1
  have ha0 : ROOTS_a m n p ι ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : (ROOTS_a m n p ι)⁻¹ =
      algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) -
        ι * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) :=
    inv_eq_of_mul_eq_one_right hmul
  have haa : ROOTS_a m n p ι * ROOTS_a m n p ι ≠ 1 := by
    rw [haeq]
    exact g2
  have h6 : ((ell m n : ℤ) : L) * (ROOTS_a m n p ι + (ROOTS_a m n p ι)⁻¹) =
      2 * ((reA m n : ℤ) : L) := by
    rw [haeq]
    exact g3
  have hap : ROOTS_a m n p ι ^ p =
      algebraMap (ZMod p) L ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) +
        ι ^ p * algebraMap (ZMod p) L ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) := by
    rw [ROOTS_a, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hι4 : ι ^ 4 = 1 := by linear_combination (ι ^ 2 - 1) * hι
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  refine ⟨h2, hl, ha0, hmul, haa, h6, ?_⟩
  rcases hodd with h1 | h3
  · left
    refine ⟨?_, by simp [CircleArtin.circleCard, h1]⟩
    have hp4 : p = 4 * (p / 4) + 1 := by omega
    have hιp : ι ^ p = ι := by
      rw [hp4, pow_succ, pow_mul, hι4, one_pow, one_mul]
    rw [hap, hιp, ROOTS_a]
  · right
    refine ⟨?_, by simp [CircleArtin.circleCard, h3]⟩
    have hp4 : p = 4 * (p / 4) + 3 := by omega
    have hιp : ι ^ p = -ι := by
      rw [hp4, pow_add, pow_mul, hι4, one_pow, one_mul]
      linear_combination ι * hι
    rw [hap, hιp, hinv]
    ring

/-- (m + n ι)/(m - n ι) = (A + B ι)/l. -/
theorem ROOTS_pi_div {L : Type*} [Field L] (m n : ℤ) (ι : L) (hι : ι ^ 2 = -1)
    (hl : ((ell m n : ℤ) : L) ≠ 0) :
    (((m : ℤ) : L) + ((n : ℤ) : L) * ι) * (((m : ℤ) : L) - ((n : ℤ) : L) * ι)⁻¹ =
      (((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * ι) * ((ell m n : ℤ) : L)⁻¹ := by
  have hprod : (((m : ℤ) : L) + ((n : ℤ) : L) * ι) * (((m : ℤ) : L) - ((n : ℤ) : L) * ι) =
      ((ell m n : ℤ) : L) := by
    unfold ell
    push_cast
    linear_combination (-((n : L) ^ 2)) * hι
  have hsq : (((m : ℤ) : L) + ((n : ℤ) : L) * ι) * (((m : ℤ) : L) + ((n : ℤ) : L) * ι) =
      ((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * ι := by
    unfold reA imB
    push_cast
    linear_combination ((n : L) ^ 2) * hι
  have hx : ((m : ℤ) : L) + ((n : ℤ) : L) * ι ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hl hprod.symm
  rw [← hsq, ← hprod, mul_inv, mul_assoc, mul_inv_cancel_left₀ hx]

/-- rot m n p ^ j = 1 iff ((A + B ι)/l) ^ j = 1, in a field of characteristic p with ι² = -1,
p not dividing bad m n. -/
theorem ROOTS_rot_pow_eq_one_iff' (m n : ℤ) (h : Good m n) {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad m n) (ι : L) (hι : ι ^ 2 = -1)
    (j : ℕ) :
    rot m n p ^ j = 1 ↔
      ((((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * ι) * ((ell m n : ℤ) : L)⁻¹) ^ j = 1 := by
  obtain ⟨h2, -, -, hmul, -, -, -⟩ := ROOTS_setup m n h hbad ι hι
  rw [ROOTS_rot_pow_eq_one_iff m n h h2 ι hι hmul j, ← ROOTS_a_eq m n p ι]
  rfl

/-- The same with (m + n ι)/(m - n ι). -/
theorem ROOTS_rot_pow_eq_one_iff_pi (m n : ℤ) (h : Good m n) {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [Algebra (ZMod p) L] [CharP L p] (hbad : ¬ p ∣ bad m n) (ι : L) (hι : ι ^ 2 = -1)
    (j : ℕ) :
    rot m n p ^ j = 1 ↔
      ((((m : ℤ) : L) + ((n : ℤ) : L) * ι) * (((m : ℤ) : L) - ((n : ℤ) : L) * ι)⁻¹) ^ j = 1 := by
  rw [ROOTS_rot_pow_eq_one_iff' m n h hbad ι hι j,
    ROOTS_pi_div m n ι hι (ROOTS_cast_ne (L := L) m n hbad).2.2.2.1]

/-- The point P = (A/l, B/l) has order dividing circleCard p. -/
theorem ROOTS_rot_pow_circleCard (m n : ℤ) (h : Good m n) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ bad m n → rot m n p ^ CircleArtin.circleCard p = 1 := by
  intro p hp hbad
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, hl, ha0, hmul, haa, h6, hfrob⟩ := ROOTS_setup m n h hbad ι hι
  rw [ROOTS_rot_pow_eq_one_iff m n h h2 ι hι hmul]
  show ROOTS_a m n p ι ^ CircleArtin.circleCard p = 1
  rcases hfrob with ⟨hf, hn⟩ | ⟨hf, hn⟩
  · rw [hn]
    have h1 : ROOTS_a m n p ι ^ (p - 1) * ROOTS_a m n p ι = ROOTS_a m n p ι := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      exact hf
    exact mul_right_cancel₀ ha0 (h1.trans (one_mul _).symm)
  · rw [hn, pow_succ, hf]
    exact inv_mul_cancel₀ ha0

end PiArtin

#print axioms PiArtin.ROOTS_setup
#print axioms PiArtin.ROOTS_rot_pow_eq_one_iff
#print axioms PiArtin.ROOTS_rot_pow_eq_one_iff'
#print axioms PiArtin.ROOTS_rot_pow_eq_one_iff_pi
#print axioms PiArtin.ROOTS_rot_pow_circleCard
#print axioms PiArtin.ROOTS_pi_div
