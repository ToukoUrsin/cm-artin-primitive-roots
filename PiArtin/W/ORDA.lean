/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PSPLIT, helper file A (port of CircleArtin/W/CORDA.lean with parameters, 30 November 2026).

* the facts from `Good m n` used by this part (prefix `PSPLIT_`);
* `rot m n p ^ circleCard p = 1` for odd primes `p` with `ℓ ≠ 0` in `ZMod p`.

`rot m n p = c + s J` with `c = A/ℓ`, `s = B/ℓ`, `J² = -1`.  In characteristic `p`:
`(c + s J)^p = c + s J^p`, and `J^p = J` (`p ≡ 1 mod 4`), `J^p = -J` (`p ≡ 3 mod 4`).
-/
import Mathlib
import PiArtin.Interfaces

namespace PiArtin

/-! ### Integer facts -/

lemma PSPLIT_sq_add_sq (m n : ℤ) : reA m n ^ 2 + imB m n ^ 2 = ell m n ^ 2 := by
  unfold reA imB ell; ring

lemma PSPLIT_prime_ell {m n : ℤ} (h : Good m n) : Prime (ell m n) :=
  Int.prime_iff_natAbs_prime.2 h.1

lemma PSPLIT_ell_nonneg (m n : ℤ) : 0 ≤ ell m n := by
  unfold ell; positivity

lemma PSPLIT_ell_pos {m n : ℤ} (h : Good m n) : 0 < ell m n :=
  lt_of_le_of_ne (PSPLIT_ell_nonneg m n) (PSPLIT_prime_ell h).ne_zero.symm

lemma PSPLIT_ell_natAbs (m n : ℤ) : ((ell m n).natAbs : ℤ) = ell m n :=
  Int.natAbs_of_nonneg (PSPLIT_ell_nonneg m n)

/-- `ℓ ∤ m`: otherwise `ℓ ∣ n` too and `ℓ² ∣ m² + n² = ℓ`. -/
lemma PSPLIT_not_dvd_aux {m n : ℤ} (hl : Prime (m ^ 2 + n ^ 2)) : ¬ (m ^ 2 + n ^ 2) ∣ m := by
  intro hm
  have hn2 : (m ^ 2 + n ^ 2) ∣ n ^ 2 := by
    have h1 : (m ^ 2 + n ^ 2) ∣ m ^ 2 := dvd_pow hm two_ne_zero
    have h2 := dvd_sub (dvd_refl (m ^ 2 + n ^ 2)) h1
    rwa [add_sub_cancel_left] at h2
  have hn : (m ^ 2 + n ^ 2) ∣ n := hl.dvd_of_dvd_pow hn2
  have h3 : (m ^ 2 + n ^ 2) ^ 2 ∣ m ^ 2 + n ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hm 2) (pow_dvd_pow_of_dvd hn 2)
  have h4 : (m ^ 2 + n ^ 2) * (m ^ 2 + n ^ 2) ∣ (m ^ 2 + n ^ 2) * 1 := by
    rwa [mul_one, ← pow_two]
  exact hl.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hl.ne_zero).1 h4))

lemma PSPLIT_not_dvd_m {m n : ℤ} (h : Good m n) : ¬ ell m n ∣ m :=
  PSPLIT_not_dvd_aux (PSPLIT_prime_ell h)

lemma PSPLIT_not_dvd_n {m n : ℤ} (h : Good m n) : ¬ ell m n ∣ n := by
  have hl := PSPLIT_prime_ell h
  have e : ell m n = n ^ 2 + m ^ 2 := by unfold ell; ring
  rw [e] at hl ⊢
  exact PSPLIT_not_dvd_aux hl

lemma PSPLIT_m_ne_zero {m n : ℤ} (h : Good m n) : m ≠ 0 := by
  rintro rfl
  exact PSPLIT_not_dvd_m h (dvd_zero _)

lemma PSPLIT_n_ne_zero {m n : ℤ} (h : Good m n) : n ≠ 0 := by
  rintro rfl
  exact PSPLIT_not_dvd_n h (dvd_zero _)

lemma PSPLIT_not_dvd_two {m n : ℤ} (h : Good m n) : ¬ ell m n ∣ 2 := by
  intro hd
  have h1 := Int.le_of_dvd (by norm_num) hd
  have h2 := PSPLIT_ell_pos h
  have h3 : ell m n ≠ 1 := fun e => (PSPLIT_prime_ell h).not_isUnit (e ▸ isUnit_one)
  have h4 : ell m n ≠ 2 := h.2
  omega

lemma PSPLIT_not_dvd_A {m n : ℤ} (h : Good m n) : ¬ ell m n ∣ reA m n := by
  intro hd
  have hl := PSPLIT_prime_ell h
  have h1 : ell m n ∣ 2 * m ^ 2 := by
    have := dvd_add hd (dvd_refl (ell m n))
    have e : reA m n + ell m n = 2 * m ^ 2 := by unfold reA ell; ring
    rwa [e] at this
  rcases hl.dvd_or_dvd h1 with h2 | h2
  · exact PSPLIT_not_dvd_two h h2
  · exact PSPLIT_not_dvd_m h (hl.dvd_of_dvd_pow h2)

lemma PSPLIT_not_dvd_B {m n : ℤ} (h : Good m n) : ¬ ell m n ∣ imB m n := by
  intro hd
  have hl := PSPLIT_prime_ell h
  unfold imB at hd
  rcases hl.dvd_or_dvd hd with h2 | h2
  · rcases hl.dvd_or_dvd h2 with h3 | h3
    · exact PSPLIT_not_dvd_two h h3
    · exact PSPLIT_not_dvd_m h h3
  · exact PSPLIT_not_dvd_n h h2

lemma PSPLIT_bad_pos {m n : ℤ} (h : Good m n) : 0 < bad m n := by
  unfold bad
  refine Int.natAbs_pos.2 ?_
  have h1 := PSPLIT_m_ne_zero h
  have h2 := PSPLIT_n_ne_zero h
  have h3 : m ^ 2 + n ^ 2 ≠ 0 := (PSPLIT_prime_ell h).ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) h3

lemma PSPLIT_not_dvd_bad_of_lt {m n : ℤ} (h : Good m n) {p : ℕ} (hp : bad m n < p) :
    ¬ p ∣ bad m n := fun hd => absurd (Nat.le_of_dvd (PSPLIT_bad_pos h) hd) (by omega)

/-! ### Reduction modulo a good prime -/

/-- A divisor of `2 m n ℓ` is not zero modulo a prime `p ∤ bad m n`. -/
lemma PSPLIT_cast_ne_zero {m n : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad m n) (x : ℤ)
    (hx : x ∣ 2 * m * n * (m ^ 2 + n ^ 2)) : (x : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hpb (Int.natCast_dvd.1 (h0.trans hx))

lemma PSPLIT_ell_ne_zero {m n : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad m n) : (ell m n : ZMod p) ≠ 0 :=
  PSPLIT_cast_ne_zero hpb _ (Dvd.intro_left _ rfl)

lemma PSPLIT_B_ne_zero {m n : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad m n) : (imB m n : ZMod p) ≠ 0 :=
  PSPLIT_cast_ne_zero hpb _ (Dvd.intro _ rfl)

lemma PSPLIT_two_ne_zero {m n : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad m n) : (2 : ZMod p) ≠ 0 := by
  have := PSPLIT_cast_ne_zero hpb 2 ⟨m * n * (m ^ 2 + n ^ 2), by ring⟩
  exact_mod_cast this

lemma PSPLIT_ne_two {m n : ℤ} {p : ℕ} (hpb : ¬ p ∣ bad m n) : p ≠ 2 := by
  rintro rfl
  exact PSPLIT_two_ne_zero hpb (by decide)

lemma PSPLIT_cast_sq_add_sq (m n : ℤ) (p : ℕ) :
    (reA m n : ZMod p) ^ 2 + (imB m n : ZMod p) ^ 2 = (ell m n : ZMod p) ^ 2 := by
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) (PSPLIT_sq_add_sq m n)

/-! ### The rotation -/

/-- `J = !![0, -1; 1, 0]`, with `J² = -1`. -/
def PSPLIT_J (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

/-- The transpose of `rot m n p` (its inverse). -/
def PSPLIT_rotT (m n : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(reA m n : ZMod p) * (ell m n : ZMod p)⁻¹, (imB m n : ZMod p) * (ell m n : ZMod p)⁻¹;
     -((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹), (reA m n : ZMod p) * (ell m n : ZMod p)⁻¹]

lemma PSPLIT_J_sq (p : ℕ) : PSPLIT_J p ^ 2 = -1 := by
  rw [pow_two, PSPLIT_J, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma PSPLIT_J_pow_four (p : ℕ) : PSPLIT_J p ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, PSPLIT_J_sq]
  simp

lemma PSPLIT_J_pow_one (p k : ℕ) (h : k % 4 = 1) : PSPLIT_J p ^ k = PSPLIT_J p := by
  conv_lhs => rw [← Nat.div_add_mod k 4, h]
  rw [pow_add, pow_mul, PSPLIT_J_pow_four, one_pow, one_mul, pow_one]

lemma PSPLIT_J_pow_three (p k : ℕ) (h : k % 4 = 3) : PSPLIT_J p ^ k = -PSPLIT_J p := by
  conv_lhs => rw [← Nat.div_add_mod k 4, h]
  rw [pow_add, pow_mul, PSPLIT_J_pow_four, one_pow, one_mul, show 3 = 2 + 1 from rfl, pow_add,
    PSPLIT_J_sq, pow_one, neg_one_mul]

lemma PSPLIT_rot_eq (m n : ℤ) (p : ℕ) :
    rot m n p = ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) • PSPLIT_J p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, PSPLIT_J]

lemma PSPLIT_rotT_eq (m n : ℤ) (p : ℕ) :
    PSPLIT_rotT m n p = ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) • (-PSPLIT_J p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PSPLIT_rotT, PSPLIT_J]

/-- `c² + s² = 1` for `c = A/ℓ`, `s = B/ℓ`. -/
lemma PSPLIT_cs {m n : ℤ} {p : ℕ} (hp : p.Prime) (hl : (ell m n : ZMod p) ≠ 0) :
    ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) * ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) +
      ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) * ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)
      = 1 := by
  have := Fact.mk hp
  have e : (ell m n : ZMod p) * (ell m n : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hl
  linear_combination ((ell m n : ZMod p)⁻¹) ^ 2 * PSPLIT_cast_sq_add_sq m n p +
    ((ell m n : ZMod p) * (ell m n : ZMod p)⁻¹ + 1) * e

lemma PSPLIT_rot_mul_rotT {m n : ℤ} {p : ℕ} (hp : p.Prime) (hl : (ell m n : ZMod p) ≠ 0) :
    rot m n p * PSPLIT_rotT m n p = 1 := by
  have h := PSPLIT_cs hp hl
  rw [rot, PSPLIT_rotT, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | ring

lemma PSPLIT_rotT_mul_rot {m n : ℤ} {p : ℕ} (hp : p.Prime) (hl : (ell m n : ZMod p) ≠ 0) :
    PSPLIT_rotT m n p * rot m n p = 1 := by
  have h := PSPLIT_cs hp hl
  rw [rot, PSPLIT_rotT, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | ring

/-- Frobenius on `c + s J`. -/
lemma PSPLIT_rot_pow_p (m n : ℤ) {p : ℕ} (hp : p.Prime) :
    rot m n p ^ p = ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) • PSPLIT_J p ^ p := by
  have := Fact.mk hp
  have hc : Commute (((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) • PSPLIT_J p) :=
    (Commute.one_left _).smul_left _
  rw [PSPLIT_rot_eq, add_pow_char_of_commute p hc, smul_pow, smul_pow, one_pow, ZMod.pow_card,
    ZMod.pow_card]

/-- `rot m n p` has order dividing `p - 1` (`p ≡ 1 mod 4`) resp. `p + 1` (`p ≡ 3 mod 4`). -/
theorem PSPLIT_rot_pow_circleCard {m n : ℤ} {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hl : (ell m n : ZMod p) ≠ 0) : rot m n p ^ CircleArtin.circleCard p = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hp1 := hp.one_lt
  rcases hmod with h | h
  · have hpow : rot m n p ^ p = rot m n p := by
      rw [PSPLIT_rot_pow_p m n hp, PSPLIT_J_pow_one p p h, ← PSPLIT_rot_eq]
    have hcc : CircleArtin.circleCard p = p - 1 := by simp [CircleArtin.circleCard, h]
    rw [hcc]
    calc rot m n p ^ (p - 1) = rot m n p ^ (p - 1) * (rot m n p * PSPLIT_rotT m n p) := by
          rw [PSPLIT_rot_mul_rotT hp hl, mul_one]
      _ = rot m n p ^ (p - 1 + 1) * PSPLIT_rotT m n p := by rw [pow_succ, mul_assoc]
      _ = 1 := by rw [Nat.sub_add_cancel hp1.le, hpow, PSPLIT_rot_mul_rotT hp hl]
  · have hpow : rot m n p ^ p = PSPLIT_rotT m n p := by
      rw [PSPLIT_rot_pow_p m n hp, PSPLIT_J_pow_three p p h, ← PSPLIT_rotT_eq]
    have hcc : CircleArtin.circleCard p = p + 1 := by simp [CircleArtin.circleCard, h]
    rw [hcc, pow_succ, hpow, PSPLIT_rotT_mul_rot hp hl]

lemma PSPLIT_circleCard_pos {p : ℕ} (hp : p.Prime) : 0 < CircleArtin.circleCard p := by
  have := hp.two_le
  unfold CircleArtin.circleCard
  split_ifs <;> omega

end PiArtin
