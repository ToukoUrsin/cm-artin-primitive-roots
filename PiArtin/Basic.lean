/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Elementary facts about the parameters of `PiArtin/Interfaces.lean`: `ℓ = ell m n = m² + n²` an odd
prime (`Good m n`), `A = reA m n = m² - n²`, `B = imB m n = 2mn`, `bad m n = |2 m n ℓ|`.

Conventions: the lemmas `PiArtin.Good.foo` take `h : Good m n` as their first explicit argument
(`m n` implicit), so that `h.foo` works.  Lemmas that need no hypothesis are also stated without it
in the namespace `PiArtin` (with `m n` explicit).
(Part PFIELD, 30 November 2026.)
-/
import Mathlib
import PiArtin.Interfaces

namespace PiArtin

/-! ## Identities (no hypothesis) -/

/-- `A² + B² = ℓ²`. -/
theorem A_sq_add_B_sq (m n : ℤ) : reA m n ^ 2 + imB m n ^ 2 = ell m n ^ 2 := by
  unfold reA imB ell; ring

theorem ell_def (m n : ℤ) : ell m n = m ^ 2 + n ^ 2 := rfl
theorem reA_def (m n : ℤ) : reA m n = m ^ 2 - n ^ 2 := rfl
theorem imB_def (m n : ℤ) : imB m n = 2 * m * n := rfl

theorem ell_nonneg (m n : ℤ) : 0 ≤ ell m n := by unfold ell; positivity

/-- `bad m n = |2 m n ℓ|`. -/
theorem bad_eq (m n : ℤ) : bad m n = (2 * m * n * ell m n).natAbs := rfl

theorem bad_eq' (m n : ℤ) : bad m n = (imB m n * ell m n).natAbs := rfl

/-- A natural number divides `bad m n` iff it divides `2 m n ℓ` in `ℤ`. -/
theorem natCast_dvd_iff_dvd_bad (m n : ℤ) (p : ℕ) :
    (p : ℤ) ∣ 2 * m * n * ell m n ↔ p ∣ bad m n := by
  rw [bad_eq, Int.natCast_dvd]

/-- Every divisor of `2 m n ℓ` is non-zero in a ring of characteristic `p ∤ bad m n`. -/
theorem cast_ne_zero_of_dvd (m n : ℤ) {L : Type*} [Ring L] {p : ℕ} [CharP L p]
    (hbad : ¬ p ∣ bad m n) {x : ℤ} (hx : x ∣ 2 * m * n * ell m n) : (x : L) ≠ 0 := by
  intro h0
  rw [CharP.intCast_eq_zero_iff L p] at h0
  exact hbad ((natCast_dvd_iff_dvd_bad m n p).mp (h0.trans hx))

theorem two_dvd_bad (m n : ℤ) : 2 ∣ bad m n := by
  have : ((2 : ℕ) : ℤ) ∣ 2 * m * n * ell m n := ⟨m * n * ell m n, by push_cast; ring⟩
  exact (natCast_dvd_iff_dvd_bad m n 2).mp this

theorem ell_natAbs_dvd_bad (m n : ℤ) : (ell m n).natAbs ∣ bad m n := by
  rw [bad_eq]; exact Int.natAbs_dvd_natAbs.mpr ⟨2 * m * n, by ring⟩

theorem m_natAbs_dvd_bad (m n : ℤ) : m.natAbs ∣ bad m n := by
  rw [bad_eq]; exact Int.natAbs_dvd_natAbs.mpr ⟨2 * n * ell m n, by ring⟩

theorem n_natAbs_dvd_bad (m n : ℤ) : n.natAbs ∣ bad m n := by
  rw [bad_eq]; exact Int.natAbs_dvd_natAbs.mpr ⟨2 * m * ell m n, by ring⟩

theorem imB_natAbs_dvd_bad (m n : ℤ) : (imB m n).natAbs ∣ bad m n := by
  rw [bad_eq']; exact Int.natAbs_dvd_natAbs.mpr ⟨ell m n, rfl⟩

/-- A number `p ∤ bad m n` is not `2` (no hypothesis on `m, n`, `p`). -/
theorem ne_two_of_not_dvd_bad (m n : ℤ) {p : ℕ} (hbad : ¬ p ∣ bad m n) : p ≠ 2 := by
  rintro rfl; exact hbad (two_dvd_bad m n)

/-- The five non-vanishing facts in a ring of characteristic `p ∤ bad m n`. -/
theorem cast_ne_zero (m n : ℤ) {L : Type*} [Ring L] {p : ℕ} [CharP L p]
    (hbad : ¬ p ∣ bad m n) :
    (2 : L) ≠ 0 ∧ ((ell m n : ℤ) : L) ≠ 0 ∧ ((m : ℤ) : L) ≠ 0 ∧ ((n : ℤ) : L) ≠ 0 ∧
      ((imB m n : ℤ) : L) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := cast_ne_zero_of_dvd m n (L := L) hbad (x := 2) ⟨m * n * ell m n, by ring⟩
    simpa using this
  · exact cast_ne_zero_of_dvd m n hbad ⟨2 * m * n, by ring⟩
  · exact cast_ne_zero_of_dvd m n hbad ⟨2 * n * ell m n, by ring⟩
  · exact cast_ne_zero_of_dvd m n hbad ⟨2 * m * ell m n, by ring⟩
  · exact cast_ne_zero_of_dvd m n hbad ⟨ell m n, rfl⟩

private theorem basic_aux (L m n : ℤ) (hL : L = m ^ 2 + n ^ 2) (hp : Prime L) (hm : L ∣ m) :
    False := by
  have hn2 : L ∣ n ^ 2 := by
    have : n ^ 2 = L - m * m := by rw [hL]; ring
    rw [this]; exact dvd_sub dvd_rfl (hm.mul_right m)
  have hn := hp.dvd_of_dvd_pow hn2
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  have h1 : L * (L * (a ^ 2 + b ^ 2)) = L * 1 := by linear_combination -hL
  have h2 := mul_left_cancel₀ hp.ne_zero h1
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨_, h2.symm⟩)

namespace Good

variable {m n : ℤ}

/-! ## The prime `ℓ` -/

theorem ell_natAbs_prime (h : Good m n) : (ell m n).natAbs.Prime := h.1

theorem ell_ne_two (h : Good m n) : ell m n ≠ 2 := h.2

/-- `ℓ` is a prime element of `ℤ`. -/
theorem ell_prime (h : Good m n) : Prime (ell m n) := Int.prime_iff_natAbs_prime.mpr h.1

theorem ell_ne_zero (h : Good m n) : ell m n ≠ 0 := h.ell_prime.ne_zero

theorem ell_pos (h : Good m n) : 0 < ell m n :=
  lt_of_le_of_ne (ell_nonneg m n) (Ne.symm h.ell_ne_zero)

theorem natAbs_ell (_h : Good m n) : ((ell m n).natAbs : ℤ) = ell m n :=
  Int.natAbs_of_nonneg (ell_nonneg m n)

theorem two_le_ell (h : Good m n) : 2 ≤ ell m n := by
  have h2 := h.ell_natAbs_prime.two_le
  have := h.natAbs_ell
  omega

theorem three_le_ell (h : Good m n) : 3 ≤ ell m n := by
  have := h.two_le_ell
  have := h.ell_ne_two
  omega

/-- `ℓ ∤ 2`. -/
theorem ell_not_dvd_two (h : Good m n) : ¬ ell m n ∣ 2 := by
  intro hd
  have := Int.le_of_dvd (by norm_num) hd
  have := h.three_le_ell
  omega

theorem ell_not_dvd_one (h : Good m n) : ¬ ell m n ∣ 1 := fun hd =>
  h.ell_prime.not_isUnit (isUnit_iff_dvd_one.mpr hd)

/-- `ℓ` is odd. -/
theorem ell_odd (h : Good m n) : Odd (ell m n) := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  obtain ⟨c, hc⟩ := hd
  have : ell m n ∣ 2 * c := ⟨1, by rw [mul_one]; exact hc.symm⟩
  rcases h.ell_prime.dvd_or_dvd this with h' | h'
  · exact h.ell_not_dvd_two h'
  · obtain ⟨d, rfl⟩ := h'
    have h1 : ell m n * (2 * d) = ell m n * 1 := by linear_combination -hc
    have h3 := mul_left_cancel₀ h.ell_ne_zero h1
    omega

theorem two_not_dvd_ell (h : Good m n) : ¬ (2 : ℤ) ∣ ell m n := by
  rw [← even_iff_two_dvd, Int.not_even_iff_odd]; exact h.ell_odd

/-- `ℓ ≡ 1 mod 4`. -/
theorem ell_emod_four (h : Good m n) : ell m n % 4 = 1 := by
  obtain ⟨c, hc⟩ := h.ell_odd
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' m <;> obtain ⟨b, hb | hb⟩ := Int.even_or_odd' n
  · have : ell m n = 4 * (a ^ 2 + b ^ 2) := by rw [ell_def, ha, hb]; ring
    omega
  · have : ell m n = 4 * (a ^ 2 + b ^ 2 + b) + 1 := by rw [ell_def, ha, hb]; ring
    omega
  · have : ell m n = 4 * (a ^ 2 + a + b ^ 2) + 1 := by rw [ell_def, ha, hb]; ring
    omega
  · have : ell m n = 4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by rw [ell_def, ha, hb]; ring
    omega

theorem five_le_ell (h : Good m n) : 5 ≤ ell m n := by
  have := h.ell_emod_four
  have := h.two_le_ell
  omega

/-! ## `m`, `n`, `A`, `B` -/

/-- `ℓ ∤ m`. -/
theorem ell_not_dvd_m (h : Good m n) : ¬ ell m n ∣ m := fun hd =>
  basic_aux (ell m n) m n rfl h.ell_prime hd

/-- `ℓ ∤ n`. -/
theorem ell_not_dvd_n (h : Good m n) : ¬ ell m n ∣ n := fun hd =>
  basic_aux (ell m n) n m (by rw [ell_def]; ring) h.ell_prime hd

theorem m_ne_zero (h : Good m n) : m ≠ 0 := by
  intro h0; exact h.ell_not_dvd_m (h0 ▸ dvd_zero _)

theorem n_ne_zero (h : Good m n) : n ≠ 0 := by
  intro h0; exact h.ell_not_dvd_n (h0 ▸ dvd_zero _)

/-- `ℓ ∤ A = m² - n²`. -/
theorem ell_not_dvd_A (h : Good m n) : ¬ ell m n ∣ reA m n := by
  intro hd
  have h2 : ell m n ∣ 2 * (m * m) := by
    have : 2 * (m * m) = ell m n + reA m n := by rw [ell_def, reA_def]; ring
    rw [this]; exact dvd_add dvd_rfl hd
  rcases h.ell_prime.dvd_or_dvd h2 with h' | h'
  · exact h.ell_not_dvd_two h'
  · rcases h.ell_prime.dvd_or_dvd h' with h'' | h'' <;> exact h.ell_not_dvd_m h''

/-- `ℓ ∤ B = 2mn`. -/
theorem ell_not_dvd_B (h : Good m n) : ¬ ell m n ∣ imB m n := by
  intro hd
  rw [imB_def] at hd
  rcases h.ell_prime.dvd_or_dvd hd with h' | h'
  · rcases h.ell_prime.dvd_or_dvd h' with h'' | h''
    · exact h.ell_not_dvd_two h''
    · exact h.ell_not_dvd_m h''
  · exact h.ell_not_dvd_n h'

theorem A_ne_zero (h : Good m n) : reA m n ≠ 0 := fun h0 =>
  h.ell_not_dvd_A (h0 ▸ dvd_zero _)

theorem B_ne_zero (h : Good m n) : imB m n ≠ 0 := fun h0 =>
  h.ell_not_dvd_B (h0 ▸ dvd_zero _)

/-- `A² + B² = ℓ²` (the hypothesis is not used; see `PiArtin.A_sq_add_B_sq`). -/
theorem A_sq_add_B_sq (_h : Good m n) : reA m n ^ 2 + imB m n ^ 2 = ell m n ^ 2 :=
  PiArtin.A_sq_add_B_sq m n

/-- `gcd(m, n) = 1`. -/
theorem gcd_eq_one (h : Good m n) : Int.gcd m n = 1 := by
  have hg : ((Int.gcd m n : ℕ) : ℤ) ∣ ell m n := by
    rw [ell_def]
    exact dvd_add (Dvd.dvd.pow (Int.gcd_dvd_left m n) two_ne_zero)
      (Dvd.dvd.pow (Int.gcd_dvd_right m n) two_ne_zero)
  have hg' : Int.gcd m n ∣ (ell m n).natAbs := Int.natCast_dvd.mp hg
  rcases (Nat.dvd_prime h.ell_natAbs_prime).mp hg' with h1 | h1
  · exact h1
  · exfalso
    apply h.ell_not_dvd_m
    have : ell m n = ((Int.gcd m n : ℕ) : ℤ) := by rw [h1, h.natAbs_ell]
    rw [this]; exact Int.gcd_dvd_left m n

theorem isCoprime (h : Good m n) : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr h.gcd_eq_one

/-! ## `bad m n` -/

theorem bad_pos (h : Good m n) : 0 < bad m n := by
  rw [bad_eq]
  exact Int.natAbs_pos.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.m_ne_zero) h.n_ne_zero) h.ell_ne_zero)

theorem bad_ne_zero (h : Good m n) : bad m n ≠ 0 := h.bad_pos.ne'

/-- A number `p > bad m n` does not divide `bad m n`. -/
theorem not_dvd_bad_of_lt (h : Good m n) {p : ℕ} (hlt : bad m n < p) : ¬ p ∣ bad m n :=
  Nat.not_dvd_of_pos_of_lt h.bad_pos hlt

/-- `ℓ ≤ bad m n` (so `bad m n < p` gives `ℓ < p`). -/
theorem ell_natAbs_le_bad (h : Good m n) : (ell m n).natAbs ≤ bad m n :=
  Nat.le_of_dvd h.bad_pos (ell_natAbs_dvd_bad m n)

theorem ne_two (_h : Good m n) {p : ℕ} (_hp : p.Prime) (hbad : ¬ p ∣ bad m n) : p ≠ 2 :=
  ne_two_of_not_dvd_bad m n hbad

/-- A number `p ∤ bad m n` is different from `ℓ`. -/
theorem ne_ell (_h : Good m n) {p : ℕ} (_hp : p.Prime) (hbad : ¬ p ∣ bad m n) :
    (p : ℤ) ≠ ell m n := by
  intro he
  apply hbad
  rw [← natCast_dvd_iff_dvd_bad, he]
  exact ⟨2 * m * n, by ring⟩

/-! ## Non-vanishing in characteristic `p ∤ bad m n` and in characteristic `0` -/

/-- In a field (or ring) of characteristic `p ∤ bad m n`: `2, ℓ, m, n, B ≠ 0`. -/
theorem cast_ne_zero (_h : Good m n) {L : Type*} [Ring L] {p : ℕ} [CharP L p] (_hp : p.Prime)
    (hbad : ¬ p ∣ bad m n) :
    (2 : L) ≠ 0 ∧ ((ell m n : ℤ) : L) ≠ 0 ∧ ((m : ℤ) : L) ≠ 0 ∧ ((n : ℤ) : L) ≠ 0 ∧
      ((imB m n : ℤ) : L) ≠ 0 :=
  PiArtin.cast_ne_zero m n hbad

/-- The same for `ZMod p`. -/
theorem cast_ne_zero_zmod (_h : Good m n) {p : ℕ} (_hp : p.Prime) (hbad : ¬ p ∣ bad m n) :
    (2 : ZMod p) ≠ 0 ∧ ((ell m n : ℤ) : ZMod p) ≠ 0 ∧ ((m : ℤ) : ZMod p) ≠ 0 ∧
      ((n : ℤ) : ZMod p) ≠ 0 ∧ ((imB m n : ℤ) : ZMod p) ≠ 0 :=
  PiArtin.cast_ne_zero m n hbad

/-- In characteristic `0`: `2, ℓ, m, n, A, B ≠ 0`. -/
theorem cast_ne_zero_charZero (h : Good m n) (L : Type*) [Ring L] [CharZero L] :
    (2 : L) ≠ 0 ∧ ((ell m n : ℤ) : L) ≠ 0 ∧ ((m : ℤ) : L) ≠ 0 ∧ ((n : ℤ) : L) ≠ 0 ∧
      ((reA m n : ℤ) : L) ≠ 0 ∧ ((imB m n : ℤ) : L) ≠ 0 :=
  ⟨two_ne_zero, Int.cast_ne_zero.mpr h.ell_ne_zero, Int.cast_ne_zero.mpr h.m_ne_zero,
    Int.cast_ne_zero.mpr h.n_ne_zero, Int.cast_ne_zero.mpr h.A_ne_zero,
    Int.cast_ne_zero.mpr h.B_ne_zero⟩

theorem ell_cast_ne_zero (h : Good m n) (L : Type*) [Ring L] [CharZero L] :
    ((ell m n : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr h.ell_ne_zero

theorem A_cast_ne_zero (h : Good m n) (L : Type*) [Ring L] [CharZero L] :
    ((reA m n : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr h.A_ne_zero

theorem B_cast_ne_zero (h : Good m n) (L : Type*) [Ring L] [CharZero L] :
    ((imB m n : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr h.B_ne_zero

theorem m_cast_ne_zero (h : Good m n) (L : Type*) [Ring L] [CharZero L] :
    ((m : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr h.m_ne_zero

theorem n_cast_ne_zero (h : Good m n) (L : Type*) [Ring L] [CharZero L] :
    ((n : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr h.n_ne_zero

end Good

end PiArtin
