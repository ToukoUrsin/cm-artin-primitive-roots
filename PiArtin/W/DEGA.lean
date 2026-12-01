/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
PDEG, part A (port of `CircleArtin/W/CDEGA.lean` to `π = m + n i`, 30 November 2026): the facts
about `ℓ = m² + n²` used by the part PDEG, the Eisenstein polynomial `auxPolyZ m n q` (at the
prime `ℓ`), and `divPolyZ m n 2 = X² - 4 m² ℓ`.  The Dickson polynomial identities are imported
from `CircleArtin/W/CDEGA.lean`.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.CDEGA

open Polynomial

namespace PiArtin

/-! ### Facts from `Good m n` -/

theorem PDEG_ell_prime (m n : ℤ) (h : Good m n) : Prime (ell m n) :=
  Int.prime_iff_natAbs_prime.mpr h.1

theorem PDEG_ell_ne_zero (m n : ℤ) (h : Good m n) : ell m n ≠ 0 := (PDEG_ell_prime m n h).ne_zero

theorem PDEG_ell_pos (m n : ℤ) (h : Good m n) : 0 < ell m n := by
  have h0 := PDEG_ell_ne_zero m n h
  have h1 : 0 ≤ ell m n := by unfold ell; positivity
  omega

theorem PDEG_ell_not_dvd_two (m n : ℤ) (h : Good m n) : ¬ ell m n ∣ 2 := by
  intro hd
  have hpos := PDEG_ell_pos m n h
  have hle : ell m n ≤ 2 := Int.le_of_dvd (by norm_num) hd
  have hne : ell m n ≠ 2 := h.2
  have h1 : ell m n = 1 := by omega
  exact (PDEG_ell_prime m n h).not_isUnit (by rw [h1]; exact isUnit_one)

theorem PDEG_m_ne_zero (m n : ℤ) (h : Good m n) : m ≠ 0 := by
  rintro rfl
  exact (PDEG_ell_prime 0 n h).not_isSquare ⟨n, by unfold ell; ring⟩

theorem PDEG_n_ne_zero (m n : ℤ) (h : Good m n) : n ≠ 0 := by
  rintro rfl
  exact (PDEG_ell_prime m 0 h).not_isSquare ⟨m, by unfold ell; ring⟩

theorem PDEG_imB_ne_zero (m n : ℤ) (h : Good m n) : imB m n ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (PDEG_m_ne_zero m n h)) (PDEG_n_ne_zero m n h)

/-- `A² + B² = ℓ²`. -/
theorem PDEG_sq_add_sq (m n : ℤ) : reA m n ^ 2 + imB m n ^ 2 = ell m n ^ 2 := by
  unfold reA imB ell; ring

/-- `2ℓ² + 2Aℓ = 4m²ℓ`. -/
theorem PDEG_two_const (m n : ℤ) :
    2 * ell m n ^ 2 + 2 * reA m n * ell m n = 4 * m ^ 2 * ell m n := by
  unfold reA ell; ring

/-! ### Monic polynomials -/

theorem PDEG_divPolyZ_monic (m n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (divPolyZ m n k).Monic ∧ (divPolyZ m n k).natDegree = k :=
  CircleArtin.CDEG_sub_C_monic (ell m n ^ 2) (2 * reA m n * ell m n ^ (k - 1)) hk

theorem PDEG_auxPolyZ_monic (m n : ℤ) {q : ℕ} (hq : q ≠ 0) :
    (auxPolyZ m n q).Monic ∧ (auxPolyZ m n q).natDegree = q :=
  CircleArtin.CDEG_sub_C_monic (ell m n) (2 * ell m n * (gaussPow m n (q - 2)).1) hq

/-- `divPolyZ m n 2 = X² - (2ℓ² + 2Aℓ)`. -/
theorem PDEG_divPolyZ_two (m n : ℤ) :
    divPolyZ m n 2 = X ^ 2 - C (2 * ell m n ^ 2 + 2 * reA m n * ell m n) := by
  rw [divPolyZ, dickson_two]
  have h2 : (3 - ((1 : ℕ) : ℤ[X])) = C 2 := by norm_num
  have e : ell m n ^ 2 * 2 + 2 * reA m n * ell m n ^ (2 - 1) =
      2 * ell m n ^ 2 + 2 * reA m n * ell m n := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring
  rw [h2, ← C_mul, sub_sub, ← C_add, e]

/-- The roots of `divPolyZ m n 2` in a ring are the square roots of `4m²ℓ`. -/
theorem PDEG_two_root_iff (m n : ℤ) {S : Type*} [CommRing S] (r : S) :
    aeval r (divPolyZ m n 2) = 0 ↔ r ^ 2 = 4 * (m : S) ^ 2 * (ell m n : S) := by
  rw [PDEG_divPolyZ_two, PDEG_two_const, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero,
    eq_intCast]
  push_cast
  rfl

/-! ### `auxPolyZ m n q` is Eisenstein at `ℓ` -/

theorem PDEG_auxPolyZ_irreducible (m n : ℤ) (h : Good m n) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hA : ¬ ell m n ∣ (gaussPow m n (q - 2)).1) : Irreducible (auxPolyZ m n q) := by
  obtain ⟨hmon, hdeg⟩ := PDEG_auxPolyZ_monic m n hq.ne_zero
  have hprime := PDEG_ell_prime m n h
  have hmap : (auxPolyZ m n q).map (Ideal.Quotient.mk (Ideal.span {ell m n})) = X ^ q := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    have e1 : Ideal.Quotient.mk (Ideal.span {ell m n}) (ell m n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have e2 : Ideal.Quotient.mk (Ideal.span {ell m n})
        (2 * ell m n * (gaussPow m n (k + 1 - 2)).1) = 0 := by
      rw [map_mul, map_mul, e1, mul_zero, zero_mul]
    rw [auxPolyZ, Polynomial.map_sub, map_dickson, map_C, e1, e2, C_0, sub_zero,
      CircleArtin.CDEG_dickson_one_zero]
  have hP : ∀ z : ℤ, z ∈ Ideal.span {ell m n} ↔ ell m n ∣ z := fun z =>
    Ideal.mem_span_singleton
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {ell m n})
  · exact (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  · rw [hmon.leadingCoeff, hP]
    exact fun hd => hprime.not_isUnit (isUnit_of_dvd_one hd)
  · intro j hj
    have hj' : j < q := by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg] at hj; exact_mod_cast hj
    have := congrArg (fun p => p.coeff j) hmap
    simp only [coeff_map, coeff_X_pow] at this
    simp only [hj'.ne, ↓reduceIte] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hq.pos
  · intro hmem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero, auxPolyZ,
      eval_sub, eval_C] at hmem
    obtain ⟨k, hk⟩ := hq.eq_two_or_odd'.resolve_left hq2
    rw [show dickson 1 (ell m n) q = dickson 1 (ell m n) (2 * k + 1) by rw [hk],
      CircleArtin.CDEG_dickson_one_eval_zero] at hmem
    generalize (gaussPow m n (q - 2)).1 = A' at hmem hA
    obtain ⟨c, hc⟩ := hmem
    have h1 : ell m n ∣ 2 * A' :=
      ⟨-c, by apply mul_left_cancel₀ hprime.ne_zero; linear_combination -hc⟩
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · exact PDEG_ell_not_dvd_two m n h h2
    · exact hA h2
  · exact hmon.isPrimitive

/-- A root of `auxPolyZ m n q` in a field of characteristic zero has degree `q` over `ℚ`. -/
theorem PDEG_aux_minpoly (m n : ℤ) (h : Good m n) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hA : ¬ ell m n ∣ (gaussPow m n (q - 2)).1) {L : Type*} [Field L] [Algebra ℚ L] (t : L)
    (ht : aeval t (auxPolyZ m n q) = 0) : (minpoly ℚ t).natDegree = q := by
  obtain ⟨hmon, hdeg⟩ := PDEG_auxPolyZ_monic m n hq.ne_zero
  have hirr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp
    (PDEG_auxPolyZ_irreducible m n h hq hq2 hA)
  have hroot : aeval t ((auxPolyZ m n q).map (Int.castRingHom ℚ)) = 0 := by
    rw [← ht]; exact aeval_map_algebraMap ℚ t (auxPolyZ m n q)
  rw [← minpoly.eq_of_irreducible_of_monic hirr hroot (hmon.map _), hmon.natDegree_map, hdeg]

end PiArtin
