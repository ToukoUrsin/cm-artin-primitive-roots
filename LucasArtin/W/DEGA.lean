/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LDEG, part A (1 December 2026; NEW, no model in PiArtin: there auxPolyZ was Eisenstein at the
prime l).  The arithmetic of the statement "a = (P + s)/(P - s) is not a q-th power in
ℚ(s), s² = D", for an odd prime q with Q < 2^q: LDEG_not_pow.
The Dickson polynomial identities are imported from CircleArtin/W/CDEGA.lean.
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CDEGA

open Polynomial

namespace LucasArtin

/-! ### Facts from NonDeg P Q -/

theorem LDEG_Q_pos (P Q : ℤ) (h : NonDeg P Q) : 0 < Q := by
  have h1 := h.1
  have h2 := sq_nonneg P
  linarith

theorem LDEG_disc_neg (P Q : ℤ) (h : NonDeg P Q) : disc P Q < 0 := by
  have h1 := h.1
  unfold disc
  linarith

theorem LDEG_disc_ne_zero (P Q : ℤ) (h : NonDeg P Q) : disc P Q ≠ 0 := (LDEG_disc_neg P Q h).ne

theorem LDEG_Q_ne_zero (P Q : ℤ) (h : NonDeg P Q) : Q ≠ 0 := (LDEG_Q_pos P Q h).ne'

/-- V² - P² D = 4Q². -/
theorem LDEG_vv_sq (P Q : ℤ) : vv P Q ^ 2 - P ^ 2 * disc P Q = 4 * Q ^ 2 := by
  unfold vv disc; ring

/-! ### D_n(y, 1) ∈ {-2, …, 2} for y ∈ {-2, …, 2} -/

theorem LDEG_seq_small (f : ℕ → ℤ) (y : ℤ) (h1 : -2 ≤ y) (h2 : y ≤ 2) (h0 : f 0 = 2)
    (h1' : f 1 = y) (hrec : ∀ n, f (n + 1 + 1) = y * f (n + 1) - f n) (n : ℕ) :
    -2 ≤ f n ∧ f n ≤ 2 := by
  interval_cases y
  · have inv : ∀ n, (f n = 2 ∧ f (n + 1) = -2) ∨ (f n = -2 ∧ f (n + 1) = 2) := by
      intro n
      induction n with
      | zero => exact Or.inl ⟨h0, h1'⟩
      | succ k ih => have := hrec k; omega
    have := inv n; omega
  · have inv : ∀ n, (f n = 2 ∧ f (n + 1) = -1) ∨ (f n = -1 ∧ f (n + 1) = -1) ∨
        (f n = -1 ∧ f (n + 1) = 2) := by
      intro n
      induction n with
      | zero => exact Or.inl ⟨h0, h1'⟩
      | succ k ih => have := hrec k; omega
    have := inv n; omega
  · have inv : ∀ n, (f n = 2 ∧ f (n + 1) = 0) ∨ (f n = 0 ∧ f (n + 1) = -2) ∨
        (f n = -2 ∧ f (n + 1) = 0) ∨ (f n = 0 ∧ f (n + 1) = 2) := by
      intro n
      induction n with
      | zero => exact Or.inl ⟨h0, h1'⟩
      | succ k ih => have := hrec k; omega
    have := inv n; omega
  · have inv : ∀ n, (f n = 2 ∧ f (n + 1) = 1) ∨ (f n = 1 ∧ f (n + 1) = -1) ∨
        (f n = -1 ∧ f (n + 1) = -2) ∨ (f n = -2 ∧ f (n + 1) = -1) ∨
        (f n = -1 ∧ f (n + 1) = 1) ∨ (f n = 1 ∧ f (n + 1) = 2) := by
      intro n
      induction n with
      | zero => exact Or.inl ⟨h0, h1'⟩
      | succ k ih => have := hrec k; omega
    have := inv n; omega
  · have inv : ∀ n, f n = 2 ∧ f (n + 1) = 2 := by
      intro n
      induction n with
      | zero => exact ⟨h0, h1'⟩
      | succ k ih => have := hrec k; omega
    have := inv n; omega

theorem LDEG_dickson_small (y : ℤ) (h1 : -2 ≤ y) (h2 : y ≤ 2) (n : ℕ) :
    -2 ≤ (dickson 1 (1 : ℤ) n).eval y ∧ (dickson 1 (1 : ℤ) n).eval y ≤ 2 := by
  refine LDEG_seq_small (fun n => (dickson 1 (1 : ℤ) n).eval y) y h1 h2 ?_ ?_ ?_ n
  · norm_num [dickson_zero]
  · simp [dickson_one]
  · intro k
    show (dickson 1 (1 : ℤ) (k + 2)).eval y = _
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, one_mul]

/-- Evaluation of Dickson polynomials commutes with ring homomorphisms. -/
theorem LDEG_eval_dickson_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a x : A)
    (k n : ℕ) : (dickson k (f a) n).eval (f x) = f ((dickson k a n).eval x) := by
  rw [← map_dickson, eval_map, eval₂_at_apply]

/-! ### A rational y with Q · D_q(y, 1) ∈ ℤ, 0 < Q < 2^q, is an integer -/

/-- For a monic integer polynomial p of degree n: vⁿ p(u/v) = uⁿ + v m. -/
theorem LDEG_scaleRoots_eval (p : ℤ[X]) (hp : p.Monic) (u v : ℤ) :
    ∃ m : ℤ, (scaleRoots p v).eval u = u ^ p.natDegree + v * m := by
  have hlast : (scaleRoots p v).coeff p.natDegree = 1 := by
    rw [coeff_scaleRoots_natDegree, hp.leadingCoeff]
  have hdvd : v ∣ (scaleRoots p v).eval u - u ^ p.natDegree := by
    rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, hlast, one_mul,
      add_sub_cancel_right]
    apply Finset.dvd_sum
    intro i hi
    rw [coeff_scaleRoots]
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨p.coeff i * v ^ k * u ^ i, by ring⟩
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨m, by linear_combination hm⟩

theorem LDEG_int_of_dickson (Q V : ℤ) (hQ : 0 < Q) {q : ℕ} (hq : q ≠ 0) (hQq : Q < 2 ^ q)
    (y : ℚ) (hy : (Q : ℚ) * (dickson 1 (1 : ℚ) q).eval y = V) : ∃ z : ℤ, y = z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨hmon, hdeg⟩ := CircleArtin.CDEG_dickson_one_monic (1 : ℤ) k
  have hs := scaleRoots_eval₂_mul (p := dickson 1 (1 : ℤ) (k + 1)) (Int.castRingHom ℚ) y
    (y.den : ℤ)
  have hnum : (Int.castRingHom ℚ) (y.den : ℤ) * y = (Int.castRingHom ℚ) y.num := by
    simp
  have he : eval₂ (Int.castRingHom ℚ) y (dickson 1 (1 : ℤ) (k + 1)) =
      (dickson 1 (1 : ℚ) (k + 1)).eval y := by
    rw [← eval_map, map_dickson, map_one]
  rw [hnum, eval₂_at_apply, hdeg, he] at hs
  obtain ⟨m, hm⟩ := LDEG_scaleRoots_eval _ hmon y.num (y.den : ℤ)
  rw [hdeg] at hm
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = (scaleRoots (dickson 1 (1 : ℤ) (k + 1)) (y.den : ℤ)).eval y.num :=
    ⟨_, rfl⟩
  rw [← hE] at hs hm
  have hZ : Q * E = V * (y.den : ℤ) ^ (k + 1) := by
    have h1 : ((Q * E : ℤ) : ℚ) = ((V * (y.den : ℤ) ^ (k + 1) : ℤ) : ℚ) := by
      simp only [eq_intCast] at hs
      push_cast
      rw [hs, ← hy]
      push_cast
      ring
    exact_mod_cast h1
  have hco : IsCoprime (y.den : ℤ) y.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact y.reduced
  have hco2 : IsCoprime ((y.den : ℤ) ^ (k + 1)) E := by
    rw [hm]
    exact ((hco.pow_right).add_mul_left_right m).pow_left
  have hdvd : (y.den : ℤ) ^ (k + 1) ∣ Q := hco2.dvd_of_dvd_mul_right ⟨V, by linear_combination hZ⟩
  have hle : (y.den : ℤ) ^ (k + 1) ≤ Q := Int.le_of_dvd hQ hdvd
  have hden : y.den = 1 := by
    by_contra hne
    have h2 : (2 : ℤ) ≤ (y.den : ℤ) := by
      have := y.den_pos
      omega
    have h3 : (2 : ℤ) ^ (k + 1) ≤ (y.den : ℤ) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h2 _
    omega
  exact ⟨y.num, ((Rat.den_eq_one_iff y).mp hden).symm⟩

/-! ### a = (P + s)/(P - s) is not a q-th power in ℚ(s) -/

section notpow

variable {L : Type*} [Field L] [CharZero L]

/-- 1, s are linearly independent over ℚ when s² = D < 0. -/
theorem LDEG_indep {D : ℚ} (hD : D < 0) {s : L} (hs : s ^ 2 = (D : L)) (x y : ℚ)
    (hxy : (x : L) + y * s = 0) : x = 0 ∧ y = 0 := by
  have h1 : ((x ^ 2 : ℚ) : L) = ((y ^ 2 * D : ℚ) : L) := by
    push_cast
    linear_combination ((x : L) - y * s) * hxy + (y : L) ^ 2 * hs
  have h2 : x ^ 2 = y ^ 2 * D := Rat.cast_injective h1
  have h3 : y ^ 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hD.le
  have hx2 : x ^ 2 = 0 := le_antisymm (h2 ▸ h3) (sq_nonneg x)
  have hx : x = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hx2
  have hy2 : y ^ 2 = 0 := by
    rw [hx2] at h2
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact h
    · exact absurd h hD.ne
  exact ⟨hx, pow_eq_zero_iff (two_ne_zero) |>.mp hy2⟩

/-- (r ± t s)ⁿ = A ± B s with rational A, B. -/
theorem LDEG_pow_form {D : ℚ} {s : L} (hs : s ^ 2 = (D : L)) (r t : ℚ) (n : ℕ) :
    ∃ A B : ℚ, ((r : L) + t * s) ^ n = A + B * s ∧ ((r : L) - t * s) ^ n = A - B * s := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, h1, h2⟩ := ih
    refine ⟨A * r + B * t * D, A * t + B * r, ?_, ?_⟩
    · rw [pow_succ, h1]; push_cast; linear_combination (B * t : L) * hs
    · rw [pow_succ, h2]; push_cast; linear_combination (B * t : L) * hs

/-- NEW (1): for a prime q with Q < 2^q, (P + s)/(P - s) is not the q-th power of an
element r + t s (r, t ∈ ℚ) of ℚ(s), s² = D. -/
theorem LDEG_not_pow (P Q : ℤ) (h : NonDeg P Q) {q : ℕ} (hq : q.Prime) (hQq : Q < 2 ^ q)
    (s : L) (hs : s ^ 2 = ((disc P Q : ℤ) : L)) (r t : ℚ) :
    ((r : L) + t * s) ^ q * ((P : L) - s) ≠ (P : L) + s := by
  intro hc
  have hQpos := LDEG_Q_pos P Q h
  have hDneg : ((disc P Q : ℤ) : ℚ) < 0 := by exact_mod_cast LDEG_disc_neg P Q h
  have hs' : s ^ 2 = (((disc P Q : ℤ) : ℚ) : L) := by rw [hs]; push_cast; rfl
  have hDL : ((disc P Q : ℤ) : L) = (P : L) ^ 2 - 4 * Q := by unfold disc; push_cast; ring
  have hQL : (Q : L) ≠ 0 := Int.cast_ne_zero.mpr hQpos.ne'
  obtain ⟨A, B, hA1, hA2⟩ := LDEG_pow_form hs' r t q
  have hcA := hc
  rw [hA1] at hcA
  -- compare the coefficients of 1 and s
  obtain ⟨e1, e2⟩ := LDEG_indep hDneg hs' (A * P - B * (disc P Q : ℤ) - P) (B * P - A - 1) (by
    push_cast
    linear_combination hcA + (B : L) * hs)
  have e1L : (A : L) * P - B * ((disc P Q : ℤ) : L) - P = 0 := by
    exact_mod_cast congrArg (Rat.cast : ℚ → L) e1
  have e2L : (B : L) * P - A - 1 = 0 := by exact_mod_cast congrArg (Rat.cast : ℚ → L) e2
  -- the conjugate equation
  have hc' : ((r : L) - t * s) ^ q * ((P : L) + s) = (P : L) - s := by
    rw [hA2]
    linear_combination e1L - s * e2L - (B : L) * hs
  -- the norm is 1
  have h4Q : ((P : L) - s) * ((P : L) + s) = 4 * Q := by
    linear_combination -hDL - hs
  have h4Q0 : ((P : L) - s) * ((P : L) + s) ≠ 0 := by
    rw [h4Q]; exact mul_ne_zero (by norm_num) hQL
  have hN : (((r : L) + t * s) * ((r : L) - t * s)) ^ q = 1 := by
    apply mul_right_cancel₀ h4Q0
    rw [mul_pow]
    linear_combination ((r : L) - t * s) ^ q * ((P : L) + s) * hc + ((P : L) + s) * hc'
  obtain ⟨N, hNdef⟩ : ∃ N : ℚ, N = r ^ 2 - t ^ 2 * (disc P Q : ℤ) := ⟨_, rfl⟩
  have hNL : ((r : L) + t * s) * ((r : L) - t * s) = (N : L) := by
    rw [hNdef]; push_cast; linear_combination -(t : L) ^ 2 * hs
  have hN0 : 0 ≤ N := by
    rw [hNdef]
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hDneg.le
    have := sq_nonneg r
    linarith
  have hN1 : N = 1 := by
    rw [hNL] at hN
    have : N ^ q = 1 := by exact_mod_cast hN
    exact (pow_eq_one_iff_of_nonneg hN0 hq.ne_zero).mp this
  rw [hN1, Rat.cast_one] at hNL
  -- Q · D_q(2r, 1) = V
  have hdick := CircleArtin.CDEG_dickson_one_eval (1 : L) ((r : L) + t * s) ((r : L) - t * s) hNL q
  have hVL : ((vv P Q : ℤ) : L) = (P : L) ^ 2 - 2 * Q := by unfold vv; push_cast; ring
  have hsum : (Q : L) * (dickson 1 (1 : L) q).eval ((2 * r : ℚ) : L) = ((vv P Q : ℤ) : L) := by
    have e : ((2 * r : ℚ) : L) = ((r : L) + t * s) + ((r : L) - t * s) := by push_cast; ring
    rw [e, hdick]
    apply mul_right_cancel₀ h4Q0
    rw [hVL]
    linear_combination (Q : L) * ((P : L) + s) * hc + (Q : L) * ((P : L) - s) * hc' +
      (P : L) ^ 2 * hs + (P : L) ^ 2 * hDL
  have hmapL := LDEG_eval_dickson_map (Rat.castHom L) (1 : ℚ) (2 * r) 1 q
  simp only [map_one, eq_ratCast] at hmapL
  rw [hmapL] at hsum
  have hQy : (Q : ℚ) * (dickson 1 (1 : ℚ) q).eval (2 * r) = (vv P Q : ℤ) := by
    apply Rat.cast_injective (α := L)
    push_cast
    exact hsum
  obtain ⟨z, hz⟩ := LDEG_int_of_dickson Q (vv P Q) hQpos hq.ne_zero hQq (2 * r) hQy
  -- |2r| ≤ 2
  have hr2 : r ^ 2 ≤ 1 := by
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hDneg.le
    rw [hN1] at hNdef
    linarith
  have hz2 : (z : ℚ) ^ 2 ≤ 4 := by rw [← hz]; nlinarith
  have hz2' : z ^ 2 ≤ 4 := by exact_mod_cast hz2
  have hzl : -2 ≤ z := by nlinarith
  have hzu : z ≤ 2 := by nlinarith
  obtain ⟨hk1, hk2⟩ := LDEG_dickson_small z hzl hzu q
  have hmapZ := LDEG_eval_dickson_map (Int.castRingHom ℚ) (1 : ℤ) z 1 q
  simp only [map_one, eq_intCast] at hmapZ
  rw [hz, hmapZ] at hQy
  have hfin : Q * (dickson 1 (1 : ℤ) q).eval z = vv P Q := by exact_mod_cast hQy
  generalize (dickson 1 (1 : ℤ) q).eval z = k at hk1 hk2 hfin
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold vv at hfin
  interval_cases k
  · exact h2 (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  · exact h3 (by linarith)
  · exact h4 (by linarith)
  · exact h5 (by linarith)
  · linarith

end notpow

end LucasArtin

#print axioms LucasArtin.LDEG_not_pow
