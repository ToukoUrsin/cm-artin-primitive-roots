/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Part LCIRC (NEW, 1 December 2026): the circle / Gaussian form of the torus theorem.

* `circleParam`: every rational point of the unit circle off the axes is
  `((c² - d²)/(c² + d²), 2cd/(c² + d²))` with integers `c, d ≠ 0`, `c² ≠ d²`.
* `nonDeg_circle`: `(P, Q) = (2c, c² + d²)` is non-degenerate for such `c, d`.
* `circleSetIff`: for `p ∤ bad`, `TorusSet (2c) (c² + d²)` is the set of primes for which the
  point generates the group of `𝔽_p`-points of the circle (from `torusSetConic`, CONIC.lean, by
  the conjugation with `diag(1, 2d)`; here `D = -(2d)²`).
* `gaussSetIff`: for `p ∤ bad`, `SplitSet (2c) (c² + d²)` is the set of primes for which
  `(c + dι)/(c - dι)` is a primitive root (`s = 2dι`).
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import LucasArtin.W.CONIC

namespace LucasArtin

/-! ### 1. The parametrization of the rational points of the circle -/

theorem circleParam (x y : ℚ) (h : x ^ 2 + y ^ 2 = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c d : ℤ, c ≠ 0 ∧ d ≠ 0 ∧ c ^ 2 ≠ d ^ 2 ∧
      x = ((c ^ 2 - d ^ 2 : ℤ) : ℚ) / ((c ^ 2 + d ^ 2 : ℤ) : ℚ) ∧
      y = ((2 * c * d : ℤ) : ℚ) / ((c ^ 2 + d ^ 2 : ℤ) : ℚ) := by
  have hx1 : 1 + x ≠ 0 := by
    intro h0
    have hx' : x = -1 := by linear_combination h0
    rw [hx'] at h
    have hy2 : y ^ 2 = 0 := by linear_combination h
    exact hy ((pow_eq_zero_iff two_ne_zero).mp hy2)
  have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hxn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hyn : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  obtain ⟨N, hN, hNdef⟩ : ∃ N : ℚ, N ≠ 0 ∧ N = (x.den : ℚ) * (y.den : ℚ) :=
    ⟨_, mul_ne_zero hxd hyd, rfl⟩
  have hc : ((((x.den : ℤ) + x.num) * (y.den : ℤ) : ℤ) : ℚ) = (1 + x) * N := by
    push_cast
    rw [hxn, hNdef]
    ring
  have hd : ((y.num * (x.den : ℤ) : ℤ) : ℚ) = y * N := by
    push_cast
    rw [hyn, hNdef]
    ring
  have hcN : (1 + x) * N ≠ 0 := mul_ne_zero hx1 hN
  have hdN : y * N ≠ 0 := mul_ne_zero hy hN
  have hsum : ((1 + x) * N) ^ 2 + (y * N) ^ 2 ≠ 0 := by
    have h1 : 0 < (y * N) ^ 2 := by positivity
    have h2 : 0 ≤ ((1 + x) * N) ^ 2 := sq_nonneg _
    linarith
  refine ⟨((x.den : ℤ) + x.num) * (y.den : ℤ), y.num * (x.den : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hcN
    rw [← hc, h0, Int.cast_zero]
  · intro h0
    apply hdN
    rw [← hd, h0, Int.cast_zero]
  · intro h0
    have h1 : (((((x.den : ℤ) + x.num) * (y.den : ℤ) : ℤ) : ℚ)) ^ 2 =
        ((y.num * (x.den : ℤ) : ℤ) : ℚ) ^ 2 := by
      rw [← Int.cast_pow, ← Int.cast_pow, h0]
    rw [hc, hd] at h1
    have h2 : 2 * x * (1 + x) * N ^ 2 = 0 := by
      linear_combination h1 + N ^ 2 * h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) hx1) (pow_ne_zero 2 hN) h2
  · rw [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_pow, hc, hd, eq_div_iff hsum]
    linear_combination N ^ 2 * (x + 1) * h
  · rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, hc,
      hd, eq_div_iff hsum]
    linear_combination N ^ 2 * y * h

/-! ### 2. Non-degeneracy -/

/-- `√3` is irrational: `a² = 3 b²` has no integer solution with `b ≠ 0`. -/
theorem LCIRC_sq_ne_three_mul (a b : ℤ) (hb : b ≠ 0) : a ^ 2 ≠ 3 * b ^ 2 := by
  intro h
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 : b ^ 2 = 0 := by linarith
    exact hb ((pow_eq_zero_iff two_ne_zero).mp h0)
  have ha' : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have h' : a.natAbs ^ 2 = 3 * b.natAbs ^ 2 := by
    have h0 := congrArg Int.natAbs h
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h0
    exact h0
  have h1 : (a.natAbs ^ 2).factorization 3 = (3 * b.natAbs ^ 2).factorization 3 := by rw [h']
  rw [Nat.factorization_pow, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hb'),
    Nat.factorization_pow, Nat.prime_three.factorization] at h1
  simp at h1
  omega

theorem nonDeg_circle (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ 2 ≠ d ^ 2) :
    NonDeg (2 * c) (c ^ 2 + d ^ 2) := by
  have hd2 : 0 < d ^ 2 := by positivity
  refine ⟨by nlinarith, mul_ne_zero two_ne_zero hc, ?_, ?_, ?_⟩
  · intro h0
    exact LCIRC_sq_ne_three_mul d c hc (by linear_combination -h0)
  · intro h0
    exact hcd (by linarith)
  · intro h0
    exact LCIRC_sq_ne_three_mul c d hd (by linear_combination h0)

/-! ### 3. The torus set on the circle -/

section
variable {F : Type*} [Field F]

/-- If `diag(1, t) R = M diag(1, t)` then `M^j = diag(1, t) R^j diag(1, t⁻¹)` and
`R^j = diag(1, t⁻¹) M^j diag(1, t)`. -/
theorem LCIRC_conj_pow (t : F) (ht : t ≠ 0) (R M : Matrix (Fin 2) (Fin 2) F)
    (hS : (!![1, 0; 0, t] : Matrix (Fin 2) (Fin 2) F) * R = M * !![1, 0; 0, t]) (j : ℕ) :
    M ^ j = !![1, 0; 0, t] * R ^ j * !![1, 0; 0, t⁻¹] ∧
      R ^ j = !![1, 0; 0, t⁻¹] * M ^ j * !![1, 0; 0, t] := by
  have h1 : (!![1, 0; 0, t] : Matrix (Fin 2) (Fin 2) F) * !![1, 0; 0, t⁻¹] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [mul_inv_cancel₀ ht]
  have h2 : (!![1, 0; 0, t⁻¹] : Matrix (Fin 2) (Fin 2) F) * !![1, 0; 0, t] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [inv_mul_cancel₀ ht]
  have hp : (!![1, 0; 0, t] : Matrix (Fin 2) (Fin 2) F) * R ^ j = M ^ j * !![1, 0; 0, t] :=
    (SemiconjBy.pow_right (show SemiconjBy _ R M from hS) j)
  constructor
  · rw [hp, mul_assoc, h1, mul_one]
  · rw [mul_assoc, ← hp, ← mul_assoc, h2, one_mul]

/-- The conic `x² - D y² = 1` with `D = -t²` and the circle, and their groups, correspond by
`(x, y) ↦ (x, t y)`. -/
theorem LCIRC_transfer (t D : F) (ht : t ≠ 0) (hD : D = -t ^ 2) (R M : Matrix (Fin 2) (Fin 2) F)
    (hS : (!![1, 0; 0, t] : Matrix (Fin 2) (Fin 2) F) * R = M * !![1, 0; 0, t]) :
    (∀ x y : F, x ^ 2 - D * y ^ 2 = 1 → ∃ j : ℕ, R ^ j = !![x, D * y; y, x]) ↔
      (∀ x y : F, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ, M ^ j = !![x, -y; y, x]) := by
  have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  constructor
  · intro H x y hxy
    obtain ⟨j, hj⟩ := H x (y * t⁻¹) (by
      rw [hD]
      linear_combination hxy + y ^ 2 * (t * t⁻¹ + 1) * e)
    refine ⟨j, ?_⟩
    rw [(LCIRC_conj_pow t ht R M hS j).1, hj, Matrix.mul_fin_two, Matrix.mul_fin_two, hD]
    have e01 : (1 * x + 0 * (y * t⁻¹)) * 0 + (1 * (-t ^ 2 * (y * t⁻¹)) + 0 * x) * t⁻¹ = -y := by
      linear_combination -y * (t * t⁻¹ + 1) * e
    have e10 : (0 * x + t * (y * t⁻¹)) * 1 + (0 * (-t ^ 2 * (y * t⁻¹)) + t * x) * 0 = y := by
      linear_combination y * e
    have e11 : (0 * x + t * (y * t⁻¹)) * 0 + (0 * (-t ^ 2 * (y * t⁻¹)) + t * x) * t⁻¹ = x := by
      linear_combination x * e
    have e00 : (1 * x + 0 * (y * t⁻¹)) * 1 + (1 * (-t ^ 2 * (y * t⁻¹)) + 0 * x) * 0 = x := by
      ring
    rw [e00, e01, e10, e11]
  · intro H x y hxy
    obtain ⟨j, hj⟩ := H x (t * y) (by
      rw [hD] at hxy
      linear_combination hxy)
    refine ⟨j, ?_⟩
    rw [(LCIRC_conj_pow t ht R M hS j).2, hj, Matrix.mul_fin_two, Matrix.mul_fin_two, hD]
    have e00 : (1 * x + 0 * (t * y)) * 1 + (1 * -(t * y) + 0 * x) * 0 = x := by ring
    have e01 : (1 * x + 0 * (t * y)) * 0 + (1 * -(t * y) + 0 * x) * t = -t ^ 2 * y := by ring
    have e10 : (0 * x + t⁻¹ * (t * y)) * 1 + (0 * -(t * y) + t⁻¹ * x) * 0 = y := by
      linear_combination y * e
    have e11 : (0 * x + t⁻¹ * (t * y)) * 0 + (0 * -(t * y) + t⁻¹ * x) * t = x := by
      linear_combination x * e
    rw [e00, e01, e10, e11]

end

/-- In characteristic `p ∤ bad (2c) (c² + d²)`: `2`, `d` and `c² + d²` are non-zero. -/
theorem LCIRC_ne_zero (c d : ℤ) (p : ℕ) [Fact p.Prime]
    (hpb : ¬ p ∣ bad (2 * c) (c ^ 2 + d ^ 2)) :
    (2 : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧ (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 ≠ 0 := by
  obtain ⟨h2, -, hQ, hD⟩ :=
    cast_ne_zero_of_not_dvd_bad (L := ZMod p) (2 * c) (c ^ 2 + d ^ 2) hpb
  refine ⟨h2, ?_, ?_⟩
  · intro h0
    apply hD
    rw [disc_def]
    push_cast
    rw [h0]
    ring
  · intro h0
    apply hQ
    push_cast
    exact h0

theorem circleSetIff (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ 2 ≠ d ^ 2) (p : ℕ) (hp : p.Prime)
    (hpb : ¬ p ∣ bad (2 * c) (c ^ 2 + d ^ 2)) :
    p ∈ TorusSet (2 * c) (c ^ 2 + d ^ 2) ↔
      ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ,
        (!![((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
            -(((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹);
            ((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
            ((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2, hd0, hQ⟩ := LCIRC_ne_zero c d p hpb
  rw [torusSetConic (2 * c) (c ^ 2 + d ^ 2) (nonDeg_circle c d hc hd hcd) p hp hpb]
  have ht : (2 : ZMod p) * (d : ZMod p) ≠ 0 := mul_ne_zero h2 hd0
  have hD : ((disc (2 * c) (c ^ 2 + d ^ 2) : ℤ) : ZMod p) = -(2 * (d : ZMod p)) ^ 2 := by
    rw [disc_def]
    push_cast
    ring
  refine LCIRC_transfer (2 * (d : ZMod p)) _ ht hD _ _ ?_
  have hQ2 : (2 : ZMod p) * ((c : ZMod p) ^ 2 + (d : ZMod p) ^ 2) ≠ 0 := mul_ne_zero h2 hQ
  rw [rot, Matrix.mul_fin_two, Matrix.mul_fin_two, hD, vv_def]
  push_cast
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-! ### 4. The split set and the Gaussian number -/

-- `hc`, `hd`, `hcd` are not needed here (the statement is fixed by the task).
set_option linter.unusedVariables false in
theorem gaussSetIff (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ 2 ≠ d ^ 2) (p : ℕ) (hp : p.Prime)
    (hpb : ¬ p ∣ bad (2 * c) (c ^ 2 + d ^ 2)) :
    p ∈ SplitSet (2 * c) (c ^ 2 + d ^ 2) ↔
      ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf (((c : ZMod p) + (d : ZMod p) * ι) * ((c : ZMod p) - (d : ZMod p) * ι)⁻¹) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2, hd0, -⟩ := LCIRC_ne_zero c d p hpb
  have e2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have ed : (d : ZMod p) * (d : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hd0
  have key : ∀ u v : ZMod p, (2 * u) * (2 * v)⁻¹ = u * v⁻¹ := by
    intro u v
    rw [mul_inv]
    linear_combination u * v⁻¹ * e2
  show (p.Prime ∧ ∃ s : ZMod p, s ^ 2 = (((2 * c) ^ 2 - 4 * (c ^ 2 + d ^ 2) : ℤ) : ZMod p) ∧
    orderOf ((((2 * c : ℤ) : ZMod p) + s) * (((2 * c : ℤ) : ZMod p) - s)⁻¹) = p - 1) ↔ _
  rw [and_iff_right hp]
  have hDc : (((2 * c) ^ 2 - 4 * (c ^ 2 + d ^ 2) : ℤ) : ZMod p) = -(2 * (d : ZMod p)) ^ 2 := by
    push_cast
    ring
  have hPc : ((2 * c : ℤ) : ZMod p) = 2 * (c : ZMod p) := by push_cast; ring
  rw [hDc, hPc]
  constructor
  · rintro ⟨s, hs, ho⟩
    have hs' : s = 2 * ((d : ZMod p) * (s * (2 * (d : ZMod p))⁻¹)) := by
      rw [mul_inv]
      linear_combination (-s * (d : ZMod p) * (d : ZMod p)⁻¹) * e2 - s * ed
    refine ⟨s * (2 * (d : ZMod p))⁻¹, ?_, ?_⟩
    · rw [mul_pow, hs, mul_inv, mul_pow]
      linear_combination (-(d : ZMod p) ^ 2 * ((d : ZMod p)⁻¹) ^ 2 * (2 * 2⁻¹ + 1)) * e2 -
        ((d : ZMod p) * (d : ZMod p)⁻¹ + 1) * ed
    · rw [← ho, ← key]
      congr 2
      · rw [mul_add, ← hs']
      · rw [mul_sub, ← hs']
  · rintro ⟨ι, hι, ho⟩
    refine ⟨2 * ((d : ZMod p) * ι), ?_, ?_⟩
    · linear_combination 4 * (d : ZMod p) ^ 2 * hι
    · rw [← ho, ← mul_add, ← mul_sub, key]

end LucasArtin

#print axioms LucasArtin.circleParam
#print axioms LucasArtin.nonDeg_circle
#print axioms LucasArtin.circleSetIff
#print axioms LucasArtin.gaussSetIff
