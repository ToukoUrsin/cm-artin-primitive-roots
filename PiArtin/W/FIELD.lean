/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
FIELD (port of `CircleArtin/W/CFIELD.lean` to the parameters `(m, n)`; part PFIELD, 30 November 2026):
the circle division fields `M_k` (splitting field of `D_k(X, ℓ²) - 2 A ℓ^(k-1)`) are Galois over `ℚ`
and totally real.  Also the conjugation lemma for the complex roots of the Kummer polynomial
`Y^(2k) - 2 A ℓ^(k-1) Y^k + ℓ^(2k)` (`star u = ℓ²/u`), which is used here and in `GFIELD.lean`.

Names: `CFIELD_dickson_add ↦ PFIELD_dickson_add`, `CFIELD_root_real ↦ PFIELD_root_real`,
`CFIELD_aeval_divPoly ↦ PFIELD_divPoly_aeval`, `GFIELD_root_conj ↦ PFIELD_root_conj`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.Basic

open Polynomial NumberField

namespace PiArtin

theorem circleGalois (m n : ℤ) : CircleGalois m n := by
  intro k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Dickson identity: `D_n(u + v, u v) = u^n + v^n`. -/
theorem PFIELD_dickson_add {R : Type*} [CommRing R] (c u v : R) (h : u * v = c) :
    ∀ n : ℕ, (dickson 1 c n).eval (u + v) = u ^ n + v ^ n
  | 0 => by
    simp only [pow_zero, dickson_zero]; norm_num
  | 1 => by simp only [eval_X, dickson_one, pow_one]
  | n + 2 => by
    simp only [eval_sub, eval_mul, PFIELD_dickson_add c u v h _, eval_X, dickson_add_two, eval_C]
    subst h
    ring

/-- If `A² + B² = l²`, `l ≠ 0` (real numbers), every complex root `u` of
`Y^(2k) - 2 A l^(k-1) Y^k + l^(2k)`, `k = j + 1`, has `|u| = |l|`: `u^k = l^(k-1) (A ± B i)`. -/
theorem PFIELD_conj_aux (A B l : ℝ) (hAB : A ^ 2 + B ^ 2 = l ^ 2) (hl : l ≠ 0) (j : ℕ) (u : ℂ)
    (hu : u ^ (2 * (j + 1)) - 2 * (A : ℂ) * (l : ℂ) ^ j * u ^ (j + 1) + ((l : ℂ) ^ 2) ^ (j + 1) = 0) :
    u ≠ 0 ∧ star u = (l : ℂ) ^ 2 / u := by
  have hABc : (A : ℂ) ^ 2 + (B : ℂ) ^ 2 = (l : ℂ) ^ 2 := by exact_mod_cast congrArg Complex.ofReal hAB
  have hfac : (u ^ (j + 1) - (((A * l ^ j : ℝ) : ℂ) + ((B * l ^ j : ℝ) : ℂ) * Complex.I)) *
      (u ^ (j + 1) - (((A * l ^ j : ℝ) : ℂ) + ((-(B * l ^ j) : ℝ) : ℂ) * Complex.I)) = 0 := by
    push_cast
    linear_combination hu + ((l : ℂ) ^ j) ^ 2 * hABc -
      (B : ℂ) ^ 2 * ((l : ℂ) ^ j) ^ 2 * Complex.I_sq
  have hr : (A * l ^ j) ^ 2 + (B * l ^ j) ^ 2 = (l ^ 2) ^ (j + 1) := by
    linear_combination (l ^ j) ^ 2 * hAB
  have hns : Complex.normSq (u ^ (j + 1)) = (l ^ 2) ^ (j + 1) := by
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, Complex.normSq_add_mul_I]
      exact hr
    · rw [sub_eq_zero.mp h, Complex.normSq_add_mul_I, neg_sq]
      exact hr
  have hn : Complex.normSq u = l ^ 2 := by
    rw [map_pow] at hns
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (sq_nonneg l) (Nat.succ_ne_zero j)).mp hns
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hn
    exact hl ((pow_eq_zero_iff two_ne_zero).mp hn.symm)
  refine ⟨hu0, ?_⟩
  have h1 : u * (starRingEnd ℂ) u = (l : ℂ) ^ 2 := by
    rw [Complex.mul_conj, hn]
    push_cast
    ring
  rw [eq_div_iff hu0, mul_comm]
  exact h1

/-- Every complex root `u` of `Y^(2k) - 2 A ℓ^(k-1) Y^k + ℓ^(2k)`, `k ≠ 0`, has `|u| = ℓ`:
its complex conjugate is `ℓ²/u`. -/
theorem PFIELD_root_conj (m n : ℤ) (h : Good m n) (k : ℕ) (hk : k ≠ 0) (u : ℂ)
    (hu : u ^ (2 * k) - 2 * ((reA m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ (k - 1) * u ^ k +
      (((ell m n : ℤ) : ℂ) ^ 2) ^ k = 0) :
    u ≠ 0 ∧ star u = ((ell m n : ℤ) : ℂ) ^ 2 / u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.add_sub_cancel] at hu
  have hAB : ((reA m n : ℤ) : ℝ) ^ 2 + ((imB m n : ℤ) : ℝ) ^ 2 = ((ell m n : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast A_sq_add_B_sq m n
  have hl : ((ell m n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h.ell_ne_zero
  have key := PFIELD_conj_aux _ _ _ hAB hl j u (by simpa only [Complex.ofReal_intCast] using hu)
  simpa only [Complex.ofReal_intCast] using key

/-- Every complex root of `D_k(X, ℓ²) - 2 A ℓ^(k-1)`, `k ≠ 0`, is real. -/
theorem PFIELD_root_real (m n : ℤ) (h : Good m n) (k : ℕ) (hk : k ≠ 0) (x : ℂ)
    (hx : (dickson 1 (((ell m n : ℤ) : ℂ) ^ 2) k -
      C (2 * ((reA m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ (k - 1))).eval x = 0) :
    (starRingEnd ℂ) x = x := by
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v : ℂ, u * v = ((ell m n : ℤ) : ℂ) ^ 2 ∧ x = u + v := by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = x ^ 2 - 4 * ((ell m n : ℤ) : ℂ) ^ 2 :=
      IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    exact ⟨(x + s) / 2, (x - s) / 2, by linear_combination (-1 / 4 : ℂ) * hs, by ring⟩
  rw [eval_sub, eval_C, PFIELD_dickson_add _ u v huv] at hx
  have hsum : u ^ k + v ^ k = 2 * ((reA m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ (k - 1) := by
    linear_combination hx
  have hprod : u ^ k * v ^ k = (((ell m n : ℤ) : ℂ) ^ 2) ^ k := by rw [← mul_pow, huv]
  have hu := PFIELD_root_conj m n h k hk u (by linear_combination u ^ k * hsum - hprod)
  have hv := PFIELD_root_conj m n h k hk v (by linear_combination v ^ k * hsum - hprod)
  have hcu : (starRingEnd ℂ) u = v :=
    hu.2.trans (by rw [div_eq_iff hu.1]; linear_combination -huv)
  have hcv : (starRingEnd ℂ) v = u :=
    hv.2.trans (by rw [div_eq_iff hv.1]; linear_combination -huv)
  rw [map_add, hcu, hcv, add_comm]

/-- The value of `divPoly m n k` at a point of a `ℚ`-algebra. -/
theorem PFIELD_divPoly_aeval {L : Type*} [Field L] [Algebra ℚ L] (m n : ℤ) (k : ℕ) (y : L) :
    aeval y (divPoly m n k) = (dickson 1 (((ell m n : ℤ) : L) ^ 2) k -
      C (2 * ((reA m n : ℤ) : L) * ((ell m n : ℤ) : L) ^ (k - 1))).eval y := by
  have h1 : aeval y (divPoly m n k) = aeval y (divPolyZ m n k) := by
    rw [divPoly, ← algebraMap_int_eq, aeval_map_algebraMap]
  rw [h1, divPolyZ, aeval_def, eval₂_eq_eval_map, Polynomial.map_sub, map_dickson, Polynomial.map_C]
  simp

theorem circleTotallyReal (m n : ℤ) (h : Good m n) : CircleTotallyReal m n := by
  intro k hk
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  set φ : CircleField m n k →+* ℂ := w.embedding
  have hfg : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet (divPoly m n k)) ?_
    intro x hx
    have hx0 : aeval x (divPoly m n k) = 0 := by
      classical
      exact (mem_rootSet'.mp hx).2
    have hφ : aeval (φ.toRatAlgHom x) (divPoly m n k) = 0 := by
      rw [aeval_algHom_apply, hx0, map_zero]
    rw [PFIELD_divPoly_aeval] at hφ
    exact PFIELD_root_real m n h k hk _ hφ
  ext x
  have := congrArg (fun f : CircleField m n k →ₐ[ℚ] ℂ => f x) hfg
  simpa using this

end PiArtin

#print axioms PiArtin.circleGalois
#print axioms PiArtin.circleTotallyReal
#print axioms PiArtin.PFIELD_root_conj
