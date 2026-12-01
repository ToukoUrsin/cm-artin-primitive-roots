/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
FIELD (port of PiArtin/W/FIELD.lean, itself a port of CircleArtin/W/CFIELD.lean, to the parameters
(P, Q); part LFIELD, 1 December 2026): the torus division fields M_k (splitting field of
D_k(X, Q²) - V Q^(k-1)) are Galois over ℚ and totally real.  Also the conjugation lemma for the complex
roots of the Kummer polynomial Y^(2k) - V Q^(k-1) Y^k + Q^(2k) (star u = Q²/u), which is used here and
in GFIELD.lean.

Changed against PiArtin/W/FIELD.lean (1 December 2026): parameters (m, n) ↦ (P, Q); 2A ↦ V = vv P Q,
ℓ ↦ Q; the real numbers (A, B) of the conjugation lemma are now (V/2, P √(-D)/2), with
A² + B² = Q² from V² - P² D = 4 Q² and D < 0.  Q is not assumed prime.

Names: PFIELD_dickson_add ↦ LFIELD_dickson_add, PFIELD_conj_aux ↦ LFIELD_conj_aux,
PFIELD_root_conj ↦ LFIELD_root_conj, PFIELD_root_real ↦ LFIELD_root_real,
PFIELD_divPoly_aeval ↦ LFIELD_divPoly_aeval.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic

open Polynomial NumberField

namespace LucasArtin

theorem torusGalois (P Q : ℤ) : TorusGalois P Q := by
  intro k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Dickson identity: D_n(u + v, u v) = u^n + v^n. -/
theorem LFIELD_dickson_add {R : Type*} [CommRing R] (c u v : R) (h : u * v = c) :
    ∀ n : ℕ, (dickson 1 c n).eval (u + v) = u ^ n + v ^ n
  | 0 => by
    simp only [pow_zero, dickson_zero]; norm_num
  | 1 => by simp only [eval_X, dickson_one, pow_one]
  | n + 2 => by
    simp only [eval_sub, eval_mul, LFIELD_dickson_add c u v h _, eval_X, dickson_add_two, eval_C]
    subst h
    ring

/-- If A² + B² = l², l ≠ 0 (real numbers), every complex root u of
Y^(2k) - 2 A l^(k-1) Y^k + l^(2k), k = j + 1, has |u| = |l|: u^k = l^(k-1) (A ± B i). -/
theorem LFIELD_conj_aux (A B l : ℝ) (hAB : A ^ 2 + B ^ 2 = l ^ 2) (hl : l ≠ 0) (j : ℕ) (u : ℂ)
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

/-- Every complex root u of Y^(2k) - V Q^(k-1) Y^k + Q^(2k), k ≠ 0, has |u| = Q:
its complex conjugate is Q²/u.  (u^k = Q^(k-1) (V ± P √D)/2, and V² - P² D = 4 Q², D < 0.) -/
theorem LFIELD_root_conj (P Q : ℤ) (h : NonDeg P Q) (k : ℕ) (hk : k ≠ 0) (u : ℂ)
    (hu : u ^ (2 * k) - ((vv P Q : ℤ) : ℂ) * ((Q : ℤ) : ℂ) ^ (k - 1) * u ^ k +
      (((Q : ℤ) : ℂ) ^ 2) ^ k = 0) :
    u ≠ 0 ∧ star u = ((Q : ℤ) : ℂ) ^ 2 / u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.add_sub_cancel] at hu
  have hD : (0 : ℝ) ≤ -((disc P Q : ℤ) : ℝ) := by
    have : ((disc P Q : ℤ) : ℝ) < 0 := by exact_mod_cast h.disc_neg
    linarith
  have hs := Real.sq_sqrt hD
  have hV : ((vv P Q : ℤ) : ℝ) ^ 2 - ((P : ℤ) : ℝ) ^ 2 * ((disc P Q : ℤ) : ℝ) =
      4 * ((Q : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast vv_sq_sub P Q
  have hAB : (((vv P Q : ℤ) : ℝ) / 2) ^ 2 +
      (((P : ℤ) : ℝ) * Real.sqrt (-((disc P Q : ℤ) : ℝ)) / 2) ^ 2 = ((Q : ℤ) : ℝ) ^ 2 := by
    linear_combination (1 / 4 : ℝ) * hV + ((P : ℤ) : ℝ) ^ 2 / 4 * hs
  have hl : ((Q : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h.Q_ne_zero
  have key := LFIELD_conj_aux _ _ _ hAB hl j u (by
    push_cast
    linear_combination hu)
  simpa only [Complex.ofReal_intCast] using key

/-- Every complex root of D_k(X, Q²) - V Q^(k-1), k ≠ 0, is real. -/
theorem LFIELD_root_real (P Q : ℤ) (h : NonDeg P Q) (k : ℕ) (hk : k ≠ 0) (x : ℂ)
    (hx : (dickson 1 (((Q : ℤ) : ℂ) ^ 2) k -
      C (((vv P Q : ℤ) : ℂ) * ((Q : ℤ) : ℂ) ^ (k - 1))).eval x = 0) :
    (starRingEnd ℂ) x = x := by
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v : ℂ, u * v = ((Q : ℤ) : ℂ) ^ 2 ∧ x = u + v := by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = x ^ 2 - 4 * ((Q : ℤ) : ℂ) ^ 2 :=
      IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    exact ⟨(x + s) / 2, (x - s) / 2, by linear_combination (-1 / 4 : ℂ) * hs, by ring⟩
  rw [eval_sub, eval_C, LFIELD_dickson_add _ u v huv] at hx
  have hsum : u ^ k + v ^ k = ((vv P Q : ℤ) : ℂ) * ((Q : ℤ) : ℂ) ^ (k - 1) := by
    linear_combination hx
  have hprod : u ^ k * v ^ k = (((Q : ℤ) : ℂ) ^ 2) ^ k := by rw [← mul_pow, huv]
  have hu := LFIELD_root_conj P Q h k hk u (by linear_combination u ^ k * hsum - hprod)
  have hv := LFIELD_root_conj P Q h k hk v (by linear_combination v ^ k * hsum - hprod)
  have hcu : (starRingEnd ℂ) u = v :=
    hu.2.trans (by rw [div_eq_iff hu.1]; linear_combination -huv)
  have hcv : (starRingEnd ℂ) v = u :=
    hv.2.trans (by rw [div_eq_iff hv.1]; linear_combination -huv)
  rw [map_add, hcu, hcv, add_comm]

/-- The value of divPoly P Q k at a point of a ℚ-algebra. -/
theorem LFIELD_divPoly_aeval {L : Type*} [Field L] [Algebra ℚ L] (P Q : ℤ) (k : ℕ) (y : L) :
    aeval y (divPoly P Q k) = (dickson 1 (((Q : ℤ) : L) ^ 2) k -
      C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))).eval y := by
  have h1 : aeval y (divPoly P Q k) = aeval y (divPolyZ P Q k) := by
    rw [divPoly, ← algebraMap_int_eq, aeval_map_algebraMap]
  rw [h1, divPolyZ, aeval_def, eval₂_eq_eval_map, Polynomial.map_sub, map_dickson, Polynomial.map_C]
  simp

theorem torusTotallyReal (P Q : ℤ) (h : NonDeg P Q) : TorusTotallyReal P Q := by
  intro k hk
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  set φ : TorusField P Q k →+* ℂ := w.embedding
  have hfg : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet (divPoly P Q k)) ?_
    intro x hx
    have hx0 : aeval x (divPoly P Q k) = 0 := by
      classical
      exact (mem_rootSet'.mp hx).2
    have hφ : aeval (φ.toRatAlgHom x) (divPoly P Q k) = 0 := by
      rw [aeval_algHom_apply, hx0, map_zero]
    rw [LFIELD_divPoly_aeval] at hφ
    exact LFIELD_root_real P Q h k hk _ hφ
  ext x
  have := congrArg (fun f : TorusField P Q k →ₐ[ℚ] ℂ => f x) hfg
  simpa using this

end LucasArtin

#print axioms LucasArtin.torusGalois
#print axioms LucasArtin.torusTotallyReal
#print axioms LucasArtin.LFIELD_root_conj
