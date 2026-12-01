/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CCALC, part C: all roots of `D_q(X, 25) - 6·5^(q-1)` (`q = m + 2` prime) lie in the field generated
by two distinct roots `x ≠ x'`.

With `x = 5 (w + w⁻¹)`, `x' = 5 (w' + w'⁻¹)`, `d = 5ι (w - w⁻¹)`, `d' = 5ι (w' - w'⁻¹)`:
`ζ = w' w⁻¹ = c + ι s`, `ζ⁻¹ = c - ι s` for `c = (x' x + d' d)/100`, `s = (x' d - d' x)/100`; `ζ` is a
primitive `q`-th root of unity and every root is `5 (w ζ^j + w⁻¹ ζ^(-j)) = x c_j + d s_j`,
`ζ^j = c_j + ι s_j`.
-/
import CircleArtin.W.CCALCB

open Polynomial

namespace CircleArtin

section field

variable {K : Type*} [Field K]

/-- `c = (x' x + d' d)/100`, the "real part" of `ζ = w' w⁻¹`. -/
noncomputable def CCALC_c (m : ℕ) (x x' : K) : K :=
  (x' * x + CCALC_d m x' * CCALC_d m x) / 100

/-- `s = (x' d - d' x)/100`, the "imaginary part" of `ζ = w' w⁻¹`. -/
noncomputable def CCALC_s (m : ℕ) (x x' : K) : K :=
  (x' * CCALC_d m x - CCALC_d m x' * x) / 100

/-- `(c_j, s_j)` with `(c + ι s)^j = c_j + ι s_j`. -/
def CCALC_cs (c s : K) : ℕ → K × K
  | 0 => (1, 0)
  | j + 1 => ((CCALC_cs c s j).1 * c - (CCALC_cs c s j).2 * s,
      (CCALC_cs c s j).1 * s + (CCALC_cs c s j).2 * c)

theorem CCALC_cs_succ (c s : K) (j : ℕ) :
    CCALC_cs c s (j + 1) = ((CCALC_cs c s j).1 * c - (CCALC_cs c s j).2 * s,
      (CCALC_cs c s j).1 * s + (CCALC_cs c s j).2 * c) := by
  rw [CCALC_cs]

theorem CCALC_cs_add (ι c s : K) (hι : ι ^ 2 = -1) :
    ∀ j, (c + ι * s) ^ j = (CCALC_cs c s j).1 + ι * (CCALC_cs c s j).2
  | 0 => by simp [CCALC_cs]
  | j + 1 => by
    rw [pow_succ, CCALC_cs_add ι c s hι j, CCALC_cs_succ]
    dsimp only
    linear_combination ((CCALC_cs c s j).2 * s) * hι

theorem CCALC_cs_sub (ι c s : K) (hι : ι ^ 2 = -1) :
    ∀ j, (c - ι * s) ^ j = (CCALC_cs c s j).1 - ι * (CCALC_cs c s j).2
  | 0 => by simp [CCALC_cs]
  | j + 1 => by
    rw [pow_succ, CCALC_cs_sub ι c s hι j, CCALC_cs_succ]
    dsimp only
    linear_combination ((CCALC_cs c s j).2 * s) * hι

theorem CCALC_cs_map {K' : Type*} [Field K'] (φ : K →+* K') (c s : K) :
    ∀ j, (CCALC_cs (φ c) (φ s) j).1 = φ (CCALC_cs c s j).1 ∧
      (CCALC_cs (φ c) (φ s) j).2 = φ (CCALC_cs c s j).2
  | 0 => by simp [CCALC_cs]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := CCALC_cs_map φ c s j
    rw [CCALC_cs_succ, CCALC_cs_succ]
    dsimp only
    rw [h1, h2]
    simp only [map_sub, map_add, map_mul, and_self]

theorem CCALC_cs_mem (S : Subfield K) (c s : K) (hc : c ∈ S) (hs : s ∈ S) :
    ∀ j, (CCALC_cs c s j).1 ∈ S ∧ (CCALC_cs c s j).2 ∈ S
  | 0 => by
    simp only [CCALC_cs]
    exact ⟨S.one_mem, S.zero_mem⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := CCALC_cs_mem S c s hc hs j
    rw [CCALC_cs_succ]
    exact ⟨S.sub_mem (S.mul_mem h1 hc) (S.mul_mem h2 hs),
      S.add_mem (S.mul_mem h1 hs) (S.mul_mem h2 hc)⟩

theorem CCALC_eval_dickson_mem (S : Subfield K) (k : ℕ) (c x : K) (hc : c ∈ S) (hx : x ∈ S) :
    ∀ n, eval x (dickson k c n) ∈ S
  | 0 => by
    simp only [dickson_zero, eval_sub, eval_ofNat, eval_natCast]
    exact S.sub_mem (ofNat_mem S 3) (natCast_mem S k)
  | 1 => by
    simp only [dickson_one, eval_X]
    exact hx
  | n + 2 => by
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C]
    exact S.sub_mem (S.mul_mem hx (CCALC_eval_dickson_mem S k c x hc hx (n + 1)))
      (S.mul_mem hc (CCALC_eval_dickson_mem S k c x hc hx n))

theorem CCALC_d_mem (S : Subfield K) (m : ℕ) (x : K) (hx : x ∈ S) : CCALC_d m x ∈ S := by
  rw [CCALC_d]
  exact S.div_mem (S.neg_mem (S.mul_mem (ofNat_mem S 8) (S.pow_mem (ofNat_mem S 5) _)))
    (CCALC_eval_dickson_mem S 2 25 x (ofNat_mem S 25) hx _)

theorem CCALC_c_mem (S : Subfield K) (m : ℕ) (x x' : K) (hx : x ∈ S) (hx' : x' ∈ S) :
    CCALC_c m x x' ∈ S := by
  rw [CCALC_c]
  exact S.div_mem (S.add_mem (S.mul_mem hx' hx)
    (S.mul_mem (CCALC_d_mem S m x' hx') (CCALC_d_mem S m x hx))) (ofNat_mem S 100)

theorem CCALC_s_mem (S : Subfield K) (m : ℕ) (x x' : K) (hx : x ∈ S) (hx' : x' ∈ S) :
    CCALC_s m x x' ∈ S := by
  rw [CCALC_s]
  exact S.div_mem (S.sub_mem (S.mul_mem hx' (CCALC_d_mem S m x hx))
    (S.mul_mem (CCALC_d_mem S m x' hx') hx)) (ofNat_mem S 100)

theorem CCALC_c_map {K' : Type*} [Field K'] (φ : K →+* K') (m : ℕ) (x x' : K) :
    φ (CCALC_c m x x') = CCALC_c m (φ x) (φ x') := by
  simp only [CCALC_c, map_div₀, map_add, map_mul, map_ofNat, CCALC_d_map]

theorem CCALC_s_map {K' : Type*} [Field K'] (φ : K →+* K') (m : ℕ) (x x' : K) :
    φ (CCALC_s m x x') = CCALC_s m (φ x) (φ x') := by
  simp only [CCALC_s, map_div₀, map_sub, map_mul, map_ofNat, CCALC_d_map]

variable [CharZero K] {m : ℕ} {ι x x' r w w' u : K}

/-- `w' w⁻¹ = c + ι s`. -/
theorem CCALC_Pt.zeta_eq (h : CCALC_Pt m ι x w) (h' : CCALC_Pt m ι x' w') :
    CCALC_c m x x' + ι * CCALC_s m x x' = w' * w⁻¹ := by
  rw [CCALC_c, CCALC_s, h.d_eq, h'.d_eq, h.hx, h'.hx]
  linear_combination
    ((w' - w'⁻¹) * (w - w⁻¹) / 4 + (w'⁻¹ * w - w' * w⁻¹) / 2) * h.hι

/-- `w'⁻¹ w = c - ι s`. -/
theorem CCALC_Pt.zeta_inv_eq (h : CCALC_Pt m ι x w) (h' : CCALC_Pt m ι x' w') :
    CCALC_c m x x' - ι * CCALC_s m x x' = w'⁻¹ * w := by
  rw [CCALC_c, CCALC_s, h.d_eq, h'.d_eq, h.hx, h'.hx]
  linear_combination
    ((w' - w'⁻¹) * (w - w⁻¹) / 4 - (w'⁻¹ * w - w' * w⁻¹) / 2) * h.hι

theorem CCALC_Pt.ratio_pow (h : CCALC_Pt m ι x w) (h' : CCALC_Pt m ι x' w') :
    (w' * w⁻¹) ^ (m + 2) = 1 := by
  rw [mul_pow, h'.hwq, h.inv_pow]
  linear_combination (-16 / 25 : K) * h.hι

/-- Every root is `x c_j + d s_j`. -/
theorem CCALC_Pt.root_eq (hq : (m + 2).Prime) (h : CCALC_Pt m ι x w) (h' : CCALC_Pt m ι x' w')
    (hr : CCALC_Pt m ι r u) (hne : x' ≠ x) :
    ∃ j, r = x * (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).1 +
      CCALC_d m x * (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).2 := by
  have : Fact (m + 2).Prime := ⟨hq⟩
  have hww := h.mul_inv
  have hζ1 : w' * w⁻¹ ≠ 1 := by
    intro h1
    have h2 : w' = w' * w⁻¹ * w := by rw [mul_assoc, inv_mul_cancel₀ h.hw, mul_one]
    rw [h1, one_mul] at h2
    apply hne
    rw [h.hx, h'.hx, h2]
  have hprim : IsPrimitiveRoot (w' * w⁻¹) (m + 2) :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (h.ratio_pow h') hζ1)
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one (h.ratio_pow hr)
  refine ⟨j, ?_⟩
  have hadd := CCALC_cs_add ι (CCALC_c m x x') (CCALC_s m x x') h.hι j
  have hsub := CCALC_cs_sub ι (CCALC_c m x x') (CCALC_s m x x') h.hι j
  have hinv : w'⁻¹ * w = (w' * w⁻¹)⁻¹ := by rw [_root_.mul_inv, inv_inv]
  rw [h.zeta_eq h', hj] at hadd
  rw [h.zeta_inv_eq h', hinv, _root_.inv_pow, hj, _root_.mul_inv, inv_inv] at hsub
  rw [h.d_eq]
  generalize (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).1 = cj at hadd hsub ⊢
  generalize (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).2 = sj at hadd hsub ⊢
  rw [hr.hx, h.hx]
  linear_combination (5 * w) * hadd + (5 * w⁻¹) * hsub - 5 * (u + u⁻¹) * hww

theorem CCALC_root_eq_of_isAlgClosed [IsAlgClosed K] (hq : (m + 2).Prime)
    (hx : eval x (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1))
    (hx' : eval x' (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1))
    (hr : eval r (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1)) (hne : x' ≠ x) :
    ∃ j, r = x * (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).1 +
      CCALC_d m x * (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).2 := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) two_pos
  obtain ⟨w, hw⟩ := CCALC_exists_pt ι hι m x hx
  obtain ⟨w', hw'⟩ := CCALC_exists_pt ι hι m x' hx'
  obtain ⟨u, hu⟩ := CCALC_exists_pt ι hι m r hr
  exact hw.root_eq hq hw' hu hne

/-- In any field of characteristic zero: every root of `D_q(X, 25) - 6·5^(q-1)` is
`x c_j + d s_j` for two given distinct roots `x ≠ x'`. -/
theorem CCALC_root_eq (hq : (m + 2).Prime)
    (hx : eval x (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1))
    (hx' : eval x' (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1))
    (hr : eval r (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1)) (hne : x' ≠ x) :
    ∃ j, r = x * (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).1 +
      CCALC_d m x * (CCALC_cs (CCALC_c m x x') (CCALC_s m x x') j).2 := by
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have tr : ∀ y : K, eval y (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1) →
      eval (φ y) (dickson 1 (25 : AlgebraicClosure K) (m + 2)) = 6 * 5 ^ (m + 1) := by
    intro y hy
    have := congrArg φ hy
    simpa only [CCALC_eval_dickson_map, map_ofNat, map_mul, map_pow] using this
  obtain ⟨j, hj⟩ := CCALC_root_eq_of_isAlgClosed hq (tr x hx) (tr x' hx') (tr r hr)
    (fun h => hne (φ.injective h))
  refine ⟨j, φ.injective ?_⟩
  rw [hj, map_add, map_mul, map_mul, CCALC_d_map, ← CCALC_c_map, ← CCALC_s_map,
    (CCALC_cs_map φ _ _ j).1, (CCALC_cs_map φ _ _ j).2]

/-- Every root lies in any subfield containing two distinct roots. -/
theorem CCALC_root_mem (S : Subfield K) (hq : (m + 2).Prime)
    (hx : eval x (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1))
    (hx' : eval x' (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1))
    (hr : eval r (dickson 1 (25 : K) (m + 2)) = 6 * 5 ^ (m + 1)) (hne : x' ≠ x)
    (hxS : x ∈ S) (hx'S : x' ∈ S) : r ∈ S := by
  obtain ⟨j, hj⟩ := CCALC_root_eq hq hx hx' hr hne
  have hcs := CCALC_cs_mem S _ _ (CCALC_c_mem S m x x' hxS hx'S) (CCALC_s_mem S m x x' hxS hx'S) j
  rw [hj]
  exact S.add_mem (S.mul_mem hxS hcs.1) (S.mul_mem (CCALC_d_mem S m x hxS) hcs.2)

end field

end CircleArtin
