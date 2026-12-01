/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LTRANS (NEW, 1 December 2026): `LucasArtin.torusSingleTransfer`:
`TIndexLemmas P Q → TIndexLemmas (sqP P Q) (sqQ P Q) → TorusSingleTransfer P Q`.

`(P₂, Q₂) = (sqP P Q, sqQ P Q)`, `g = gcd(P², Q)`: `g P₂ = V`, `g² Q₂ = Q²`, `D₂ g² = P² D`.
For a prime `p ∤ bad P Q` (then `g, P ≠ 0` in characteristic `p`):
* `IsSquare D₂ ↔ IsSquare D` in `ZMod p`, so `tcard P₂ Q₂ p = tcard P Q p`;
* in an algebraic closure with `s² = D`: `s₂ = P s / g` has `s₂² = D₂` and
  `a₂ = (V₂ + P₂ s₂)/(2 Q₂) = ((V + P s)/(2Q))² = a²`; so `rot P Q p ^ m = 1` (`↔ a^m = 1`) implies
  `rot P₂ Q₂ p ^ m = 1` (`↔ a₂^m = 1`) if also `p ∤ bad P₂ Q₂`.
Hence `q ∣ tindex P Q p → q ∣ tindex P₂ Q₂ p` for all primes `p > B = bad P Q · bad P₂ Q₂`, the two
counting functions differ by at most `B + 1`, and `(B + 1) log N ≤ (B + 1) N^(1/2) (log N)³` for
`N ≥ 3`: `TorusSingleUpper P Q` holds with the same `A`, with `C + B + 1` and `max N₀ 3`.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import LucasArtin.W.ROOTSA
import LucasArtin.W.SQ
import RankArtin.W.GDT

open Filter Finset
open scoped Topology

namespace LucasArtin

open scoped Classical

/-- The algebra: with `g P₂ = V`, `g² Q₂ = Q²`, `s² = D`, `V² - P² D = 4Q²`: `s₂ = P s/g` is a
square root of `P₂² - 4Q₂` and `(P₂² - 2Q₂ + P₂ s₂)/(2Q₂) = ((V + P s)/(2Q))²`. -/
theorem LTRANS_a_sq {L : Type*} [Field L] (V Pc Qc D s g P2 Q2 : L)
    (hVD : V ^ 2 - Pc ^ 2 * D = 4 * Qc ^ 2) (hs : s ^ 2 = D) (h2 : (2 : L) ≠ 0)
    (hQ : Qc ≠ 0) (hg : g ≠ 0) (hP2 : g * P2 = V) (hQ2 : g ^ 2 * Q2 = Qc ^ 2) :
    (Pc * s * g⁻¹) ^ 2 = P2 ^ 2 - 4 * Q2 ∧
    ((P2 ^ 2 - 2 * Q2) + P2 * (Pc * s * g⁻¹)) * (2 * Q2)⁻¹ =
      ((V + Pc * s) * (2 * Qc)⁻¹) ^ 2 := by
  have e1 : P2 = V / g := by
    rw [eq_div_iff hg]
    linear_combination hP2
  have e2 : Q2 = Qc ^ 2 / g ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hg)]
    linear_combination hQ2
  have hkey : Pc ^ 2 * s ^ 2 = V ^ 2 - 4 * Qc ^ 2 := by
    rw [hs]
    linear_combination -hVD
  have key : (V ^ 2 - 2 * Qc ^ 2 + V * Pc * s) * 2 = (V + Pc * s) ^ 2 := by
    linear_combination -hkey
  have h4 : (4 : L) ≠ 0 := by
    rw [show (4 : L) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  constructor
  · have h1 : (Pc * s * g⁻¹) ^ 2 = (Pc ^ 2 * s ^ 2) / g ^ 2 := by ring
    have h2 : P2 ^ 2 - 4 * Q2 = (V ^ 2 - 4 * Qc ^ 2) / g ^ 2 := by
      rw [e1, e2]
      ring
    rw [h1, h2, hkey]
  · have hx : ((P2 ^ 2 - 2 * Q2) + P2 * (Pc * s * g⁻¹)) * (2 * Q2)⁻¹ =
        (V ^ 2 - 2 * Qc ^ 2 + V * Pc * s) * 2 / (4 * Qc ^ 2) := by
      rw [e1, e2]
      field_simp
      ring
    have ha : ((V + Pc * s) * (2 * Qc)⁻¹) ^ 2 = (V + Pc * s) ^ 2 / (4 * Qc ^ 2) := by
      field_simp
      ring
    rw [hx, ha, key]

/-- `⟨a²⟩ ⊆ ⟨a⟩`: `rot P Q p ^ m = 1` implies `rot P₂ Q₂ p ^ m = 1`. -/
theorem LTRANS_rot_sq_pow (P Q : ℤ) (h : NonDeg P Q) (h' : NonDeg (sqP P Q) (sqQ P Q)) {p : ℕ}
    (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) (hpb' : ¬ p ∣ bad (sqP P Q) (sqQ P Q)) (m : ℕ)
    (hm : rot P Q p ^ m = 1) : rot (sqP P Q) (sqQ P Q) p ^ m = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨g, hgQ, hgP, hgQ2⟩ := LTRANS_sq_ids P Q h
  obtain ⟨h2, -, hQ, -⟩ :=
    cast_ne_zero_of_not_dvd_bad (L := AlgebraicClosure (ZMod p)) P Q hpb
  have hg : ((g : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := hgQ
    apply hQ
    rw [hw, Int.cast_mul, h0, zero_mul]
  have hP2 : ((g : ℤ) : AlgebraicClosure (ZMod p)) * ((sqP P Q : ℤ) : AlgebraicClosure (ZMod p)) =
      ((vv P Q : ℤ) : AlgebraicClosure (ZMod p)) := by
    rw [← Int.cast_mul, hgP]
  have hQ2 : ((g : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 *
      ((sqQ P Q : ℤ) : AlgebraicClosure (ZMod p)) = ((Q : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_mul, hgQ2, Int.cast_pow]
  have hVD : ((vv P Q : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 -
      ((P : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 * ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) =
      4 * ((Q : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sub, vv_sq_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
  obtain ⟨k1, k2⟩ := LTRANS_a_sq _ _ _ _ s _ _ _ hVD hs h2 hQ hg hP2 hQ2
  have hd2 : ((disc (sqP P Q) (sqQ P Q) : ℤ) : AlgebraicClosure (ZMod p)) =
      ((sqP P Q : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 -
        4 * ((sqQ P Q : ℤ) : AlgebraicClosure (ZMod p)) := by
    rw [disc_def, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  have hv2 : ((vv (sqP P Q) (sqQ P Q) : ℤ) : AlgebraicClosure (ZMod p)) =
      ((sqP P Q : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 -
        2 * ((sqQ P Q : ℤ) : AlgebraicClosure (ZMod p)) := by
    rw [vv_def, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  rw [ROOTS_rot_pow_eq_one_iff P Q h hpb s hs m] at hm
  rw [ROOTS_rot_pow_eq_one_iff (sqP P Q) (sqQ P Q) h' hpb' _ (k1.trans hd2.symm) m, hv2, k2,
    pow_right_comm, hm, one_pow]

/-- The torus of `(P₂, Q₂)` is the torus of `(P, Q)`: `D₂ = D (P/g)²`. -/
theorem LTRANS_tcard_sq (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} (hp : p.Prime)
    (hpb : ¬ p ∣ bad P Q) : tcard (sqP P Q) (sqQ P Q) p = tcard P Q p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hgQ, hgP, hgQ2⟩ := LTRANS_sq_ids P Q h
  obtain ⟨-, hP, hQ, -⟩ := cast_ne_zero_of_not_dvd_bad (L := ZMod p) P Q hpb
  have hg : ((g : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := hgQ
    apply hQ
    rw [hw, Int.cast_mul, h0, zero_mul]
  have hint : disc (sqP P Q) (sqQ P Q) * g ^ 2 = P ^ 2 * disc P Q := by
    rw [disc_def (sqP P Q) (sqQ P Q)]
    linear_combination (g * sqP P Q + vv P Q) * hgP - 4 * hgQ2 + vv_sq_sub P Q
  have hc : ((disc (sqP P Q) (sqQ P Q) : ℤ) : ZMod p) * ((g : ℤ) : ZMod p) ^ 2 =
      ((P : ℤ) : ZMod p) ^ 2 * ((disc P Q : ℤ) : ZMod p) := by
    rw [← Int.cast_pow, ← Int.cast_mul, hint, Int.cast_mul, Int.cast_pow]
  have eP : ((P : ℤ) : ZMod p) * ((P : ℤ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hP
  have eg : ((g : ℤ) : ZMod p) * ((g : ℤ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hg
  have hiff : IsSquare ((disc (sqP P Q) (sqQ P Q) : ℤ) : ZMod p) ↔
      IsSquare ((disc P Q : ℤ) : ZMod p) := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r * ((g : ℤ) : ZMod p) * ((P : ℤ) : ZMod p)⁻¹, ?_⟩
      linear_combination (-(((P : ℤ) : ZMod p)⁻¹) ^ 2) * hc +
        (((g : ℤ) : ZMod p) ^ 2 * (((P : ℤ) : ZMod p)⁻¹) ^ 2) * hr -
        ((disc P Q : ℤ) : ZMod p) * (((P : ℤ) : ZMod p) * ((P : ℤ) : ZMod p)⁻¹ + 1) * eP
    · rintro ⟨r, hr⟩
      refine ⟨r * ((P : ℤ) : ZMod p) * ((g : ℤ) : ZMod p)⁻¹, ?_⟩
      linear_combination ((((g : ℤ) : ZMod p)⁻¹) ^ 2) * hc +
        (((P : ℤ) : ZMod p) ^ 2 * (((g : ℤ) : ZMod p)⁻¹) ^ 2) * hr -
        ((disc (sqP P Q) (sqQ P Q) : ℤ) : ZMod p) *
          (((g : ℤ) : ZMod p) * ((g : ℤ) : ZMod p)⁻¹ + 1) * eg
  rcases LTRANS_tcard_cases P Q p with ⟨hsq, hcc⟩ | ⟨hsq, hcc⟩ <;>
    rcases LTRANS_tcard_cases (sqP P Q) (sqQ P Q) p with ⟨hsq', hcc'⟩ | ⟨hsq', hcc'⟩
  · rw [hcc, hcc']
  · exact absurd (hiff.mpr hsq) hsq'
  · exact absurd (hiff.mp hsq') hsq
  · rw [hcc, hcc']

theorem torusSingleTransfer (P Q : ℤ) (h : NonDeg P Q) :
    TIndexLemmas P Q → TIndexLemmas (sqP P Q) (sqQ P Q) → TorusSingleTransfer P Q := by
  intro hT hT' hS
  obtain ⟨A, C, N₀, hN⟩ := hS
  have h' : NonDeg (sqP P Q) (sqQ P Q) := (sqPairGood P Q h).1
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = bad P Q * bad (sqP P Q) (sqQ P Q) := ⟨_, rfl⟩
  have b1 := h.bad_pos
  have b2 := h'.bad_pos
  have hB1 : bad P Q ≤ B := by
    rw [hB]
    exact Nat.le_mul_of_pos_right _ b2
  have hB2 : bad (sqP P Q) (sqQ P Q) ≤ B := by
    rw [hB]
    exact Nat.le_mul_of_pos_left _ b1
  have himp : ∀ q p : ℕ, p.Prime → B < p → q ∣ tindex P Q p →
      q ∣ tindex (sqP P Q) (sqQ P Q) p := by
    intro q p hp hlt hq
    have hb1 : ¬ p ∣ bad P Q := h.not_dvd_bad_of_lt (lt_of_le_of_lt hB1 hlt)
    have hb2 : ¬ p ∣ bad (sqP P Q) (sqQ P Q) := h'.not_dvd_bad_of_lt (lt_of_le_of_lt hB2 hlt)
    have e := LTRANS_tcard_sq P Q h hp hb1
    rw [(hT p hp hb1).2.2 q] at hq
    rw [(hT' p hp hb2).2.2 q, e]
    exact ⟨hq.1, LTRANS_rot_sq_pow P Q h h' hp hb1 hb2 _ hq.2⟩
  refine ⟨A, C + ((B + 1 : ℕ) : ℝ), max N₀ 3, fun N hNle q hq => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hNle
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hNle
  have hmain := hN N hN0 q hq
  have hcard := RankArtin.GDT_card_le (fun p => q ∣ tindex P Q p)
    (fun p => q ∣ tindex (sqP P Q) (sqQ P Q) p) B N (fun p hp hlt => himp q p hp hlt)
  have hcard' : (#{p ∈ N.primesBelow | q ∣ tindex P Q p} : ℝ) ≤
      (#{p ∈ N.primesBelow | q ∣ tindex (sqP P Q) (sqQ P Q) p} : ℝ) + ((B + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans Real.exp_one_lt_three.le hN3'
  have hsqrt1 : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog3 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlog1 (by norm_num)
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hE : Real.log N ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by
    calc Real.log N ≤ Real.log N ^ 3 := hlog3
      _ = 1 * Real.log N ^ 3 := (one_mul _).symm
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 :=
          mul_le_mul_of_nonneg_right hsqrt1 (by positivity)
  have hBnn : (0 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (#{p ∈ N.primesBelow | q ∣ tindex P Q p} : ℝ) * Real.log N
      ≤ ((#{p ∈ N.primesBelow | q ∣ tindex (sqP P Q) (sqQ P Q) p} : ℝ) + ((B + 1 : ℕ) : ℝ)) *
          Real.log N := mul_le_mul_of_nonneg_right hcard' hlog0
    _ = (#{p ∈ N.primesBelow | q ∣ tindex (sqP P Q) (sqQ P Q) p} : ℝ) * Real.log N +
          ((B + 1 : ℕ) : ℝ) * Real.log N := by ring
    _ ≤ (A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) +
          ((B + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) :=
        add_le_add hmain (mul_le_mul_of_nonneg_left hE hBnn)
    _ = A * N / ((q : ℝ) * ((q : ℝ) - 1)) +
          (C + ((B + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by ring

end LucasArtin

#print axioms LucasArtin.torusSingleTransfer
