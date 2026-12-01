/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 30 November 2026 (part CORD): the proof of `RankArtin.genDensityTranslation`
(RankArtin/W/GDT.lean) was adapted from `(ZMod p)ˣ` to the rotation `rot p` of the circle
(`CircleArtin/W/CORD.lean`).
Changed 30 November 2026 (part GBRIDGE): `circleDensityTranslation` adapted from `CircleSet` to
`GaussSet`; new: the comparison of `orderOf (rot p)` with the order of `(3 + 4ι)/5` in `ZMod p`.
Changed 30 November 2026 (part PSPLIT): port of CircleArtin/W/GDT.lean to the parameters
`(m, n)`: `(3 + 4ι)/5 ↦ (m + nι)/(m - nι) = (A + Bι)/ℓ`, `5 < p ↦ bad m n < p`.
-/
/-
GDT: `PiArtin.gaussSetTranslation : GaussSetTranslation m n`.

For a prime `p ∤ bad m n` and `ι ∈ 𝔽_p` with `ι² = -1`: `(m + nι)(m - nι)⁻¹ = (A + Bι)/ℓ` and
`rot m n p ^ j = 1 ↔ ((A + Bι)/ℓ)^j = 1` for all `j`, so the two orders agree.  Hence
`p ∈ GaussSet m n ↔ p % 4 = 1 ∧ cindex m n p = 1` for `p > bad m n`, and the two counting
functions differ by at most `bad m n + 1`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.ORDA
import PiArtin.W.ORD
import CircleArtin.W.CROOTSA

open Filter Finset
open scoped Topology

namespace PiArtin

open scoped Classical

/-- `rot m n p ^ j = 1` iff `((A + Bι)/ℓ)^j = 1`, for `ι² = -1` in `ZMod p`. -/
theorem PSPLIT_rot_pow_eq_one_iff {m n : ℤ} {p : ℕ} [Fact p.Prime]
    (hl : (ell m n : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (ι : ZMod p) (hι : ι ^ 2 = -1) (j : ℕ) :
    rot m n p ^ j = 1 ↔
      ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹ +
        ι * ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) ^ j = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, y, h1, h3, h4⟩ :=
    CircleArtin.CROOTS_mat_pow (RingHom.id (ZMod p)) ι hι
      ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) j
  simp only [RingHom.id_apply] at h3 h4
  have hmul : ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹ +
        ι * ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) *
      ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹ -
        ι * ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹)) = 1 := by
    linear_combination PSPLIT_cs hp hl -
      ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) ^ 2 * hι
  have hrot : rot m n p = !![(reA m n : ZMod p) * (ell m n : ZMod p)⁻¹,
      -((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹);
      (imB m n : ZMod p) * (ell m n : ZMod p)⁻¹, (reA m n : ZMod p) * (ell m n : ZMod p)⁻¹] := rfl
  rw [hrot, h1, ← h3]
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
    have h' : x - ι * y = 1 := by
      have := congrArg (fun t => t ^ j) hmul
      simp only [mul_pow, one_pow] at this
      rw [← h3, h, one_mul, ← h4] at this
      exact this
    have hx : x = 1 := by
      have : (2 : ZMod p) * (x - 1) = 0 := by linear_combination h + h'
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 h2
      · exact sub_eq_zero.mp h0
    have hy : y = 0 := by
      have : ι * y = 0 := by linear_combination h - hx
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hι0
      · exact h0
    rw [hx, hy, neg_zero, Matrix.one_fin_two]

/-- `(m + nι)/(m - nι) = (A + Bι)/ℓ`. -/
theorem PSPLIT_quot_eq {m n : ℤ} {p : ℕ} [Fact p.Prime] (hl : (ell m n : ZMod p) ≠ 0)
    (ι : ZMod p) (hι : ι ^ 2 = -1) :
    ((m : ZMod p) + (n : ZMod p) * ι) * ((m : ZMod p) - (n : ZMod p) * ι)⁻¹ =
      (reA m n : ZMod p) * (ell m n : ZMod p)⁻¹ +
        ι * ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) := by
  have hA : (reA m n : ZMod p) = (m : ZMod p) ^ 2 - (n : ZMod p) ^ 2 := by
    unfold reA; push_cast; ring
  have hB : (imB m n : ZMod p) = 2 * (m : ZMod p) * (n : ZMod p) := by
    unfold imB; push_cast; ring
  have hL : (ell m n : ZMod p) = (m : ZMod p) ^ 2 + (n : ZMod p) ^ 2 := by
    unfold ell; push_cast; ring
  have e : (ell m n : ZMod p) * (ell m n : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hl
  have huv : ((m : ZMod p) + (n : ZMod p) * ι) * ((m : ZMod p) - (n : ZMod p) * ι) =
      (ell m n : ZMod p) := by
    rw [hL]
    linear_combination (-(n : ZMod p) ^ 2) * hι
  have hinv : ((m : ZMod p) - (n : ZMod p) * ι)⁻¹ =
      ((m : ZMod p) + (n : ZMod p) * ι) * (ell m n : ZMod p)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (ell m n : ZMod p)⁻¹ * huv + e
  rw [hinv, hA, hB]
  linear_combination ((n : ZMod p) ^ 2 * (ell m n : ZMod p)⁻¹) * hι

/-- `rot m n p` and `(m + nι)/(m - nι)` have the same order. -/
theorem PSPLIT_orderOf_eq {m n : ℤ} {p : ℕ} [Fact p.Prime] (hpb : ¬ p ∣ bad m n) (ι : ZMod p)
    (hι : ι ^ 2 = -1) :
    orderOf (rot m n p) =
      orderOf (((m : ZMod p) + (n : ZMod p) * ι) * ((m : ZMod p) - (n : ZMod p) * ι)⁻¹) := by
  have hl : (ell m n : ZMod p) ≠ 0 := PSPLIT_ell_ne_zero hpb
  have h2 : (2 : ZMod p) ≠ 0 := PSPLIT_two_ne_zero hpb
  rw [orderOf_eq_orderOf_iff]
  intro j
  rw [PSPLIT_rot_pow_eq_one_iff hl h2 ι hι j, PSPLIT_quot_eq hl ι hι]

/-- For primes `p ∤ bad m n`: `(m + nι)/(m - nι)` is a primitive root modulo `p` iff
`p ≡ 1 mod 4` and `P` generates the circle group. -/
theorem PSPLIT_mem_gaussSet_iff {m n : ℤ} (hC : CIndexLemmas m n) {p : ℕ} (hp : p.Prime)
    (hpb : ¬ p ∣ bad m n) : p ∈ GaussSet m n ↔ p % 4 = 1 ∧ cindex m n p = 1 := by
  have := Fact.mk hp
  have h2 : p ≠ 2 := PSPLIT_ne_two hpb
  have hC2 := (hC p hp hpb).2.1
  constructor
  · rintro ⟨-, ι, hι, hord⟩
    have h4 : p % 4 = 1 := by
      have h3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 ⟨ι, by rw [← hι, pow_two]⟩
      rcases hp.eq_two_or_odd with h | h <;> omega
    refine ⟨h4, hC2.2 ?_⟩
    rw [PSPLIT_orderOf_eq hpb ι hι, hord]
    simp [CircleArtin.circleCard, h4]
  · rintro ⟨h4, h1⟩
    obtain ⟨ι, hι⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
    have hι' : ι ^ 2 = -1 := by rw [pow_two, ← hι]
    refine ⟨hp, ι, hι', ?_⟩
    rw [← PSPLIT_orderOf_eq hpb ι hι', hC2.1 h1]
    simp [CircleArtin.circleCard, h4]

theorem gaussSetTranslation (m n : ℤ) (h : Good m n) : GaussSetTranslation m n := by
  intro hC D
  refine PSPLIT_density_iff (GaussSet m n) (fun p => p % 4 = 1 ∧ cindex m n p = 1) (bad m n) ?_ D
  intro p hp hB
  exact PSPLIT_mem_gaussSet_iff hC hp (PSPLIT_not_dvd_bad_of_lt h hB)

end PiArtin

#print axioms PiArtin.gaussSetTranslation
