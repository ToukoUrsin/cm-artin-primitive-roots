/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LDEG, part B (1 December 2026).  Port of PiArtin/W/DEGB.lean (PDEG part B, 30 November 2026, itself a
port of CircleArtin/W/CDEGB.lean) to the parameters (P, Q): the root calculus in an algebraically
closed field Ω of characteristic zero, for elements L, V, p, D, s of Ω with s² = D and
V² - p² D = 4 L² (in the application L = Q, V = vv P Q, p = P, D = disc P Q).
Changed on 1 December 2026: ι (ι² = -1) ↦ s (s² = D), 2A ↦ V, 2Bι ↦ p s; the cyclotomic element is
ζ + ζ⁻¹ (degree (q - 1)/2) instead of ι ζ; NEW: LDEG_mem_quadratic and LDEG_q_dvd_omega (the Kummer
argument that replaces the Eisenstein polynomial of the special case).
The lemma CDEG_tower is imported from CircleArtin/W/CDEGB.lean.
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CDEGB
import LucasArtin.W.DEGA

open Polynomial IntermediateField

namespace LucasArtin

section omega

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- (3a) A root x of D_q(X, L²) - V L^(q-1) is L (w + w⁻¹) with 2 L w^q = V + p s. -/
theorem LDEG_exists_w [IsAlgClosed Ω] {s x L V p D : Ω} (hs : s ^ 2 = D) (hL : L ≠ 0)
    (hV : V ^ 2 - p ^ 2 * D = 4 * L ^ 2) {q : ℕ} (hq : q ≠ 0)
    (hx : (dickson 1 (L ^ 2) q).eval x = V * L ^ (q - 1)) :
    ∃ w : Ω, w ≠ 0 ∧ L * (w + w⁻¹) = x ∧ 2 * L * w ^ q = V + p * s := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x / L) ^ 2 - 4) (n := 2) two_pos
  obtain ⟨w, hwdef⟩ : ∃ w : Ω, w = (x / L + r) / 2 := ⟨_, rfl⟩
  have hw : w ^ 2 - (x / L) * w + 1 = 0 := by rw [hwdef]; linear_combination (1 / 4) * hr
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hinv : w⁻¹ = x / L - w := inv_eq_of_mul_eq_one_right (by linear_combination -hw)
  have hsum : L * (w + w⁻¹) = x := by rw [hinv]; field_simp; ring
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hD := CircleArtin.CDEG_dickson_one_eval (L ^ 2) (L * w) (L * w⁻¹)
    (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0]; ring) (k + 1)
  obtain ⟨v, hv⟩ : ∃ v : Ω, v = w ^ (k + 1) := ⟨_, rfl⟩
  rw [show L * w + L * w⁻¹ = x by rw [← hsum]; ring, hx, mul_pow, mul_pow, inv_pow, ← hv,
    Nat.add_sub_cancel] at hD
  have hv0 : v ≠ 0 := by rw [hv]; exact pow_ne_zero _ hw0
  have hLk : L ^ k ≠ 0 := pow_ne_zero _ hL
  have h3 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0
  have h1 : L * (v + v⁻¹) = V := by
    apply mul_left_cancel₀ hLk
    linear_combination -hD
  have hq' : L * v ^ 2 - V * v + L = 0 := by
    linear_combination v * h1 - L * h3
  have hfac : (2 * L * v - V - p * s) * (2 * L * v - V + p * s) = 0 := by
    linear_combination 4 * L * hq' + hV - p ^ 2 * hs
  rcases mul_eq_zero.mp hfac with h | h
  · refine ⟨w, hw0, hsum, ?_⟩
    rw [← hv]
    linear_combination h
  · refine ⟨w⁻¹, inv_ne_zero hw0, by rw [inv_inv, add_comm]; exact hsum, ?_⟩
    rw [inv_pow, ← hv]
    apply mul_left_cancel₀ (mul_ne_zero hL hv0)
    linear_combination 2 * L ^ 2 * h3 - (1 / 2) * (V + p * s) * h - (1 / 2) * hV +
      (1 / 2) * p ^ 2 * hs

/-- 2 L w⁻¹^q = V - p s. -/
theorem LDEG_inv_pow {s w L V p D : Ω} (hs : s ^ 2 = D) (hL : L ≠ 0)
    (hV : V ^ 2 - p ^ 2 * D = 4 * L ^ 2) (hw0 : w ≠ 0) {q : ℕ}
    (hwq : 2 * L * w ^ q = V + p * s) : 2 * L * w⁻¹ ^ q = V - p * s := by
  have h3 : w ^ q * w⁻¹ ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  have hne : 2 * L * w ^ q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hL) (pow_ne_zero _ hw0)
  apply mul_left_cancel₀ hne
  linear_combination 4 * L ^ 2 * h3 - (V - p * s) * hwq - hV + p ^ 2 * hs

/-- (3b) d = L s (w - w⁻¹) satisfies d · E_(q-1)(x, L²) = p D L^(q-1). -/
theorem LDEG_d {s w L V p D : Ω} (hs : s ^ 2 = D) (hL : L ≠ 0)
    (hV : V ^ 2 - p ^ 2 * D = 4 * L ^ 2) (hw0 : w ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hwq : 2 * L * w ^ q = V + p * s) :
    (dickson 2 (L ^ 2) (q - 1)).eval (L * (w + w⁻¹)) * (L * s * (w - w⁻¹)) =
      p * D * L ^ (q - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := CircleArtin.CDEG_dickson_two_eval (L ^ 2) (L * w) (L * w⁻¹)
    (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0]; ring) k
  have h2 := LDEG_inv_pow hs hL hV hw0 hwq
  rw [show L * w + L * w⁻¹ = L * (w + w⁻¹) by ring, mul_pow, mul_pow] at h
  linear_combination s * h + (1 / 2) * s * L ^ k * hwq - (1 / 2) * s * L ^ k * h2 +
    p * L ^ k * hs

theorem LDEG_d_eq {s w L V p D : Ω} (hs : s ^ 2 = D) (hL : L ≠ 0) (hp : p ≠ 0) (hD : D ≠ 0)
    (hV : V ^ 2 - p ^ 2 * D = 4 * L ^ 2) (hw0 : w ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hwq : 2 * L * w ^ q = V + p * s) :
    p * D * L ^ (q - 1) / (dickson 2 (L ^ 2) (q - 1)).eval (L * (w + w⁻¹)) =
      L * s * (w - w⁻¹) := by
  have h := LDEG_d hs hL hV hw0 hq hwq
  have hE : (dickson 2 (L ^ 2) (q - 1)).eval (L * (w + w⁻¹)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact mul_ne_zero (mul_ne_zero hp hD) (pow_ne_zero _ hL) h.symm
  rw [div_eq_iff hE, ← h]; ring

/-- (4) ζ = w' w⁻¹ satisfies ζ + ζ⁻¹ = -2 S, S = (d d'/D - x x')/(4L²). -/
theorem LDEG_zeta {s w w' L D : Ω} (hs : s ^ 2 = D) (hL : L ≠ 0) (hD : D ≠ 0) (hw0 : w ≠ 0)
    (hw0' : w' ≠ 0) :
    w' * w⁻¹ + (w' * w⁻¹)⁻¹ =
      -2 * ((L * s * (w - w⁻¹) * (L * s * (w' - w'⁻¹)) / D -
        L * (w + w⁻¹) * (L * (w' + w'⁻¹))) / (4 * L ^ 2)) := by
  subst hs
  have hs0 : s ≠ 0 := fun h => hD (by rw [h]; ring)
  rw [mul_inv, inv_inv]
  field_simp
  ring

theorem LDEG_minpoly_zeta [alg : Algebra ℚ Ω] {ζ : Ω} {q : ℕ} (hq : q.Prime)
    (h : IsPrimitiveRoot ζ q) : (minpoly ℚ ζ).natDegree = q - 1 := by
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [← cyclotomic_eq_minpoly_rat h hq.pos, natDegree_cyclotomic, Nat.totient_prime hq]

/-- The degree of S = (d d'/D - x x')/(4L²) over ℚ is divisible by (q - 1)/2. -/
theorem LDEG_omega_main [IsAlgClosed Ω] [Algebra ℚ Ω] {L V p D : Ω} (hL : L ≠ 0) (hp : p ≠ 0)
    (hD : D ≠ 0) (hV : V ^ 2 - p ^ 2 * D = 4 * L ^ 2) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {x x' : Ω} (hx : (dickson 1 (L ^ 2) q).eval x = V * L ^ (q - 1))
    (hx' : (dickson 1 (L ^ 2) q).eval x' = V * L ^ (q - 1)) (hne : x' ≠ x) :
    (q - 1) / 2 ∣ (minpoly ℚ ((p * D * L ^ (q - 1) / (dickson 2 (L ^ 2) (q - 1)).eval x *
        (p * D * L ^ (q - 1) / (dickson 2 (L ^ 2) (q - 1)).eval x') / D - x * x') /
        (4 * L ^ 2))).natDegree := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq D (n := 2) two_pos
  obtain ⟨w, hw0, rfl, hwq⟩ := LDEG_exists_w hs hL hV hq.ne_zero hx
  obtain ⟨w', hw0', rfl, hwq'⟩ := LDEG_exists_w hs hL hV hq.ne_zero hx'
  rw [LDEG_d_eq hs hL hp hD hV hw0 hq.ne_zero hwq, LDEG_d_eq hs hL hp hD hV hw0' hq.ne_zero hwq']
  have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL
  have hpow : w' ^ q = w ^ q := mul_left_cancel₀ h2L (by rw [hwq, hwq'])
  have hζq : (w' * w⁻¹) ^ q = 1 := by
    rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
  have hζ1 : w' * w⁻¹ ≠ 1 := by
    intro h
    rw [mul_inv_eq_one₀ hw0] at h
    exact hne (by rw [h])
  have := Fact.mk hq
  have hprim : IsPrimitiveRoot (w' * w⁻¹) q := by
    have h := IsPrimitiveRoot.orderOf (w' * w⁻¹)
    rwa [orderOf_eq_prime hζq hζ1] at h
  have hη0 : w' * w⁻¹ ≠ 0 := mul_ne_zero hw0' (inv_ne_zero hw0)
  have hint : IsIntegral ℚ (w' * w⁻¹) := (hprim.isIntegral hq.pos).tower_top
  obtain ⟨d, hd, hmul⟩ := CircleArtin.CDEG_tower hint hη0
    (LDEG_zeta (L := L) hs hL hD hw0 hw0')
  rw [LDEG_minpoly_zeta hq hprim] at hmul
  obtain ⟨k, hk⟩ := hq.eq_two_or_odd'.resolve_left hq2
  rcases hd with rfl | rfl
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩

/-- Every element of ℚ(s), s² = D ∈ ℚ, is r + t s with r, t ∈ ℚ. -/
theorem LDEG_mem_quadratic [Algebra ℚ Ω] {s : Ω} {D : ℚ} (hs : s ^ 2 = (D : Ω)) (b : Ω)
    (hb : b ∈ ℚ⟮s⟯) : ∃ r t : ℚ, b = (r : Ω) + t * s := by
  have hint : IsIntegral ℚ s := ⟨X ^ 2 - C D, monic_X_pow_sub_C D two_ne_zero, by simp [hs]⟩
  have hb' : b ∈ Algebra.adjoin ℚ {s} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact hb
  refine Algebra.adjoin_induction (p := fun x _ => ∃ r t : ℚ, x = (r : Ω) + t * s)
    ?_ ?_ ?_ ?_ hb'
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by rw [hx]; simp⟩
  · intro r
    exact ⟨r, 0, by simp⟩
  · rintro x y _ _ ⟨r, t, rfl⟩ ⟨r', t', rfl⟩
    exact ⟨r + r', t + t', by push_cast; ring⟩
  · rintro x y _ _ ⟨r, t, rfl⟩ ⟨r', t', rfl⟩
    exact ⟨r * r' + t * t' * D, r * t' + t * r', by
      push_cast; linear_combination (t * t' : Ω) * hs⟩

omit [CharZero Ω] in
/-- The tower law ℚ ⊆ ℚ(u) ⊆ ℚ(u)(v) = ℚ(u, v), with all three fields inside Ω. -/
theorem LDEG_tower_finrank [Algebra ℚ Ω] (u v : Ω) :
    Module.finrank ℚ ℚ⟮u⟯ * Module.finrank ℚ⟮u⟯ ℚ⟮u⟯⟮v⟯ = Module.finrank ℚ ℚ⟮u, v⟯ := by
  have hle : ℚ⟮u⟯ ≤ ℚ⟮u, v⟯ := by
    rw [adjoin_simple_le_iff]; exact subset_adjoin ℚ _ (Set.mem_insert _ _)
  have h4 := finrank_bot_mul_relfinrank hle
  have h5 : adjoin ℚ⟮u⟯ ({u, v} : Set Ω) = ℚ⟮u⟯⟮v⟯ := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro z hz
      rcases hz with hz | hz
      · rw [hz]
        exact (ℚ⟮u⟯⟮v⟯).algebraMap_mem (⟨u, mem_adjoin_simple_self ℚ u⟩ : ℚ⟮u⟯)
      · rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact mem_adjoin_simple_self _ _
    · exact adjoin.mono _ _ _ (by simp)
  rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle, h5] at h4
  exact h4

/-- NEW (2)-(3): q divides the degree over ℚ of every root x of D_q(X, Q²) - V Q^(q-1), for an odd
prime q with Q < 2^q: X^q - a is irreducible over ℚ(s) (a is not a q-th power there), a root w
of it lies in ℚ(x, s), and [ℚ(x, s) : ℚ(x)] ≤ 2. -/
theorem LDEG_q_dvd_omega (P Q : ℤ) (h : NonDeg P Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hQq : Q < 2 ^ q) [IsAlgClosed Ω] [Algebra ℚ Ω] {x : Ω} (hxint : IsIntegral ℚ x)
    (hx : (dickson 1 ((Q : Ω) ^ 2) q).eval x = ((vv P Q : ℤ) : Ω) * (Q : Ω) ^ (q - 1)) :
    q ∣ (minpoly ℚ x).natDegree := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (((disc P Q : ℤ) : Ω)) (n := 2) two_pos
  have hQ0 : (Q : Ω) ≠ 0 := Int.cast_ne_zero.mpr (LDEG_Q_ne_zero P Q h)
  have hP0 : (P : Ω) ≠ 0 := Int.cast_ne_zero.mpr h.2.1
  have hD0 : ((disc P Q : ℤ) : Ω) ≠ 0 := Int.cast_ne_zero.mpr (LDEG_disc_ne_zero P Q h)
  have hs0 : s ≠ 0 := fun h0 => hD0 (by rw [← hs, h0]; ring)
  have hV : ((vv P Q : ℤ) : Ω) ^ 2 - (P : Ω) ^ 2 * ((disc P Q : ℤ) : Ω) = 4 * (Q : Ω) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → Ω) (LDEG_vv_sq P Q)
  obtain ⟨w, hw0, hxw, hwq⟩ := LDEG_exists_w hs hQ0 hV hq.ne_zero hx
  have hVdef : ((vv P Q : ℤ) : Ω) = (P : Ω) ^ 2 - 2 * Q := by unfold vv; push_cast; ring
  have hs' : s ^ 2 = (P : Ω) ^ 2 - 4 * Q := by rw [hs]; unfold disc; push_cast; ring
  have h4Q : ((P : Ω) - s) * ((P : Ω) + s) = 4 * Q := by linear_combination -hs'
  have hPs : (P : Ω) - s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h4Q
    exact mul_ne_zero (by norm_num) hQ0 h4Q.symm
  have hwa : w ^ q * ((P : Ω) - s) = (P : Ω) + s := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hQ0)
    have hwq' := hwq
    rw [hVdef] at hwq'
    linear_combination ((P : Ω) - s) * hwq' - (P : Ω) * hs'
  -- F = ℚ(s) and a ∈ F
  have hsF : s ∈ ℚ⟮s⟯ := mem_adjoin_simple_self ℚ s
  have haF : ((P : Ω) + s) / ((P : Ω) - s) ∈ ℚ⟮s⟯ :=
    div_mem (add_mem (intCast_mem _ P) hsF) (sub_mem (intCast_mem _ P) hsF)
  have hsq : s ^ 2 = (((disc P Q : ℤ) : ℚ) : Ω) := by rw [hs]; push_cast; rfl
  have hirr : Irreducible (X ^ q - C (⟨_, haF⟩ : ℚ⟮s⟯) : ℚ⟮s⟯[X]) := by
    apply irreducible_X_pow_sub_C_of_prime hq
    intro b hb
    obtain ⟨r, t, hrt⟩ := LDEG_mem_quadratic hsq (b : Ω) b.2
    have hb' : (b : Ω) ^ q = ((P : Ω) + s) / ((P : Ω) - s) := by
      have := congrArg (fun z : ℚ⟮s⟯ => (z : Ω)) hb
      simpa using this
    rw [hrt, eq_div_iff hPs] at hb'
    exact LDEG_not_pow P Q h hq hQq s hs r t hb'
  have hroot : aeval w (X ^ q - C (⟨_, haF⟩ : ℚ⟮s⟯) : ℚ⟮s⟯[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    show w ^ q = ((P : Ω) + s) / ((P : Ω) - s)
    rw [eq_div_iff hPs]; exact hwa
  have hmon : (X ^ q - C (⟨_, haF⟩ : ℚ⟮s⟯) : ℚ⟮s⟯[X]).Monic := monic_X_pow_sub_C _ hq.ne_zero
  have hwint : IsIntegral ℚ⟮s⟯ w := ⟨_, hmon, hroot⟩
  have hfin : Module.finrank ℚ⟮s⟯ ℚ⟮s⟯⟮w⟯ = q := by
    rw [adjoin.finrank hwint, ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon,
      natDegree_X_pow_sub_C]
  have ht1 := LDEG_tower_finrank s w
  have hq1 : q ∣ Module.finrank ℚ ℚ⟮s, w⟯ := by
    rw [← ht1, hfin]; exact dvd_mul_left _ _
  -- the tower ℚ ⊆ ℚ(x) ⊆ ℚ(x)(s)
  have hpDmon : (X ^ 2 - C (((disc P Q : ℤ) : ℚ⟮x⟯)) : ℚ⟮x⟯[X]).Monic :=
    monic_X_pow_sub_C _ two_ne_zero
  have hpDroot : aeval s (X ^ 2 - C (((disc P Q : ℤ) : ℚ⟮x⟯)) : ℚ⟮x⟯[X]) = 0 := by
    simp [hs]
  have hsint : IsIntegral ℚ⟮x⟯ s := ⟨_, hpDmon, hpDroot⟩
  have he : Module.finrank ℚ⟮x⟯ ℚ⟮x⟯⟮s⟯ = (minpoly ℚ⟮x⟯ s).natDegree := adjoin.finrank hsint
  have he2 : (minpoly ℚ⟮x⟯ s).natDegree ≤ 2 := by
    have h1 := natDegree_le_of_dvd (minpoly.dvd ℚ⟮x⟯ s hpDroot) hpDmon.ne_zero
    rwa [natDegree_X_pow_sub_C] at h1
  have he0 : 0 < (minpoly ℚ⟮x⟯ s).natDegree := minpoly.natDegree_pos hsint
  have ht2 := LDEG_tower_finrank x s
  have hx1 : Module.finrank ℚ ℚ⟮x⟯ = (minpoly ℚ x).natDegree := adjoin.finrank hxint
  have hx2 : Module.finrank ℚ ℚ⟮x, s⟯ =
      (minpoly ℚ x).natDegree * (minpoly ℚ⟮x⟯ s).natDegree := by
    rw [← ht2, hx1, he]
  -- ℚ(s, w) ⊆ ℚ(x, s)
  have hxK : x ∈ ℚ⟮x, s⟯ := subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hsK : s ∈ ℚ⟮x, s⟯ := subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  have hEK : (dickson 2 ((Q : Ω) ^ 2) (q - 1)).eval x ∈ ℚ⟮x, s⟯ := by
    have e : (dickson 2 ((Q : Ω) ^ 2) (q - 1)).eval x =
        aeval x (dickson 2 ((Q : ℚ) ^ 2) (q - 1)) := by
      rw [CircleArtin.CDEG_aeval_dickson]; simp
    have h1 := IntermediateField.aeval_coe ℚ⟮x, s⟯ (⟨x, hxK⟩ : ℚ⟮x, s⟯)
      (dickson 2 ((Q : ℚ) ^ 2) (q - 1))
    rw [e, show aeval x (dickson 2 ((Q : ℚ) ^ 2) (q - 1)) = _ from h1]
    exact SetLike.coe_mem _
  have hd := LDEG_d_eq hs hQ0 hP0 hD0 hV hw0 hq.ne_zero hwq
  rw [hxw] at hd
  have hw_eq : w = (x + (P : Ω) * ((disc P Q : ℤ) : Ω) * (Q : Ω) ^ (q - 1) /
      (dickson 2 ((Q : Ω) ^ 2) (q - 1)).eval x / s) / (2 * Q) := by
    rw [hd, ← hxw]; field_simp; ring
  have hwK : w ∈ ℚ⟮x, s⟯ := by
    rw [hw_eq]
    exact div_mem (add_mem hxK (div_mem (div_mem (mul_mem (mul_mem (intCast_mem _ P)
      (intCast_mem _ _)) (pow_mem (intCast_mem _ Q) _)) hEK) hsK))
      (mul_mem (ofNat_mem _ 2) (intCast_mem _ Q))
  have hle : ℚ⟮s, w⟯ ≤ ℚ⟮x, s⟯ := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with hz | hz
    · rw [hz]; exact hsK
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]; exact hwK
  have h3 := hq1.trans (IntermediateField.finrank_dvd_of_le_right hle)
  rw [hx2] at h3
  have hco : Nat.Coprime q (minpoly ℚ⟮x⟯ s).natDegree :=
    Nat.coprime_of_lt_prime (by omega) (by have := hq.two_le; omega) hq
  exact hco.dvd_of_dvd_mul_right h3

end omega

end LucasArtin

#print axioms LucasArtin.LDEG_omega_main
#print axioms LucasArtin.LDEG_q_dvd_omega
