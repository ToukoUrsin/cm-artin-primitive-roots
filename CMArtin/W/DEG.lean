/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

DEG (part CG, 1 December 2026): the degree of the Kummer fields, [Kum F a q : F] ≥ q (q - 1)/c for
all primes q, for a ∈ F of absolute value 1 at every embedding and not a root of unity.
Model: LucasArtin/W/DEG.lean (torusDegreeLower).  What differs: the q-part is Mathlib's
irreducibility of X^q - a (a not a q-th power in F); "a is a q-th power in F for only finitely many
primes q" is proved by Northcott's finiteness theorem (no valuations); the cyclotomic part is the
full degree q - 1 of ℚ(ζ_q), which divides [Kum F a q : ℚ] = [F : ℚ] [Kum F a q : F].
CG_zeta is adapted from CK_roots / CK_root_zeta in CMArtin/W/KUM.lean (part CK, 1 December 2026):
only the prime case, two distinct roots instead of all of them.
-/
import Mathlib
import CMArtin.Interfaces

open Polynomial NumberField

namespace CMArtin

theorem CG_ne_zero (F : Type) [Field F] [NumberField F] (a : F)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) : a ≠ 0 := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  rintro rfl
  have h0 := ha φ
  rw [map_zero, norm_zero] at h0
  exact zero_ne_one h0

/-- If a is not a root of unity, b^m = b^n = a forces m = n. -/
theorem CG_pow_inj {F : Type*} [Field F] {a b : F} (ha0 : a ≠ 0)
    (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) {m n : ℕ} (hm : b ^ m = a) (hn : b ^ n = a)
    (hmn : m ≤ n) : m = n := by
  by_contra hne
  have hlt : m < n := lt_of_le_of_ne hmn hne
  have h1 : b ^ (n - m) = 1 := by
    have h2 : b ^ m * b ^ (n - m) = b ^ m * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hmn, mul_one, hn, hm]
    exact mul_left_cancel₀ (by rw [hm]; exact ha0) h2
  apply hnu (n - m) (by omega)
  rw [← hm, ← pow_mul, mul_comm, pow_mul, h1, one_pow]

/-- (iii) a is a q-th power in F for only finitely many primes q: if c a is integral (c ∈ ℤ, c ≠ 0)
and b^q = a, then c b is an algebraic integer all of whose conjugates have absolute value |c|;
there are finitely many such (Northcott), and c b determines q. -/
theorem CG_finite_pow (F : Type) [Field F] [NumberField F] (a : F)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
    {q : ℕ | q.Prime ∧ ∃ b : F, b ^ q = a}.Finite := by
  classical
  have ha0 := CG_ne_zero F a ha
  obtain ⟨c, hc0, hca⟩ := exists_integral_multiples ℤ ℚ ({a} : Finset F)
  have hca' : IsIntegral ℤ ((c : F) * a) := by
    have := hca a (Finset.mem_singleton_self a)
    rwa [zsmul_eq_mul] at this
  have hcF : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hcI : IsIntegral ℤ (c : F) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := c))
  have hfin := NumberField.Embeddings.finite_of_norm_le F ℂ (|(c : ℝ)|)
  refine (hfin.biUnion (t := fun x => {q : ℕ | q.Prime ∧ (x / (c : F)) ^ q = a}) ?_).subset ?_
  · intro x _
    apply Set.Subsingleton.finite
    intro q hq q' hq'
    rcases le_total q q' with h | h
    · exact CG_pow_inj ha0 hnu hq.2 hq'.2 h
    · exact (CG_pow_inj ha0 hnu hq'.2 hq.2 h).symm
  · rintro q ⟨hq, b, hb⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨(c : F) * b, ⟨?_, ?_⟩, hq, ?_⟩
    · apply IsIntegral.of_pow hq.pos
      have e : ((c : F) * b) ^ q = (c : F) ^ (q - 1) * ((c : F) * a) := by
        rw [mul_pow, hb, ← mul_assoc, pow_sub_one_mul hq.ne_zero]
      rw [e]
      exact (hcI.pow _).mul hca'
    · intro φ
      have hb1 : ‖φ b‖ = 1 := by
        have h2 : ‖φ b‖ ^ q = 1 := by rw [← norm_pow, ← map_pow, hb]; exact ha φ
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne_zero).mp h2
      rw [map_mul, map_intCast, norm_mul, hb1, mul_one, Complex.norm_intCast]
    · rw [mul_div_cancel_left₀ b hcF, hb]

/-- A q-th root w of a and a primitive q-th root of unity in Kum F a q (q prime, a ≠ 0). -/
theorem CG_zeta (F : Type) [Field F] [NumberField F] (a : F) (ha0 : a ≠ 0) {q : ℕ}
    (hq : q.Prime) :
    ∃ w ζ : Kum F a q, w ^ q = algebraMap F (Kum F a q) a ∧ IsPrimitiveRoot ζ q := by
  classical
  have hsplit : ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).Splits :=
    SplittingField.splits _
  have hsep : (X ^ q - C a : F[X]).Separable :=
    separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hq.ne_zero) ha0
  have hsep' : ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).Separable := hsep.map
  have hcard : ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep'), ← hsplit.natDegree_eq_card_roots,
      natDegree_map, natDegree_X_pow_sub_C]
  have hmem : ∀ r : Kum F a q,
      r ∈ ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots.toFinset ↔
        r ^ q = algebraMap F (Kum F a q) a := by
    intro r
    rw [Multiset.mem_toFinset, mem_roots hsep'.ne_zero, IsRoot.def, eval_map_algebraMap]
    simp only [map_sub, aeval_X_pow, aeval_C]
    exact sub_eq_zero
  have h1 : 1 < ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots.toFinset.card := by
    rw [hcard]; exact hq.one_lt
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp h1
  rw [hmem] at hw hw'
  have ha' : algebraMap F (Kum F a q) a ≠ 0 := by rwa [Ne, map_eq_zero]
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hw
    exact ha' hw.symm
  refine ⟨w, w' / w, hw, ?_⟩
  have hζq : (w' / w) ^ q = 1 := by rw [div_pow, hw, hw', div_self ha']
  have hζ1 : w' / w ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hw0] at h
    exact hne h.symm
  have := Fact.mk hq
  have h := IsPrimitiveRoot.orderOf (w' / w)
  rwa [orderOf_eq_prime hζq hζ1] at h

theorem CG_minpoly_zeta {Ω : Type*} [Field Ω] [CharZero Ω] [alg : Algebra ℚ Ω] {ζ : Ω} {q : ℕ}
    (hq : q.Prime) (h : IsPrimitiveRoot ζ q) : (minpoly ℚ ζ).natDegree = q - 1 := by
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [← cyclotomic_eq_minpoly_rat h hq.pos, natDegree_cyclotomic, Nat.totient_prime hq]

/-- (i) q - 1 divides [Kum F a q : ℚ]. -/
theorem CG_sub_one_dvd (F : Type) [Field F] [NumberField F] (a : F) (ha0 : a ≠ 0) {q : ℕ}
    (hq : q.Prime) : q - 1 ∣ Module.finrank ℚ (Kum F a q) := by
  obtain ⟨w, ζ, -, hζ⟩ := CG_zeta F a ha0 hq
  have h := minpoly.degree_dvd (K := ℚ) (IsIntegral.of_finite ℚ ζ)
  rwa [CG_minpoly_zeta hq hζ] at h

/-- (ii) q divides [Kum F a q : F] if a is not a q-th power in F. -/
theorem CG_q_dvd (F : Type) [Field F] [NumberField F] (a : F) (ha0 : a ≠ 0) {q : ℕ}
    (hq : q.Prime) (hn : ∀ b : F, b ^ q ≠ a) : q ∣ Module.finrank F (Kum F a q) := by
  obtain ⟨w, ζ, hw, -⟩ := CG_zeta F a ha0 hq
  have hirr : Irreducible (X ^ q - C a : F[X]) := irreducible_X_pow_sub_C_of_prime hq hn
  have hroot : aeval w (X ^ q - C a : F[X]) = 0 := by
    simp only [map_sub, aeval_X_pow, aeval_C]
    exact sub_eq_zero.mpr hw
  have hmin : (X ^ q - C a : F[X]) = minpoly F w :=
    minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C a hq.ne_zero)
  have h := minpoly.degree_dvd (K := F) (IsIntegral.of_finite F w)
  rwa [← hmin, natDegree_X_pow_sub_C] at h

/-- [Kum F a q : F] ≥ q (q - 1)/c with c = [F : ℚ] + q₀², q₀ a bound for the primes q such that a
is a q-th power in F. -/
theorem kumDegreeLower (F : Type) [Field F] [NumberField F] (a : F)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) : KumDegreeLower F a := by
  have ha0 := CG_ne_zero F a ha
  obtain ⟨q₀, hq₀⟩ := (CG_finite_pow F a ha hnu).bddAbove
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  refine ⟨Module.finrank ℚ F + q₀ * q₀, by omega, ?_⟩
  intro q hq
  have hpos : 0 < Module.finrank F (Kum F a q) := Module.finrank_pos
  by_cases hpw : ∃ b : F, b ^ q = a
  · have hle : q ≤ q₀ := hq₀ ⟨hq, hpw⟩
    calc q * (q - 1) ≤ q₀ * q₀ := Nat.mul_le_mul hle ((Nat.sub_le _ _).trans hle)
      _ ≤ (Module.finrank ℚ F + q₀ * q₀) * 1 := by omega
      _ ≤ (Module.finrank ℚ F + q₀ * q₀) * Module.finrank F (Kum F a q) :=
          Nat.mul_le_mul_left _ hpos
  · have hn : ∀ b : F, b ^ q ≠ a := fun b hb => hpw ⟨b, hb⟩
    have h1 : q ∣ Module.finrank F (Kum F a q) := CG_q_dvd F a ha0 hq hn
    have h2 : q - 1 ∣ Module.finrank ℚ F * Module.finrank F (Kum F a q) := by
      rw [Module.finrank_mul_finrank]
      exact CG_sub_one_dvd F a ha0 hq
    have h2le := hq.two_le
    have hco : Nat.Coprime q (q - 1) := Nat.coprime_of_lt_prime (by omega) (by omega) hq
    have h3 := Nat.le_of_dvd (Nat.mul_pos hd hpos)
      (hco.mul_dvd_of_dvd_of_dvd (h1.mul_left _) h2)
    exact h3.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end CMArtin

#print axioms CMArtin.kumDegreeLower
