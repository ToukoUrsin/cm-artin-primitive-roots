/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from RankArtin/W/SV5A.lean for `CMArtin.PairSieve` (several indices above each prime: every count of
primes becomes a sum of `Multiset.countP` over the primes), 1 December 2026.
-/
import Mathlib
import CMArtin.Interfaces
import ArtinPrimitiveRoots.W.SWHOLEA
import ArtinPrimitiveRoots.W.SWHOLEL
import RankArtin.W.SV3A
import RankArtin.W.SV5A

/-! PS, part A: counting in multisets, exponents, the single-prime bound, the level step and the
large range `q > N^(1-θ) log N` for `PairSieve` (adapted from RankArtin/W/SV5A). -/

open Filter Finset Real
open scoped Topology
open Artin

namespace CMArtin

noncomputable section
open scoped Classical

/-! ### Counting in multisets -/

theorem CS_countP_mono {α : Type*} {s : Multiset α} {P Q : α → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ a ∈ s, P a → Q a) : Multiset.countP P s ≤ Multiset.countP Q s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have h2 := h a (Multiset.mem_cons_self a s)
    rw [Multiset.countP_cons, Multiset.countP_cons]
    by_cases hP : P a
    · rw [if_pos hP, if_pos (h2 hP)]; omega
    · rw [if_neg hP]; split_ifs <;> omega

theorem CS_countP_or_le {α : Type*} (s : Multiset α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] [DecidablePred fun a => P a ∨ Q a] :
    Multiset.countP (fun a => P a ∨ Q a) s ≤ Multiset.countP P s + Multiset.countP Q s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
    by_cases hP : P a
    · rw [if_pos (Or.inl hP), if_pos hP]; split_ifs <;> omega
    · by_cases hQ : Q a
      · rw [if_pos (Or.inr hQ), if_neg hP, if_pos hQ]; omega
      · rw [if_neg (not_or.2 ⟨hP, hQ⟩), if_neg hP, if_neg hQ]; omega

theorem CS_countP_exists_le {α ι : Type*} (s : Multiset α) (Q : Finset ι) (P : ι → α → Prop)
    [∀ q, DecidablePred (P q)] [DecidablePred fun a => ∃ q ∈ Q, P q a] :
    Multiset.countP (fun a => ∃ q ∈ Q, P q a) s ≤ ∑ q ∈ Q, Multiset.countP (P q) s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have e : ∑ q ∈ Q, Multiset.countP (P q) (a ::ₘ s) =
        ∑ q ∈ Q, Multiset.countP (P q) s + ∑ q ∈ Q, if P q a then 1 else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => Multiset.countP_cons _ _ _
    have h1 : (if ∃ q ∈ Q, P q a then 1 else 0) ≤ ∑ q ∈ Q, if P q a then 1 else 0 := by
      split_ifs with h
      · obtain ⟨q, hq, hP⟩ := h
        calc 1 = if P q a then 1 else 0 := by rw [if_pos hP]
          _ ≤ _ := single_le_sum (f := fun q => if P q a then 1 else 0)
            (fun _ _ => Nat.zero_le _) hq
      · exact Nat.zero_le _
    rw [Multiset.countP_cons, e]
    exact Nat.add_le_add ih h1

/-- Inclusion–exclusion for "no element of `A` divides an entry", for a multiset of entries. -/
theorem CS_countP_incl_excl (s : Multiset ℕ) (A : Finset ℕ)
    [DecidablePred fun i : ℕ => ∀ q ∈ A, ¬ q ∣ i]
    [∀ T : Finset ℕ, DecidablePred fun i : ℕ => ∀ q ∈ T, q ∣ i] :
    ((Multiset.countP (fun i => ∀ q ∈ A, ¬ q ∣ i) s : ℕ) : ℤ) =
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ #T * ((Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) s : ℕ) : ℤ) := by
  have key : ∀ i : ℕ, (if ∀ q ∈ A, ¬ q ∣ i then (1 : ℤ) else 0) =
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ #T * (if ∀ q ∈ T, q ∣ i then 1 else 0) := by
    intro i
    have h1 : A.powerset.filter (fun T => ∀ q ∈ T, q ∣ i) = (A.filter (· ∣ i)).powerset := by
      ext T
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        exact mem_filter.2 ⟨h1 hx, h2 x hx⟩
      · intro h
        exact ⟨fun x hx => (mem_filter.1 (h hx)).1, fun x hx => (mem_filter.1 (h hx)).2⟩
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, h1, sum_powerset_neg_one_pow_card]
    by_cases hc : ∀ q ∈ A, ¬ q ∣ i
    · rw [if_pos hc, if_pos]
      exact filter_eq_empty_iff.2 hc
    · rw [if_neg hc, if_neg]
      intro he
      exact hc (filter_eq_empty_iff.1 he)
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have e : ∀ T : Finset ℕ, ((Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) (a ::ₘ s) : ℕ) : ℤ) =
        ((Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) s : ℕ) : ℤ) +
          (if ∀ q ∈ T, q ∣ a then 1 else 0) := by
      intro T
      rw [Multiset.countP_cons]
      push_cast
      rfl
    rw [Multiset.countP_cons, sum_congr rfl (fun T _ => by rw [e T])]
    simp only [mul_add, sum_add_distrib]
    rw [← key a, ← ih]
    push_cast
    rfl

/-! ### Sums of counts over a set of primes -/

theorem CS_sum_mono {s : Finset ℕ} {f : ℕ → Multiset ℕ} {Φ Ψ : ℕ → ℕ → Prop}
    [∀ p, DecidablePred (Φ p)] [∀ p, DecidablePred (Ψ p)]
    (h : ∀ p ∈ s, ∀ i ∈ f p, Φ p i → Ψ p i) :
    ∑ p ∈ s, Multiset.countP (Φ p) (f p) ≤ ∑ p ∈ s, Multiset.countP (Ψ p) (f p) :=
  sum_le_sum fun p hp => CS_countP_mono (h p hp)

theorem CS_sum_or_le (s : Finset ℕ) (f : ℕ → Multiset ℕ) (Φ Ψ : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (Φ p)] [∀ p, DecidablePred (Ψ p)]
    [∀ p, DecidablePred fun i => Φ p i ∨ Ψ p i] :
    ∑ p ∈ s, Multiset.countP (fun i => Φ p i ∨ Ψ p i) (f p) ≤
      ∑ p ∈ s, Multiset.countP (Φ p) (f p) + ∑ p ∈ s, Multiset.countP (Ψ p) (f p) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun p _ => CS_countP_or_le (f p) (Φ p) (Ψ p)

theorem CS_sum_exists_le (s : Finset ℕ) (f : ℕ → Multiset ℕ) (Q : Finset ℕ) (P : ℕ → ℕ → Prop)
    [∀ q, DecidablePred (P q)] [DecidablePred fun i => ∃ q ∈ Q, P q i] :
    ∑ p ∈ s, Multiset.countP (fun i => ∃ q ∈ Q, P q i) (f p) ≤
      ∑ q ∈ Q, ∑ p ∈ s, Multiset.countP (P q) (f p) := by
  rw [sum_comm]
  exact sum_le_sum fun p _ => CS_countP_exists_le (f p) Q P

/-- A condition on the prime only: at most `m` entries above each prime satisfying it. -/
theorem CS_sum_const_le (s : Finset ℕ) (f : ℕ → Multiset ℕ) (m : ℕ)
    (hm : ∀ p, Multiset.card (f p) ≤ m) (Ψ : ℕ → Prop) [DecidablePred Ψ]
    [∀ p, DecidablePred fun _ : ℕ => Ψ p] :
    ∑ p ∈ s, Multiset.countP (fun _ => Ψ p) (f p) ≤ m * #{p ∈ s | Ψ p} := by
  rw [card_filter, mul_sum]
  refine sum_le_sum fun p _ => ?_
  by_cases h : Ψ p
  · rw [if_pos h, mul_one]
    exact (Multiset.countP_le_card _ _).trans (hm p)
  · rw [if_neg h, mul_zero]
    exact (Multiset.countP_eq_zero.2 fun _ _ => h).le

/-- Five conditions covering a sixth. -/
theorem CS_sum_cover5 (s : Finset ℕ) (f : ℕ → Multiset ℕ) (Φ₀ Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (Φ₀ p)] [∀ p, DecidablePred (Φ₁ p)] [∀ p, DecidablePred (Φ₂ p)]
    [∀ p, DecidablePred (Φ₃ p)] [∀ p, DecidablePred (Φ₄ p)] [∀ p, DecidablePred (Φ₅ p)]
    (h : ∀ p ∈ s, ∀ i ∈ f p, Φ₀ p i → Φ₁ p i ∨ Φ₂ p i ∨ Φ₃ p i ∨ Φ₄ p i ∨ Φ₅ p i) :
    ∑ p ∈ s, Multiset.countP (Φ₀ p) (f p) ≤
      ∑ p ∈ s, Multiset.countP (Φ₁ p) (f p) + (∑ p ∈ s, Multiset.countP (Φ₂ p) (f p) +
        (∑ p ∈ s, Multiset.countP (Φ₃ p) (f p) + (∑ p ∈ s, Multiset.countP (Φ₄ p) (f p) +
          ∑ p ∈ s, Multiset.countP (Φ₅ p) (f p)))) := by
  have h0 := CS_sum_mono (Ψ := fun p i => Φ₁ p i ∨ Φ₂ p i ∨ Φ₃ p i ∨ Φ₄ p i ∨ Φ₅ p i) h
  have h1 := CS_sum_or_le s f Φ₁ (fun p i => Φ₂ p i ∨ Φ₃ p i ∨ Φ₄ p i ∨ Φ₅ p i)
  have h2 := CS_sum_or_le s f Φ₂ (fun p i => Φ₃ p i ∨ Φ₄ p i ∨ Φ₅ p i)
  have h3 := CS_sum_or_le s f Φ₃ (fun p i => Φ₄ p i ∨ Φ₅ p i)
  have h4 := CS_sum_or_le s f Φ₄ Φ₅
  exact le_trans h0 (le_trans h1 (Nat.add_le_add_left (le_trans h2 (Nat.add_le_add_left
    (le_trans h3 (Nat.add_le_add_left h4 _)) _)) _))

/-- Inclusion–exclusion for the sums of counts. -/
theorem CS_sum_incl_excl (s : Finset ℕ) (f : ℕ → Multiset ℕ) (A : Finset ℕ)
    [DecidablePred fun i : ℕ => ∀ q ∈ A, ¬ q ∣ i]
    [∀ T : Finset ℕ, DecidablePred fun i : ℕ => ∀ q ∈ T, q ∣ i] :
    ((∑ p ∈ s, Multiset.countP (fun i => ∀ q ∈ A, ¬ q ∣ i) (f p) : ℕ) : ℤ) =
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ #T *
        ((∑ p ∈ s, Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) (f p) : ℕ) : ℤ) := by
  rw [Nat.cast_sum, sum_congr rfl (fun p _ => CS_countP_incl_excl (f p) A), sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [Nat.cast_sum, mul_sum]

/-! ### The sieve data -/

theorem CS_rho_pos (S : PairSieve) : 0 < S.ρ := zero_lt_one.trans S.one_lt_ρ

theorem CS_theta_lt_one (S : PairSieve) : S.θ < 1 := by
  have h1 := S.θ_pos
  have h2 := S.one_lt_ρ
  have h3 := S.θ_mul_ρ
  nlinarith

theorem CS_c_nonneg (S : PairSieve) : 0 ≤ S.c := by
  have h := (Nat.cast_nonneg _).trans (S.ord 1 0)
  rw [Nat.cast_one, Real.one_rpow] at h
  linarith

/-- The single-prime bound divided by `log N`. -/
theorem CS_single_le (S : PairSieve) {N : ℕ} (hN₀ : S.N₀ ≤ N) (hN3 : 3 ≤ N) {q : ℕ}
    (hq : q.Prime) :
    ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) ≤
      |S.A| * ((N : ℝ) / Real.log N) * S.u q + |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2) := by
  have hlN := SWHOLE.one_le_log hN3
  have hl : 0 < Real.log N := by linarith
  have h := S.single N hN₀ q hq
  have hu := S.u_nonneg q
  have e1 : S.A * N * S.u q ≤ |S.A| * N * S.u q := by
    apply mul_le_mul_of_nonneg_right _ hu
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  have e2 : S.C * (N : ℝ) ^ S.θ * Real.log N ^ 3 ≤ |S.C| * (N : ℝ) ^ S.θ * Real.log N ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hl.le 3)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hd : (N : ℝ) / Real.log N * Real.log N = N := div_mul_cancel₀ _ hl.ne'
  have heq : |S.A| * ((N : ℝ) / Real.log N) * S.u q + |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2) =
      (|S.A| * N * S.u q + |S.C| * (N : ℝ) ^ S.θ * Real.log N ^ 3) / Real.log N := by
    rw [eq_div_iff hl.ne']
    linear_combination |S.A| * S.u q * hd
  rw [heq, le_div_iff₀ hl]
  linarith

/-- Fixed level: the pairs with no prime factor below `y` in the index have density `level y`. -/
theorem CS_level_tendsto (S : PairSieve) (y : ℕ) :
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ y.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y)) := by
  have hAp : ∀ T ∈ y.primesBelow.powerset, ∀ q ∈ T, q.Prime := fun T hT q hq =>
    (Nat.mem_primesBelow.1 (mem_powerset.1 hT hq)).2
  have h : Tendsto (fun N : ℕ => ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T *
      (((∑ p ∈ N.primesBelow, Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ))) atTop (𝓝 (S.level y)) := by
    rw [PairSieve.level]
    exact tendsto_finsetSum _ fun T hT => (S.dens T (hAp T hT)).const_mul _
  refine h.congr fun N => ?_
  have h' : ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ y.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) =
      ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T *
        ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => ∀ q ∈ T, q ∣ i) (S.idx p) : ℕ) : ℝ) := by
    exact_mod_cast CS_sum_incl_excl N.primesBelow S.idx y.primesBelow
  rw [h', sum_div]
  exact sum_congr rfl fun T _ => by ring

/-- Large range `q > N^(1-θ) log N` via the order bound: with `z = ⌈N^θ / log N⌉` the count is
`≤ c (z^ρ + 1) ≤ c 2^ρ N / log^ρ N + c (2^ρ + 1)`. -/
theorem CS_large (S : PairSieve) : Tendsto (fun N : ℕ =>
    ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => S.B < p ∧ ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
  have hc := CS_c_nonneg S
  have hρ0 : 0 ≤ S.ρ := (CS_rho_pos S).le
  apply RankArtin.SV5.tendsto_div_pi'_of_le_rpow S.one_lt_ρ (K := S.c * (2 : ℝ) ^ S.ρ)
    (K' := S.c * ((2 : ℝ) ^ S.ρ + 1))
  filter_upwards [eventually_ge_atTop 3] with N hN
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hlN := SWHOLE.one_le_log hN
  have hl : 0 < Real.log N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hNθ0 : 0 ≤ (N : ℝ) ^ S.θ := Real.rpow_nonneg hNpos.le _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (N : ℝ) ^ S.θ / Real.log N := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg hNθ0 hl.le
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = ⌈a⌉₊ := ⟨_, rfl⟩
  have hzR : a ≤ z := by rw [hz]; exact Nat.le_ceil _
  have hξ0 : 0 ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) hl.le
  have hprod : a * ((N : ℝ) ^ (1 - S.θ) * Real.log N) = N := by
    have h1 : (N : ℝ) ^ S.θ * (N : ℝ) ^ (1 - S.θ) = N := by
      rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
    have h2 : (N : ℝ) ^ S.θ / Real.log N * Real.log N = (N : ℝ) ^ S.θ :=
      div_mul_cancel₀ _ hl.ne'
    calc a * ((N : ℝ) ^ (1 - S.θ) * Real.log N)
        = ((N : ℝ) ^ S.θ / Real.log N * Real.log N) * (N : ℝ) ^ (1 - S.θ) := by rw [ha]; ring
      _ = N := by rw [h2, h1]
  have hsub : ∑ p ∈ N.primesBelow, Multiset.countP (fun i => S.B < p ∧ ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ i) (S.idx p) ≤
      ∑ p ∈ N.primesBelow with S.B < p,
        Multiset.countP (fun i => S.n p ≤ z * i) (S.idx p) := by
    rw [sum_filter]
    refine sum_le_sum fun p hpN => ?_
    by_cases hB : S.B < p
    · rw [if_pos hB]
      refine CS_countP_mono fun i hi hp => ?_
      obtain ⟨_, q, hq, hqY, hqd⟩ := hp
      have hpp := (Nat.mem_primesBelow.1 hpN).2
      have hpN' := (Nat.mem_primesBelow.1 hpN).1
      have hn0 := S.n_pos p hpp hB
      have hi0 : 0 < i := Nat.pos_of_dvd_of_pos (S.i_dvd p hpp hB i hi) hn0
      have hqi : q ≤ i := Nat.le_of_dvd hi0 hqd
      have hiR : (N : ℝ) ^ (1 - S.θ) * Real.log N < (i : ℝ) :=
        hqY.trans_le (by exact_mod_cast hqi)
      have hnle := S.n_le p
      have h1 : (S.n p : ℝ) ≤ N := by exact_mod_cast (by omega : S.n p ≤ N)
      have h3 : a * ((N : ℝ) ^ (1 - S.θ) * Real.log N) ≤ (z : ℝ) * (i : ℝ) :=
        mul_le_mul hzR hiR.le hξ0 (Nat.cast_nonneg _)
      have h4 : (S.n p : ℝ) ≤ ((z * i : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        linarith
      exact_mod_cast h4
    · rw [if_neg hB]
      exact (Multiset.countP_eq_zero.2 fun i _ h => hB h.1).le
  have hz1 : (z : ℝ) ≤ a + 1 := by rw [hz]; exact (Nat.ceil_lt_add_one ha0).le
  have haρ : a ^ S.ρ ≤ (N : ℝ) / Real.log N ^ S.ρ := by
    rw [ha, Real.div_rpow hNθ0 hl.le, ← Real.rpow_mul hNpos.le]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
    calc (N : ℝ) ^ (S.θ * S.ρ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 S.θ_mul_ρ
      _ = N := Real.rpow_one _
  have h2ρ : 0 ≤ (2 : ℝ) ^ S.ρ := Real.rpow_nonneg (by norm_num) _
  have hzρ : (z : ℝ) ^ S.ρ ≤ (2 : ℝ) ^ S.ρ * (a ^ S.ρ + 1) := by
    have hm0 : 0 ≤ max a 1 := le_max_of_le_right zero_le_one
    have hm : (z : ℝ) ≤ 2 * max a 1 := by
      have h1 := le_max_left a 1
      have h2 := le_max_right a 1
      linarith
    calc (z : ℝ) ^ S.ρ ≤ (2 * max a 1) ^ S.ρ := Real.rpow_le_rpow (Nat.cast_nonneg _) hm hρ0
      _ = (2 : ℝ) ^ S.ρ * (max a 1) ^ S.ρ := Real.mul_rpow (by norm_num) hm0
      _ ≤ (2 : ℝ) ^ S.ρ * (a ^ S.ρ + 1) := by
          apply mul_le_mul_of_nonneg_left _ h2ρ
          rcases le_total a 1 with h | h
          · rw [max_eq_right h, Real.one_rpow]
            linarith [Real.rpow_nonneg ha0 S.ρ]
          · rw [max_eq_left h]
            linarith
  have hfin : (z : ℝ) ^ S.ρ + 1 ≤ (2 : ℝ) ^ S.ρ * ((N : ℝ) / Real.log N ^ S.ρ + 1) + 1 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right haρ 1) h2ρ
    linarith
  calc _ ≤ ((∑ p ∈ N.primesBelow with S.B < p,
          Multiset.countP (fun i => S.n p ≤ z * i) (S.idx p) : ℕ) : ℝ) := Nat.cast_le.2 hsub
    _ ≤ S.c * ((z : ℝ) ^ S.ρ + 1) := S.ord z N
    _ ≤ S.c * ((2 : ℝ) ^ S.ρ * ((N : ℝ) / Real.log N ^ S.ρ + 1) + 1) :=
        mul_le_mul_of_nonneg_left hfin hc
    _ = S.c * (2 : ℝ) ^ S.ρ * ((N : ℝ) / Real.log N ^ S.ρ) + S.c * ((2 : ℝ) ^ S.ρ + 1) := by
        ring

end

end CMArtin
