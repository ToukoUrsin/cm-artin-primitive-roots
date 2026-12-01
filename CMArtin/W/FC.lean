/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CF3: the fibre count (piece FibreCount from FibreTorsor and FibreNonempty), the
count of the degree-one primes of the Kummer field (piece HomCountKum), and its summed form
`pairCount_dvd_eq` for the bridge files.
-/
import CMArtin.Interfaces

open Finset Polynomial NumberField

namespace CMArtin

/-- Piece FibreCount: a non-empty fibre has `[K_k : F]` elements, an empty one none. -/
theorem fibreCount (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) :
    FibreTorsor F a c → FibreNonempty F a c → FibreCount F a c := by
  intro hT hN k p hk hp hpc ρ
  by_cases h : k ∣ p - 1 ∧ res F a p ρ ^ ((p - 1) / k) = 1
  · rw [ite_eq_left h]
    exact hT k p hk hp hpc ρ ((hN k p hk hp hpc ρ).mpr h)
  · rw [ite_eq_right h]
    have : IsEmpty {ρ' : 𝓞 (Kum F a k) →+* ZMod p //
        ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))) = ρ} :=
      not_nonempty_iff.mp fun hne => h ((hN k p hk hp hpc ρ).mp hne)
    exact Nat.card_of_isEmpty

/-- The number of elements of a finite type is the sum of the sizes of the fibres of a map to a
finite type. -/
theorem CF3_card_eq_sum_fibres {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {x : α // f x = b} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

/-- `∑_b (if P b then d else 0) = d · #{b // P b}`. -/
theorem CF3_sum_ite_const {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P] (d : ℕ) :
    ∑ b : β, (if P b then d else 0) = d * Nat.card {b : β // P b} := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Piece HomCountKum: `#Hom(𝓞 K_k, 𝔽_p) = [K_k : F] · #{ρ : k ∣ idx ρ}` for `p ∤ c k`. -/
theorem homCountKum (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (hfin : HomFinite) :
    IdxLemmas F a c → FibreCount F a c → HomCountKum F a c := by
  classical
  intro hI hC k p hk hp hpc
  have hpc' : ¬ p ∣ c := fun h => hpc (Dvd.dvd.mul_right h k)
  have : Finite (𝓞 F →+* ZMod p) := hfin F p hp
  have : Finite (𝓞 (Kum F a k) →+* ZMod p) := hfin (Kum F a k) p hp
  let _ : Fintype (𝓞 F →+* ZMod p) := Fintype.ofFinite _
  rw [CF3_card_eq_sum_fibres
    (fun ρ' : 𝓞 (Kum F a k) →+* ZMod p => ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))))]
  have h1 : ∀ ρ : 𝓞 F →+* ZMod p,
      Nat.card {ρ' : 𝓞 (Kum F a k) →+* ZMod p //
        ρ'.comp (algebraMap (𝓞 F) (𝓞 (Kum F a k))) = ρ} =
      if k ∣ idx F a p ρ then Module.finrank F (Kum F a k) else 0 := by
    intro ρ
    rw [hC k p hk hp hpc ρ]
    exact if_congr ((hI p hp hpc' ρ).2.2 k hk).symm rfl rfl
  rw [Finset.sum_congr rfl fun ρ _ => h1 ρ]
  exact CF3_sum_ite_const _ _

set_option linter.unusedVariables false in
/-- The summed form of HomCountKum, over the primes `p < N` not dividing `c k` (`hfin` is not
used, `hH` gives each term; it is kept for the agreed signature). -/
theorem pairCount_dvd_eq (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (hfin : HomFinite)
    (hH : HomCountKum F a c) (k : ℕ) (hk : k ≠ 0) (N : ℕ) :
    (Module.finrank F (Kum F a k) : ℝ) *
        (∑ p ∈ N.primesBelow with ¬ p ∣ c * k,
          (Nat.card {ρ : 𝓞 F →+* ZMod p // k ∣ idx F a p ρ} : ℝ)) =
      ∑ p ∈ N.primesBelow with ¬ p ∣ c * k, (Nat.card (𝓞 (Kum F a k) →+* ZMod p) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rw [hH k p hk (Nat.prime_of_mem_primesBelow hp.1) hp.2]
  push_cast
  rfl

end CMArtin

#print axioms CMArtin.fibreCount
#print axioms CMArtin.homCountKum
#print axioms CMArtin.pairCount_dvd_eq
