/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Part CF2, stage 2: `CMArtin.fibreNonempty`.  The fibre of `Hom(𝓞 K_k, 𝔽_p) → Hom(𝓞 F, 𝔽_p)` over
`ρ` is non-empty iff `k ∣ p - 1` and the residue of `a` under `ρ` is a `k`-th power.
-/
import CMArtin.W.FNB

open NumberField Polynomial

namespace CMArtin

theorem fibreNonempty (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) (c : ℕ)
    (hc : Clears F a c) (hG : KumGalois F a) (hR : KumRoots F a) : FibreNonempty F a c := by
  intro k p hk hp hpck ρ
  have : Fact p.Prime := ⟨hp⟩
  have := hG k hk
  obtain ⟨w, ζ, hw, hζ, htop⟩ := hR k hk
  have hpc : (c : ZMod p) ≠ 0 := fun h =>
    hpck (((CharP.cast_eq_zero_iff (ZMod p) p c).mp h).mul_right k)
  have hpk : (k : ZMod p) ≠ 0 := fun h =>
    hpck (((CharP.cast_eq_zero_iff (ZMod p) p k).mp h).mul_left c)
  obtain ⟨W, Z, u, u', hWm, hZm, hZ, hu, hu', hK⟩ :=
    CF2_setup F (Kum F a k) a c k hk hc w ζ hw hζ
  constructor
  · rintro ⟨ρ', hρ'⟩
    exact CF2_forward F (Kum F a k) a ha c k p hk hpc hpk ρ ρ' hρ' W Z u u' hZ hu hu' hK
  · rintro ⟨h1, h2⟩
    obtain ⟨ρ', hρ'⟩ := CF2_backward F (Kum F a k) a ha c k p hk hpc hpk ρ w ζ hw hζ htop W Z u
      hWm hZm hZ hu hK h1 h2
    exact ⟨⟨ρ', hρ'⟩⟩

end CMArtin

#print axioms CMArtin.fibreNonempty
