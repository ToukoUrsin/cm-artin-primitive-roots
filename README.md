# Artin's primitive root conjecture for norm-one elements of CM fields, conditional on Axiom's RH for CM and totally real fields (Lean 4)

Every result of this repository about norm-one elements, circle points and Lucas sequences is conditional only on
Axiom's theorem of 29 Nov 2026 (RH for Dedekind zeta of CM and totally real fields), which itself contains RH and
rests on three literature results taken as axioms, one an unrefereed preprint. That theorem
([AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real), Hexagon 2611.01389) enters here as
two Lean axioms whose statements are copied from it; its proof is not part of this repository
([What is assumed](#what-is-assumed)).

What is claimed is one thing: **a primitive-root density for one element of infinite order, not assuming GRH for
the Kummer fields.** Let F be a CM field and a ∈ F with |φ(a)| = 1 at every complex embedding φ, a not a root of
unity; for example (3 + 4i)/5 in Q(i). Then the primes of degree one of F at which a is a primitive root have a
natural density δ, and δ is the inclusion-exclusion series over the degrees of the fields F(ζ_k, a^(1/k)), as in
Artin's heuristic. For [F : Q] = 2 this is Artin's conjecture for Lucas sequences with complex roots, for points
of conics, and for every rational point of the circle x² + y² = 1; for (3/5, 4/5) the density is (20/19)·A, and
for (3 + 4i)/5 as a primitive root it is (10/19)·A, where A = 0.3739558... is Artin's constant.

The reason is one observation: for such a the fields F(ζ_k, a^(1/k)) are again CM fields, so Axiom's theorem
applies to them, and Hooley's 1967 argument (in Lenstra's 1977 generality) runs with that theorem in place of GRH.
This is a short note's worth of mathematics: a corollary of Axiom's theorem and of Hooley and Lenstra, with a
complete Lean proof relative to the two axioms. It is not a famous conjecture settled: Artin's conjecture for
integers such as a = 2 is out of reach of this method, because Q(ζ_k, 2^(1/k)) is not a CM field for k ≥ 3. The
density δ can be 0, and no criterion for δ > 0 is proved ([What is not proved](#what-is-not-proved)).

A short write-up is in [paper/note.md](paper/note.md). The companion repository
[ToukoUrsin/artin-primitive-roots](https://github.com/ToukoUrsin/artin-primitive-roots) formalises Hooley's
theorem for integers a under GRH for the Kummer fields; the directory `ArtinPrimitiveRoots/` here is a part of it.

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

## What is proved

Axiom columns: S = `[propext, Classical.choice, Quot.sound]` (Lean's three standard axioms);
CC = `LiteratureERH.centralConj_poleRemovedZeta`; TR = `LiteratureERH.totallyReal_poleRemovedZeta` (the two
statements copied from Axiom's theorem); DZ = `RankArtin.Upstream.dedekindZeta_ne_zero` (Cureton–Thorner).
The exact output of `#print axioms` is in [How to check](#how-to-check).

| theorem | file | in one line | axioms |
|---|---|---|---|
| `CMArtin.cm_artin` | `CMArtin/Final.lean` | F a CM field, a of absolute value 1 at every embedding, not a root of unity: the degree-one primes of F at which a is a primitive root have a density δ; δ is the inclusion-exclusion limit over [F(ζ_k, a^(1/k)) : F]; δ ≥ 1 − Σ_q 1/[K_q : F] | S + CC |
| `CMArtin.torus_artin` | `CMArtin/FinalT.lean` | the same δ for the degree-one primes 𝔭 of the totally real subfield F0 at which the residue of a in 𝓞_F/𝔭𝓞_F has the order of the norm-one group (p − 1 if 𝔭 splits, p + 1 if not); the non-split ones have density δ/2 | S + CC |
| `CMArtin.root_artin`, `root_artin_density` | `CMArtin/Final.lean` | the same for F = Q(a), counted as roots r mod p of the minimal polynomial of a with r a primitive root | S + CC |
| `CMArtin.cm_artin_isCMField`, `torus_artin_isCMField` | `CMArtin/Example.lean` | both theorems for Mathlib's `NumberField.IsCMField F` with F0 = `maximalRealSubfield F` | S + CC |
| `CMArtin.cmData_three_five`, `cmData_zeta_eight` | `CMArtin/Example.lean` | the hypotheses hold for Q(i), a = (3 + 4i)/5 and for Q(ζ_8), a = ζ_8·(3 + 4i)/5 (the theorems are not vacuous) | S |
| `LucasArtin.lucas_rank_artin` | `LucasArtin/Final.lean` | P² < 4Q, non-degenerate: the primes whose rank of appearance in U_n(P, Q) is p − 1 or p + 1 have a density | S + TR |
| `LucasArtin.lucas_torus_artin`, `lucas_conic_artin` | `LucasArtin/Final.lean` | the same set as: the point of α/β generates the conic x² − D y² = 1 mod p | S + TR |
| `LucasArtin.circle_point_artin`, `circle_rational_point_artin` | `LucasArtin/Final.lean` | every rational point of the circle other than (±1, 0), (0, ±1): the primes at which it generates the circle mod p have a density | S + TR |
| `LucasArtin.lucas_split_artin`, `gauss_ratio_artin` | `LucasArtin/Final.lean` | the primes with D a square mod p at which α/β is a primitive root have a density | S + CC |
| `PiClosed.pi_circle_closed`, `pi_circle_closed'` | `PiClosed/Final.lean` | m² + n² = ℓ an odd prime: the circle density of ((m² − n²)/ℓ, 2mn/ℓ) is A·(1 + 1/(ℓ² − ℓ − 1)) | S + TR |
| `PiClosed.pi_gauss_closed`, `pi_gauss_closed'` | `PiClosed/Final.lean` | the primitive-root density of (m + ni)/(m − ni) is half of that | S + CC |
| `PiClosed.circle_three_five_closed`, `circle_three_five_closed'` | `PiClosed/Final.lean` | (3/5, 4/5) generates the circle mod p for primes of density (20/19)·A | S + TR |
| `PiClosed.gauss_three_five_closed`, `gauss_two_one_closed` | `PiClosed/Final.lean` | (3 + 4ι)/5 = (2 + ι)/(2 − ι) is a primitive root mod p for primes of density (10/19)·A | S + CC |
| `PiArtin.pi_artin`, `pi_circle_artin`; `CircleArtin.circle_artin`, `gauss_artin` | `PiArtin/Final.lean`, `CircleArtin/Final.lean`, `FinalG.lean` | earlier stages, used by the above: the densities for π/π̄ exist and are ≥ 1/24 resp. ≥ 1/12 | S + CC resp. S + TR |
| `RankArtin.artin_rank31`, `artin_rank32` | `RankArtin/Final31.lean`, `Final.lean` | not about norm-one elements: any 31 primes generate (Z/p)^× for a set of primes p with a density ≥ 1/12 | S + DZ |
| `RankArtin.artin_rank31_unconditional` | `RankArtin/Final31Import.lean` | the same with the Cureton–Thorner theorem imported from its source instead of assumed | S (from-source build only, see below) |

Only the last line is free of axioms beyond Lean's three: the rank ≥ 31 theorem rests on the Cureton–Thorner
zero-free half-plane Re s > 31/32, which AxiomMath/DedekindZetaZeroFree proves in Lean with no axioms. Everything
else in the table is conditional on Axiom's theorem of 29 Nov 2026.

## Exact Lean statements

The statements below are copied by a script from the `.lean` files (from `theorem` to just before `:=`).

Notation. `N.primesBelow` is the set of primes p < N and `Nat.primeCounting' N` their number.
`𝓞 F →+* ZMod p` is the type of ring homomorphisms from the ring of integers of F to Z/p; for p prime these are
the prime ideals of F of norm p (the kernels), so a sum over p of `Nat.card` of a set of such ρ counts pairs
(p, 𝔭). `(X ^ k - C a : F[X]).SplittingField` is F(ζ_k, a^(1/k)). The sum
`∑ T ∈ y.primesBelow.powerset, (-1) ^ #T / finrank (… ∏ q ∈ T, q)` is Σ μ(k)/[K_k : F] over the squarefree k all
of whose prime factors are < y. `Set.HasDensity S δ {p | p.Prime}` is natural density within the primes
(`ArtinPrimitiveRoots/Density.lean`, copied from google-deepmind/formal-conjectures), and `ArtinConstant` is A:

```lean
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)
```

### All CM fields

```lean
theorem cm_artin (F : Type) [Field F] [NumberField F] (a : F)
    (hF : ∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x))
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1)
    (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ : 𝓞 F →+* ZMod p //
          ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧ orderOf (ρ u * (ρ v)⁻¹) = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F →+* ZMod p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1
```

`hF` says that complex conjugation on F is induced by one field map, the same at every embedding (F is totally
real or CM; it is word for word the hypothesis `hconj` of the axiom CC). `ha`: |φ(a)| = 1 at every embedding.
`hnu`: a is not a root of unity. Under `ha` and `hnu` the field cannot be totally real (a = ±1 would follow), so
F is CM in every instance. The conjuncts say: (1) the number of pairs (p, ρ), p < N, at which a is a primitive root,
divided by π'(N), tends to δ, where a is a primitive root at ρ if a = u/v with u, v integers of F, ρ(v) ≠ 0 and
ρ(u)/ρ(v) of order p − 1; (2) the number of all pairs divided by π'(N) tends to 1, so δ is the density among the
primes of degree one of F; (3) δ is the inclusion-exclusion limit; (4), (5) Σ_q 1/[K_q : F] converges and
δ ≥ 1 − Σ_q 1/[K_q : F]; (6), (7) 0 ≤ δ ≤ 1.

```lean
/-- The hypotheses of the torus form: `F/F0` quadratic, `F0` real at every embedding, complex
conjugation on `F` independent of the embedding, `|φ(a)| = 1`, `a` not a root of unity. -/
structure CMData : Prop where
  deg : Module.finrank F0 F = 2
  real : ∀ (φ : F →+* ℂ) (x : F0), star (φ (algebraMap F0 F x)) = φ (algebraMap F0 F x)
  conj : ∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x)
  norm : ∀ φ : F →+* ℂ, ‖φ a‖ = 1
  nu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1

/-- The prime `ker ρ0` of `F0` has a prime of degree one of `F` above it. -/
def SplitsAt (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : Prop :=
  ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0

/-- `𝓞 F/𝔭𝓞 F` for `𝔭 = ker ρ0`. -/
abbrev Quo (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : Type :=
  𝓞 F ⧸ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))

/-- The residue of `a` in `𝓞 F/𝔭𝓞 F`: `u/v` for `a = u/v` with `v` a unit mod `𝔭𝓞 F`; `0` if there is
no such representation. -/
def resQ (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) : Quo F0 F p ρ0 :=
  if h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) then
    Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) h.choose *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))
        h.choose_spec.choose)
  else 0
```

```lean
theorem torus_artin (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F]
    (a : F) (h : CMData F0 F a) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          ¬ SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p + 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 (δ / 2)) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          ¬ SplitsAt F0 F p ρ0} : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F0 →+* ZMod p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1
```

`torus_artin` counts the primes ρ0 of degree one of F0. The first limit is the density of those at which the
residue of a in 𝓞_F/𝔭𝓞_F (𝔭 = ker ρ0) has order p − 1 (𝔭 split) or p + 1 (𝔭 not split); the second says that the
non-split ones among them have density δ/2; the third and fourth that the non-split primes have density 1/2 and all
primes of degree one density 1. The remaining conjuncts are those of `cm_artin`, with the same δ.

```lean
theorem root_artin_density (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (h1 : ∀ z : ℂ, aeval z f = 0 → ‖z‖ = 1) (hcyc : ∀ n : ℕ, n ≠ 0 → ¬ f ∣ X ^ n - 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
          (f.map (Int.castRingHom (ZMod p))).IsRoot r ∧ orderOf r = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
          (f.map (Int.castRingHom (ZMod p))).IsRoot r} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1)
```

Here only the polynomial f appears: f irreducible over Z, not constant, all complex roots of absolute value 1,
not dividing any X^n − 1. Such f are never monic (a monic one would be cyclotomic, by Kronecker's theorem); an
example is 5X² − 6X + 5, with roots (3 ± 4i)/5.

### The quadratic case in its classical forms

```lean
def vv (P Q : ℤ) : ℤ := P ^ 2 - 2 * Q

def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

def divPolyZ (P Q : ℤ) (k : ℕ) : ℤ[X] :=
  dickson 1 (Q ^ 2) k - C (vv P Q * Q ^ (k - 1))

def divPoly (P Q : ℤ) (k : ℕ) : ℚ[X] := (divPolyZ P Q k).map (Int.castRingHom ℚ)

abbrev TorusField (P Q : ℤ) (k : ℕ) : Type := (divPoly P Q k).SplittingField
```

```lean
theorem lucas_rank_artin (P Q : ℤ) (h1 : P ^ 2 < 4 * Q) (h2 : P ≠ 0) (h3 : P ^ 2 ≠ Q)
    (h4 : P ^ 2 ≠ 2 * Q) (h5 : P ^ 2 ≠ 3 * Q) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (TorusField P Q (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes => ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes, ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧
        (IsLeast {n : ℕ | 0 < n ∧ (p : ℤ) ∣ lucasU P Q n} (p - 1) ∨
          IsLeast {n : ℕ | 0 < n ∧ (p : ℤ) ∣ lucasU P Q n} (p + 1))} : Set ℕ).HasDensity δ
        {p | p.Prime}
```

```lean
theorem circle_rational_point_artin (x y : ℚ) (h : x ^ 2 + y ^ 2 = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c d : ℤ, c ≠ 0 ∧ d ≠ 0 ∧ c ^ 2 ≠ d ^ 2 ∧
      x = ((c ^ 2 - d ^ 2 : ℤ) : ℚ) / ((c ^ 2 + d ^ 2 : ℤ) : ℚ) ∧
      y = ((2 * c * d : ℤ) : ℚ) / ((c ^ 2 + d ^ 2 : ℤ) : ℚ) ∧
      ∃ δ : ℝ,
        Tendsto (fun N : ℕ => ∑ T ∈ N.primesBelow.powerset,
          (-1 : ℝ) ^ #T /
            (Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
        Summable (fun q : Nat.Primes =>
          ((Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹) ∧
        1 - ∑' q : Nat.Primes,
          ((Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹ ≤ δ ∧
        ({p : ℕ | p.Prime ∧ ∀ u v : ZMod p, u ^ 2 + v ^ 2 = 1 → ∃ j : ℕ,
          (!![((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
              -(((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹);
              ((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
              ((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹] :
            Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![u, -v; v, u]} : Set ℕ).HasDensity δ
          {p | p.Prime}
```

The other theorems of `LucasArtin/Final.lean` (`lucas_torus_artin`, `lucas_conic_artin`, `circle_point_artin`,
`lucas_split_artin`, `gauss_ratio_artin`) have the same shape; each carries its statement in a docstring.

### Closed forms

```lean
/-- The rotation by `P = (A/ℓ, B/ℓ)`, reduced modulo `p`. -/
def rot (m n : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(reA m n : ZMod p) * (ell m n : ZMod p)⁻¹, -((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹);
     (imB m n : ZMod p) * (ell m n : ZMod p)⁻¹, (reA m n : ZMod p) * (ell m n : ZMod p)⁻¹]

/-- The primes `p` for which `P` generates the group of `𝔽_p`-points of the circle. -/
def CircleSet (m n : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (rot m n p) = CircleArtin.circleCard p}

/-- The primes `p` such that `(m + n ι)/(m - n ι)` is a primitive root modulo `p`, for a square root
`ι` of `-1` modulo `p`. -/
def GaussSet (m n : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
    orderOf (((m : ZMod p) + (n : ZMod p) * ι) * ((m : ZMod p) - (n : ZMod p) * ι)⁻¹) = p - 1}

/-- The number of points of the circle `x² + y² = 1` over `𝔽_p`, `p` an odd prime
(see `CircleCardSpec`). -/
def circleCard (p : ℕ) : ℕ := if p % 4 = 1 then p - 1 else p + 1
```

(`reA m n = m² − n²`, `imB m n = 2mn`, `ell m n = m² + n²`.)

```lean
theorem pi_circle_closed (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    (PiArtin.CircleSet m n).HasDensity
      (ArtinConstant *
        (1 + 1 / (((m ^ 2 + n ^ 2 : ℤ) : ℝ) ^ 2 - ((m ^ 2 + n ^ 2 : ℤ) : ℝ) - 1)))
      {p | p.Prime}

theorem pi_gauss_closed (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    (PiArtin.GaussSet m n).HasDensity
      (ArtinConstant *
        (1 + 1 / (((m ^ 2 + n ^ 2 : ℤ) : ℝ) ^ 2 - ((m ^ 2 + n ^ 2 : ℤ) : ℝ) - 1)) / 2)
      {p | p.Prime}

theorem circle_three_five_closed' :
    ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 →
        ∃ j : ℕ, (!![3 * (5 : ZMod p)⁻¹, -(4 * (5 : ZMod p)⁻¹);
          4 * (5 : ZMod p)⁻¹, 3 * (5 : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ).HasDensity
      (20 / 19 * ArtinConstant) {p | p.Prime}

theorem gauss_three_five_closed :
    ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) = p - 1} : Set ℕ).HasDensity
      (10 / 19 * ArtinConstant) {p | p.Prime}
```

### Rank at least 31 (not about norm-one elements)

```lean
/-- `ℚ(ζ_k, ℓ^{1/k} : ℓ ∈ S)`, the splitting field of `∏_{ℓ ∈ S} (X^k - ℓ)`. -/
abbrev RadicalField (S : Finset ℕ) (k : ℕ) : Type :=
  (∏ ℓ ∈ S, (X ^ k - C (ℓ : ℚ)) : ℚ[X]).SplittingField

/-- The primes `p` such that every non-zero residue modulo `p` is a product of elements of `S`. -/
def GenSet (S : Finset ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∀ x : ZMod p, x ≠ 0 →
    x ∈ Submonoid.closure ((fun ℓ : ℕ => (ℓ : ZMod p)) '' (S : Set ℕ))}

theorem artin_rank31_unconditional (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hr : 31 ≤ S.card) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (RadicalField S (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      (GenSet S).HasDensity δ {p | p.Prime}
```

### What a reader should know about these statements

These points come from the pre-release check (unfolding every definition in the statements and trying to break
them). None of them is an error; each is a place where the Lean statement and the informal sentence differ.

- **Orders, not "generates".** Lean states `orderOf (residue) = p - 1` (or `p + 1`, or the number of points of the
  circle). That this means "a generates the group" uses standard facts that the reader supplies: for all but
  finitely many p the residue lies in the cyclic group in question, and that group has the stated order. For the
  circle and the conics, the forms "every point is a power of the given point" are proved in Lean
  (`circle_three_five_closed'`, `pi_circle_closed'`, `circle_point_artin`, `lucas_conic_artin`).
- **Lean's conventions for undefined values.** `orderOf x = 0` when x has infinite order or is 0; in `ZMod p`,
  `0⁻¹ = 0`; the residue is 0 by convention when a has no denominator prime to ρ. Each of these can occur only at
  the finitely many p dividing a denominator or a discriminant, and finitely many primes do not change a density.
  One visible effect: p = 2 belongs to the set of `gauss_three_five_closed` (in Z/2, ι = 1 and the order of 1 is
  1 = p − 1).
- **δ is pinned down, and can be 0.** In `cm_artin` and `torus_artin` the number δ is determined twice, as the
  limit of the counts and as the limit of the inclusion-exclusion sums. Nothing says δ > 0. If a is a square in F
  then δ = 0; for instance the point (−7/25, 24/25), the double of (3/5, 4/5), is covered by
  `circle_point_artin` with density 0. The lower bound 1 − Σ_q 1/[K_q : F] can be negative. The only positivity
  results are for (m + ni)/(m − ni) with m² + n² an odd prime (`PiArtin`: δ ≥ 1/24 and ≥ 1/12; `PiClosed`: the
  exact values).
- **What is counted.** `cm_artin` counts pairs (p, 𝔭) with 𝔭 a prime of F of norm p, relative to the number of
  rational primes; the second conjunct shows this is a density among the primes of degree one of F. It is not a
  statement about rational primes p unless [F : Q] = 2 (the `LucasArtin` and `PiClosed` theorems are about
  rational primes). `torus_artin` counts primes of degree one of F0 only.
- **Not vacuous.** The hypotheses of `cm_artin` and `torus_artin` are proved in Lean for two examples
  (`cmData_three_five`, `cmData_zeta_eight`, standard axioms only), and `CMArtin.TX_examples_apply` applies both
  theorems to them.
- **The prime number theorem is also taken from the axiom.** The proofs get the asymptotics of π'(N) from the
  case K = Q of the axiom (`CMArtin.CBD_primeCounting`), so even the normalisation depends on it. This costs
  nothing logically (the hypothesis contains RH) but it means no part of the density statements is axiom-free.

## What is assumed

File `CircleArtin/Upstream.lean`, namespace `LiteratureERH`, and file `RankArtin/Upstream.lean`:

```lean
-- CircleArtin/Upstream.lean, namespace LiteratureERH
axiom totallyReal_poleRemovedZeta
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0

axiom centralConj_poleRemovedZeta
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0

-- RankArtin/Upstream.lean, namespace RankArtin.Upstream
axiom dedekindZeta_ne_zero
    (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0
```

**The first two axioms** are the statements of the theorems `totallyReal_poleRemovedZeta` and
`centralConj_poleRemovedZeta` in `main.lean` of https://github.com/AxiomMath/erh-totally-real at commit
`c578e9b1b80b7d649bde82eb8f0ff02d176ae301` (29 Nov 2026; Hexagon 2611.01389, "The Extended Riemann Hypothesis for
Dedekind zeta functions of totally real fields"). `entireRayHeckeL K (normRayClassChar K 1)` is the entire function
(s − 1)·ζ_K(s); TR says it has no zero with Re s > 1/2 for K totally real, CC says the same for every number field
on which complex conjugation is one field map at all embeddings (the totally real and the CM fields). K = Q
satisfies both, so each axiom contains the Riemann hypothesis. The definitions they need are copied with them from
`lean/Lib/Analytic/HeckeHalfPlane.lean` (lines 27 to 344) of the same commit. The pre-release check compared the
two axiom statements with upstream token by token (identical) and the copied definitions with upstream (identical
up to the removed modifiers `public` and `@[expose] public`). Upstream elaborates its files with
`maxSynthPendingDepth = 3`; `CircleArtin/Upstream.lean` sets the same option before the copied code, so the axiom
statements are elaborated as upstream's are. The files `CircleArtin/W/TRRH.lean` and `CircleArtin/W/GZF.lean` turn
the axioms into "ζ_K has no zero with Re s > 1/2".

**What upstream assumes in turn.** Upstream proves the two theorems in Lean modulo three axioms of its own (file
`external.lean`): `External.averagedColmez` (the averaged Colmez formula: Yuan–Zhang; Andreatta–Goren–Howard–Madapusi),
`External.dasguptaKakde` (Dasgupta–Kakde) and `External.dkswDyadicUnits` (Dasgupta–Kakde–Silliman–Wang, an
unrefereed preprint). These are literature results stated in Lean and not proved there. The upstream repository is
a few days old, about 1.3 million lines, machine-written, and has not been refereed. If one of its three axioms
were transcribed wrongly, the theorems here would be conditional on an unproved or false statement.
Upstream's proof is not part of the default build. An import build against upstream compiled from source was run for this tree on 1 Dec 2026 and succeeded; in it every theorem above depends only on Lean's three axioms and upstream's three (see "Import build" under [How to check](#how-to-check)).

**The third axiom** (DZ) is used only by `RankArtin.artin_rank31` and `artin_rank32`. It is the statement of the
theorem `DedekindZetaZeroFree.dedekindZeta_ne_zero` of https://github.com/AxiomMath/DedekindZetaZeroFree at commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (Cureton–Thorner: no zero of any Dedekind zeta function with
Re s > 31/32), which that repository proves with no axioms beyond Lean's three. It is an axiom in the default
build only because compiling that proof takes hours; `RankArtin/Final31Import.lean` imports the theorem itself.
That build was run for this tree on 1 Dec 2026 and gives `'RankArtin.artin_rank31_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]` (see [How to check](#how-to-check)).

There is no other `axiom` declaration and no `sorry` in the repository.

## What is not proved

- **Rational primes for [F : Q] > 2.** Nothing is proved about the set of rational primes p such that a is a
  primitive root at every (or some) prime above p. The counting is over primes of degree one of F or of F0.
- **Positivity and the value of δ for general F.** No criterion for δ > 0, and no closed form δ = (rational)·A,
  except for (m + ni)/(m − ni) with m² + n² an odd prime. In particular for π of composite norm the density is
  proved to exist and to equal the series, but its value is not computed.
- **Rank ≥ 2.** Only one element a is treated. Subgroups generated by several norm-one elements, Frobenius
  conditions and near-primitive roots (index t > 1) are not done.
- **Error terms.** All theorems are limits without a rate.
- **Primes of higher degree, counting by norm**, and tori of dimension ≥ 2 over Q.
- **Anything outside CM fields.** Integers a (Hooley's case), units of real quadratic fields, Lucas sequences
  with positive discriminant such as Fibonacci, and the elliptic analogues remain conditional on GRH; their Kummer
  or division fields are not CM.
- **Upstream itself.** Axiom's theorem is assumed, not re-proved (see above for what was and was not rebuilt).

## Relation to the literature

Under GRH for the Kummer fields all of this is known, in greater generality and with more precision:

- C. Hooley, *On Artin's conjecture*, J. reine angew. Math. 225 (1967): the method, for integers a.
- H. W. Lenstra Jr., *On Artin's conjecture and Euclid's algorithm in global fields*, Invent. Math. 42 (1977),
  Theorem (3.1): a number field K, a finitely generated subgroup W of K^×, Frobenius conditions. `cm_artin` is the
  case W = ⟨a⟩ at primes of degree one, with GRH replaced by Axiom's theorem.
- H. Roskam, *Artin's primitive root conjecture for quadratic fields*, J. Théor. Nombres Bordeaux 14 (2002).
- Y.-M. J. Chen, *On primitive roots of one-dimensional tori*, J. Number Theory 93 (2002): the tori of
  `LucasArtin` under GRH, with a positivity criterion and the explicit constant; the closed form of `PiClosed` is
  his Theorem 2.2 at K = Q(i), as we read it.
- W. J. Palenstijn, *Radicals in arithmetic*, thesis, Leiden 2014, Theorem 6.4, §6.2 and Example 6.8: rank-one
  tori under GRH, with the remark that the division fields of a torus that is compact at infinity are real.
- C. Sanna, Ramanujan J. 63 (2024), Theorem 1.1: Lucas sequences under GRH, every index of appearance, with an
  error term; `lucas_rank_artin` is the case t = 1, D < 0, without the error term.
- P. E. Blanksby, J. H. Loxton, *A note on the characterization of CM-fields*, J. Austral. Math. Soc. Ser. A 26
  (1978): the criterion behind the one observation (|a| = 1 at every embedding).
- S. Pineda, Hexagon 2611.00956 (23 Nov 2026) and 2611.01069 (26 Nov 2026), §4.1 and Proposition 4.5: for
  norm-one subgroups of Q(i) of rank ≥ 2, with (3 + 4i)/5 = (2 + i)/(2 − i) among the generators, complex conjugation
  is central in the Galois group of the Kummer fields; his theorem needs rank ≥ 2 and he names rank one as an
  "Artin-type primitive-generation question". The present result is that rank-one case, conditional on
  Axiom's theorem.
- R. Gupta, M. R. Murty, *Primitive points on elliptic curves*, Compositio Math. 58 (1986): the bound for the
  primes at which a group has small order (the last range of the sieve).
- F. Pappalardi, *On the r-rank Artin conjecture*, Math. Comp. 66 (1997), and D. Cureton, J. Thorner
  (AxiomMath/DedekindZetaZeroFree): the rank ≥ 31 theorem of `RankArtin` is Pappalardi's remark with their
  half-plane.
- M. Bhargava, Hexagon 2610.00228 (Oct 2026): positive lower density of primes with a given primitive root, for
  integers a only, and not the exact density.
- Found in the novelty check below, nearest in content: Kimmel, Acta Arith. 216 (2024) (elements of relative
  norm one under GRH); Cera Da Conceição, arXiv:2604.20014, Lemma 10 (for negative discriminant complex conjugation
  acts as γ → γ⁻¹ on the Kummer fields; used for divisibility densities).

So the structural observation is in print in several places, and the theorem under GRH is Lenstra's. What is new
here is the combination with Axiom's theorem, and the Lean proof.

The claim is deliberately narrow. Exact densities of other kinds are known with no hypothesis at all: Hasse
(1966; the primes p for which 2 has even order, 17/24), Lagarias (1985; the primes dividing a Lucas number, 2/3),
Bilharz (1937) with Weil's theorem (Artin's conjecture over function fields), and P. Sgobba (arXiv:2508.08996, 2025;
the primes of a number field at which the index of a finitely generated group lies in a set S, under convergence
conditions on series attached to S, as his abstract states them). Unconditional exact densities of
those kinds exist; this repository does not add one, because its result assumes Axiom's theorem.

## Novelty check

Checked on 1 December 2026, 03:59 to 04:20 UTC, for an Artin-type primitive-root density for norm-one elements,
circle points or Lucas sequences with complex roots that does not assume GRH for the Kummer fields. **Result: no
prior or concurrent statement found as of 2026-12-01 04:20 UTC.**

- arXiv math.NT: the listing of Monday 30 Nov (57 new) and the catch-up page for Tuesday 1 Dec as far as it was
  posted (94 entries seen, ids up to 2611.40033; the regular Tuesday listing was not yet out at 04:20 UTC); the
  newest 200 math.NT records and 36 keyword and author queries through the arXiv API. Nothing on the subject.
- hexagonmath.org: all 201 works published since 29 Nov 18:00 UTC, up to 2612.00047 (04:16 UTC), and 18 keyword
  queries. Nothing. Pineda's two preprints and Axiom's are still at version 1.
- GitHub: the AxiomMath organisation (erh-totally-real is still one commit; its 12 forks are unchanged), lsernau,
  and 41 repository, code, issue and commit searches. No Artin, torus or Lucas corollary. Nearest:
  textureai/clocks-of-1-over-ell (30 Nov), which remarks that Axiom's theorem does not reach the integer base 2
  because Q(ζ_p, 2^(1/p)) has no central complex conjugation; the negative half of the same observation.
- Lean Zulip (the Riemann Hypothesis channel to 1 Dec 01:57 UTC) and the rh-polymath Zulip (to 03:58 UTC),
  MathOverflow and Mathematics Stack Exchange (number-theory tags to 1 Dec 03:39 UTC), Axiom's announcement on X,
  Reddit and Hacker News threads on Axiom's theorem, several blogs. Nothing.
- Re-check of arXiv only, 1 Dec 07:58 UTC: the math.NT page of new listings still showed Monday 30 Nov; the newest
  300 math.NT records of the arXiv API (submitted up to 30 Nov 17:01 UTC) and one keyword query. Nothing.
- Not searchable: replies and quotes on X, Google Scholar, MathSciNet, zbMATH, private work. The first arXiv
  listing that can contain reactions to Axiom's theorem (Tuesday 1 Dec) was only partly visible. The deduction is
  short, and Pineda's §4.1 points at it, so others may make it at any time.

## Numerics

Counts of primes p ≤ 10^8 (π(10^8) = 5,761,455) by an independent C program ([paper/counts.c](paper/counts.c)),
written for the pre-release check; evidence, not proof.

| point | circle count | proportion | closed form | p ≡ 1 mod 4 and primitive root | proportion | closed form |
|---|---|---|---|---|---|---|
| (3/5, 4/5) | 2,268,036 | 0.393657 | (20/19)·A = 0.393638 | 1,134,507 | 0.196913 | (10/19)·A = 0.196819 |
| (5/13, 12/13) | 2,169,099 | 0.376485 | (156/155)·A = 0.376368 | 1,084,486 | 0.188231 | 0.188184 |
| (15/17, 8/17) | 2,162,832 | 0.375397 | (272/271)·A = 0.375336 | 1,081,809 | 0.187767 | 0.187668 |
| (21/29, 20/29) | 2,157,851 | 0.374532 | (812/811)·A = 0.374417 | 1,079,503 | 0.187366 | 0.187208 |
| (−7/25, 24/25) | 0 | 0 | δ = 0 | 0 | 0 | 0 |

One standard deviation of such a proportion is about 0.0002; all differences are below one. For p < 400 the sets
were also evaluated literally from the Lean definitions, with Lean's conventions, and agree with the program at
every prime it counts (it skips p = 2 and p | ℓ). For fields of degree > 2 no value of δ is proved, so there is
nothing to compare a count with.

## How to check

Versions: Lean `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
DedekindZetaZeroFree `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (the pins of upstream's own manifest).

```
lake exe cache get        # Mathlib's compiled files
lake build                # the seven libraries, and the modules of DedekindZetaZeroFree they import, from source
for t in RankArtin CircleArtin PiArtin LucasArtin PiClosed CMArtin; do lake env lean $t/AxiomsCheck.lean; done
```

**Clean build** (1 Dec 2026, from an empty directory, 8 vCPU, 32 GB): `lake build` exit 0 in 956 s, `Build completed successfully (18831 jobs)`, no line mentioning an error, no `sorry` warning; 235 of the 242 modules of the seven directories have compiled files, the other seven being the six `AxiomsCheck.lean` files (run by the loop above) and `RankArtin/Final31Import.lean` (below).

Output of the six `AxiomsCheck.lean` files in that build, unedited:

```
=== axioms (lake env lean RankArtin/AxiomsCheck.lean)
'RankArtin.artin_rank_of_zeroFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankArtin.artin_rank31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RankArtin.Upstream.dedekindZeta_ne_zero]
'RankArtin.artin_rank32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RankArtin.Upstream.dedekindZeta_ne_zero]
exit 0
=== axioms (lake env lean CircleArtin/AxiomsCheck.lean)
'CircleArtin.circle_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'CircleArtin.circle_artin'' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'CircleArtin.circleCardSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CircleArtin.gauss_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'LiteratureERH.totallyReal_poleRemovedZeta' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'LiteratureERH.centralConj_poleRemovedZeta' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
exit 0
=== axioms (lake env lean PiArtin/AxiomsCheck.lean)
'PiArtin.pi_artin' depends on axioms: [propext, Classical.choice, LiteratureERH.centralConj_poleRemovedZeta, Quot.sound]
'PiArtin.pi_circle_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
exit 0
=== axioms (lake env lean LucasArtin/AxiomsCheck.lean)
'LucasArtin.lucas_torus_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'LucasArtin.lucas_conic_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'LucasArtin.lucas_rank_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'LucasArtin.lucas_split_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'LucasArtin.circle_point_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'LucasArtin.circle_rational_point_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'LucasArtin.gauss_ratio_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
exit 0
=== axioms (lake env lean PiClosed/AxiomsCheck.lean)
'PiClosed.pi_circle_closed' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'PiClosed.pi_circle_closed'' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'PiClosed.pi_gauss_closed' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'PiClosed.pi_gauss_closed'' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'PiClosed.circle_three_five_closed' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'PiClosed.circle_three_five_closed'' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'PiClosed.gauss_two_one_closed' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'PiClosed.gauss_three_five_closed' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
exit 0
=== axioms (lake env lean CMArtin/AxiomsCheck.lean)
'CMArtin.cm_artin' depends on axioms: [propext, Classical.choice, LiteratureERH.centralConj_poleRemovedZeta, Quot.sound]
'CMArtin.idx_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CMArtin.root_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'CMArtin.root_artin_density' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'CMArtin.torus_artin' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'CMArtin.cm_artin_isCMField' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'CMArtin.torus_artin_isCMField' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
'CMArtin.cmData_three_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'CMArtin.cmData_zeta_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'CMArtin.TX_examples_apply' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.centralConj_poleRemovedZeta,
 Quot.sound]
exit 0
```

(The last two lines of the `CircleArtin` block print the two axioms themselves.) A text search of all `.lean` files
for `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `ofReduceBool`, `@[extern`
finds the three axiom declarations above and two comment lines, nothing else.

**Kernel replay.** After the clean build, `leanchecker` (the kernel re-checker shipped with Lean 4.36.0) was run on each of the 235 compiled modules, one module per process (`lake env leanchecker <Module>`, with `ulimit -s unlimited`): all 235 ended with exit code 0. Every declaration of this repository is in one of them. The six root files (`CMArtin.lean` etc.) contain only import lines; on their names the tool ended with a segmentation fault (exit 139, no output). The cause was not determined (a two-file test project with an imports-only root file replays with exit 0, and the tool is known to crash on Lean 4.36.0 when one process replays many modules); it is a crash of the tool, not a rejection by the kernel, and those six files declare nothing. The replay covers the modules of this repository only, not Mathlib or DedekindZetaZeroFree.

**Import build** (the two axioms replaced by upstream's own proofs). The import build compiles erh-totally-real at `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` from source, adds the seven libraries of this repository to its lakefile (in a directory `ours/` of the upstream checkout; upstream's manifest unchanged), and replaces `CircleArtin/Upstream.lean` by a file that imports upstream's `main` instead of copying the definitions and stating the two axioms. The kernel then checks every theorem here against upstream's own proofs. Run for this tree on 1 Dec 2026 (16 vCPU, 128 GB of memory, `vm.max_map_count` raised; same tree hash as below; `RankArtin/Final31Import.lean` left out, it is the next paragraph): `lake build` exit 0 after 13619 s, `Build completed successfully (34980 jobs)`, no error line. In that build the two statements are theorems, and all 29 theorems that depend on CC or TR in the default build depend on

```
[propext, Classical.choice, External.averagedColmez, External.dasguptaKakde, External.dkswDyadicUnits, Quot.sound]
```

and on nothing else; the five theorems with S only and the two rank theorems with DZ are as in the default build. This shows that the two copied statements are exactly what upstream proves, and that nothing here depends on the copy. It does not check upstream's three axioms against the papers they come from.

<details>
<summary>Output of the six AxiomsCheck files in the import build, unedited</summary>

```
=== axioms (lake env lean ours/RankArtin/AxiomsCheck.lean)
'RankArtin.artin_rank_of_zeroFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankArtin.artin_rank31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RankArtin.Upstream.dedekindZeta_ne_zero]
'RankArtin.artin_rank32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RankArtin.Upstream.dedekindZeta_ne_zero]
=== axioms (lake env lean ours/CircleArtin/AxiomsCheck.lean)
'CircleArtin.circle_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CircleArtin.circle_artin'' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CircleArtin.circleCardSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CircleArtin.gauss_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LiteratureERH.totallyReal_poleRemovedZeta' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LiteratureERH.centralConj_poleRemovedZeta' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
=== axioms (lake env lean ours/PiArtin/AxiomsCheck.lean)
'PiArtin.pi_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiArtin.pi_circle_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
=== axioms (lake env lean ours/LucasArtin/AxiomsCheck.lean)
'LucasArtin.lucas_torus_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LucasArtin.lucas_conic_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LucasArtin.lucas_rank_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LucasArtin.lucas_split_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LucasArtin.circle_point_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LucasArtin.circle_rational_point_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'LucasArtin.gauss_ratio_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
=== axioms (lake env lean ours/PiClosed/AxiomsCheck.lean)
'PiClosed.pi_circle_closed' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.pi_circle_closed'' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.pi_gauss_closed' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.pi_gauss_closed'' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.circle_three_five_closed' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.circle_three_five_closed'' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.gauss_two_one_closed' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'PiClosed.gauss_three_five_closed' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
=== axioms (lake env lean ours/CMArtin/AxiomsCheck.lean)
'CMArtin.cm_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CMArtin.idx_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CMArtin.root_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CMArtin.root_artin_density' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CMArtin.torus_artin' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CMArtin.cm_artin_isCMField' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CMArtin.torus_artin_isCMField' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
'CMArtin.cmData_three_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'CMArtin.cmData_zeta_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'CMArtin.TX_examples_apply' depends on axioms: [propext,
 Classical.choice,
 External.averagedColmez,
 External.dasguptaKakde,
 External.dkswDyadicUnits,
 Quot.sound]
```

</details>

**Rank 31 from source.** `lake build RankArtin.Final31Import` compiles DedekindZetaZeroFree from source (it needs `vm.max_map_count` raised, e.g. to 1048576) and then prints the axioms. Run for this tree on 1 Dec 2026 (16 vCPU, 128 GB; same tree hash as below): `lake build DedekindZetaZeroFree.Main RankArtin.Final31` exit 0 after 5689 s (29385 jobs), then `lake build RankArtin.Final31Import` exit 0 (29387 jobs), with the output

```
info: RankArtin/Final31Import.lean:52:0: 'DedekindZetaZeroFree.dedekindZeta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: RankArtin/Final31Import.lean:53:0: 'RankArtin.artin_rank31_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same file checks that the axiom DZ of the default build has exactly the type of the imported theorem.

**Identity of the tree.** The builds above print the SHA-256 of the sorted list of SHA-256 hashes of all
`.lean` files, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`:
`fbc0cb5be751e3cd109fe1a77fca80591063fa960769d9042f3688cca28d7e75`. To recompute:

```
find . -type f \( -name '*.lean' -o -name 'lakefile.toml' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) \
  -not -path './.lake/*' | sort | xargs sha256sum | sha256sum
```

## Layout

| directory | files | lines | contents |
|---|---|---|---|
| `CMArtin/` | 50 | 9673 | all CM fields: `Final.lean`, `FinalT.lean` (torus form), `Example.lean`, `Interfaces*.lean`, `W/` (the pieces) |
| `LucasArtin/` | 38 | 7134 | the quadratic case: Lucas sequences, conics, circle points |
| `PiClosed/` | 10 | 1588 | exact degrees and the closed forms |
| `PiArtin/` | 32 | 5507 | (m + ni)/(m − ni) with m² + n² an odd prime: existence and lower bounds |
| `CircleArtin/` | 41 | 6495 | the case (3 + 4i)/5; `Upstream.lean` with the two axioms and the copied definitions |
| `RankArtin/` | 33 | 4506 | the analytic input for arbitrary number fields from a zero-free half-plane; the sieve; the rank theorems |
| `ArtinPrimitiveRoots/` | 38 | 7951 | the 38 files of the companion repository that the other libraries import, unchanged (density definitions, Artin's constant, the ported explicit formula, Brun–Titchmarsh, Euler products) |

Each library has a root file (`CMArtin.lean` etc.) and an `AxiomsCheck.lean`. `ArtinPrimitiveRoots/` has no root
file here: its main theorems (Hooley's theorem for integers under GRH) are in the companion repository, and a
comment in `ArtinPrimitiveRoots/Statement.lean` that mentions `Hooley.lean` refers to a file there.
`RankArtin/Final31Import.lean` is not in the default build (it compiles all of DedekindZetaZeroFree).
[paper/note.md](paper/note.md) is the write-up and [paper/counts.c](paper/counts.c) the counting program.

## Licence

Apache License 2.0 ([LICENSE](LICENSE)). Copyright 2026 Touko Ursin. Parts are ported or copied from other
Apache-2.0 works; [NOTICE](NOTICE) lists each source, its commit and its notices, and the header of every such
file names the source and the changes.
