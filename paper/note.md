# Artin's primitive root conjecture for norm-one elements of CM fields

A note on the Lean 4 development in this repository. 1 December 2026.

Everything in sections 1 to 4 is conditional only on Axiom's theorem of 29 Nov 2026 (RH for Dedekind zeta of CM
and totally real fields), which itself contains RH and rests on three literature results taken as axioms, one an
unrefereed preprint. We call this hypothesis (H). The statements below are theorems of the form "(H) implies ...";
in Lean, (H) is two axioms (README, "What is assumed").

This is a short note. The result is a corollary of (H) and of the method of Hooley (1967) as generalised by Lenstra
(1977); the one new remark is in section 2. The Lean kernel has checked the proofs; no human mathematician has
refereed the statements or this text.

## 1. Statements

Notation. A CM field is a totally complex quadratic extension F of a totally real number field F0. For a number field
F, a *prime of degree one above p* is a ring homomorphism ρ : O_F → Z/p (its kernel is a prime ideal of norm p). For a
in F, the *residue* of a at ρ is ρ(u)/ρ(v) for any u, v in O_F with a = u/v and ρ(v) ≠ 0. π'(N) is the number of
primes p < N. A is Artin's constant, the product of 1 − 1/(p(p − 1)) over all primes p; A = 0.3739558136...

For a in F and k ≥ 1 let K_k = F(ζ_k, a^(1/k)), the splitting field of X^k − a over F, and

    δ(F, a) = lim_{y → ∞} Σ_{k | ∏_{q < y} q} μ(k) / [K_k : F].

**Theorem 1** (`CMArtin.cm_artin`). Assume (H). Let F be a CM field and a in F with |φ(a)| = 1 for every embedding
φ : F → C, a not a root of unity. Then the limit δ = δ(F, a) exists, 0 ≤ δ ≤ 1, the series Σ_q 1/[K_q : F] over the
primes q converges, δ ≥ 1 − Σ_q 1/[K_q : F], and

    #{(p, ρ) : p < N, ρ of degree one above p, the residue of a at ρ has order p − 1} / π'(N) → δ    (N → ∞).

The number of all pairs (p, ρ) with p < N is asymptotic to π'(N), so δ is the natural density, among the primes of
degree one of F, of those at which a is a primitive root.

**Theorem 2** (`CMArtin.torus_artin`). Assume (H). With F, F0, a as above, count the primes ρ0 of degree one of F0.
The residue of a in O_F/𝔭O_F, 𝔭 = ker ρ0, lies in the group of elements of norm one, which for large p is cyclic of
order p − 1 if 𝔭 splits in F and of order p + 1 if 𝔭 is inert. The pairs (p, ρ0), p < N, at which the residue has
this order, divided by π'(N), tend to the same δ; the inert ones among them tend to δ/2; all inert pairs tend to 1/2.

**Corollary 3** (library `LucasArtin`). Assume (H). Let P, Q be integers with D = P² − 4Q < 0 and P² not in
{0, Q, 2Q, 3Q}, and U_n the Lucas sequence U_0 = 0, U_1 = 1, U_{n+2} = P U_{n+1} − Q U_n. The primes p whose rank of
appearance (the least n > 0 with p | U_n) is p − 1 or p + 1 have a natural density (`lucas_rank_artin`); it is the
density of the primes at which the point of α/β generates the group of F_p-points of the conic x² − D y² = 1
(`lucas_conic_artin`, `lucas_torus_artin`). In particular every rational point (x, y) of the circle x² + y² = 1 other
than (±1, 0), (0, ±1) generates the group of points of the circle modulo p for a set of primes p that has a natural
density (`circle_rational_point_artin`). In each case the density is the inclusion-exclusion limit over explicit
fields, as in Theorem 1.

**Theorem 4** (`PiClosed.pi_circle_closed`, `pi_gauss_closed`). Assume (H). Let m, n be integers with ℓ = m² + n²
an odd prime. The primes p at which the point ((m² − n²)/ℓ, 2mn/ℓ) generates the circle modulo p have natural density

    A · (1 + 1/(ℓ² − ℓ − 1)),

and the primes p at which −1 is a square and (m + ni)/(m − ni) is a primitive root have half that density. For
(3/5, 4/5) and (3 + 4i)/5 these are (20/19)·A = 0.39364 and (10/19)·A = 0.19682
(`circle_three_five_closed`, `gauss_three_five_closed`).

What the theorems do not say. δ can be 0: if a is a square in F it is never a generator for large p (for example the
point (−7/25, 24/25), the double of (3/5, 4/5)). No criterion for δ > 0 and no closed form is proved except in
Theorem 4. The primes are counted as degree-one primes of F (Theorem 1) or of F0 (Theorem 2); for [F : Q] > 2 there
is no statement about rational primes. There is no error term. Only one element a is treated (rank one).

## 2. The one observation

Hooley's proof of Artin's conjecture needs the Riemann hypothesis for the Dedekind zeta functions of the Kummer
fields K_k. For a rational number a these fields are neither totally real nor CM once k ≥ 3: complex conjugation
does not commute with the automorphism a^(1/k) → ζ_k a^(1/k). So Axiom's theorem says nothing about them.

**Lemma** (`CMArtin.kumCentralConj`). Let F be a number field on which complex conjugation is the same automorphism c
under every embedding (F totally real or CM), and a in F with |φ(a)| = 1 for every embedding φ. Then for every k ≥ 1
complex conjugation is the same automorphism of K_k under every embedding of K_k.

Proof. K_k is generated over F by the roots w of X^k − a. For an embedding ψ of K_k, |ψ(w)|^k = |ψ(a)| = 1, so the
complex conjugate of ψ(w) is ψ(w)^(−1) = ψ(w^(−1)); and the complex conjugate of ψ(x) is ψ(c x) for x in F. So ψ(K_k)
is stable under complex conjugation, and τ_ψ = ψ^(−1) ∘ conj ∘ ψ is an automorphism of K_k that is c on F and sends
each root w to w^(−1). These two properties determine it, so τ_ψ does not depend on ψ. ∎

Hence each K_k is a CM field (it contains F, so it is not totally real), its maximal real subfield M_k is totally
real, and (H) applies to both. That |a| = 1 at all embeddings is the right condition is the criterion of Blanksby
and Loxton (1978). For one-dimensional tori the fact that the division fields are real is in Palenstijn's thesis
(2014, §6.2 and Example 6.8); for Lucas sequences the central involution is in Sanna (2024); for the group
generated by (3 + 4i)/5 it is Proposition 4.5 of Pineda's preprint (Hexagon 2611.01069, 26 Nov 2026), whose §4.1
calls the rank-one case an "Artin-type primitive-generation question". What is added here is the conclusion: with
Axiom's theorem of 29 Nov 2026 in place of GRH, the conditional theorems of Lenstra (1977, Theorem 3.1), Roskam
(2002), Chen (2002) and Sanna (2024) hold for such a, in the form stated in section 1, without assuming GRH for the
Kummer fields.

## 3. Proof sketch, keyed to the Lean names

All names are in the namespace `CMArtin` unless a namespace is given; the files are in `CMArtin/W/`.

**Step 1: the fields K_k.** `kumGalois`: K_k/F is Galois. `kumRoots`: K_k = F(w, ζ) with w^k = a and ζ a primitive
k-th root of unity. `kumCentralConj`: the lemma above. `kumDegreeLower`: there is c > 0 with
[K_q : F] ≥ q(q − 1)/c for all primes q (here a is not a root of unity). `denomCoprime`, `kumDifferent`,
`kumDiscBound`: log |d_{K_q}| ≤ C·[K_q : Q]·log q, for an a that need not be integral.

**Step 2: the splitting criterion as a count.** For a prime ρ of degree one of F above p, outside finitely many p,
the primes of degree one of K_k above ρ are either none or exactly [K_k : F], and the second case holds exactly when
k | p − 1 and the residue of a is a k-th power, that is, when k divides the index of the residue in F_p^×
(`fibreNonempty`, `fibreTorsor`, `fibreCount`). Summing over ρ: #Hom(O_{K_k}, Z/p) = [K_k : F] · #{ρ : k | idx ρ}
(`homCountKum`).

**Step 3: the analytic input.** `CircleArtin.centralConjZeroFree` is the only place where the axiom enters: for a
number field K with a central complex conjugation, ζ_K has no zero with real part > 1/2. From it, by the explicit
formula (`RankArtin.quasiSmoothed`, ported from the sources named in NOTICE), follow the prime ideal theorem for
primes of degree one, `homThetaAsymp`, and the uniform bound `homThetaUpper`:
θ_K(N) ≤ A·N + C·√N·log²N·(log |d_K| + [K : Q]) with A, C independent of K. The prime number theorem itself is
taken from the same source (the case K = Q, `CBD_primeCounting`).

**Step 4: densities for a fixed k and bounds for a single q.** `pairBridgeDensity`: for squarefree k the pairs (p, ρ)
with k | idx ρ have density 1/[K_k : F]. `pairBridgeUpper`: for a prime q the number of pairs with q | idx ρ, p < N,
is at most (A·N/(q(q − 1)) + C·√N·log³N)/log N. `pairOrderBound`: the pairs at which the residue has order at most z
number at most c·(z² + 1).

**Step 5: Hooley's sieve in four ranges** (`pairSieveDensity`, for pairs instead of primes). Primes q < y by
inclusion-exclusion with Step 4; y ≤ q ≤ √N/log⁵N by the single-q bound; √N/log⁵N < q ≤ √N·log N by the
Brun–Titchmarsh inequality (`Artin.weakBrunTitchmarsh`, `RankArtin.middleFromBT5`); larger q by `pairOrderBound`.
The limit of the inclusion-exclusion sums exists because Σ_q 1/[K_q : F] converges (`RankArtin.primeSeriesBound`
with Step 1).

**Step 6: assembly.** `idx_eq_one_iff` translates "index 1" into the order condition of the statement, and
`cm_artin` (file `CMArtin/Final.lean`) collects the pieces. `root_artin` and `root_artin_density` restate it for
F = Q(a) through the roots modulo p of the minimal polynomial f of a (`polyField`, `polyHomRoots`). These two
statements have content only for non-monic f (a monic irreducible f with all roots on the unit circle is cyclotomic,
by Kronecker's theorem), for example f = 5X² − 6X + 5.

**Theorem 2.** At a split prime of F0 there are two primes of F above it and a has the same index at both
(`SplitLemmas`, `SplitHalf`), so the split half follows from Theorem 1. At an inert prime the p-th power map on
O_F/𝔭O_F is complex conjugation, so the residue of a has order dividing p + 1 (`InertLemmas`). The fields are now
the totally real fields M_k (`MKum`), with [M_k : F0] = [K_k : F] (`MKumFacts`): outside finitely many p, a prime ρ0
of F0 has a prime of degree one of M_k above it exactly when k divides the index of a at ρ0, split or inert
(`FibreMIf`, `FibreMOnlyIf`, `HomCountM`). The same sieve then gives δ/2 for the inert primes (`InertMain`), and
`torus_artin` (`CMArtin/FinalT.lean`) adds the two halves.

**Corollary 3** is the case F = Q(√D), written out for matrices, conics and Lucas sequences
(`LucasArtin/Final.lean`); the fields are given as splitting fields over Q of explicit polynomials (`TorusField`,
`CMField`).

**Theorem 4** computes the degrees. For ℓ = m² + n² an odd prime and k squarefree, [K_k : Q] = 2·k·φ(k)/ε and
[M_k : Q] = k·φ(k)/ε, where ε = 2 if 2ℓ divides k and ε = 1 otherwise (`GaussDegreeExact`, `CircleDegreeExact` in
`PiClosed/Interfaces.lean`). The inclusion-exclusion limit is then

    Σ_k μ(k)·ε_k/(k·φ(k)) = A + (1/2)·(1/(ℓ(ℓ − 1)))·∏_{q ∤ 2ℓ} (1 − 1/(q(q − 1))) = A·(1 + 1/(ℓ² − ℓ − 1))

(`HooleyValue`, `CircleLevelLimit`, `GaussLevelLimit`).

## 4. Numerical check

Counts of primes p ≤ 10^8 (π(10^8) = 5,761,455), by a C program written for this check (`paper/counts.c`), which
shares no code with the Lean development. "Circle": p ∤ 2L and (A/L, B/L) generates the circle modulo p. "Split":
those of them with p ≡ 1 mod 4, where the condition is that (A + Bi)/L is a primitive root modulo p. The standard
deviation of such a proportion over 5.76 million primes is about 0.0002.

| point (A/L, B/L) | a | circle count | proportion | predicted | split count | proportion | predicted |
|---|---|---|---|---|---|---|---|
| (3/5, 4/5) | (2 + i)/(2 − i) | 2,268,036 | 0.393657 | (20/19)·A = 0.393638 | 1,134,507 | 0.196913 | 0.196819 |
| (5/13, 12/13) | (3 + 2i)/(3 − 2i) | 2,169,099 | 0.376485 | (156/155)·A = 0.376368 | 1,084,486 | 0.188231 | 0.188184 |
| (15/17, 8/17) | (4 + i)/(4 − i) | 2,162,832 | 0.375397 | (272/271)·A = 0.375336 | 1,081,809 | 0.187767 | 0.187668 |
| (21/29, 20/29) | (5 + 2i)/(5 − 2i) | 2,157,851 | 0.374532 | (812/811)·A = 0.374417 | 1,079,503 | 0.187366 | 0.187208 |
| (−7/25, 24/25) | ((2 + i)/(2 − i))² | 0 | 0 | 0 | 0 | 0 | 0 |

The last row is a case with δ = 0. For p < 400 the sets were also computed literally from the Lean definitions
(with Lean's conventions 0⁻¹ = 0 and "order 0" for elements of infinite order) and agree with the program at every
prime it counts; the conventions matter only at p = 2, which belongs to the Lean set of `gauss_three_five_closed`
and is not counted in the table. This is evidence for the closed forms, not a proof of anything.

## 5. Credits

- C. Hooley, On Artin's conjecture, J. reine angew. Math. 225 (1967): the method.
- H. W. Lenstra Jr., On Artin's conjecture and Euclid's algorithm in global fields, Invent. Math. 42 (1977):
  the general conditional theorem (Theorem 3.1), of which Theorem 1 is a case with GRH replaced by (H).
- P. E. Blanksby, J. H. Loxton, A note on the characterization of CM-fields, J. Austral. Math. Soc. Ser. A 26 (1978).
- H. Roskam, Artin's primitive root conjecture for quadratic fields, J. Théor. Nombres Bordeaux 14 (2002).
- Y.-M. J. Chen, On primitive roots of one-dimensional tori, J. Number Theory 93 (2002): the quadratic case under
  GRH, with the closed form of Theorem 4 (his Theorem 2.2).
- W. J. Palenstijn, Radicals in arithmetic, thesis, Leiden 2014, §6.2 and Example 6.8.
- C. Sanna, Ramanujan J. 63 (2024), Theorem 1.1: Lucas sequences under GRH, with an error term and every index.
- S. Pineda, Hexagon 2611.00956 and 2611.01069 (November 2026), §4.1 and Proposition 4.5.
- R. Gupta, M. R. Murty, Primitive points on elliptic curves, Compositio Math. 58 (1986): the bound for the primes
  at which a group has small order. F. Pappalardi, On the r-rank Artin conjecture, Math. Comp. 66 (1997), and
  D. Cureton, J. Thorner (zero-free half-plane Re s > 31/32, AxiomMath/DedekindZetaZeroFree): the rank ≥ 31
  theorem of the library `RankArtin`, which is not about norm-one elements.
- M. Bhargava, Hexagon 2610.00228 (October 2026): positive lower density for integers a; integers only.
- The hypothesis (H): AxiomMath/erh-totally-real, Hexagon 2611.01389 (29 November 2026).
- Exact densities of other kinds that need no hypothesis exist: H. Hasse (1966; the primes p with ord_p(2) even,
  17/24), J. Lagarias (1985; the primes dividing a Lucas number, 2/3), H. Bilharz (1937) with Weil's theorem
  (function fields).

The Lean sources that this development ports or copies are listed in the file NOTICE.
