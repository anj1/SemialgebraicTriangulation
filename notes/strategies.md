# Research directions for the torsion and homotopy-model targets

Status key: **[Lean]** checked in this repository, **[math]** argued here
on paper and not formalized, **[open]** not known to us.
We have not checked any of these results for novelty against the literature.

---

## 1. Smooth hypersurface reduction [Lean, conditional on neighbourhood retracts]

**Formalized.** `compactSmoothTorsion_iff_torsion`: given
`NeighborhoodRetracts`, `SinglyExpTorsion ↔ SinglyExpCompactSmoothTorsion`.
The latter is torsion for whole compact smooth hypersurfaces `{G = 0}`. The
only hypothesis is qualitative and classically true. See
`Triang/CompactSmoothReduction.lean`.

The perturbation `P = F_ε − η∑xᵢ^m`, with `m > deg F_ε` even, does three
jobs. It makes the critical points of `P` a power system, so there are at
most `(m−1)^k` of them (`PowerSystem.count`). That removes semialgebraic
Sard. It also makes `{P ≥ 0}` bounded, so all of `{y² = P − δ}` is compact.
Finally, the doubled piece is clopen in that hypersurface, which gives a
retraction. The earlier version
`smoothTorsion_implies_torsion` (`Triang/SmoothReduction.lean`) assumes
`FiniteCriticalValues` and targets clopen pieces. See §1.3 for unions
(`basicTorsion_implies_torsion`). The paper argument below is kept for
reference.

Let `S = {p_1 ≥ 0, …, p_s ≥ 0} ⊆ ℝ^k` be bounded, `deg p_i ≤ d`, and add
`p_0 = R² − |x|²`, which is redundant for `R` large. For `ε > 0` put
`F_ε = ∏_{i=0}^{s} (p_i + ε)`, of degree at most `sd + 2`, and

    M = M_{ε,δ} = {p_i + ε ≥ 0 ∀ i,  F_ε ≥ δ}.

**Claim.** For suitable `0 < δ ≪ ε`, `Tor H_i(S;ℤ)` embeds in `Tor H_i(DM;ℤ)`
for every `i`. Here `DM` is a union of compact connected components of the
smooth hypersurface `Z(y² − F_ε(x) + δ) ⊆ ℝ^{k+1}`. In fact `H_i(S)` is a
direct summand of `H_i(DM)`.

Checks of each step:

1. *`S ⊆ M`.* On `S` every factor is `≥ ε`, so `F_ε ≥ ε^{s+1}`. It suffices
   to take `δ < ε^{s+1}`.
2. *`M ⊆ U` for a retracting neighbourhood `U` of `S`.* `M ⊆ S_ε := {p_i ≥ −ε ∀i}`.
   The `S_ε` are compact (because of `p_0`), decrease, and intersect in `S`.
   So `S_ε ⊆ U` for small `ε`. Compact semialgebraic sets are neighbourhood
   retracts (they are triangulable ENRs). Then `S → M → U → S` is the
   identity, which makes `H_i(S)` a direct summand of `H_i(M)`.
3. *`M` is a compact smooth manifold with boundary.* On `M` every factor is
   in fact `> 0`, because the product is `≥ δ > 0`. The sign vector of the
   factors is locally constant on `{F_ε > 0}`, so `M` is a union of connected
   components of `{F_ε ≥ δ}`. Semialgebraic Sard gives finitely many critical
   values of `F_ε`. For every other `δ`, `M` is a smooth manifold with boundary
   `M ∩ F_ε^{-1}(δ)`.
4. *The double is a smooth algebraic hypersurface piece.* Let
   `G(x,y) = y² − F_ε(x) + δ`. Then `∇G = (−∇F_ε, 2y)` vanishes only where
   `y = 0` and `F_ε = δ`, `∇F_ε = 0`. Those points are excluded because `δ` is
   a regular value. The set `DM = Z(G) ∩ (M × ℝ)` equals
   `Z(G) ∩ ({p_i + ε > 0 ∀ i} × ℝ)`, so it is open and closed in `Z(G)`. It is
   also compact, and `deg G ≤ sd + 2`.
5. *Retraction.* `x ↦ (x, √(F_ε(x) − δ))` is a continuous section of the
   projection `DM → M`. So `H_i(M)` is a direct summand of `H_i(DM)`.

The ambient dimension rises by one and the base `sd` by two, so the
singly exponential shape is preserved.

**What the reduction does not give.** On a compact smooth hypersurface,
Morse theory gives a CW structure with at most `D(D−1)^k` cells,
`D = deg G`. However, a cell count alone does not bound torsion. The Moore
space `M(ℤ/m, n)` has three cells for every `m`. The difficulty moves
entirely to the incidence numbers. See §1.2.

### 1.1 Reformulation: only the exponent of the torsion matters [math]

By universal coefficients, `dim H_i(X;𝔽_p) = b_i + t_i(p) + t_{i−1}(p)`,
where `t_i(p)` is the number of `p`-primary cyclic summands of
`Tor H_i(X;ℤ)`. Betti number bounds of Milnor–Thom–Basu type hold for every
coefficient field: Morse-theoretic and Mayer–Vietoris arguments do not
depend on the field. They give `t_i(p) ≤ N := (O(sd))^k` uniformly in `p`.
Write `Tor H_i ≅ ⊕_{j ≤ r} ℤ/m_j` with `m_1 | ⋯ | m_r`. Then `r ≤ N`, and

    log₂ |Tor H_i| ≤ N · log₂ m_r.

**Consequence:** `SinglyExpTorsion` is equivalent to a singly exponential
bound on `log₂` of the *exponent* of `Tor H_i`. The number of cyclic factors
is already controlled. Formalizing this would require field-coefficient
Betti bounds, which the repository does not have.

### 1.2 What would finish the smooth case [open]

For a chain complex of free groups with `N` generators and integer
incidence entries bounded by `E`, Hadamard's inequality applied to a
nonzero maximal minor gives `|Tor H_i| ≤ (E√N)^N`. So a cell structure
with singly exponentially many cells, whose incidence numbers have
singly exponential *bit size*, suffices. Morse–Smale incidence numbers are
signed counts of gradient trajectories, that is, intersection numbers of
unstable and stable manifolds inside a level set. If those manifolds could
be chosen semialgebraic with controlled complexity, Bezout or Milnor–Thom
bounds on isolated intersection points would bound `E`. Gradient flows are
not semialgebraic in general. So the concrete question is:

> Does a compact smooth hypersurface of degree `D` in `ℝ^{k+1}` admit a
> cell or handle structure with `D^{O(k)}` cells whose attaching maps are
> semialgebraic of complexity `D^{O(k)}`?

Any polynomial-map realization of the attaching maps would bound their
degrees by the number of preimages of a regular value.

### 1.3 Unions of basic closed sets [Lean, resolved]

Resolved by the colored-selection encoding: a union of `M` clauses is a
retract of one basic closed set in `ℝ^(3k+2)` of complexity `(sd)^O(k)`
(`Triang/UnionReduction.lean`, `Triang/UnionTorsion.lean`). The colored
partition of unity comes from `k+1` shifted cube grids (`Triang/ColoredPartition.lean`).
A coordinate is near a wall of at most one grid, so some color is always
away from all walls. No triangulation is needed.

Original notes on the obstacles:

`small_clause_cover` writes any closed formula as a union of at most
`(4c+3)^k` basic closed sets `B_j`. The Milnor product smooths
intersections. Unions are the problem:

* Choosing the `δ_j` generically makes the boundaries of the `M_j`
  transverse. This gives a manifold with corners. Rounding corners is
  standard topologically but not algebraic with controlled degree.
* Mayer–Vietoris over the `B_J` fails because, as noted, torsion can come
  from differentials between torsion-free terms.
* Gabrielov–Vorobjov compact approximations keep the monotone Boolean
  structure, so they also produce unions.

The component-cover result in §2 handles unions differently: the union
structure is moved into the cover hypothesis.

---

### 1.4 Fermat normal form [Lean]

`fermatTorsion_iff_torsion` (`Triang/FermatReduction.lean`): given
`NeighborhoodRetracts`, `SinglyExpTorsion` is equivalent to the bound for
smooth hypersurfaces

    X = {G = 0} ⊆ ℝ^N,   G = ∑_{i=1}^N x_i^m + Q,   m even,  deg Q < m.

The doubling equation is `y^m + ∑x_i^m − λF + δ = 0` with `λ` large; scaling
`F` up instead of `η` down avoids any change of coordinates. Starting from
`ψ` of size `sd` in `ℝ^k`, the union step gives `N = 3k+3`, and
`m ≤ 6 + 4c₀` where `c₀ = (sd)^O(k)`.

Facts about this class:

* `X` is compact (`fermat_bounded`, in Lean). There are no real points at
  infinity because `m` is even, so `X` is the full real locus of the
  projective closure `X̄ ⊆ ℂP^N`. `X̄` is nonsingular at infinity, since
  `∑x_i^m` is Fermat. [math]
* `height_critical_count` (Lean): the height `x_N` has at most `m^N` critical
  points on `{G = 0}`. The equations `x_j^m = −(x_j ∂_jQ)/m` and
  `x_N^m = ∑_j (x_j ∂_jQ)/m − Q` form a power system. The key degree fact is
  `deg(x_j ∂_jQ) ≤ deg Q` (`deg_X_mul_pderiv`). Mixed exponents would give
  `m(m−1)^(N−1)`.
* Choose `δ` also outside the finitely many *complex* critical values.
  Then `X_ℂ` is smooth. Since `G` is tame (Broughton), `X_ℂ` is homotopy
  equivalent to a bouquet of `(m−1)^N` spheres `S^(N−1)`. [math, classical]
* **The class is exactly as hard as the general problem.** This follows from
  the equivalence. Any proof for Fermat hypersurfaces must actually use the
  extra structure; the normal form cannot simplify the problem away.

**Cell count versus exponent.** Make the height Morse by a generic small
change of `Q`; the real locus changes only by an isotopy. The Morse
inequalities then hold over every field: `∑_i b_i(X;𝔽) ≤ m^N` for every
`𝔽`. Through §1.1 this bounds the number of cyclic summands of each
`Tor H_i(X;ℤ)` by `m^N`. Formalizing it would need Morse theory, which
Mathlib lacks. [math]

So on this class the whole conjecture is equivalent to:

> **Exponent problem.** The exponent `e_i` of `Tor H_i(X;ℤ)` satisfies
> `log₂ e_i ≤ m^(poly N)`.

The target `singlyExp` allows `log|Tor| ≤ size^(poly N)`. Integer
incidence numbers of *doubly exponential magnitude* are therefore acceptable.
Only their bit size needs to be singly exponential (Hadamard, §1.2).

### 1.5 Can Picard–Lefschetz theory control integral attaching data? [math, assessment]

Short answer: not by itself. The complex side is well controlled but
torsion-free. The bridge from complex to real data carries only mod-2
information, and Smith theory explains why. Details:

**What the complex picture gives.** Use the height `x_N` as a Lefschetz
pencil. Its fibres `X_{ℂ,t}` are again of Fermat type, in `N−1` variables:
substituting `x_N = t` keeps the leading form `∑_{i<N} x_i^m`. Each smooth
fibre is a bouquet of `μ' = (m−1)^(N−1)` spheres `S^(N−2)`. There are
`m(m−1)^(N−1)` complex critical points, each with a vanishing cycle
`δ_p ∈ H_{N−2}(X_{ℂ,t};ℤ)`. Monodromy acts by `T_p(x) = x ± ⟨x,δ_p⟩δ_p`.
For the leading form alone, the Pham basis and Sebastiani–Thom give a
distinguished basis with Gram entries in `{0, ±1}`. The global monodromy at
infinity is the Pham monodromy, of finite order `m`.

**Gap 1: complex data does not determine real integral data.** Take a real
critical point `p` of index `k` and a real regular value `t` beside it. A
conjugation-invariant representative of `δ_p` meets `X_{ℝ,t}` in the real
vanishing sphere `S_p^{k−1}`. Suppose `p` and `q` have index difference 1 and
no critical value lies between them. The Morse incidence number is
`⟨S_p, S_q⟩` in `X_{ℝ,t}`, which has dimension `N−2`.

Intersection points of `δ_p` and `δ_q` are either real, giving `S_p ∩ S_q`,
or come in conjugate pairs. Hence

    ⟨δ_p, δ_q⟩_{X_{ℂ,t}} ≡ ±⟨S_p, S_q⟩_{X_{ℝ,t}}  (mod 2),

and nothing stronger holds in general: conjugate pairs contribute `0` or
`±2`. This is Smith theory in disguise. Fixed sets of involutions are
controlled by the ambient space only in `𝔽₂`-homology. Odd torsion and torsion
exponents of the fixed set are invisible to the conjugation action on
`H_*(X_ℂ;ℤ)`. Smith theory for `ℤ/p` actions sees only `𝔽_p`-ranks, never
exponents. So any successful argument must use geometric input beyond the
equivariant homotopy type of `(X_ℂ, conj)`.

**Gap 2: complex intersection numbers are not a priori small.** Suppose
intermediate critical values lie between `p` and `q`. Comparing their
vanishing cycles then requires detours into `ℂ`, which breaks conjugation
invariance. Relating the resulting distinguished basis to the Pham basis
takes a braid. The braid monodromy of the critical-value curve over a real
segment has word length `m^O(N)`, by bounding the real crossings.

Each Hurwitz move `δ_j ↦ δ_j ± ⟨δ_j,δ_i⟩δ_i` can roughly cube the
coefficient sizes, so `log E` can triple. This gives only
`log E ≤ 3^(m^O(N))`, a doubly exponential bit size, which is not enough.
Cauchy–Schwarz would bound the entries for definite lattices, but the
Milnor lattice of `∑x_i^m` is indefinite except in ADE cases. So the
complex route would still need a structural bound on the Gram matrices,
for instance through Stokes data. None is known to us.

**Where the complex structure might still help.**

1. *All-real morsifications.* Suppose all critical points and values of
   the height are real. In that case A'Campo–Gusein-Zade compute the
   Dynkin diagram from the real picture for plane curves, with entries in
   `{0, ±1}`. A higher-dimensional analogue for Fermat-type hypersurfaces
   would give bounded incidences in that case. Such morsifications do not
   always exist. [open]
2. *Transfer, which attacks the exponent directly.* Let `Y → X` be a
   `d`-fold ramified covering in Dold's sense, with `H_*(Y;ℤ)`
   torsion-free. Dold's transfer satisfies `π_* ∘ tr = d`, so `d` kills
   `Tor H_*(X)`, and `log|Tor| ≤ m^N log d` by §1.4. One would need
   `log d ≤ m^(poly N)` and a torsion-free `Y`. A finite quotient
   `X = Y/Γ` is the simplest case, with `d = |Γ|`. We know no such
   construction for real hypersurfaces. Unlike Smith theory, though, this
   mechanism does see exponents. [open]
3. *Semialgebraic representatives of attaching classes.* The incidence
   between `p` and `q` is the homological intersection, in the level set,
   of the descending class of `p` and the ascending class of `q`. Suppose
   these classes had semialgebraic cycle representatives of complexity
   `m^(poly N)`. Local intersection indices are local degrees, which are
   bounded by preimage counts. Milnor–Thom-type bounds would then give
   `|incidence| ≤ m^(poly N)`, which is far more than needed. Level sets are
   again of Fermat type, which suggests an induction on `N`. Depth `N` with
   `m^O(N)` loss per level stays singly exponential. The gradient flow is not
   semialgebraic; the question is whether a homologous semialgebraic
   substitute of controlled complexity exists. Polar varieties or
   roadmap-style constructions are candidates. [open]

**Recommendation.** Treat Picard–Lefschetz theory as a source of mod-2
information and of cell counts, not of integral data. The most promising
formulations of the bottleneck are the exponent problem (§1.4) together with
item 3 above. Item 3 is a quantitative statement about cycle representatives
on Fermat-type level sets, and it inducts on dimension.

## 2. Multinerve reduction [Lean]

`Triang/ComponentCarrier.lean` and `Triang/ComponentTorsion.lean` prove:

* `SinglyExpComponentCover`: closed pieces in which each **connected
  component** of each nonempty intersection is **contractible**.
  Disconnected intersections are allowed.
* `singlyExpLerayCover_implies_componentCover`: the new target is weaker
  than `SinglyExpLerayCover`.
* `componentCover_implies_torsion_of_compatible`:
  `CompatibleTriangulations → SinglyExpComponentCover → SinglyExpTorsion`,
  with `C ↦ C + 9`.

**How the multinerve is avoided.** The multinerve is never built.
The existing label scheme needs the cone used for an ordered simplex to
depend only on the vertex labels. For the multinerve, the cone must live
on the *component* of the cell `⋂_{i ∋ vertices} U_i` that contains the
simplex. The new label of a point `x` is the pair

    (weak sign pattern s of x for all cover polynomials,
     the connected component of W_s = {y : pattern(y) ⊇ s} containing x).

`W_s` is a single closed clause in the cover polynomials, so
`component_count` bounds its components by `(4B³+3)^k`. That component of
`W_s` is connected and lies in every piece containing `x`. Therefore it
determines the component of *every* intersection through `x`. The alphabet
has at most `((4B³+3)²)^k` letters, which is still singly exponential.
The number of multinerve faces never enters.

### 2.1 Integrally acyclic components [Lean]

`Triang/AcyclicCarrier.lean` and `Triang/AcyclicComponentTorsion.lean` weaken
the hypothesis further:

* `IntegrallyAcyclic C`: `C` is path-connected and `H_i(C;ℤ) = 0` for
  `i ≥ 1`, using Mathlib singular homology.
* `SinglyExpAcyclicComponentCover`: each connected component of each nonempty
  intersection is integrally acyclic.
* `acyclicComponentCover_implies_torsion_of_compatible`:
  `CompatibleTriangulations → SinglyExpAcyclicComponentCover → SinglyExpTorsion`.
* `singlyExpLerayCover_implies_acyclicComponentCover` and
  `singlyExpComponentCover_implies_acyclic`: the chain of weakenings
  `Leray ⇒ contractible components ⇒ acyclic components`.

**Proof idea.** The cone operators of the label scheme are replaced by
*chosen fillings*. A region `R` fills if every augmented singular cycle
supported in `R` bounds a chain supported in `R` (`Fills`). Path-connected
regions with vanishing positive homology fill (`fills_of_acyclic`). In
degrees `≤ 1` a fan of paths from a base point gives the filling. In higher
degrees a cycle is pulled back to `R`, filled there using the vanishing
homology, and pushed forward. The acyclic carrier homotopy and the label
lifting go through with `fill` in place of `Fan.lift`. The lift only needs
a filling of one specific chain per label tuple, never a chain-level
contraction. The torsion count is then the same as in `LabelTorsion`.

**What remains for an unconditional torsion theorem.**

1. `CompatibleTriangulations`. This is qualitative and true by classical
   triangulation theorems (Hardt–Lambrechts–Turchin–Volić §2), but it is not
   formalized.
2. Constructing singly exponential covers with acyclic components. This is
   the real geometric content. The Basu–Pollack–Roy covers have contractible
   pieces but uncontrolled intersections. Note that *components* of
   intersections are now allowed to be many. Only their acyclicity matters,
   and their number never enters the bound.

---

## 3. Balanced simplicial replacement [open]

Sanity check of the target recurrence: `T(k,ℓ) ≤ T(k,⌈ℓ/2⌉)^{k^{c}}` with
`T(k,1) = (sd)^{k^{O(1)}}` gives `T(k,k) = (sd)^{k^{O(1) + c·log₂ k}}`.
That is exactly `quasiSinglyExp`. The Basu–Karisani recursion instead has
the form `T(ℓ) = T(ℓ−1)^{k^c}`, because the nerve lemma for
`ℓ`-equivalence needs `p`-fold intersections to be `(ℓ−p)`-connected. Each
level repairs these one degree at a time.

A batched step would need a gluing statement of the following form:

> Given a cover whose `p`-fold intersections have `(⌈ℓ/2⌉ − p)`-equivalent
> models of size `T`, produce `ℓ`-equivalent models of all `p`-fold
> intersections with `p ≤ ℓ` simultaneously, in size `T^{k^{O(1)}}`.

The analogous halving in roadmap algorithms (Basu–Roy–Safey El
Din–Schost) works because connectivity is a 0-dimensional property that
glues along a codimension-`k/2` slice. We know no analogue of that
slicing argument for higher connectivity, so this item stays [open].
