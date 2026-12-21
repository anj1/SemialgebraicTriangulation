// Triangulating quartic zero sets requires doubly exponentially many simplices.
// Compile with:  typst compile main.typ

#set document(
  title: "Triangulating quartic zero sets requires doubly exponentially many simplices",
  author: "Alireza Nejati",
)
#set page(paper: "a4", margin: (x: 2.6cm, y: 2.8cm), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true)
#set heading(numbering: "1.1")
#show heading: set block(above: 1.4em, below: 0.9em)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.5pt)
#show link: set text(fill: rgb("#1f3f8f"))

// ---------- theorem environments ----------
#let thm-env(supplement, italic: true) = (name: none, body) => figure(
  kind: "thm",
  supplement: supplement,
  numbering: "1",
  outlined: false,
  caption: name,
  if italic { emph(body) } else { body },
)
#show figure: set block(breakable: true)
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.2em, below: 1.2em, {
  set align(left)
  set par(justify: true)
  strong[#it.supplement #it.counter.display(it.numbering)]
  if it.caption != none [ (#it.caption.body)]
  [. ]
  it.body
})
#let theorem = thm-env("Theorem")
#let lemma = thm-env("Lemma")
#let proposition = thm-env("Proposition")
#let corollary = thm-env("Corollary")
#let definition = thm-env("Definition", italic: false)
#let remark = thm-env("Remark", italic: false)
#let construction = thm-env("Construction", italic: false)
#let proof(body, name: [Proof]) = block(width: 100%, above: 0.8em, below: 1.2em)[
  _#name._ #body #h(1fr) $square$
]

#let Homeo = math.op("Homeo")
#let Tests = $cal(T)$
#let Marks = $cal(M)$
#let pr = math.op("pr")

// ---------- title ----------
#align(center)[
  #block(text(size: 16pt, weight: "bold")[
    Triangulating quartic zero sets requires \ doubly exponentially many simplices
  ])
  #v(0.6em)
  #text(size: 12pt)[Alireza Nejati]
  #v(0.2em)
  // TODO: affiliation and contact address.
  #text(size: 10pt, style: "italic")[Independent Researcher]
  #v(0.4em)
  #text(size: 10pt)[20 December 2026]
]

#v(1em)
#pad(x: 2.2em)[
  #set text(size: 10pt)
  #set par(justify: true)
  *Abstract.* For every $m >= 279$ we construct a real polynomial $g$ of
  degree four in $m$ variables whose zero set $Z(g)$ is a compact subset of
  $[-1,1]^m$, such that every finite simplicial complex homeomorphic to $Z(g)$
  has at least $2^(2^(floor((m-279)\/88)))$ vertices. The same set is the
  common zero set of $O(m)$ polynomials of degree at most two. Triangulation
  by cylindrical algebraic decomposition uses $2^(2^(O(m)))$ simplices. Hence
  the worst-case triangulation size of compact zero sets of quartic
  polynomials in $m$ variables is $2^(2^(Theta(m)))$. Degree four is the least
  degree for which this happens. In at least two variables, the compact zero
  set of a polynomial of degree at most three is empty, a point or an
  ellipsoid. The quartic examples rule out a singly exponential bound on
  triangulation size for compact semialgebraic sets, even when arbitrary
  homeomorphisms are allowed. A contractible variant defined by a single
  conjunction of $O(m)$ weak quadratic inequalities has the same lower
  bound in dimensions $m = 88 n + 279$ for integers $n >= 0$. The proof
  constructs a finite set preserved by every self-homeomorphism. Its
  points must be vertices of every triangulation. Invariance under all
  homeomorphisms works like a universal quantifier. It allows a
  repeated-squaring construction in the spirit of Fischer--Rabin and
  Davenport--Heintz, here with a quantifier-free input. A common scaling
  coordinate reduces the cubic relations of the construction to quadratic
  ones. Spheres of dimensions $5, 10, 15, dots$ sharing a single set of
  coordinates over a torus mark the relevant loci topologically. As a
  corollary, every Whitney stratification of $Z(g)$ into connected strata has
  at least $2^(2^(floor((m-279)\/88)))$ zero-dimensional strata. The vertex
  bounds for the quartic, quadratic and contractible examples and the
  refutations of the singly exponential triangulation conjectures are
  formally verified in Lean 4 with Mathlib.
]

#v(0.8em)

= Introduction <sec-intro>

== Background

Every compact semialgebraic set $S subset RR^m$ is homeomorphic, by a
semialgebraic homeomorphism, to the underlying space of a finite simplicial
complex @Loj64 @Hir75 @BCR98. Effective versions of this theorem go through
cylindrical algebraic decomposition @Col75. If $S$ is described by $s$
polynomials of degree at most $d$, the resulting triangulation has
$(s d)^(2^(O(m)))$ simplices @BPR06[Ch.~5] @BK23[§1.1]. In asymptotic bounds
we take $s >= 1$ and $d >= 2$ as upper bounds, increasing them if necessary.

Other problems admit much smaller, _singly exponential_ bounds of
the form $(s d)^(m^(O(1)))$. These include the sum of the Betti numbers
@OP49 @Mil64 @Tho65 @Bas99 @GV05, the number of connected components, the
complexity of roadmap algorithms @BPR06, and the number of homotopy types of
fibres of a coordinate projection restricted to $S$ @BV07.
Basu and Karisani @BK23 construct, for each fixed $ell$, simplicial complexes
of size $(s d)^(m^(O(ell)))$ that are _$ell$-equivalent_ to a closed set $S$:
over $RR$, they are connected to $S$ by a zigzag of maps inducing isomorphisms
on homotopy groups $pi_i$ for $i <= ell$ (over general real closed fields, on
homology groups). They describe a singly exponential triangulation algorithm as a
"holy grail" of algorithmic real algebraic geometry @BK23[§1.1.1]. They also
note that even the _existence_ of triangulations of singly exponential size was
not known (see also @Bas14).

Doubly exponential lower bounds are known for real quantifier elimination
@DH88 @Wei88 and for the number of cells required by cylindrical algebraic
decomposition @DH88[Thm.~2] @BD07. The latter bounds concern decompositions subject to
cylindricity constraints. Neither result gives a lower bound for arbitrary
triangulations of a set given by a quantifier-free formula.

The closest predecessor for triangulation size is the work of Kerber and
Sagraloff @KS11. They ask how many simplices a simplicial complex in $RR^m$
needs in order to be ambient isotopic to a real algebraic hypersurface of
degree $d$. Their lower bounds come from points that every such complex must
use as vertices. Their general lower bound @KS11[Prop.~2] is $Omega(d^m)$
vertices for fixed $m$, coming from the multiple intersection points of $d$
hyperplanes in general position. They point out that the gap to the doubly
exponential cylindrical upper bounds widens with the dimension, since their
lower bounds grow singly exponentially in $m$ @KS11[§1]. Our lower bound
fixes the degree at four, grows doubly exponentially in $m$ and holds for
arbitrary homeomorphisms instead of ambient isotopies.

== Results

For $g in RR[x_1, dots, x_m]$ we write $Z(g) = {x in RR^m : g(x) = 0}$. A
_triangulation_ of a set $S$ is a finite geometric simplicial complex $K$ in
some $RR^N$ together with a homeomorphism $|K| -> S$ (@sec-setting).

#theorem(name: [Main theorem])[
  For every integer $m >= 279$ there is a polynomial
  $g in RR[x_1, dots, x_m]$ of total degree exactly $4$ such that:
  + $Z(g) subset [-1,1]^m$; in particular $Z(g)$ is compact;
  + for every $N$, every finite geometric simplicial complex $K$ in $RR^N$
    whose underlying space $|K|$ is homeomorphic to $Z(g)$ has at least
    $2^(2^(floor((m - 279)\/88)))$ vertices.
] <thm-main>

Item (2) holds for arbitrary homeomorphisms $|K| -> Z(g)$; they need not be
semialgebraic. @thm-main is obtained from a system of quadratic equations by
taking the sum of squares:

#theorem(name: [Quadratic systems])[
  For every integer $n >= 0$ there is a list of $98 n + 307$ polynomials of total
  degree at most $2$ in $88 n + 279$ variables whose common zero set $X$ is
  contained in $[-1,1]^(88 n + 279)$, such that every finite geometric
  simplicial complex homeomorphic to $X$ has at least $2^(2^n)$ vertices.
] <thm-quad>

Our input formulas are _closed formulas_. They are finite
disjunctions of conjunctions of atoms $p >= 0$ and $p <= 0$ with
$p in RR[x_1, dots, x_m]$. For the exact complexity measure, let $s$ count
distinct polynomials and $d$ be their maximum total degree, with $d = 0$
for the empty list. The complexity of the formula
is $s dot max(1, d)$. Following the formalization, we write
$ "size"(phi) = s dot max(1, d) + 2 $
for the base of all exponential bounds. The $+2$ only rules out bases $0$ and
$1$. The set $Z(g)$ of @thm-main is the realization of the formula
$g >= 0 and g <= 0$, of size exactly $6$, independently of $m$.

The sets of Theorems @thm-main[] and @thm-quad[] retract onto a torus of
positive dimension (the pole set $X_0$ of @sec-markers), so they are not
contractible. A small modification gives contractible examples, at the cost
of using inequalities:

#theorem(name: [Contractible inputs])[
  For every integer $n >= 0$ there is a closed formula $phi$ in
  $88 n + 279$ variables with the following properties. It is a single
  conjunction of weak inequalities $p >= 0$ with $deg p <= 2$, and
  $"size"(phi) <= 420 n + 1324$. Its realization $S$ is contained in
  $[-1,1]^(88 n + 279)$ and is contractible. Every finite geometric simplicial
  complex homeomorphic to $S$ has at least $2^(2^n)$ vertices.
] <thm-contr>

Every geometric simplicial complex has at least as many simplices as
vertices, so we obtain:

#corollary(name: [No singly exponential triangulations])[
  For every constant $C$ there is a closed formula $phi$ in $m$ variables
  with bounded realization $S$ such that every triangulation of $S$ has more
  than $"size"(phi)^((m+1)^C)$ simplices. In fact $phi$ can be taken to be
  $g >= 0 and g <= 0$ for a single quartic polynomial $g$. In particular,
  there is no triangulation bound of the form $(s d)^(m^(O(1)))$, even if the
  homeomorphism need not be semialgebraic and its complexity is not bounded.
] <cor-sexp>

#proof[
  Take $g$ from @thm-main and $phi = (g >= 0 and g <= 0)$, so that
  $"size"(phi) = 6$. For $m$ large enough,
  $ 6^((m+1)^C) < 2^(2^(floor((m-279)\/88))), $
  since the left side is $2^(O(m^C))$ and the exponent on the right grows
  exponentially in $m$.
]

The lower bound of @thm-main is optimal up to the constant in the second
exponent. For $d >= 1$ and $m >= 1$, let $tau_d (m)$ be the least $tau$ such
that every compact set $Z(g)$, with $g in RR[x_1, dots, x_m]$ of degree at
most $d$, has a triangulation with at most $tau$ simplices.

#corollary(name: [Optimal exponent])[
  For every $d >= 4$ there is a constant $C_d$ such that for all $m >= 279$
  $ m / 88 - 5 <= log_2 log_2 tau_d (m) <= C_d dot m. $
  For $d <= 3$ and $m >= 2$, on the other hand, $tau_d (m) <= 2^(m+1)$.
] <cor-exponent>

The lower bound is @thm-main, and the upper bound for $d >= 4$ is the
cylindrical decomposition bound $(s d)^(2^(O(m)))$ with $s = 1$. The
statement for $d <= 3$ is elementary (@prop-low-degree). In the same way,
@thm-quad shows that the worst-case triangulation size of compact algebraic
sets cut out by $O(m)$ quadratic equations is $2^(2^(Theta(m)))$.
For intermediate dimensions we append equations setting extra coordinates
to zero, as in the proof of @thm-main. A system of linear equations defines
either the empty set or an affine subspace, so degree two is minimal for
systems of equations.

The proof yields more than a count. In each construction every triangulation
must place vertices at all points of an explicit finite invariant set.
For @thm-main take $n = floor((m-279)\/88)$. The first coordinates of the
points take exactly $2^(2^n)$ distinct values, the roots
$cos((2j - 1) pi \/ 2^(2^n + 1))$, $1 <= j <= 2^(2^n)$, of a Chebyshev
polynomial (@rem-chebyshev). Every point in a finite invariant set forms
a zero-dimensional stratum of any Whitney stratification with connected
strata (@prop-whitney). We use this connectedness convention throughout.

#corollary[
  Every Whitney stratification of the set $Z(g)$ of @thm-main has at least
  $2^(2^(floor((m-279)\/88)))$ zero-dimensional strata. The same bound holds
  for the number of zero-cells in every finite regular CW structure on
  $Z(g)$ (@cor-cw). Both conclusions hold for the sets of
  Theorems @thm-quad[] and @thm-contr[] with $2^(2^n)$ in place of this
  number.
] <cor-whitney-intro>

The set of @thm-contr is contractible. A single point is therefore a
homotopy model of it, and all of its reduced homology groups vanish. Our lower
bound thus separates triangulations from homotopy models. In particular, a
point is $ell$-equivalent to this set for every $ell$. So no bound on the size
of $ell$-equivalent complexes, as in Basu and Karisani @BK23, can by
itself give a bound on triangulation size. Whether every
compact semialgebraic set is _homotopy equivalent_ to a simplicial complex of
singly exponential size remains open. So does the weaker question of whether
the logarithm of the order of the torsion subgroup in each integral homology
group admits a uniform singly exponential bound (@sec-open). Our method
requires finite orbits under the homeomorphism group. On a manifold of
positive dimension without boundary, every orbit is infinite.

== The idea

There are five steps.

_Step 1: rigid points are vertices._ Let $P subset |K|$ be a finite set that
is mapped into itself by every self-homeomorphism of $|K|$. Then $P$
consists of vertices. If a point $p$ lies in the relative interior of a
simplex of positive dimension, rescaling its barycentric coordinates gives
self-homeomorphisms of $|K|$ that move $p$ to infinitely many distinct points
(@prop-vertices).

_Step 2: forcing a doubly exponential rigid set._ Let $f(x) = 2x^2 - 1$.
Consider continuous maps $g$ of the cube $Q = [-1,1]^k$ to itself that
preserve, in both directions, the zero loci of the coordinates, of
$x_i - 1$, and of the cubic polynomials
$ G_(a b c d) = (2 x_a^2 - x_b^2) x_d - x_c x_b^2. $
Where $x_b x_d != 0$, the equation $G_(a b c d) = 0$ says
$f(x_a \/ x_b) = x_c \/ x_d$. Such a $g$ therefore preserves this relation
between ratios of pairs of coordinates. Now take a point where two spare
coordinates vanish. Perturb them to $(t z, t)$ with $t > 0$ small. Their ratio
is then $z$, an arbitrary intermediate value. This lets us apply an already
preserved relation $f^([N])(x_a \/ x_b) = x_c \/ x_d$ twice and pass to the
limit $t -> 0$. The relation $f^([2N])(x_a \/ x_b) = x_c \/ x_d$ is then
preserved as well. Each new pair of coordinates doubles the length of the
iterate. With $k = 2n + 3$ coordinates, every such $g$ maps the set
${(xi, 1, 0, dots, 0) : f^([2^n])(xi) = 0}$, which has $2^(2^n)$ points, into
itself (@prop-forced).

This is the topological counterpart of the repeated-squaring trick of
Fischer and Rabin @FR74, which Davenport and Heintz @DH88 used for real
quantifier elimination. A formula
$R_(j+1)(u, w) <-> exists v thin R_j (u, v) and R_j (v, w)$ uses $R_j$
twice. A universal quantifier lets one write a single copy. Here the shared
copy comes from invariance under _all_ admissible maps.

The doubly exponential finite set itself is not new. Davenport and Heintz
@DH88[§2] start from the complex equation $x_1^4 = x_2$, written in real and
imaginary parts, and compose it with itself in this way. For $|z| = 1$ we
have $"Re"(z^2) = 2 "Re"(z)^2 - 1$, so $"Re"(z^(2^N)) = f^([N])("Re" z)$.
Taking real parts thus turns their iterated powering into iteration of $f$.
Their formula with $6k$ quantifiers defines the $2^(2^(k+1))$ complex roots
of unity of that order, as isolated points of $RR^2$ @DH88[Prop.~2].
Hence every cylindrical algebraic decomposition of $RR^(6k+2)$ adapted to
their $8k + 2$ polynomials of degree at most four has at least
$2^(2^(k+1))$ zero-dimensional cells @DH88[Thm.~2]. Brown and Davenport
@BD07[§3] give a linear real version based on iterating the tent map
$Lambda(t) = 1 - |2t - 1|$. Their formula defines exactly the $2^(2^n)$ points
$(2j - 1) \/ 2^(2^n + 1)$, $1 <= j <= 2^(2^n)$ @BD07[Thm.~3]. The
homeomorphism $t |-> cos(pi t)$ from $[0,1]$ onto $[-1,1]$ conjugates $Lambda$
to $f$ and maps these points onto the first coordinates of our forced set
(@rem-chebyshev). In both works the points are defined by a quantified
formula, and the lower bounds concern quantifier elimination or
cylindrical decomposition. What is new here is that the set is forced by
topological invariance of a set defined without quantifiers, and that it
survives arbitrary homeomorphisms. The vanishing
coordinate pairs of @sec-forcing make one copy of a relation serve twice.
Sections @sec-quadratic[]--@sec-markers[] make this invariance intrinsic
within the stated degree and dimension bounds.

_Step 3: quadratic tests with a common scale._ There are $k^4$ index
quadruples for the tests $G_(a b c d)$. We replace these tests by $O(k)$
quadratic ones. Add seven auxiliary
coordinates $A, B, C, D, T, A', B'$, and mark the zero loci of
$A - T x_i$, $B - T x_i$, $C - T x_i$, $D - T x_i$ for all $i$, of
$A' - A^2$, $B' - B^2$, and of the single polynomial
$H = (2A' - B') D - C B'$. Along the curve
$t |-> (x, t x_a, t x_b, t x_c, t x_d, t, t^2 x_a^2, t^2 x_b^2)$ we have
$H = t^3 G_(a b c d)(x)$. Since $t != 0$ is detected by the marked zero
locus of $T$, a map preserving the marks preserves $G_(a b c d) = 0$ on the
curve for $t > 0$, and in the limit at $t = 0$. One scale $T$ serves all
quadruples at once (@sec-quadratic).

_Step 4: making the marks topological._ It remains to build a compact
algebraic set whose self-homeomorphisms induce maps preserving the marks.
Each coordinate of the cube becomes a circle $z_j^2 + w_j^2 = 1$, so the base
is a torus $(S^1)^q$ and no inequalities are needed. Over the zero locus of
the $i$-th mark we attach a sphere of dimension $5i$, using one shared set
of sphere coordinates for all marks, and a "tag" coordinate $u_i$ selecting
the active sphere. Each mark depends on at most four coordinates. Freezing
the corresponding circle factors leaves at least $q - 4 + 5i$ free dimensions
on the $i$-th piece near every point, even where the mark's zero locus is
singular. Conversely, any Euclidean space that injects continuously into
this piece has dimension at most $q + 5i$. Spacing the sphere dimensions by
five therefore makes the pieces distinguishable by invariance of domain, and
every self-homeomorphism preserves each piece (@sec-markers).

_Step 5: one equation._ All equations have degree at most two. Their sum of
squares is a single quartic with the same real zero set.

The construction uses $12 n + 37$ marks including two zero entries,
$88 n + 279$ coordinates and $98 n + 307$ equations of degree at most two.
All three counts are linear in $n$. The invariant set has at least
$2^(2^n)$ points.

== Formal verification

Theorems @thm-main[], @thm-quad[] and @thm-contr[] are formally verified in
Lean 4 @MU21 with Mathlib @Mathlib20, including the counts of variables and
equations, the bound on the size of the formula, compactness and
contractibility. So is the refutation of the singly exponential triangulation
conjectures, whose formal statements were written before the proof was
found. They appear in @sec-lean together with the corresponding theorems.
The proofs depend only on the standard axioms `propext`, `Classical.choice`
and `Quot.sound`. The Lean development also proves the dimension lemma we
need from scratch, using singular homology (@lem-dim). The elementary
@prop-low-degree, the upper bound in @cor-exponent (which is cited from the
literature), and the corollaries on Whitney stratifications and CW complexes
have not been formalized.

== Organization

@sec-setting fixes conventions. @sec-rigid proves that rigid points are
vertices. @sec-forcing carries out the Chebyshev forcing argument with cubic
tests, and @sec-quadratic reduces it to quadratic tests. @sec-topology
recalls the dimension lemma and a criterion for rigid covers.
@sec-markers builds the algebraic set and proves that its pieces are
intrinsic. @sec-proofs proves the three theorems. @sec-consequences derives
consequences. @sec-lean describes the formalization, and @sec-open lists
open problems.

= Setting and conventions <sec-setting>

We index coordinates of $RR^m$ by ${0, dots, m-1}$ unless otherwise indicated.
We write $Q_k = [-1,1]^k$ and use $|v|^2 = sum_i v_i^2$ for vectors.
The sup norm used in Lean gives the same topology and bounded sets.
We allow equality in $A subset B$.

#definition[
  A _closed atom_ is $p >= 0$ or $p <= 0$ with $p in RR[x_0, dots, x_(m-1)]$.
  A _closed formula_ $phi$ is a finite list of clauses, each a finite list of
  closed atoms. Its _realization_ is the set of points satisfying every atom
  of at least one clause. If $phi$ contains $s$ distinct polynomials with
  maximum total degree $d$ (zero if $s = 0$), then the _complexity_ of $phi$ is $s dot max(1,d)$
  and $"size"(phi) = s dot max(1,d) + 2$.
]

Realizations of closed formulas are exactly the closed semialgebraic sets @BCR98.
Repeated occurrences of a polynomial are counted once. The number of
clauses, the number of monomials and the sizes of the coefficients are not
part of the measure. This is the standard convention @BPR06. For Theorems
@thm-main[] and @thm-quad[] it plays no role: the inputs there are a single
polynomial and a list of polynomials, of explicitly bounded number and degree.
The equations in @con-system have integer coefficients of absolute value
at most $4$. The extra inequalities in @thm-contr use only the additional
constant $1\/2$.

#definition[
  A _finite geometric simplicial complex_ $K$ in $RR^N$ is a finite set of
  nonempty affinely independent finite subsets of $RR^N$ (its _faces_ or
  _simplices_). It is closed under passing to nonempty subsets, and the convex
  hulls of any two faces meet in the convex hull of a common face or not at
  all. Its _underlying space_ is $|K| = union.big_(sigma in K) "conv"(sigma)$,
  and its _vertices_ are the points $v$ with ${v} in K$. A _triangulation_ of
  $S subset RR^m$ is a pair $(K, h)$ with $h : |K| -> S$ a homeomorphism.
  Its _size_ is the number of faces of $K$, counted in all dimensions.
]

For compact semialgebraic $S$ the triangulation theorem gives triangulations
with $h$ semialgebraic. Our
lower bounds hold for every homeomorphism, so we do not impose this
condition. We write $Homeo(X)$ for the group of self-homeomorphisms of a
space $X$, and $f^([N])$ for the $N$-fold iterate of a self-map $f$.

= Rigid points are vertices <sec-rigid>

#proposition[
  Let $K$ be a finite geometric simplicial complex, $X$ a topological space,
  and $e : |K| -> X$ a homeomorphism. Suppose $P subset X$ is finite and
  $g(P) subset P$ for every $g in Homeo(X)$. Then $e^(-1)(P)$ consists of
  vertices of $K$. In particular $|P|$ is at most the number of vertices of
  $K$.
] <prop-vertices>

#proof[
  Conjugating by $e$, we may assume $X = |K|$. Let $V$ be the vertex set and
  let
  $ W = {w in [0,1]^V : sum_(v in V) w_v = 1 "and" "supp"(w) in K}. $
  The map $beta : W -> |K|$, $beta(w) = sum_v w_v v$, is a continuous
  bijection. Injectivity uses affine independence of each face and the
  intersection axiom. The set $W$ is a finite union of closed coordinate
  simplices, hence compact. Since $|K|$ is Hausdorff, $beta$ is a homeomorphism.

  For $a in (0, infinity)^V$, define $sigma_a : W -> W$ by
  $ sigma_a (w)_v = (a_v w_v) / (sum_(u in V) a_u w_u). $
  This preserves supports, so it maps $W$ into $W$. It is continuous, and
  $sigma_(1 \/ a)$ is its inverse. Hence
  $beta compose sigma_a compose beta^(-1) in Homeo(|K|)$.

  Let $p in P$ and $w = beta^(-1)(p)$. Suppose that $w_i > 0$ and $w_j > 0$
  for two distinct vertices $i != j$. Let $a^((r))$ take the value $r + 1$ at $i$
  and $1$ elsewhere. The points $sigma_(a^((r)))(w)$, $r in NN$, are pairwise
  distinct. Indeed, comparing the ratios of their $i$- and $j$-coordinates
  gives $(r+1) w_i \/ w_j$. All these points lie in the finite set
  $beta^(-1)(P)$, which is a contradiction. So $w$ is supported on a single
  vertex $i$, which means $p = i$.
]

= Forcing a Chebyshev orbit <sec-forcing>

Let $f(x) = 2x^2 - 1$.

#lemma[
  For every $N >= 0$ and every $y in (-1, 1)$, the equation $f^([N])(x) = y$
  has exactly $2^N$ solutions in $(-1, 1)$. Every real solution of
  $f^([N])(x) = 0$ lies in $(-1, 1)$.
] <lem-roots>

#proof[
  Use induction on $N$. Let $y in (-1,1)$ and $alpha = sqrt((y+1) \/ 2)$. Then
  $alpha in (0, 1)$, and $f(x) = y$ exactly when $x = plus.minus alpha$. Both
  $plus.minus alpha$ lie in $(-1, 1)$. The solutions of
  $f^([N])(x) = alpha$ and of $f^([N])(x) = -alpha$ are disjoint sets of
  size $2^N$ each. For the second claim, if $f(z) in (-1,1)$ then
  $2 z^2 < 2$, so $z in (-1,1)$. Induct on $N$.
]

#remark[
  Since $f$ is the Chebyshev polynomial $T_2$ and $T_a compose T_b = T_(a b)$,
  we have $f^([N]) = T_(2^N)$. Its roots are $cos((2j-1) pi \/ 2^(N+1))$ for
  $1 <= j <= 2^N$. Equivalently, let $Lambda(t) = 1 - |2t - 1|$ be the tent map on
  $[0,1]$ and $h(t) = cos(pi t)$, a homeomorphism $[0,1] -> [-1,1]$. Then
  $h(Lambda(t)) = 2 h(t)^2 - 1 = f(h(t))$, hence $h compose Lambda^([N]) = f^([N]) compose h$.
  Since $h(1\/2) = 0$, $h$ maps the solutions of $Lambda^([N])(t) = 1\/2$, namely
  the points $(2j-1) \/ 2^(N+1)$, onto the roots of $f^([N])$. For
  $N = 2^n$ these are the $2^(2^n)$ points that Brown and Davenport define by a
  quantified formula of length linear in $n$ @BD07[Thm.~3]. Similarly,
  $"Re"(z^(2^N)) = f^([N])("Re" z)$ for $|z| = 1$ relates $f$ to the
  iterated powering of Davenport and Heintz @DH88.
] <rem-chebyshev>

Fix $k >= 1$ and index coordinates of $RR^k$ by ${0, dots, k-1}$. For
indices $a, b, c, d$ let
$ G_(a b c d) = (2 x_a^2 - x_b^2) x_d - x_c x_b^2. $

#definition[
  The _test set_ $Tests_k$ consists of the polynomials $x_i$, $x_i - 1$
  ($0 <= i < k$) and $G_(a b c d)$ ($0 <= a, b, c, d < k$). A map
  $g : Q_k -> RR^k$ is _admissible_ if it is continuous, $g(Q_k) subset Q_k$,
  and for all $x in Q_k$ and $p in Tests_k$
  $ p(x) = 0 <==> p(g(x)) = 0. $
] <def-admissible>

#lemma[
  If $x_b != 0$ and $x_d != 0$, then
  $G_(a b c d)(x) = 0 <==> f(x_a \/ x_b) = x_c \/ x_d$.
] <lem-graph>

#proof[Divide by $x_b^2 x_d$.]

#lemma(name: [Doubling])[
  Let $g$ be admissible, $n >= 0$, and $ell + 2n <= k$. Let $x in Q_k$ with
  $x_i = 0$ for all $i >= ell$. Let $a, b, c, d < ell$ with $x_b != 0$,
  $x_d != 0$ and
  $ f^([2^n]) (x_a \/ x_b) = x_c \/ x_d. $
  Then $g(x)_b != 0$, $g(x)_d != 0$, and
  $f^([2^n]) (g(x)_a \/ g(x)_b) = g(x)_c \/ g(x)_d$.
] <lem-doubling>

#proof[
  Write $y = g(x)$. Admissibility applied to the tests $x_b$ and $x_d$ gives
  $y_b != 0$ and $y_d != 0$. We induct on $n$, for all $ell, x, a, b, c, d$
  simultaneously. For $n = 0$ the claim follows from @lem-graph and
  admissibility for the test $G_(a b c d)$.

  For the inductive step, let $u = ell$, $v = ell + 1$ (so $v < k$), and
  $z = f^([2^n])(x_a \/ x_b)$. For $t in RR$ let $x(t)$ agree with $x$
  except that $x(t)_u = t z$ and $x(t)_v = t$. Then $x(0) = x$, and
  $t |-> x(t)$ is continuous. For all sufficiently small $t > 0$ the point
  $x(t)$ lies in $Q_k$, since $|x_u|, |x_v| = 0 < 1$. Moreover
  $x(t)_i = 0$ for $i >= ell + 2$, and $x(t)_v = t != 0$. At $x(t)$ we have
  $ f^([2^n])(x(t)_a \/ x(t)_b) = z = x(t)_u \/ x(t)_v, quad
    f^([2^n])(x(t)_u \/ x(t)_v) = f^([2^n])(z) = x(t)_c \/ x(t)_d, $
  where the second equation uses $f^([2^(n+1)]) = f^([2^n]) compose f^([2^n])$.
  Apply the induction hypothesis with $ell + 2$ in place of $ell$, to the
  quadruples $(a, b, u, v)$ and $(u, v, c, d)$. Write $y(t) = g(x(t))$. Then
  $y(t)_b, y(t)_v, y(t)_d != 0$ and
  $ f^([2^(n+1)])(y(t)_a \/ y(t)_b) = f^([2^n])(y(t)_u \/ y(t)_v) = y(t)_c \/ y(t)_d. $
  As $t -> 0^+$ we have $y(t) -> y$ by continuity of $g$. Since $y_b, y_d != 0$
  and $f$ is continuous, the outer terms converge to
  $f^([2^(n+1)])(y_a \/ y_b)$ and $y_c \/ y_d$, which are therefore equal.
]

Only the denominators of the two outer ratios need to stay bounded away
from zero. The intermediate ratio $y(t)_u \/ y(t)_v$ has been eliminated
before the limit is taken.

#proposition[
  Let $n >= 0$ and $k >= 2n + 3$. Put
  $ F_n = {(xi, 1, 0, dots, 0) in RR^k : f^([2^n])(xi) = 0}. $
  Then $|F_n| = 2^(2^n)$, $F_n subset Q_k$, and $g(F_n) subset F_n$ for every
  admissible $g$.
] <prop-forced>

#proof[
  By @lem-roots, $F_n$ has $2^(2^n)$ points, and they lie in $Q_k$. Let
  $p = (xi, 1, 0, dots, 0) in F_n$ and $y = g(p)$. The tests $x_1 - 1$ and
  $x_i$ ($i >= 2$) give $y_1 = 1$ and $y_i = 0$ for $i >= 2$. Apply
  @lem-doubling with $ell = 3$ and $(a, b, c, d) = (0, 1, 2, 1)$. The
  hypothesis reads $f^([2^n])(xi) = 0$, and the conclusion reads
  $f^([2^n])(y_0) = 0$. Hence $y in F_n$.
]

= Quadratic tests with a common scale <sec-quadratic>

The test set $Tests_k$ includes a cubic expression for each of the $k^4$
index quadruples. Some coincide or vanish identically. We now
replace it by a list of $O(k)$ polynomials of degree at most two, at the cost
of seven extra coordinates.

Fix $k >= 1$ and put $q = k + 7$. Write points of $RR^q$ as
$ z = (x, A, B, C, D, T, A', B'), quad x in RR^k. $
Let $iota : RR^k -> RR^q$, $iota(x) = (x, 0, dots, 0)$, and let
$pi : RR^q -> RR^k$ be the projection $z |-> x$.

#definition[
  The _mark list_ $Marks_k subset RR[z]$ consists of
  + the coordinates $z_j$ and the polynomials $z_j - 1$, for $0 <= j < q$;
  + the polynomials $A - T x_i$, $B - T x_i$, $C - T x_i$, $D - T x_i$,
    for $0 <= i < k$;
  + the polynomials $A' - A^2$, $B' - B^2$ and
    $H = (2A' - B') D - C B'$.
  A map $g : Q_q -> RR^q$ is _$Marks$-admissible_ if it is continuous,
  $g(Q_q) subset Q_q$, and $p(z) = 0 <==> p(g(z)) = 0$ for all $z in Q_q$
  and $p in Marks_k$.
] <def-marks>

#lemma[
  $|Marks_k| <= 6k + 17$. Every $p in Marks_k$ has degree at most $2$,
  depends on at most four of the coordinates, and satisfies $|p(z)| <= 4$
  for $z in Q_q$.
] <lem-marks>

#proof[
  The counts are $2q + 4k + 3 = 6k + 17$. The polynomial $H$ depends on
  $A', B', C, D$, and every other mark on at most three coordinates. On
  $Q_q$ we have $|H| <= 2|A' D| + |B' D| + |C B'| <= 4$, and every other mark
  is bounded by $2$.
]

The six polynomials $A - T x_a$, $B - T x_b$, $C - T x_c$, $D - T x_d$,
$A' - A^2$ and $B' - B^2$ _wire_ the auxiliary coordinates to the quadruple
$(a, b, c, d)$. On their common zero set,
#math.equation(block: true, numbering: "(1)", $ H = (2 T^2 x_a^2 - T^2 x_b^2) T x_d - T x_c dot T^2 x_b^2
    = T^3 G_(a b c d)(x). $) <eq-wiring>

#lemma(name: [Common scale])[
  Let $g$ be $Marks$-admissible and $x in Q_k$. Then
  $g(iota(x)) = iota(macron(g)(x))$ for a point $macron(g)(x) in Q_k$. If
  $G_(a b c d)(x) = 0$ for some $a, b, c, d < k$, then
  $G_(a b c d)(macron(g)(x)) = 0$.
] <lem-scale>

#proof[
  The seven auxiliary coordinates of $iota(x)$ vanish. They are marks, so the
  auxiliary coordinates of $g(iota(x))$ vanish too. This gives the first
  claim, with $macron(g)(x) = pi(g(iota(x))) in Q_k$.

  For $t in [0, 1]$ put
  $ y(t) = (x, t x_a, t x_b, t x_c, t x_d, t, t^2 x_a^2, t^2 x_b^2) in Q_q. $
  Then $y(0) = iota(x)$, and $y(t)$ lies on the common zero set of the six
  wiring marks. By admissibility so does $g(y(t))$. By @eq-wiring,
  $H(y(t)) = t^3 G_(a b c d)(x) = 0$, so $H(g(y(t))) = 0$. Applying
  @eq-wiring at $g(y(t))$ gives
  $ T(g(y(t)))^3 dot G_(a b c d)(pi(g(y(t)))) = 0. $
  For $t > 0$ the coordinate $T$ of $y(t)$ is $t != 0$. Since $T$ is a mark,
  $T(g(y(t))) != 0$ and so $G_(a b c d)(pi(g(y(t)))) = 0$. Letting
  $t -> 0^+$ and using continuity of $g$ at $iota(x)$, we obtain
  $G_(a b c d)(macron(g)(x)) = 0$.
]

The lemma gives only one direction of the cubic tests, because the curve
$y(t)$ is chosen in the source. The other direction comes from an inverse.
We allow the inverse to depend on the point, which will be needed in
@sec-markers.

#proposition(name: [Forcing with quadratic marks])[
  Let $n >= 0$ and $k >= 2n + 3$. Let $g$ be $Marks$-admissible, and suppose
  that for every $z in Q_q$ there is a $Marks$-admissible $r$ with
  $r(g(z)) = z$. Then $macron(g)$ is admissible in the sense of
  @def-admissible, and $g(iota(F_n)) subset iota(F_n)$.
] <prop-quad-forcing>

#proof[
  The map $macron(g) = pi compose g compose iota$ is continuous and maps
  $Q_k$ into $Q_k$. The tests $x_i$ and $x_i - 1$ of $Tests_k$ are marks,
  and $g(iota(x)) = iota(macron(g)(x))$, so they are preserved in both
  directions. If $G_(a b c d)(x) = 0$, then $G_(a b c d)(macron(g)(x)) = 0$ by
  @lem-scale. Conversely, suppose $G_(a b c d)(macron(g)(x)) = 0$. Choose
  $r$ with $r(g(iota(x))) = iota(x)$. Then
  $ macron(r)(macron(g)(x)) = pi(r(iota(macron(g)(x)))) = pi(r(g(iota(x)))) = x, $
  and @lem-scale applied to $r$ at the point $macron(g)(x)$ gives
  $G_(a b c d)(x) = 0$. So $macron(g)$ is admissible. By @prop-forced,
  $macron(g)(F_n) subset F_n$, and hence
  $g(iota(F_n)) = iota(macron(g)(F_n)) subset iota(F_n)$.
]

= Two topological tools <sec-topology>

We need one fact from dimension theory.

#lemma(name: [Dimension])[
  If $u : RR^a -> RR^b$ is continuous and injective, then $a <= b$.
] <lem-dim>

This is a classical consequence of Brouwer's invariance of domain.
The formalization proves @lem-dim directly. We sketch the argument.

#proof(name: [Sketch of the formal proof])[
  Suppose $a > b$. Restricting $u$ gives a continuous injection
  $v : RR^(b+1) -> RR^b$. Starting with $u_0 : RR^0 -> RR^b$ sending the
  unique point to zero, define $u_M (x_0, x') = v(x_0, u_(M-1)(x'))$ for
  $M >= 1$. Each $u_M : RR^M -> RR^b$ is continuous and injective. Take
  $M = 2b + 4$, and let $Delta$ be the $(b+1)$-skeleton of the standard simplex
  spanned by the unit vectors of $RR^M$. It has more $(b+1)$-faces than
  $b$-faces, so its top boundary map has a nonzero kernel. Thus
  $H_(b+1)(Delta; ZZ) != 0$. The map $u_M$ restricts to an embedding of the
  compact set $Delta$ into $RR^b$. Extend the inverse to a continuous
  $beta : RR^b -> RR^M$ by Tietze's theorem.

  Next we need a retraction onto $Delta$. Put
  $c_i (z) = max(z_i - "dist"(z, Delta), 0)$ and $rho(z) = c(z) \/ sum_i c_i (z)$.
  It is defined on the open set where the sum is positive and retracts this
  set onto $Delta$. To see that $rho(z) in Delta$, let $y$ be a nearest point
  of $Delta$ to $z$, lying on a face $sigma$. Every coordinate with $i in.not sigma$
  satisfies $z_i <= "dist"(z, Delta)$, so $c_i (z) = 0$.

  Cover $u_M (Delta)$ by finitely many closed cubes contained in the open
  set $beta^(-1)("dom" rho)$, and let $P$ be their union, a finite polyhedron.
  Then $rho compose beta compose (u_M |_Delta) = "id"_Delta$ factors through $P$. Hence
  $H_(b+1)(Delta)$ is a direct summand of $H_(b+1)(P) = 0$, which is a
  contradiction. The vanishing of homology of polyhedra in $RR^b$ above
  degree $b$ is proved in the Lean library by comparing singular and
  simplicial homology.
]

#lemma(name: [Rigid covers])[
  Let $X$ be a topological space covered by closed sets
  $T_1, dots, T_l$. Assume:
  + _(purity)_ every open set $U$ meeting $T_i$ contains a nonempty open set
    $V subset U inter T_i$;
  + _(monotonicity)_ if $e in Homeo(X)$, $U$ is open and nonempty,
    $U subset T_i$ and $e(U) subset T_j$, then $i <= j$.
  Then $e(T_i) = T_i$ for every $e in Homeo(X)$ and every $i$.
] <lem-rigid>

#proof[
  It suffices to show $e(T_i) subset T_i$ for all $e$; then apply this to
  $e^(-1)$. Suppose $x in T_i$ and $e(x) in.not T_i$. By purity applied to
  the open set $e^(-1)(X without T_i)$, there is a nonempty open
  $V subset T_i$ with $e(V) inter T_i = emptyset$. Pick $y in V$ and $j$ with
  $e(y) in T_j$. By purity again, there is a nonempty open
  $W subset e(V) inter T_j$. Monotonicity for $e$ on $e^(-1)(W) subset T_i$
  gives $i <= j$. Monotonicity for $e^(-1)$ on $W subset T_j$ gives $j <= i$.
  So $j = i$ and $W subset T_i inter e(V) = emptyset$, which is a
  contradiction.
]

= Shared spheres over a torus <sec-markers>

== The construction

Fix $n >= 0$ and put $k = 2n + 3$, $q = k + 7 = 2n + 10$ and
$ell = 6k + 19 = 12 n + 37$. By @lem-marks, $|Marks_k| + 2 <= ell$, so we can
fix polynomials $P_1, dots, P_ell in RR[z_0, dots, z_(q-1)]$ such that
$P_1 = P_2 = 0$, every element of $Marks_k$ occurs among them, and every
$P_i$ is either $0$ or an element of $Marks_k$. Put $D_i = 5i$.

The ambient space has dimension
$ m_0 = 2q + 7 ell = 88 n + 279, $
with coordinates
$ (z, w, r, u, y) in RR^q times RR^q times RR^ell times RR^ell times RR^(5 ell), $
where $y = (y_1, dots, y_(5 ell))$. Write $s(u) = sum_(i=1)^ell u_i$.

#construction(name: [The quadratic system])[
  Let $Sigma_n$ be the following list of polynomials:
  #set enum(numbering: "(E1)")
  + $z_j^2 + w_j^2 - 1$ for $0 <= j < q$ #h(1fr) ($q$ equations);
  + $4 r_i - P_i (z)$ for $1 <= i <= ell$ #h(1fr) ($ell$ equations);
  + $u_i r_i$ for $1 <= i <= ell$ #h(1fr) ($ell$ equations);
  + $u_i (s(u) - u_i)$ for $1 <= i <= ell$ #h(1fr) ($ell$ equations);
  + $y_j sum_(i : D_i < j) u_i$ for $1 <= j <= 5 ell$ #h(1fr) ($5 ell$ equations);
  + $sum_j y_j^2 + sum_i u_i^2 - s(u)$ #h(1fr) ($1$ equation).
  Let $X subset RR^(m_0)$ be its common zero set.
] <con-system>

Every polynomial in $Sigma_n$ has degree at most $2$. The list has
$q + 8 ell + 1 = 98 n + 307$ entries, counting repetitions and the zero
polynomials in (E5) for $j <= 5$. The coordinates $z_j, w_j$ describe a
point of the torus
$ M = {(z, w) in RR^q times RR^q : z_j^2 + w_j^2 = 1 "for all" j} tilde.equiv (S^1)^q, $
and $z in Q_q$ for $(z, w) in M$. The coordinates $r_i = P_i (z) \/ 4$ form a
graph over $M$; they only serve to keep (E3) quadratic. The $u_i$ are _tags_
and $y$ are the shared sphere coordinates.

#definition[
  For $1 <= i <= ell$ the _piece_ $Pi_i subset RR^(m_0)$ is the set of points
  $(z, w, r, u, y)$ with $(z, w) in M$, $r = P(z) \/ 4$, $P_i (z) = 0$,
  $u_a = 0$ for $a != i$, $y_j = 0$ for $j > D_i$, and
  $ (u_i - 1/2)^2 + sum_(j <= D_i) y_j^2 = 1/4. $
  The _pole set_ is $X_0 = {(z, w, P(z) \/ 4, 0, 0) : (z, w) in M}$.
] <def-pieces>

Thus $Pi_i$ is homeomorphic to $(M inter {P_i (z) = 0}) times S^(D_i)$, where
the sphere $S^(D_i)$ of radius $1\/2$ lives in the coordinates
$(u_i, y_1, dots, y_(D_i))$. The point $u_i = 0$, $y = 0$ is its _pole_.
The pole set $X_0$ is homeomorphic to $M$, and by @lem-structure(1) below the
map $(z, w, r, u, y) |-> (z, w, r, 0, 0)$ retracts $X$ onto $X_0$.

#lemma(name: [Structure of $X$])[
  + $X = union.big_(i = 1)^ell Pi_i$, and each $Pi_i$ is closed.
  + If $i != j$, then $Pi_i inter Pi_j subset X_0$. A point of $X_0$ lies in
    $Pi_i$ if and only if $P_i (z) = 0$. In particular $X_0 = Pi_1 inter Pi_2$.
  + $X subset [-1, 1]^(m_0)$, so $X$ is compact.
] <lem-structure>

#proof[
  (1) Each $Pi_i$ is closed, being defined by equations. Substituting shows
  that $Pi_i subset X$. Conversely, let $xi = (z, w, r, u, y) in X$. By (E1)
  and (E2), $(z, w) in M$ and $r = P(z) \/ 4$. Suppose first that $u_i != 0$
  for some $i$. Then (E4) gives $u_i = s(u)$, so
  $sum_(a != i) u_a = 0$. By (E4) again, $u_a^2 = u_a s(u)$ for every $a$.
  Summing over $a != i$ gives $sum_(a != i) u_a^2 = 0$, so $u_a = 0$ for all
  $a != i$. Then (E3) gives $r_i = 0$, that is, $P_i (z) = 0$. For $j > D_i$
  the sum in (E5) equals $u_i != 0$, so $y_j = 0$. Finally (E6) reads
  $sum_j y_j^2 + u_i^2 = u_i$, which is the sphere equation. So
  $xi in Pi_i$. If instead $u = 0$, then (E6) gives $y = 0$, so $xi in X_0$,
  and $X_0 subset Pi_1$ because $P_1 = 0$.

  (2) If $xi in Pi_i inter Pi_j$ with $i != j$, then $u_a = 0$ for $a != i$
  and for $a != j$, so $u = 0$. The sphere equation of $Pi_i$ then gives
  $y = 0$. The second claim is immediate from the definition, and the third
  follows since $P_1 = P_2 = 0$.

  (3) On $M$, $|z_j|, |w_j| <= 1$. By @lem-marks, $|r_i| = |P_i (z)| \/ 4 <= 1$.
  On $Pi_i$, the sphere equation gives $u_i in [0, 1]$ and $|y_j| <= 1\/2$,
  and the other coordinates vanish.
]

== The pieces are intrinsic

Each $P_i$ depends on at most four of the coordinates $z_0, dots, z_(q-1)$
(@lem-marks). The free circle factors provide local coordinates.

#lemma(name: [Charts])[
  Let $xi in Pi_i$, and let $F subset {0, dots, q-1}$ be a set with
  $|F| >= q - 4$ such that $P_i$ does not depend on the coordinates $z_a$,
  $a in F$. For every open set $O subset RR^(m_0)$ containing $xi$ there are a
  continuous injection $chi : RR^(|F| + D_i) -> RR^(m_0)$ and a nonempty open
  set $W subset RR^(|F| + D_i)$ with $chi(W) subset O inter Pi_i$.
] <lem-charts>

#proof[
  Write $xi = (z^0, w^0, r^0, u^0, y^0)$. Let $epsilon_a = 1$ if
  $w^0_a >= 0$ and $epsilon_a = -1$ otherwise, and let $delta = -1$ if
  $u^0_i <= 1\/2$ and $delta = 1$ otherwise. Write $t_+ = max(t, 0)$. For
  $(v, eta) in RR^F times RR^(D_i)$ let $chi(v, eta) = (z, w, r, u, y)$ where
  $ z_a = cases(v_a & "if" a in F, z^0_a & "otherwise"), quad
    w_a = epsilon_a sqrt((1 - z_a^2)_+), quad r = P(z)\/4, $
  $ y_j = cases(eta_j & "if" j <= D_i, 0 & "otherwise"), quad
    u_i = 1/2 + delta sqrt((1/4 - |eta|^2)_+), quad u_a = 0 "for" a != i. $
  The map $chi$ is continuous, and it is injective because $v$ and $eta$ can
  be read off from $z$ and $y$. Let
  $ W = chi^(-1)(O) inter {(v, eta) : |v_a| < 1 "for all" a in F, |eta|^2 < 1/4}. $
  It is open. For $(v, eta) in W$ we have $chi(v, eta) in Pi_i$: the circle
  and sphere equations hold by construction, $P_i (z) = P_i (z^0) = 0$ since
  $P_i$ does not depend on the coordinates in $F$, and the remaining
  conditions are built in. It remains to see that $W != emptyset$. Let
  $c = (z^0|_F, y^0_1, dots, y^0_(D_i))$. The choice of signs gives
  $chi(c) = xi$. For $0 < t < 1$ the point $t c$ satisfies the two strict
  inequalities, because $|z^0_a| <= 1$ and $|y^0|^2 <= 1\/4$. As $t -> 1$ we
  have $chi(t c) -> xi in O$, so $t c in W$ for $t$ close to $1$.
]

#lemma(name: [Upper bound])[
  If $psi : RR^d -> Pi_j$ is a continuous injection, then $d <= q + D_j$.
] <lem-upper>

#proof[
  Let $rho_j : Pi_j -> RR^(q + D_j)$ map a point to
  $(z, y_1, dots, y_(D_j))$. A point of $Pi_j$ is determined by
  $rho_j$ together with the signs of $w_0, dots, w_(q-1)$ and of
  $u_j - 1\/2$. Indeed, $w_a^2 = 1 - z_a^2$, $(u_j - 1\/2)^2 = 1\/4 - |y|^2$,
  $r = P(z)\/4$, and all other coordinates vanish. Consider the $q + 1$
  continuous functions $f_a = w_a compose psi$ and
  $f_q = (u_j - 1\/2) compose psi$ on $RR^d$. For a sign vector
  $e in {plus.minus 1}^(q+1)$ let $C_e = {v : f_a (v) = e_a |f_a (v)| "for all" a}$.
  These finitely many closed sets cover $RR^d$. By the Baire category theorem
  one of them, say $C_e$, has nonempty interior $O'$. On $O'$ the map
  $rho_j compose psi$ is injective. Precomposing with a continuous injection
  $RR^d -> O'$ and applying @lem-dim gives $d <= q + D_j$.
]

#proposition[
  Every $h in Homeo(X)$ satisfies $h(Pi_i) = Pi_i$ for all $i$.
] <prop-pieces>

#proof[
  We check the hypotheses of @lem-rigid for the closed cover
  $Pi_1, dots, Pi_ell$ of $X$ (@lem-structure).

  _Purity._ Let $U subset X$ be open and meet $Pi_i$ at a point $xi$. Write
  $U = O inter X$ with $O$ open in $RR^(m_0)$, and take $chi$ and $W$ from
  @lem-charts. Since $W$ is open, it contains a point $(v, eta)$ with
  $eta_1 != 0$. Then $chi(v, eta) in U inter Pi_i$ has $y != 0$, and the
  sphere equation forces $u_i != 0$. So
  $V = U inter {u_i != 0}$ is open in $X$ and nonempty. It is contained in
  $Pi_i$, because $u_i = 0$ on every $Pi_j$ with $j != i$.

  _Monotonicity._ Let $U subset Pi_i$ be open in $X$ and nonempty, and let
  $h(U) subset Pi_j$. Write $U = O inter X$ with $O$ open in $RR^(m_0)$.
  Pick $xi in U$ and choose $F$ as in @lem-charts, with $|F| >= q - 4$.
  The lemma gives $chi(W) subset O inter Pi_i subset U$.
  Composing a continuous injection $RR^(|F| + D_i) -> W$
  with $chi$ and $h$ gives a continuous injection
  $RR^(|F| + D_i) -> Pi_j$. By @lem-upper,
  $ q - 4 + 5i <= |F| + D_i <= q + D_j = q + 5j. $
  Hence $5(i - j) <= 4$, so $i <= j$.
]

#remark[
  We need no regularity hypothesis on the zero set of a mark.
  Indeed, @lem-charts only uses the
  circle factors on which the mark does not depend. A constant spacing of
  the sphere dimensions therefore suffices. Since all pieces share the
  coordinates $y$, the total number of coordinates is linear in the number
  of marks. With disjoint blocks of coordinates for each marker and a
  spacing of $q+1$, the blocks alone would use
  $(q+1) sum_(i=1)^ell i = Theta(q ell^2)$ coordinates, cubic in $n$.
] <rem-spacing>

== The forced set

For a sign vector $epsilon in {plus.minus 1}^q$ define the section
$ hat(sigma)_epsilon : Q_q -> X_0, quad
  hat(sigma)_epsilon (z) = (z, (epsilon_a sqrt(1 - z_a^2))_a, P(z)\/4, 0, 0). $
It is continuous, and every point of $X_0$ equals $hat(sigma)_epsilon (z)$
for its own $z$ and a suitable $epsilon$. Let
$pr : RR^(m_0) -> RR^q$ be the projection onto the $z$-coordinates.

#proposition[
  Let $F_n$ and $iota$ be as in Sections @sec-forcing[] and @sec-quadratic[],
  and let
  $ cal(P) = {hat(sigma)_epsilon (iota(p)) : epsilon in {plus.minus 1}^q, p in F_n} subset X_0. $
  Then $cal(P)$ is finite, $|cal(P)| >= 2^(2^n)$, and $h(cal(P)) subset cal(P)$
  for every $h in Homeo(X)$.
] <prop-forced-X>

#proof[
  Each $z in iota(F_n)$ has exactly one coordinate of absolute value one,
  namely $z_1 = 1$, since $|z_0| < 1$ by @lem-roots. Thus $w_1 = 0$ and the
  other $q-1$ signs are independent, giving
  $|cal(P)| = 2^(q-1) dot 2^(2^n)$. Let $h in Homeo(X)$. By
  @prop-pieces and @lem-structure(2), $h(X_0) = h(Pi_1 inter Pi_2) = X_0$. For
  $epsilon in {plus.minus 1}^q$ put
  $ g_(h, epsilon) = pr compose h compose hat(sigma)_epsilon : Q_q -> Q_q. $

  _$g_(h, epsilon)$ is $Marks$-admissible._ It is continuous, and its values
  lie in $Q_q$ because $h$ preserves $X_0$. Let $p in Marks_k$, say
  $p = P_i$. By @lem-structure(2) and @prop-pieces,
  $ p(z) = 0 <==> hat(sigma)_epsilon (z) in Pi_i
    <==> h(hat(sigma)_epsilon (z)) in Pi_i <==> p(g_(h,epsilon)(z)) = 0, $
  where the last step uses $h(hat(sigma)_epsilon (z)) in X_0$.

  _Pointwise inverses._ Let $z in Q_q$. The point $h(hat(sigma)_epsilon (z)) in X_0$
  equals $hat(sigma)_(epsilon')(g_(h,epsilon)(z))$ for some $epsilon'$. Then
  $g_(h^(-1), epsilon')(g_(h, epsilon)(z)) = pr(hat(sigma)_epsilon (z)) = z$,
  and $g_(h^(-1), epsilon')$ is $Marks$-admissible by the previous paragraph.

  By @prop-quad-forcing, $g_(h,epsilon)(iota(F_n)) subset iota(F_n)$. Now
  let $hat(sigma)_epsilon (iota(p)) in cal(P)$. Its image under $h$ lies in
  $X_0$, and its projection $g_(h,epsilon)(iota(p))$ lies in $iota(F_n)$. Every
  point of $X_0$ over a point of $iota(F_n)$ belongs to $cal(P)$. Hence
  $h(cal(P)) subset cal(P)$.
]

The construction of the induced map uses a choice of section $epsilon$.
The section through the image point may vary with the point, which is why
@prop-quad-forcing allows pointwise inverses.

= Proofs of the main theorems <sec-proofs>

== Quadratic systems

#proof(name: [Proof of @thm-quad])[
  Take the $98 n + 307$ polynomials $Sigma_n$ of @con-system, in
  $88 n + 279$ variables and of degree at most $2$. Their common zero set
  $X$ lies in $[-1,1]^(88 n + 279)$ by @lem-structure. Let $K$ be a finite
  geometric simplicial complex and $e : |K| -> X$ a homeomorphism. By
  @prop-forced-X, the finite set $cal(P)$ is mapped into itself by every
  self-homeomorphism of $X$ and has at least $2^(2^n)$ points. By
  @prop-vertices, $K$ has at least $2^(2^n)$ vertices.
]

== One quartic equation

#proof(name: [Proof of @thm-main])[
  Let $m >= 279$, $n = floor((m - 279)\/88)$ and
  $p = m - 279 - 88 n in {0, dots, 87}$. Consider the $98 n + 307 + p$
  polynomials in $m = 88 n + 279 + p$ variables consisting of $Sigma_n$ and
  the coordinates $x_e$ of the $p$ extra variables. Let
  $g = sum_f f^2$, the sum over all these polynomials. Then
  $Z(g) = X times {0}$, which lies in $[-1,1]^m$ and is homeomorphic to $X$.
  @thm-quad gives the vertex bound.

  The degree of $g$ is at most $4$. Its homogeneous part of degree $4$ is
  $sum_f f_2^2$, where $f_2$ is the degree-two part of $f$. This is a sum of
  squares of real forms, not all zero (for instance $u_1 r_1 in Sigma_n$).
  Evaluating at a point where some $f_2$ is nonzero shows that it is a
  nonzero polynomial. So $g$ has degree exactly $4$.
]

The same argument gives the formula of size $6$: the closed formula
$g >= 0 and g <= 0$ has one polynomial, of degree $4$.

#remark[
  By @rem-chebyshev, the forced points of $Z(g)$ are explicit. They are the
  points with
  $ z = (cos((2j - 1) pi \/ 2^(2^n + 1)), 1, 0, dots, 0), quad
    w_a = plus.minus sqrt(1 - z_a^2), quad r = P(z)\/4, quad u = 0, quad y = 0, $
  and vanishing padding coordinates, for $1 <= j <= 2^(2^n)$.
] <rem-explicit>

== Contractible inputs

Let $X^+ = X inter {w_a >= 0 "for all" a, u_i <= 1\/2 "for all" i}$ and
$Pi_i^+ = Pi_i inter X^+$. Each $Pi_i^+$ is homeomorphic to
$(Q_q inter {P_i = 0}) times B^(D_i)$, where the closed ball $B^(D_i)$ is the
lower hemisphere $u_i <= 1\/2$ of the sphere, with the pole at its centre.
The pole set becomes $X_0^+ = X_0 inter X^+$, the image of
$hat(sigma)_+ := hat(sigma)_((1, dots, 1))$, which is homeomorphic to $Q_q$.

#lemma[
  Lemmas @lem-structure[]–@lem-upper[] and Propositions @prop-pieces[] and
  @prop-forced-X[] hold for $X^+$, $Pi_i^+$ and $X_0^+$, with $epsilon$
  restricted to $(1, dots, 1)$ in @prop-forced-X.
] <lem-half>

#proof[
  @lem-structure is unchanged. In @lem-charts, if $xi in Pi_i^+$ then
  $epsilon_a = 1$ for all $a$ and $delta = -1$. So $chi$ takes values with
  $w >= 0$ and $u_i <= 1\/2$, and $chi(W) subset O inter Pi_i^+$.
  @lem-upper applies to the subset $Pi_j^+$ of $Pi_j$. The proof of
  @prop-pieces goes through unchanged. In the proof of @prop-forced-X
  we use only the positive section. Each $z in iota(F_n)$ has exactly one lift to
  $X_0^+$, so the invariant set has $2^(2^n)$ elements.
]

#lemma[
  $X^+$ is contractible.
] <lem-contractible>

#proof[
  For $t in [0, 1]$ and $c in [0, 1\/2]$ put
  $phi_t (c) = 1/2 - sqrt(1/4 - t^2 (1/4 - (c - 1/2)^2))$, and define
  $ H_t (z, w, r, u, y) = (z, w, r, (phi_t (u_a))_a, t y). $
  We have $phi_t (0) = 0$ and $phi_1 (c) = c$ for $c <= 1\/2$, so
  $H_1 = "id"$. On $Pi_i^+$ the sphere equation gives
  $1/4 - (u_i - 1/2)^2 = |y|^2$, hence
  $ (phi_t (u_i) - 1/2)^2 + |t y|^2 = 1/4 - t^2 |y|^2 + t^2 |y|^2 = 1/4, $
  and $phi_t (u_i) <= 1\/2$. So $H_t$ maps $Pi_i^+$ into itself. The
  homotopy $H$ is continuous, and $H_0$ maps $X^+$ onto $X_0^+$ by
  $xi |-> hat(sigma)_+ (pr(xi))$. Thus $"id"_(X^+)$ is homotopic to
  $hat(sigma)_+ compose pr$, which factors through the convex set $Q_q$. So
  $X^+$ is contractible.
]

#proof(name: [Proof of @thm-contr])[
  Let $phi$ be the single conjunction of the atoms $f >= 0$ and $-f >= 0$ for
  $f in Sigma_n$, $w_a >= 0$ for $0 <= a < q$, and $1/2 - u_i >= 0$ for
  $1 <= i <= ell$. Its realization is $X^+$, which lies in
  $[-1,1]^(88 n + 279)$ and is closed, hence compact. It is contractible by
  @lem-contractible. The formula contains at most
  $2(98 n + 307) + q + ell = 210 n + 661$ distinct polynomials, all of degree
  at most $2$, so $"size"(phi) <= 2(210 n + 661) + 2 = 420 n + 1324$. The
  vertex bound follows from @lem-half and @prop-vertices as in the proof of
  @thm-quad.
]

= Consequences <sec-consequences>

== The singly exponential triangulation conjectures

@cor-sexp refutes both the existence form and the effective form of the
singly exponential triangulation conjecture. The effective form also bounds
the complexity of the homeomorphism's graph, so it implies the existence
form. In particular, no algorithm can explicitly list the simplices of a
triangulation of every compact semialgebraic set in time $(s d)^(m^(O(1)))$.
The output alone may need
$2^(2^(Omega(m)))$ simplices, even for the zero set of a single quartic.

== Optimal exponent and minimal degree

The lower bound of @cor-exponent follows from @thm-main, since
$floor((m-279)\/88) >= m\/88 - 367\/88 > m\/88 - 5$. The upper bound is the
cylindrical decomposition bound $(s d)^(2^(O(m)))$ @BPR06[Ch.~5] with
$s = 1$. It remains to treat small degrees.

#proposition[
  Let $m >= 2$ and let $g in RR[x_1, dots, x_m]$ have degree at most $3$.
  If $Z(g)$ is compact, then $Z(g)$ is empty, a point, or an ellipsoid. In
  particular it has a triangulation with at most $2^(m+1)$ simplices.
] <prop-low-degree>

#proof[
  If $g$ is constant, then $Z(g)$ is empty or $RR^m$. Suppose $g$ has odd
  degree $d$, with leading form $g_d$. Since $g_d (-v) = -g_d (v)$ and
  $g_d != 0$, there is a unit vector $v$ with $g_d (v) > 0 > g_d (-v)$. For
  large $R$ we get $g(R v) > 0 > g(-R v)$. The sphere of radius $R$ is
  connected because $m >= 2$, so it meets $Z(g)$. Hence $Z(g)$ is unbounded.

  Suppose $g(x) = x^top A x + b^top x + c$ with $A != 0$ symmetric. If $A$ is
  positive or negative definite, completing the square shows that $Z(g)$ is
  empty, a point, or an ellipsoid. Otherwise there is $v != 0$ with
  $v^top A v = 0$. Along lines in direction $v$,
  $g(x + t v) = g(x) + t (2 x^top A v + b^top v)$ is affine in $t$. If
  $A v = 0$ and $b^top v = 0$, then $Z(g)$ is invariant under translation by
  $RR v$, so it is empty or unbounded. If $A v = 0$ and $b^top v != 0$, every
  such line meets $Z(g)$, including lines arbitrarily far from the origin
  since $m >= 2$. If $A v != 0$, take $w = A v$, which is perpendicular to $v$.
  On the line $lambda w + RR v$ the slope is $2 lambda |w|^2 + b^top v$,
  nonzero for all sufficiently large $|lambda|$. Thus $Z(g)$ meets lines
  at distance $|lambda| |w|$ from the origin and is unbounded.

  An ellipsoid is homeomorphic to $S^(m-1)$, which is triangulated by the
  boundary of an $m$-simplex with $2^(m+1) - 2$ faces.
]

For $m = 1$ a nonzero polynomial of degree at most three has at most
three real roots, and $x^3 - x$ attains this bound. Thus $tau_3 (1) = 3$.
A compact set defined by linear equations in any dimension is empty or a point.
So degree four is optimal for a single equation, and degree two for
systems of equations. Since the zero set of a polynomial of odd degree in
at least two variables is never compact, the next case after quadrics is
precisely the case of quartics.

== Regular CW complexes

#corollary[
  Every finite regular CW complex homeomorphic to one of the sets of
  Theorems @thm-main[], @thm-quad[] or @thm-contr[] has at least as many
  zero-cells as the vertex bound stated there.
] <cor-cw>

#proof[
  Let $p$ lie in an open cell of dimension $j > 0$. Identify its closure
  with a closed ball by regularity. A homeomorphism fixing the boundary
  can send $p$ to any interior point, by mapping the segments from $p$ to
  the boundary linearly onto the segments from the new point to the same
  boundary points. Extend by the identity on the remaining $j$-skeleton.

  In a regular CW complex the boundary of each cell is a subcomplex
  @Bjo84. Thus a homeomorphism of the skeleton preserving each cell
  preserves the boundary of every cell of the next dimension. Extend over
  each such closed ball by coning its boundary homeomorphism. These maps
  agree on overlaps and glue to a homeomorphism since the complex is finite.
  Induction gives infinitely many possible images of $p$ in the whole
  complex. Hence the finite invariant sets constructed in @prop-forced-X
  and @lem-half, transported by the given homeomorphisms, consist of
  zero-cells.
]

In particular the vertex bound holds for every finite polyhedral complex
whose underlying space is homeomorphic to one of these sets.

== Whitney stratifications

Recall that a Whitney stratification of a closed set $S subset RR^m$ is a
locally finite partition of $S$ into connected smooth submanifolds
(_strata_) that satisfies the frontier condition and Whitney's condition (b).

#proposition[
  Let $S subset RR^m$ be compact with a Whitney stratification. Let $p$ lie
  in a stratum of positive dimension. Then the orbit of $p$ under $Homeo(S)$
  is infinite. Consequently, if $P subset S$ is finite and $g(P) subset P$
  for every $g in Homeo(S)$, then every point of $P$ is a 0-dimensional
  stratum.
] <prop-whitney>

#proof[
  Let $Y$ be the stratum containing $p$ and $j = dim Y >= 1$. By the
  Thom--Mather local structure theorem @Mat12 @GM88[Part I, §1.4], $p$ has an
  open neighbourhood $U$ in $S$ with a homeomorphism
  $theta : U -> B times "cone"^circle.small (L)$. Here $B$ is the open unit
  ball of $RR^j$ and $L$ is a compact space. For $L != emptyset$ the open
  cone is $(L times [0, 1)) \/ (L times {0})$ with apex $*$. For an empty
  link the cone is a single point $*$. In both cases $theta(p) = (0, *)$.

  Fix a unit vector $nu in RR^j$ and a smooth bump function
  $chi : RR^j -> [0, 1]$ supported in the ball of radius $1\/2$ with
  $chi(0) = 1$. For $s in [0, s_0]$, with $s_0 > 0$ so small that
  $s_0 dot "Lip"(chi) < 1$, the map $phi_s (y) = y + s chi(y) nu$ is a
  homeomorphism of $RR^j$ supported in the ball of radius $1\/2$. It depends
  continuously on $s$, and so does its inverse. Indeed, solving
  $phi_s(y) = x$ amounts to finding the fixed point of the uniform
  contraction $y |-> x - s chi(y) nu$. Let $r(c)$ denote the radial
  coordinate of a cone point $c$, with $r(*) = 0$. Define
  $ Psi_s(y, c) = (phi_(lambda(c)) (y), c), quad
    lambda(c) = s max(0, 1 - 2r(c)). $
  This homeomorphism of the product is the identity outside the compact
  set $overline(B)_(1\/2) times {c : r(c) <= 1\/2}$. So
  $theta^(-1) Psi_s theta$ extends by the identity to a self-homeomorphism of
  $S$. It sends $p$ to $theta^(-1)(s nu, *)$. Different values of
  $s in (0, s_0]$ give different images.
]

The argument only uses the conical local structure along strata. It
therefore also gives the orbit conclusion for locally cone-like
stratifications @Sie72. Connectedness ensures that each zero-dimensional
stratum consists of a single point.

Together with our theorems, this proves @cor-whitney-intro. Mostowski and
Rannou @MR91 compute the canonical Whitney stratification of a complex
algebraic set $X subset CC^n$ defined by equations whose degrees sum to $D$.
Their algorithm runs in time $D^(n^(O(k)))$ and outputs
$D^(n^(O(k)))$ strata, where $k$ is the number of nonempty sets in the
associated filtration. Rannou @Ran98 gives an upper bound for computing
semialgebraic Whitney stratifications that is doubly exponential in the
depth of the filtration. Helmer and Mohr @HM25 give faster algorithms for
complex varieties and an algorithm for minimizing a stratification.
Over $RR$ their stratification algorithm still applies, but minimization
need not give a minimal real Whitney stratification @HM25[Rem.~3.10].
As in our convention, the strata in @MR91 and @HM25 are the connected
components of the differences of successive filtration sets. None of these
works gives a lower bound.
@cor-whitney-intro shows that doubly exponential growth in $m$ is
unavoidable for the _number_ of connected strata, even for the zero set
of a single quartic. The singly exponential smooth stratification scheme
of Chazelle, Edelsbrunner, Guibas and Sharir @CEGS91 therefore cannot
guarantee such conical neighbourhoods along all its cells.

Grigoriev and Milman @GM12[§1] describe the validity of a doubly
exponential lower bound on the computational complexity of stratifications
as a long-standing problem. They propose to attack it by finding polynomial
maps whose universal Thom--Whitney (a) stratification has quasistrata
(associated with the Glaeser bundle) of degree doubly exponential in the
dimension. In @GM12[§9] they note that only an exponential lower bound is
obvious, and ask whether their doubly exponential upper bound is sharp.
@cor-whitney-intro gives a different kind of obstruction. It is based on
the cardinality of an intrinsically distinguished finite set, not on the
degree of the strata. It is a lower bound on the size of the output when
the connected strata are listed one by one, and it concerns
Whitney (b) stratifications, which have the conical structure used in
@prop-whitney. We do not claim that it settles the computational
question of @GM12. An algorithm may output disconnected strata or
describe unions of strata succinctly, for instance as algebraic sets, and
such output models would need a separate analysis. In particular, the
algorithms of @MR91 and @HM25 represent a stratification by its filtration.
A doubly exponential number of connected strata does not by itself imply
a doubly exponential number of filtration levels.

== What the construction does not do

The set of @thm-contr is contractible, so the lower bound does not
require large Betti numbers or torsion. In particular, it is
consistent with our results that every compact semialgebraic set is
homotopy equivalent to a simplicial complex with $(s d)^(m^(O(1)))$
simplices. Such a bound would imply the torsion bound in @sec-open.

The inequalities in @thm-contr are essential for contractibility. A compact
contractible real algebraic set is a point. Indeed, suppose it has a
triangulation of dimension $d > 0$. By Sullivan's theorem @Sul71, each
point link has even Euler characteristic. This parity is intrinsic, since
the reduced homology of the link is the local homology at the point
shifted by one degree. Consider a face of dimension $d-1$ incident to
$r >= 1$ top-dimensional simplices. At an interior point the link is the
$(d-1)$-fold suspension of $r$ points. Its Euler characteristic has the
parity of $r$, since suspension sends $chi$ to $2-chi$. Thus the sum of
all $d$-simplices is a nonzero cycle over $ZZ\/2$, and there are no
$(d+1)$-simplices to bound it. This contradicts contractibility. In
dimension zero, connectedness gives a single point.

On a positive-dimensional manifold without boundary, homeomorphisms
supported in a coordinate ball can move its centre to infinitely many
points. Thus our method does not apply to smooth compact hypersurfaces
$Z(g)$ with $m >= 2$ and $nabla g != 0$ on $Z(g)$.

= Formal verification <sec-lean>

The formalization is written in Lean 4 (toolchain `v4.34.1`) against a
pinned revision of Mathlib. The Lean source is available publicly at https://github.com/anj1/SemialgebraicTriangulation\.
 The definitions are fixed in
`Triang/Statements.lean`. In the formal conjectures a triangulation is a
finite geometric simplicial complex in some $RR^N$ (Mathlib's
`Geometry.SimplicialComplex`) together with a semialgebraic homeomorphism
from its underlying space onto the set. Its size `numSimplices` counts all
faces. The conjectures refuted in @cor-sexp are stated as follows:

```lean
def singlyExp (C : ℕ) (k sd : ℕ) : ℕ := sd ^ ((k + 1) ^ C)

def TriangulationSizeWithin (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ClosedFormula k), Bornology.IsBounded φ.realization →
    ∃ T : Triangulation φ.realization, T.numSimplices ≤ B k φ.size

def SinglyExpTriangulation : Prop :=
  ∃ C : ℕ, TriangulationSizeWithin (singlyExp C)

def SinglyExpEffectiveTriangulation : Prop :=
  ∃ C : ℕ, EffectiveTriangulationWithin (singlyExp C)
```

The effective variant also requires the ambient dimension $N$ and the
complexity of a quantifier-free description of the graph of the
homeomorphism to be at most `singlyExp C k φ.size`. The main results are in
the namespace `SemialgebraicTriangulation.Lower.Quadratic`. The file
`Problems/linearTriangulationLowerBound.lean` spells out the quantifiers
over complexes and homeomorphisms. For @thm-main the statement is

```lean
example (m : ℕ) (hm : 279 ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧
      let S := {x : RSpace m | eval x g = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → 2^(2^((m-279)/88)) ≤ K.vertices.ncard
```

In the following statements, `Hard n X` says that every finite geometric
simplicial complex homeomorphic to `X` has at least `2^(2^n)` vertices.
The homeomorphism can be an arbitrary `≃ₜ`.

```lean
theorem linear_quadratic_inputs (n : ℕ) :      -- Theorem 2
    ∃ f : Fin (98*n+307) → Poly (88*n+279), (∀ i, (f i).totalDegree ≤ 2) ∧
      zeroSet f ⊆ cube _ ∧ IsCompact (zeroSet f) ∧ Hard n (zeroSet f)

theorem quartic_formula (m : ℕ) (hm : 279 ≤ m) : -- formula of size six
    ∃ φ : ClosedFormula m, φ.polys.card = 1 ∧ φ.size = 6 ∧
      (∀ g ∈ φ.polys, g.totalDegree = 4) ∧ IsCompact φ.realization ∧
      Hard ((m-279)/88) φ.realization

theorem contractible_inputs (n : ℕ) :          -- Theorem 3
    ∃ φ : ClosedFormula (88*n+279), φ.clauses.length = 1 ∧
      φ.size ≤ 420*n+1324 ∧ (∀ g ∈ φ.polys, g.totalDegree ≤ 2) ∧
      φ.realization ⊆ cube _ ∧ IsCompact φ.realization ∧
      ContractibleSpace φ.realization ∧ Hard n φ.realization

theorem not_singlyExpTriangulation : ¬ SinglyExpTriangulation
theorem not_singlyExpEffectiveTriangulation : ¬ SinglyExpEffectiveTriangulation
```

The two negations are in the parent namespace
`SemialgebraicTriangulation`. In @thm-contr the use of only $p >= 0$
atoms follows from the definition of `conjunction` in `Hemisphere.lean`.
The formal proof of exact degree four avoids the leading-form argument
by adding the square of one quadratic equation a second time if necessary.

The two negative theorems were proved first, from an earlier construction
that remains in the library as `Lower.hard_inputs`. It uses the cubic tests
of @sec-forcing directly, together with a separate block of cube
coordinates for each marker. This gives sets in dimension $O(n^9)$,
defined by $O(m)$ polynomials of degree at most $3$. The intermediate theorem
`Lower.Quadratic.hard_inputs` combines those markers with the quadratic marks
of @sec-quadratic, giving dimension $O(n^3)$ and degree $2$. Both are
superseded by @thm-main, from which @cor-sexp follows directly.

The command `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound` for all theorems above. No `sorry`, additional axioms,
`native_decide` or `implemented_by` are used.

#show figure.where(kind: table): set text(size: 9.5pt)
#show figure.where(kind: table): set par(justify: false)
#figure(
  table(
    columns: (auto, 1fr, auto),
    align: (left, left, left),
    stroke: 0.4pt,
    inset: 5pt,
    table.header([*File*], [*Content*], [*Paper*]),
    [`InvariantVertices`], [barycentric scaling; finite invariant sets are vertices], [@prop-vertices],
    [`Iteration`], [Chebyshev roots, tests, doubling, forced set], [@sec-forcing],
    [`Skeleton`, `Dimension`], [skeleta with nonzero top homology; continuous injections], [@lem-dim],
    [`Markers`], [rigid covers; disjoint cube markers], [@lem-rigid],
    [`MarkedFormula`, `LowerBound`], [original cubic construction; refutations], [@cor-sexp],
    [`Quadratic`], [mark list, common scale, forcing with quadratic marks], [@sec-quadratic],
    [`Torus`], [product of circles and its sections], [@sec-markers],
    [`SharedSpheres`], [tag equations, pieces, common pole], [@lem-structure],
    [`MarkerCharts`], [charts, purity, upper bound, preserved pieces], [@prop-pieces],
    [`LinearMarkers`], [marker list, induced maps, forced set], [@prop-forced-X],
    [`MarkerEquations`], [the system $Sigma_n$ and its pieces], [@con-system],
    [`Quartic`], [quadratic systems, sum of squares and padding], [Theorems @thm-main[]–@thm-quad[]],
    [`Hemisphere`], [half version, contraction, single clause], [@thm-contr],
  ),
  caption: [Files of the lower-bound development (about 2,900 lines), excluding
    the earlier library on simplicial and singular homology.],
) <tab-files>

To build the library and check the results, run

```sh
lake exe cache get && lake build
lake env lean Problems/linearTriangulationLowerBound.lean
lake env lean Problems/not_singlyExpTriangulation.lean
lake env lean Problems/not_singlyExpEffectiveTriangulation.lean
```

= Open problems <sec-open>

+ _Constants._ For $m >= 279$, @cor-exponent places $log_2 log_2 tau_4 (m)$ between
  $m\/88 - 5$ and $C m$ for some constant $C$. What is the correct constant?
  Does $log_2 log_2 tau_4 (m) \/ m$ converge?
+ _Homotopy models._ Is every compact semialgebraic set homotopy
  equivalent to a finite simplicial complex with $(s d)^(m^(O(1)))$
  simplices? A quasi-singly exponential bound $(s d)^(m^(O(log m)))$ would
  already be new.
+ _Torsion._ For compact semialgebraic $S subset RR^m$, is
  $log_2 |"Tors" H_i (S; ZZ)| <= (s d)^(m^(O(1)))$ uniformly in $i$?
  A negative answer would also rule out singly exponential homotopy models.
  Indeed, for a complex with $M$ faces the torsion order is bounded by
  $(2 M^2 + 1)^M$ in every degree (`Chains.torsion_count` in `Triang/Torsion.lean`).
+ _Smooth hypersurfaces._ Is there a family of smooth compact hypersurfaces
  $Z(g_m) subset RR^m$ of bounded degree, or even of degree polynomial in
  $m$, whose triangulations need doubly exponentially many simplices? Such a lower
  bound in positive dimension would require a different argument.
+ _Leray covers._ Does every compact semialgebraic set admit a cover by
  $(s d)^(m^(O(1)))$ closed semialgebraic sets of complexity
  $(s d)^(m^(O(1)))$, such that all nonempty intersections are contractible?
  Such covers do not require a triangulation, so our argument does not
  apply.

#heading(numbering: none)[AI Disclosure]
Generative AI tools were used extensively in this work. GPT-6.3 Astra
(OpenAI) @OpenAI26 was used to explore the conjectures, develop proof
strategies and derive intermediate results. Claude Opus 5.5 (Anthropic)
@Ant26 was used to draft the manuscript. The author checked the arguments and takes
full responsibility for its correctness and originality.

#set text(size: 10pt)
#bibliography("refs.bib", style: "springer-mathphys", title: [References])
