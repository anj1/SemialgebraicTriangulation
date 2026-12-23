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
// The numeric bibliography style drops citation locators; put them back
// inside the brackets, e.g. "[16, Thm. 3]".
#show cite: it => {
  if it.supplement == none { return it }
  let supp = it.supplement
  show regex("\]$"): _ => [, #supp\]]
  cite(it.key)
}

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
#let Eqs = $cal(E)$
#let liminfop = math.op("lim inf", limits: true)
#let limsupop = math.op("lim sup", limits: true)
#let pr = math.op("pr")
#let lbl = math.op("lab")

// ---------- title ----------
#align(center)[
  #block(text(size: 16pt, weight: "bold")[
    Triangulating quartic zero sets requires \ doubly exponentially many simplices
  ])
  #v(0.6em)
  #text(size: 12pt)[Alireza Nejati]
  #v(0.2em)
  #text(size: 10pt, style: "italic")[Independent Researcher]
  #v(0.4em)
  #text(size: 10pt)[22 December 2026]
]

#v(1em)
#pad(x: 2.2em)[
  #set text(size: 10pt)
  #set par(justify: true)
  *Abstract.* For every $m >= 37$ we construct a real polynomial $g$ of
  degree four in $m$ variables whose zero set $Z(g)$ is a compact subset of
  $[-1,1]^m$, such that every finite simplicial complex homeomorphic to $Z(g)$
  has at least $2^(3^((m - 12 sqrt(m) - 27)\/3))$ vertices. The same set is
  the common zero set of $O(sqrt(m))$ quadratics, and a contractible variant
  is defined by $O(sqrt(m))$ weak quadratic inequalities. An explicit count
  for cylindrical triangulations gives an upper bound of
  $2^(2^(m + O(log m)))$ simplices, so the worst-case triangulation size
  $tau_4 (m)$ satisfies
  $(log_2 3)\/3 <= liminfop log_2 log_2 tau_4 (m) \/ m
    <= limsupop log_2 log_2 tau_4 (m) \/ m <= 1$.
  Degree four is minimal: in at least two variables, compact zero sets of
  degree at most three are empty, points or ellipsoids. Hence there is no
  singly exponential bound on triangulation size for compact semialgebraic
  sets, even for arbitrary homeomorphisms. The proof forces vertices at a
  finite set of points fixed by every isotopy starting at the identity.
  Invariance under all isotopies acts as a universal quantifier and allows a
  repeated-composition construction in the spirit of Fischer--Rabin and
  Davenport--Heintz, here with a quantifier-free input. As a corollary, every
  Whitney stratification of $Z(g)$ into connected strata has doubly
  exponentially many zero-dimensional strata. The examples nevertheless have
  closed Leray covers of polynomial size, singly exponential homotopy models
  and torsion-free homology. The lower bounds, including the coefficient
  $(log_2 3)\/3$, and the refutations of the singly exponential
  triangulation conjectures are formally verified in Lean 4 with Mathlib.

  #v(0.4em)
  *Keywords.* Semialgebraic sets, triangulation, complexity lower bounds,
  Whitney stratifications, formal verification.

  *MSC 2020.* 14P10, 57Q15, 14Q20, 68W30, 68V15.
]

#v(0.8em)

= Introduction <sec-intro>

== Background

Every compact semialgebraic set $S subset RR^m$ is homeomorphic, by a
semialgebraic homeomorphism, to the underlying space of a finite simplicial
complex @Loj64 @Hir75 @BCR98. Effective versions of this theorem go through
cylindrical algebraic decomposition @Col75. If $S$ is described by $s$
polynomials of degree at most $d$, the resulting triangulation has
$(s d)^(2^(O(m)))$ simplices @BPR06[Ch.~5], @BK23[§1.1]. In asymptotic bounds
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
decomposition @DH88[Thm.~2], @BD07. The latter bounds concern decompositions subject to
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
Throughout, for an integer $n >= 0$ we put
$ r_n = ceil(sqrt(3n + 3)), quad m_n = 3n + 12 r_n + 13. $
Thus $m_n = 3n + O(sqrt(n+1))$, and $m_0 = 37$, $m_1 = 52$, $m_2 = 55$.

#theorem(name: [Main theorem])[
  Let $n >= 0$ and $m >= m_n$ be integers. There is a polynomial
  $g in RR[x_1, dots, x_m]$ of total degree exactly $4$ such that:
  + $Z(g) subset [-1,1]^m$; in particular $Z(g)$ is compact;
  + for every $N$, every finite geometric simplicial complex $K$ in $RR^N$
    whose underlying space $|K|$ is homeomorphic to $Z(g)$ has at least
    $2^(3^n)$ vertices.
] <thm-main>

Item (2) holds for arbitrary homeomorphisms $|K| -> Z(g)$; they need not be
semialgebraic. Choosing $n$ as large as possible gives a bound in terms of
$m$ alone (@sec-proofs):

#corollary(name: [Explicit form])[
  For every integer $m >= 37$ there is a polynomial $g$ of degree exactly $4$
  in $m$ variables with $Z(g) subset [-1,1]^m$, such that every
  triangulation of $Z(g)$ has at least $2^(3^((m - 12 sqrt(m) - 27)\/3))$
  vertices. Equivalently, for the number $V$ of vertices and the number $F$
  of simplices of any triangulation,
  $ log_2 log_2 F >= log_2 log_2 V >= (log_2 3)/3 (m - 12 sqrt(m) - 27). $
] <cor-explicit>

@thm-main is obtained from a system of quadratic equations by taking the
sum of squares:

#theorem(name: [Quadratic systems])[
  For every integer $n >= 0$ there is a list of $12 r_n + 19$ polynomials of
  total degree at most $2$ in $m_n$ variables whose common zero set $X$ is
  contained in $[-1,1]^(m_n)$, such that every finite geometric simplicial
  complex homeomorphic to $X$ has at least $2^(3^n)$ vertices.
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

The sets of Theorems @thm-main[] and @thm-quad[] retract onto a sphere of
dimension $3n + 4$ (@lem-structure), so they are not contractible. A small
modification gives contractible examples, at the cost of using
inequalities:

#theorem(name: [Contractible inputs])[
  For every integer $n >= 0$ there is a closed formula $phi$ in
  $m_n$ variables with the following properties. It is a single
  conjunction of weak inequalities $p >= 0$ with $deg p <= 2$, and
  $"size"(phi) <= 48 r_n + 82$. Its realization $S$ is contained in
  $[-1,1]^(m_n)$ and is contractible. Every finite geometric simplicial
  complex homeomorphic to $S$ has at least $2^(3^n)$ vertices.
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
  Take $g$ from @thm-main with $m = m_n$ and $phi = (g >= 0 and g <= 0)$,
  so that $"size"(phi) = 6$. For $n$ large enough,
  $ 6^((m_n+1)^C) < 2^(3^n), $
  since the left side is $2^(O(n^C))$ and the exponent on the right grows
  exponentially in $n$.
]

The lower bound of @thm-main is optimal up to a constant factor in the
second exponent, and we can bound that factor explicitly. For $d >= 1$ and
$m >= 1$, let $tau_d (m)$ be the least $tau$ such that every compact set
$Z(g)$, with $g in RR[x_1, dots, x_m]$ of degree at most $d$, has a
triangulation with at most $tau$ simplices.

#corollary(name: [Optimal exponent])[
  For every $d >= 4$ there is a constant $C_d$ such that for all $m >= 37$
  $ (log_2 3)/3 (m - 12 sqrt(m) - 27) <= log_2 log_2 tau_d (m)
    <= m + log_2 m + C_d. $
  In particular
  $ 0.528 < (log_2 3)/3 <= liminfop_(m -> infinity) (log_2 log_2 tau_d (m))/m
    <= limsupop_(m -> infinity) (log_2 log_2 tau_d (m))/m <= 1. $
  For $d <= 3$ and $m >= 2$, on the other hand, $tau_d (m) <= 2^(m+1)$.
] <cor-exponent>

The lower bound is @cor-explicit, since $tau_d$ increases with $d$. The upper
bound is @thm-upper, an explicit count of the simplices produced by
cylindrical decomposition. The usual statement $(s d)^(2^(O(m)))$ of the
cylindrical bound leaves the constant in the second exponent unspecified.
The statement for $d <= 3$ is elementary (@prop-low-degree). In the same
way, @thm-quad shows that the worst-case triangulation size of compact
algebraic sets cut out by $O(sqrt(m))$ quadratic equations is
$2^(2^(Theta(m)))$. For intermediate dimensions we append equations
setting extra coordinates to zero, as in the proof of @thm-main. A system
of linear equations defines either the empty set or an affine subspace, so
degree two is minimal for systems of equations.

The proof yields more than a count. In each construction every triangulation
must place vertices at all points of an explicit finite set. For
@thm-main, the ratios of the first two coordinates of these points take
exactly $2^(3^n)$ distinct values, the roots
$cos((2j - 1) pi \/ 2^(3^n + 1))$, $1 <= j <= 2^(3^n)$, of a Chebyshev
polynomial (@rem-chebyshev, @rem-explicit). These points are fixed by every
isotopy of the set starting at the identity. Every such point forms a
zero-dimensional stratum of any Whitney stratification with connected
strata (@prop-whitney). We use this connectedness convention throughout.

#corollary[
  Every Whitney stratification of the set $Z(g)$ of @thm-main has at least
  $2^(3^n)$ zero-dimensional strata. The same bound holds for the number of
  zero-cells in every finite regular CW structure on $Z(g)$ (@cor-cw). Both
  conclusions hold for the sets of Theorems @thm-quad[] and @thm-contr[].
] <cor-whitney-intro>

The set of @thm-contr is contractible. A single point is therefore a
homotopy model of it, and all of its reduced homology groups vanish. Our lower
bound thus separates triangulations from homotopy models. In particular, a
point is $ell$-equivalent to this set for every $ell$. So no bound on the size
of $ell$-equivalent complexes, as in Basu and Karisani @BK23, can by
itself give a bound on triangulation size. The non-contractible sets of
@thm-quad are also simple in every respect except triangulation size. They
have closed covers by $O(m^5)$ semialgebraic sets of polynomial complexity
all of whose nonempty intersections are contractible, homotopy models with
$2^(O(m))$ simplices, and torsion-free integral homology (@prop-covers).
Whether every compact semialgebraic set is _homotopy equivalent_ to a
simplicial complex of singly exponential size remains open. So does the
weaker question of whether the logarithm of the order of the torsion
subgroup in each integral homology group admits a uniform singly
exponential bound (@sec-open). Our method requires points that every
isotopy from the identity fixes. On a manifold of positive dimension
without boundary there are no such points.

== The idea

There are five steps.

_Step 1: points fixed by motions are vertices._ A _motion_ of a space is a
family of homeomorphisms $h_s$, $s in RR$, with $h_0 = "id"$, depending
continuously on $s$ at every point (@def-motion). Let $p in |K|$ lie in the
relative interior of a simplex of positive dimension. Rescaling one of its
positive barycentric coordinates by a factor $s^2 + 1$ gives a motion of
$|K|$ that moves $p$. So a point fixed by every motion is a vertex. If a
finite set is mapped into itself by every motion, then each of its points
is fixed, by continuity (@prop-vertices).

_Step 2: forcing a doubly exponential set by tripling._ Let
$f(x) = 2x^2 - 1$ and let
$ G_(a b c d) = (2 x_a^2 - x_b^2) x_d - x_c x_b^2. $
Consider continuous maps $g$ of $RR^k without {0}$ to itself that
preserve, in both directions, the zero sets of all the cubic forms
$G_(a b c d)$. Where $x_b x_d != 0$, the equation $G_(a b c d) = 0$ says
$f(x_a \/ x_b) = x_c \/ x_d$. Such a $g$ therefore preserves this relation
between ratios of pairs of coordinates. It also preserves the zero set of
each coordinate (@lem-zero-sets). Now take a point where three spare
coordinates vanish, and perturb them to $(t z_1, t z_2, t)$ with $t > 0$
small. The ratios $z_1, z_2$ are then arbitrary intermediate values with the
common denominator $t$. This lets us apply an already preserved relation
$f^([N])(x_a \/ x_b) = x_c \/ x_d$ three times and pass to the limit
$t -> 0$. The relation $f^([3N])(x_a \/ x_b) = x_c \/ x_d$ is then
preserved as well. Each new triple of coordinates triples the length of the
iterate. With $k = 3n + 3$ coordinates, every such $g$ that preserves the
unit sphere maps a set of $2 dot 2^(3^n)$ points on it into itself
(@prop-forced).

This is the topological counterpart of the repeated-squaring trick of
Fischer and Rabin @FR74, which Davenport and Heintz @DH88 used for real
quantifier elimination. A formula
$R_(j+1)(u, w) <-> exists v thin R_j (u, v) and R_j (v, w)$ uses $R_j$
twice. A universal quantifier lets one write a single copy. Here the shared
copy comes from invariance under _all_ admissible maps. Each intermediate
value costs coordinates, and the common denominator saves one per step.
Three new coordinates then gain a factor three, which is better per
coordinate than two coordinates gaining a factor two (@rem-scope).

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
to $f$, and maps the analogous points for $3^n$ iterations onto our forced
ratios (@rem-chebyshev). In both works the points are defined by a
quantified formula, and the lower bounds concern quantifier elimination or
cylindrical decomposition. What is new here is that the set is forced by
topological invariance of a set defined without quantifiers, and that it
survives arbitrary homeomorphisms. Sections @sec-selectors[] and
@sec-intrinsic[] make this invariance intrinsic within the stated degree
and dimension bounds.

_Step 3: selectors with a common scale._ There are $k^4$ index quadruples
for the tests $G_(a b c d)$. Arrange the $k$ coordinates in an $r times r$
array $L$ with $r = ceil(sqrt(k))$, repeating entries if necessary. A scale
coordinate $t$ and, for each of the four arguments, a row vector and a
column vector in $RR^r$ subject to the quadratic _one-hot_ equations
$ sum_i R_i = t, quad R_i (t - R_i) = 0 $
select one entry of the array. If $t != 0$, each vector equals $t$ times a
unit vector. Two bilinear readouts give $t^2 x_(L(i,j))$ for the selected row
$i$ and column $j$. One more quadratic equation in the four readouts then
equals $t^6 G_(a b c d)(x)$ for the selected quadruple. All $k^4$ tests are
thus encoded by $O(r) = O(sqrt(k))$ quadratic equations (@sec-selectors).

_Step 4: making the tests topological._ The scale $t$ moves on a circle
$t^2 + y^2 = t$ through the origin. The base point $x$ lies on the unit
sphere $S^(k-1)$, which we place as the equator of a sphere
$Sigma tilde.equiv S^(k+1)$ where $t = 0$. Off $Sigma$ the solution set
consists of products $A_lambda times (S^1 without "pole")$, one for every
choice $lambda$ of rows and columns, where $A_lambda subset S^(k-1)$ is the
zero set of the selected test. Points of $Sigma$ have neighbourhoods
containing copies of $RR^(k+1)$, while the rest of the set embeds locally in
$RR^k$. So every homeomorphism preserves $Sigma$. Along a motion, a point off
$Sigma$ cannot switch between the finitely many choices $lambda$. Taking a
limit along the circle over a point of $A_lambda$ shows that motions
preserve every $A_lambda$ on the equator (@sec-intrinsic).

_Step 5: one equation._ All equations have degree at most two. Their sum of
squares is a single quartic with the same real zero set.

The construction uses $m_n = 3n + 12 r_n + 13$ coordinates and
$12 r_n + 19$ equations of degree at most two. The forced set has
$2 dot 2^(3^n)$ points.

== Formal verification

Theorems @thm-main[], @thm-quad[] and @thm-contr[] are formally verified in
Lean 4 @MU21 with Mathlib @Mathlib20, including the counts of variables and
equations, the bound on the size of the formula, compactness and
contractibility. So are the lower bound on the coefficient in
@cor-explicit and the refutation of the singly exponential triangulation
conjectures, whose formal statements were written before the proof was
found. They appear in @sec-lean together with the corresponding theorems.
The proofs depend only on the standard axioms `propext`, `Classical.choice`
and `Quot.sound`. The Lean development also proves the dimension lemma we
need from scratch, using singular homology (@lem-dim). The upper bound
@thm-upper, the elementary @prop-low-degree, the results on covers and
homology in @sec-covers, and the corollaries on Whitney stratifications and
CW complexes have not been formalized.

== Organization

@sec-setting fixes conventions. @sec-rigid proves that points fixed by
motions are vertices. @sec-forcing carries out the Chebyshev forcing argument
by tripling. @sec-selectors builds the quadratic system and describes its
zero set, and @sec-intrinsic shows that motions preserve the tests.
@sec-proofs proves the lower bounds. @sec-upper gives the explicit upper
bound. @sec-covers constructs small Leray covers and computes homology.
@sec-consequences derives further consequences. @sec-lean describes the
formalization, and @sec-open lists open problems.

= Setting and conventions <sec-setting>

We index coordinates of $RR^k$ by ${0, dots, k-1}$ unless otherwise indicated.
We write $Q_k = [-1,1]^k$, use $|v|^2 = sum_i v_i^2$ for vectors, and write
$S^(k-1) = {v in RR^k : |v| = 1}$. The sup norm used in Lean gives the same
topology and bounded sets. We allow equality in $A subset B$.

#definition[
  A _closed atom_ is $p >= 0$ or $p <= 0$ with $p in RR[x_0, dots, x_(m-1)]$.
  A _closed formula_ $phi$ is a finite list of clauses, each a finite list of
  closed atoms. Its _realization_ is the set of points satisfying every atom
  of at least one clause. If $phi$ contains $s$ distinct polynomials with
  maximum total degree $d$ (zero if $s = 0$), then the _complexity_ of $phi$ is $s dot max(1,d)$
  and $"size"(phi) = s dot max(1,d) + 2$.
]

Realizations of closed formulas are exactly the closed semialgebraic sets
@BCR98[Thm.~2.7.2]. Repeated occurrences of a polynomial are counted once.
The number of clauses, the number of monomials and the sizes of the
coefficients are not part of the measure. This is the standard convention
@BPR06. For Theorems @thm-main[] and @thm-quad[] it plays no role: the
inputs there are a single polynomial and a list of polynomials, of
explicitly bounded number and degree. The equations in @con-system have
integer coefficients of absolute value at most $2$.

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

#definition[
  A _motion_ of a topological space $X$ is a family $(h_s)_(s in RR)$ in
  $Homeo(X)$ such that $h_0 = "id"_X$ and, for every $x in X$, the maps
  $s |-> h_s (x)$ and $s |-> h_s^(-1)(x)$ are continuous. A point $x$ is
  _fixed by motions_ if $h_s (x) = x$ for every motion and every $s$.
] <def-motion>

If $(h_s)$ is a motion, so is $(h_s^(-1))$, its _reverse_. Every isotopy
$H : X times [0,1] -> X$ through homeomorphisms with $H_0 = "id"$ and
continuous inverses gives a motion, by extending the parameter
constantly outside $[0,1]$. Only the pointwise continuity in
@def-motion is needed below, and this is the form used in the
formalization.

#lemma[
  Let $X$ be a $T_1$ space and $P subset X$ finite. If $h_s (P) subset P$
  for every motion $(h_s)$ and every $s$, then every point of $P$ is fixed
  by motions.
] <lem-finite-fixed>

#proof[
  For $p in P$ the map $s |-> h_s (p)$ is continuous from $RR$ into the
  finite, hence discrete, subspace $P$. Since $RR$ is connected it is
  constant, equal to $h_0 (p) = p$.
]

= Points fixed by motions are vertices <sec-rigid>

#proposition[
  Let $K$ be a finite geometric simplicial complex, $X$ a topological space,
  and $e : |K| -> X$ a homeomorphism. Let $P subset X$ be a set of points
  fixed by motions. Then $e^(-1)(P)$ consists of vertices of $K$. In
  particular $|P|$ is at most the number of vertices of $K$.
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
  $sigma_(1 \/ a)$ is its inverse.

  Let $p in P$ and $w = beta^(-1)(p)$. Choose a vertex $i$ with $w_i > 0$.
  Let $a^((s))$ take the value $s^2 + 1$ at $i$ and $1$ elsewhere. Then
  $h_s = beta compose sigma_(a^((s))) compose beta^(-1)$ is a motion of
  $|K|$: $a^((0)) = 1$, and both $sigma_(a^((s)))(w')$ and
  $sigma_(1\/a^((s)))(w')$ depend continuously on $s$ for each $w'$. Since $p$
  is fixed, $sigma_(a^((1)))(w) = w$. The denominator is
  $1 + w_i$, so $w_v = w_v \/ (1 + w_i)$ for every $v != i$, which forces
  $w_v = 0$. Thus $w$ is supported on the single vertex $i$, which means
  $p = i$.
]

= Forcing a Chebyshev orbit by tripling <sec-forcing>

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
  quantified formula of length linear in $n$ @BD07[Thm.~3]. We use
  $N = 3^n$. Similarly,
  $"Re"(z^(2^N)) = f^([N])("Re" z)$ for $|z| = 1$ relates $f$ to the
  iterated powering of Davenport and Heintz @DH88.
] <rem-chebyshev>

Fix $k >= 1$, and write $U_k = RR^k without {0}$. For indices
$a, b, c, d in {0, dots, k-1}$, repetitions allowed, let
$ G_(a b c d) = (2 x_a^2 - x_b^2) x_d - x_c x_b^2. $
We call the zero sets of the cubic forms $G_(a b c d)$ the _marks_.

#definition[
  A map $g : U_k -> U_k$ _respects the marks_ if it is continuous and for
  all $x in U_k$ and all $a, b, c, d < k$
  $ G_(a b c d)(x) = 0 <==> G_(a b c d)(g(x)) = 0. $
] <def-respect>

#lemma[
  + If $x_b != 0$ and $x_d != 0$, then
    $G_(a b c d)(x) = 0 <==> f(x_a \/ x_b) = x_c \/ x_d$.
  + All the forms $G_(a b c d)$ vanish at $x in RR^k$ if and only if all
    coordinates of $x$ are equal.
] <lem-graph>

#proof[
  (1) Divide by $x_b^2 x_d$. (2) If all coordinates equal $c$, then every
  form equals $(2c^2 - c^2) c - c^3 = 0$. Conversely, if $x != 0$, pick $i$
  with $x_i != 0$. Then $G_(i i c d)(x) = x_i^2 (x_d - x_c)$ vanishes for all
  $c, d$, so all coordinates are equal.
]

#lemma(name: [Coordinate zero sets])[
  Let $g$ respect the marks, $x in U_k$ and $i < k$. Then $x_i = 0$ if and
  only if $g(x)_i = 0$.
] <lem-zero-sets>

#proof[
  We claim that for $y in U_k$, $y_i = 0$ holds exactly when
  $G_(i i c d)(y) = 0$ for all $c, d$, but not all forms vanish at $y$. Both
  conditions are preserved by $g$ in both directions, which proves the
  lemma. If $y_i = 0$, then $G_(i i c d)(y) = y_i^2 (y_d - y_c) = 0$, and if
  all forms vanished, all coordinates would equal $y_i = 0$ by
  @lem-graph(2), contradicting $y != 0$. If $y_i != 0$ and all
  $G_(i i c d)(y) = y_i^2 (y_d - y_c)$ vanish, then all coordinates of $y$
  are equal and all forms vanish.
]

#lemma(name: [Tripling])[
  Let $g$ respect the marks, $n >= 0$, and $ell + 3n <= k$. Let $x in U_k$
  with $x_i = 0$ for all $i >= ell$. Let $a, b, c, d < ell$ with $x_b != 0$,
  $x_d != 0$ and
  $ f^([3^n]) (x_a \/ x_b) = x_c \/ x_d. $
  Then $g(x)_b != 0$, $g(x)_d != 0$, and
  $f^([3^n]) (g(x)_a \/ g(x)_b) = g(x)_c \/ g(x)_d$.
] <lem-tripling>

#proof[
  Write $y = g(x)$. @lem-zero-sets gives $y_b != 0$ and $y_d != 0$. We
  induct on $n$, for all $ell, x, a, b, c, d$ simultaneously. For $n = 0$ the
  claim follows from @lem-graph(1) applied at $x$ and at $y$.

  For the inductive step, let $u = ell$, $v = ell + 1$, $o = ell + 2$ (so
  $o < k$), and put
  $ z_1 = f^([3^n])(x_a \/ x_b), quad z_2 = f^([3^n])(z_1). $
  For $t in RR$ let $x(t)$ agree with $x$ except that
  $ x(t)_u = t z_1, quad x(t)_v = t z_2, quad x(t)_o = t. $
  Then $x(0) = x$, $t |-> x(t)$ is continuous, $x(t) in U_k$ since
  $x(t)_b = x_b != 0$, and $x(t)_i = 0$ for $i >= ell + 3$. For $t > 0$
  we have $x(t)_o = t != 0$ and, using
  $f^([3^(n+1)]) = f^([3^n]) compose f^([3^n]) compose f^([3^n])$,
  $ f^([3^n])(x(t)_a / x(t)_b) = x(t)_u / x(t)_o, quad
    f^([3^n])(x(t)_u / x(t)_o) = x(t)_v / x(t)_o, quad
    f^([3^n])(x(t)_v / x(t)_o) = x(t)_c / x(t)_d. $
  Apply the induction hypothesis with $ell + 3$ in place of $ell$, to the
  quadruples $(a, b, u, o)$, $(u, o, v, o)$ and $(v, o, c, d)$. Write
  $y(t) = g(x(t))$. All three relations hold at $y(t)$, with nonzero
  denominators $y(t)_b$, $y(t)_o$, $y(t)_d$. Composing them _before_ taking
  a limit gives
  $ f^([3^(n+1)])(y(t)_a \/ y(t)_b) = y(t)_c \/ y(t)_d. $
  As $t -> 0^+$ we have $y(t) -> y$ by continuity of $g$. Since $y_b, y_d != 0$
  and $f$ is continuous, the two sides converge to
  $f^([3^(n+1)])(y_a \/ y_b)$ and $y_c \/ y_d$, which are therefore equal.
]

Only the denominators of the two outer ratios need to stay bounded away
from zero. The intermediate ratios $y(t)_u \/ y(t)_o$ and
$y(t)_v \/ y(t)_o$ are eliminated before the limit is taken.

#proposition[
  Let $n >= 0$ and $k >= 3n + 3$. Put
  $ P_n = {x in S^(k-1) : x_1 != 0, thin x_i = 0 "for" i >= 2, thin
    f^([3^n])(x_0 \/ x_1) = 0}. $
  Then $P_n$ consists of the $2 dot 2^(3^n)$ points
  $plus.minus (xi, 1, 0, dots, 0) \/ sqrt(1 + xi^2)$ with $f^([3^n])(xi) = 0$.
  If $g$ respects the marks and $g(U_k) subset S^(k-1)$, then
  $g(P_n) subset P_n$.
] <prop-forced>

#proof[
  The description of $P_n$ is immediate, and the number of roots $xi$ is
  $2^(3^n)$ by @lem-roots. Let $x in P_n$ and $y = g(x)$. Then
  $y in S^(k-1)$, and @lem-zero-sets gives $y_1 != 0$ and $y_i = 0$ for
  $i >= 2$. Apply @lem-tripling with $ell = 3$ and
  $(a, b, c, d) = (0, 1, 2, 1)$. The hypothesis reads
  $f^([3^n])(x_0 \/ x_1) = 0 = x_2 \/ x_1$, and the conclusion reads
  $f^([3^n])(y_0 \/ y_1) = y_2 \/ y_1 = 0$. Hence $y in P_n$.
]

#remark(name: [Scope of tripling])[
  With $b >= 2$ fresh coordinates in one step, one can store $b - 1$
  intermediate ratios with a common denominator and multiply the length of
  the iterate by $b$. For a sequence of such steps the gain in
  $log_2 log_2$ is $sum_i log_2 b_i$, using $sum_i b_i$ coordinates. Since
  $(log b)\/b$ decreases for $b >= 3$ and $3^2 > 2^3$, we have
  $log_2 b <= (log_2 3)\/3 dot b$ for all integers $b >= 2$, with equality
  only for $b = 3$. Thus tripling is optimal for this particular rule of
  composition. It does not show that $(log_2 3)\/3$ is the correct constant
  in @cor-exponent.
] <rem-scope>

= Selectors: the quadratic system <sec-selectors>

== The construction

Fix $n >= 0$ and put $k = 3n + 3$ and $r = r_n = ceil(sqrt(k))$, the least
integer with $r^2 >= k$. Fix a surjective map
$L : {1, dots, r}^2 -> {0, dots, k-1}$, the _array_. The ambient space
$RR^(m_n)$ has coordinates
$ x in RR^k, quad z, w, t, y in RR, quad R^a, C^a, W^a in RR^r,
  quad A_a in RR quad (1 <= a <= 4), quad B_1, B_2 in RR. $
Their number is $k + 4 + 12 r + 4 + 2 = 3n + 12 r + 13 = m_n$.

#construction(name: [The quadratic system])[
  Let $Eqs_n$ be the following list of polynomials, where $a$ ranges over
  ${1, 2, 3, 4}$ and $i, j$ over ${1, dots, r}$:
  #set enum(numbering: "(S1)")
  + $|x|^2 + z^2 + w^2 - 1$ #h(1fr) ($1$ equation);
  + $t^2 + y^2 - t$ #h(1fr) ($1$ equation);
  + $t z$ and $t w$ #h(1fr) ($2$ equations);
  + $sum_i R^a_i - t$ and $sum_j C^a_j - t$ #h(1fr) ($8$ equations);
  + $R^a_i (t - R^a_i)$ and $C^a_j (t - C^a_j)$ #h(1fr) ($8 r$ equations);
  + $W^a_j - sum_i R^a_i x_(L(i,j))$ #h(1fr) ($4 r$ equations);
  + $A_a - sum_j C^a_j W^a_j$ #h(1fr) ($4$ equations);
  + $B_1 - A_1^2$ and $B_2 - A_2^2$ #h(1fr) ($2$ equations);
  + $(2 B_1 - B_2) A_4 - A_3 B_2$ #h(1fr) ($1$ equation).
  Let $X subset RR^(m_n)$ be its common zero set.
] <con-system>

Every polynomial in $Eqs_n$ has degree at most $2$, and the list has
$12 r + 19$ entries. The coordinates $R^a$ and $C^a$ are the row and
column _selectors_ of the $a$-th argument, $W^a$ the selected row, and $A_a$
the selected entry. The coordinates $B_1, B_2$ only serve to keep (S9)
quadratic.

A _label_ is a tuple $lambda = (i_1, j_1, dots, i_4, j_4) in {1, dots, r}^8$.
We write
$ alpha(lambda) = (L(i_1, j_1), dots, L(i_4, j_4)), quad
  A_lambda = {x in S^(k-1) : G_(alpha(lambda))(x) = 0}, $
and call $alpha(lambda)$ the _quadruple_ of $lambda$.
Since $L$ is surjective, every index quadruple is $alpha(lambda)$ for some
$lambda$. Let
$Gamma = {(t, y) in RR^2 : t^2 + y^2 = t}$, a circle of radius $1\/2$ whose
_pole_ is the origin.

For $x in RR^k$, $(t, y) in RR^2$ and a label $lambda$, let
$xi_lambda (x, t, y) in RR^(m_n)$ be the point with these coordinates
$x, t, y$, with $z = w = 0$, $R^a = t e_(i_a)$, $C^a = t e_(j_a)$,
$W^a_j = t x_(L(i_a, j))$, $A_a = t^2 x_(L(i_a, j_a))$, $B_1 = A_1^2$ and
$B_2 = A_2^2$. Here $e_i$ are the unit vectors of $RR^r$. Let $Sigma$ be
the set of points of $RR^(m_n)$ with $|x|^2 + z^2 + w^2 = 1$ and all other
coordinates zero, a sphere of dimension $k + 1$. Its _equator_ is
$E = Sigma inter {z = w = 0}$, a copy of $S^(k-1)$. Let
$C_lambda = {xi_lambda (x, t, y) : x in A_lambda, (t, y) in Gamma}$.

#lemma(name: [Structure of $X$])[
  + $X = Sigma union union.big_lambda C_lambda$, and $X inter {t = 0} = Sigma$.
  + The map $A_lambda times Gamma -> C_lambda$,
    $(x, (t, y)) |-> xi_lambda (x, t, y)$, is a homeomorphism. It maps
    $A_lambda times {"pole"}$ onto $C_lambda inter Sigma subset E$. For
    $lambda != mu$ we have $C_lambda inter C_mu subset E$.
  + On $X without Sigma$ the label is well defined and locally constant: the
    point lies in $C_lambda$ for exactly one $lambda$, read off from the
    vectors $R^a \/ t$ and $C^a \/ t$.
  + $X subset [-1,1]^(m_n)$, so $X$ is compact. Sending a point of $X$ to
    the point of $Sigma$ with the same coordinates $x, z, w$ is a retraction
    of $X$ onto $Sigma$.
] <lem-structure>

#proof[
  Let $q in X$. If $t = 0$, then (S2) gives $y = 0$, and (S5) gives
  $R^a_i = C^a_j = 0$. Then (S6)--(S8) give $W = A = B = 0$, (S9) holds, and
  (S1) says $q in Sigma$. Conversely every point of $Sigma$ satisfies all
  equations.

  Suppose $t != 0$. Then (S3) gives $z = w = 0$, and (S1) gives
  $x in S^(k-1)$. By (S5) each entry of $R^a$ is $0$ or $t$, and by (S4)
  exactly one entry equals $t$. The same holds for $C^a$. So
  $R^a = t e_(i_a)$ and $C^a = t e_(j_a)$ for a unique label $lambda$.
  Then (S6) and (S7) give $W^a_j = t x_(L(i_a, j))$ and
  $A_a = t^2 x_(L(i_a, j_a))$, and (S8) determines $B$. Writing
  $(a', b', c', d') = alpha(lambda)$, the polynomial (S9) equals
  $ (2 t^4 x_(a')^2 - t^4 x_(b')^2) t^2 x_(d') - t^2 x_(c') t^4 x_(b')^2
    = t^6 G_(alpha(lambda))(x). $
  Hence $q = xi_lambda (x, t, y)$ with $x in A_lambda$ and
  $(t, y) in Gamma$. Conversely such points satisfy all equations, also for
  $t = 0$, where $xi_lambda (x, 0, 0) in E$. This proves (1) and (3).

  For (2), the map is continuous and its inverse is the restriction of the
  projection $q |-> (x, (t, y))$. Points of $C_lambda$ with $t = 0$ are the
  points $xi_lambda (x, 0, 0) = (x, 0, dots, 0)$ with $x in A_lambda$. If
  $q in C_lambda inter C_mu$ has $t != 0$, then $lambda = mu$ by (3).

  For (4), on $Sigma$ all coordinates are bounded by $1$. On $C_lambda$ we
  have $|x_i| <= 1$, $t in [0, 1]$, $|y| <= 1\/2$, and every remaining
  coordinate is a product of a power of $t$ and powers of coordinates of
  $x$, so it is bounded by $1$. The retraction is the identity on $Sigma$,
  and maps $xi_lambda (x, t, y)$ to $(x, 0, dots, 0) in E$.
]

#remark[
  Different labels may have the same quadruple, and then the products
  $C_lambda$ have the same base. Repeated entries in the array are harmless
  for the same reason. Each set $A_lambda$ is defined by a test in at most
  four coordinates. For instance $G_(a a a a) = 0$ identically, so
  $A_lambda = S^(k-1)$ whenever all four selected entries coincide.
] <rem-labels>

= Motions preserve the tests <sec-intrinsic>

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

#lemma(name: [The sphere is intrinsic])[
  Every $h in Homeo(X)$ satisfies $h(Sigma) = Sigma$.
] <lem-sigma>

#proof[
  _(a) Points of $Sigma$._ Since $Sigma$ is a sphere of dimension $k + 1$,
  every open subset of $X$ meeting $Sigma$ contains the image of a
  continuous injection $RR^(k+1) -> Sigma$.

  _(b) No copy of $RR^(k+1)$ off $Sigma$._ Suppose
  $phi : RR^(k+1) -> X without Sigma$ is continuous and injective. By
  @lem-structure(3) and connectedness, $phi$ takes values in
  $C_lambda without Sigma$ for a single $lambda$. A point
  $xi_lambda (x, t, y)$ of $C_lambda without Sigma$ is determined by
  $(t, x_1, dots, x_(k-1)) in RR^k$ together with the signs of $x_0$ and of
  $y$, since $x_0^2 = 1 - sum_(i >= 1) x_i^2$ and $y^2 = t - t^2$. The four
  closed sets where $x_0 compose phi$ and $y compose phi$ have prescribed
  weak signs cover $RR^(k+1)$. By the Baire category theorem one of them
  has nonempty interior $O$. The map
  $v |-> (t, x_1, dots, x_(k-1))(phi(v))$ is injective on $O$. Precomposing
  with a continuous injection $RR^(k+1) -> O$ contradicts @lem-dim.

  _(c)_ Let $p in Sigma$ and suppose $h(p) in.not Sigma$. The set
  $h^(-1)(X without Sigma)$ is open, since $Sigma = X inter {t = 0}$ is
  closed, and it contains $p$. By (a) it contains the image of a continuous
  injection $RR^(k+1) -> X$, and composing with $h$ contradicts (b). So
  $h(Sigma) subset Sigma$, and the same holds for $h^(-1)$.
]

#lemma(name: [Labels are stable])[
  Let $(h_s)$ be a motion of $X$ and $q in C_lambda without Sigma$. Then
  $h_s (q) in C_lambda without Sigma$ for every $s$.
] <lem-stable>

#proof[
  By @lem-sigma, $h_s (q) in.not Sigma$ for every $s$. By
  @lem-structure(3) the label of $h_s (q)$ is a continuous function of $s$
  with values in a finite discrete set. It is constant, equal to the label
  $lambda$ of $h_0 (q) = q$.
]

#lemma(name: [Tests on the equator])[
  Let $(h_s)$ be a motion of $X$, $s in RR$, and $x in A_lambda$. Write
  $hat(x) = (x, 0, dots, 0) in E$. Then $h_s (hat(x)) = hat(x')$ for a
  point $x' in A_lambda$.
] <lem-tests>

#proof[
  For $a > 0$ let $gamma(a) = xi_lambda (x, a^2\/(1 + a^2), a\/(1 + a^2))$.
  This is a point of $C_lambda without Sigma$, and $gamma(a) -> hat(x)$ as
  $a -> 0^+$. By @lem-stable, $h_s (gamma(a)) in C_lambda$ for every
  $a > 0$. Since $C_lambda$ is closed and $h_s$ is continuous,
  $h_s (hat(x)) in C_lambda$. By @lem-sigma also $h_s (hat(x)) in Sigma$,
  and $C_lambda inter Sigma = {hat(x') : x' in A_lambda}$ by
  @lem-structure(2).
]

Since $G_(0 0 0 0) = 0$ identically and $L$ is surjective, some label has
$A_lambda = S^(k-1)$. Hence every motion maps the equator $E$ into
itself.

#proposition[
  Let $n >= 0$ and let $P_n subset S^(k-1)$ be as in @prop-forced. Every
  point of the set $cal(P) = {hat(x) : x in P_n} subset E$, which has
  $2 dot 2^(3^n)$ elements, is fixed by motions of $X$.
] <prop-forced-X>

#proof[
  Let $(h_s)$ be a motion and $s in RR$. Define $g : U_k -> U_k$ by letting
  $g(x)$ be the $x$-coordinates of $h_s (hat(x \/ |x|))$. Since $h_s$ maps
  $E$ into $E$, $g$ is continuous and takes values in $S^(k-1)$. We claim
  that $g$ respects the marks. Let $G_(a b c d)(x) = 0$. Choose $lambda$
  with $alpha(lambda) = (a, b, c, d)$. By homogeneity $x \/ |x| in A_lambda$,
  so $G_(a b c d)(g(x)) = 0$ by @lem-tests. Conversely, suppose
  $G_(a b c d)(g(x)) = 0$. Then $h_s (hat(x \/ |x|)) = hat(g(x))$ with
  $g(x) in A_lambda$. Apply @lem-tests to the reverse motion $(h_s^(-1))$ at
  this point. It gives $x\/|x| in A_lambda$, so $G_(a b c d)(x) = 0$.

  By @prop-forced, $g(P_n) subset P_n$, so $h_s (cal(P)) subset cal(P)$.
  This holds for every motion and every $s$. By @lem-finite-fixed, every
  point of $cal(P)$ is fixed by motions.
]

The proof does not show that $cal(P)$ is invariant under all
homeomorphisms of $X$. A homeomorphism might, for instance, permute the
products $C_lambda$ according to a permutation of the coordinates of $x$.
Motions cannot do this, and @prop-vertices only needs motions.

= Proofs of the lower bounds <sec-proofs>

== Quadratic systems and one quartic equation

#proof(name: [Proof of @thm-quad])[
  Take the $12 r_n + 19$ polynomials $Eqs_n$ of @con-system, in $m_n$
  variables and of degree at most $2$. Their common zero set $X$ lies in
  $[-1,1]^(m_n)$ by @lem-structure. Let $K$ be a finite geometric simplicial
  complex and $e : |K| -> X$ a homeomorphism. By @prop-forced-X, the
  $2 dot 2^(3^n)$ points of $cal(P)$ are fixed by motions of $X$. By
  @prop-vertices, $K$ has at least that many vertices.
]

#proof(name: [Proof of @thm-main])[
  Let $p = m - m_n >= 0$. Consider the $12 r_n + 19 + p$ polynomials in
  $m$ variables consisting of $Eqs_n$ and the $p$ extra coordinates
  themselves. Let $g = sum_f f^2$, the sum over all these polynomials. Then
  $Z(g) = X times {0}$, which lies in $[-1,1]^m$ and is homeomorphic to $X$.
  @thm-quad gives the vertex bound.

  The degree of $g$ is at most $4$. Its homogeneous part of degree $4$ is
  $sum_f f_2^2$, where $f_2$ is the degree-two part of $f$. This is a sum of
  squares of real forms, not all zero (for instance $t z in Eqs_n$).
  Evaluating at a point where some $f_2$ is nonzero shows that it is a
  nonzero polynomial. So $g$ has degree exactly $4$.
]

The same argument gives the formula of size $6$: the closed formula
$g >= 0 and g <= 0$ has one polynomial, of degree $4$.

#proof(name: [Proof of @cor-explicit])[
  Let $m >= 37$ and $s = floor(sqrt(m))$. If $m < 12 s + 25$, take $n = 0$;
  then $m_0 = 37 <= m$ and $m <= 3n + 12 s + 27$ hold trivially. Otherwise
  let $n = floor((m - 12 s - 25)\/3)$. Since $3n + 3 <= m$ we have
  $r_n <= s + 1$, so $m_n <= 3n + 12 s + 25 <= m$. Also
  $m - 12 s - 25 < 3n + 3$. In both cases $m_n <= m$ and
  $3n >= m - 12 s - 27 >= m - 12 sqrt(m) - 27$. @thm-main gives $g$ with
  at least $2^(3^n) >= 2^(3^((m - 12 sqrt(m) - 27)\/3))$ vertices in every
  triangulation, and taking $log_2$ twice gives the second form, since
  $log_2 3^(1\/3) = (log_2 3)\/3$.
]

#remark[
  The forced points of $Z(g)$ are explicit. By @rem-chebyshev they are the
  points with
  $ x = plus.minus (xi_j, 1, 0, dots, 0) / sqrt(1 + xi_j^2), quad
    xi_j = cos((2j - 1) pi / 2^(3^n + 1)), quad 1 <= j <= 2^(3^n), $
  and all other coordinates zero.
] <rem-explicit>

== Contractible inputs

Let $X^+ = X inter {w <= 0, y >= 0}$, $Sigma^+ = Sigma inter {w <= 0}$
and $C_lambda^+ = C_lambda inter {y >= 0}$. Thus $Sigma^+$ is a closed
hemisphere of $Sigma$, a closed ball of dimension $k + 1$ containing the
equator $E$ in its boundary. Each $C_lambda^+$ is homeomorphic to
$A_lambda times Gamma^+$, where the arc $Gamma^+ = Gamma inter {y >= 0}$
joins the pole to the point $(1, 0)$.

#lemma[
  Lemmas @lem-structure[]–@lem-tests[] and @prop-forced-X hold for $X^+$,
  $Sigma^+$ and $C_lambda^+$ in place of $X$, $Sigma$ and $C_lambda$.
] <lem-half>

#proof[
  @lem-structure restricts directly. In @lem-sigma(a), every open subset
  of $X^+$ meeting $Sigma^+$ contains an open ball of the interior of the
  closed ball $Sigma^+$. In (b) the sign of $y$ is now fixed, and the rest is
  unchanged. @lem-stable is unchanged. The curve $gamma$ in @lem-tests has
  $y >= 0$, so it lies in $X^+$. The proof of @prop-forced-X goes through
  verbatim, since $cal(P) subset E subset X^+$.
]

#lemma[
  $X^+$ is contractible.
] <lem-contractible>

#proof[
  On $X$ every coordinate is a polynomial in $(x, z, w, t, y, R, C)$, by
  (S6)–(S8), so it suffices to write homotopies in these coordinates. For
  $a in [0, 1]$ let
  $ H_a (x, z, w, t, y, R, C) = (x, z, w, a t, sqrt(a t - a^2 t^2), a R, a C). $
  On $Sigma^+$, where $t = y = 0$ and $R = C = 0$, this is the identity. On
  $C_lambda^+$ it maps $xi_lambda (x, t, y)$ to $xi_lambda (x, t', y')$
  with $(t', y') = (a t, sqrt(a t - a^2 t^2)) in Gamma^+$. So $H_a$ maps
  $X^+$ into $X^+$, depends continuously on $(a, q)$, and $H_1 = "id"$
  because $y = sqrt(t - t^2)$ on $Gamma^+$. Moreover $H_0$ maps $X^+$ into
  $Sigma^+$. Finally the closed ball $Sigma^+$ contracts within itself by
  $(x, z, w) |-> (a x, a z, -sqrt(1 - a^2 |x|^2 - a^2 z^2))$. So
  $"id"_(X^+)$ is homotopic to a constant map.
]

#proof(name: [Proof of @thm-contr])[
  Let $phi$ be the single conjunction of the atoms $f >= 0$ and $-f >= 0$ for
  $f in Eqs_n$, together with $-w >= 0$ and $y >= 0$. Its realization is
  $X^+$, which lies in $[-1,1]^(m_n)$ and is closed, hence compact. It is
  contractible by @lem-contractible. The formula contains at most
  $2(12 r_n + 19) + 2 = 24 r_n + 40$ distinct polynomials, all of degree at
  most $2$, so $"size"(phi) <= 2(24 r_n + 40) + 2 = 48 r_n + 82$. The vertex
  bound follows from @lem-half and @prop-vertices as in the proof of
  @thm-quad.
]

= An explicit upper bound <sec-upper>

The usual statement of the cylindrical triangulation bound,
$(s d)^(2^(O(m)))$, leaves the constant in the second exponent unspecified.
We give the counting argument explicitly. This is an existence argument for
simplex counts. It uses the classical projection and lifting method of
cylindrical algebraic decomposition @Col75 @BPR06, with generic orthogonal
changes of coordinates. We do not bound the cost of constructing the
projection polynomials or the homeomorphism.

#theorem(name: [Upper bound])[
  For every $d >= 1$ there is a constant $c_d$ such that for every $m >= 1$
  and every polynomial $g$ of degree at most $d$ in $m$ variables with
  $Z(g)$ compact, $Z(g)$ has a triangulation with at most
  $2^(c_d m 2^m)$ simplices. Consequently
  $log_2 log_2 tau_d (m) <= m + log_2 m + log_2 c_d$.
] <thm-upper>

The proof occupies the rest of this section. For a finite family $cal(F)$
of polynomials in $h >= 1$ variables containing the ball polynomial
$R^2 - |x|^2$ for some $R > 0$, call a triangulation $(K, e)$ of the closed
ball $B_R^h$ _adapted_ to $cal(F)$ if every member of $cal(F)$ has constant
sign on the image of every open simplex. For a compact zero set $Z(g)$,
take a ball containing it and $cal(F) = {g, R^2 - |x|^2}$. The simplices of
an adapted triangulation on which $g$ vanishes form a subcomplex, since
$Z(g)$ is closed, and this subcomplex triangulates $Z(g)$.

_Projection step._ Let $cal(F)$ consist of $s$ polynomials of degree at most
$D >= 2$ in $h$ variables. Discard constants. Choose a unit vector on which
the top homogeneous part of every member is nonzero. Such vectors exist
since the product of the top forms is a nonzero polynomial. Rotate it to the
last axis. Each member, as a polynomial in the last variable $z$, now has a
constant nonzero leading coefficient. The ball is unchanged.

For each member and each product of two distinct members, call it $P$,
form the Sylvester matrix of $P$ and $partial_z P$. At every base point its
nullity equals the degree of $gcd(P, partial_z P)$, hence the degree of $P$
minus its number of distinct complex roots @BPR06[Ch.~4]. For each possible
positive minor size, include the sum of squares of all minors of that size
in the projected family $cal(F)'$. Over $RR$ its vanishing records that the
rank is below that size. Also include the ball polynomial in $h - 1$
variables. The matrices have size less than $4D$ and entries of degree at
most $2D$, so for an absolute constant $C$ the family $cal(F)'$ has
$ s' <= C s^2 D quad "members of degree at most" quad D' <= C D^2. $
Recursively, triangulate $B_R^(h-1)$ adapted to $cal(F)'$, starting with a
point in dimension zero, and undo the rotation at the end.

_Root sections._ Fix an open simplex $sigma$ of the base triangulation, with
closure $Delta$. Over $sigma$ the rank of every Sylvester matrix is
constant, so every member and every product of two members has a constant
number of distinct complex roots. By continuity of roots, each distinct
root stays in its own small disk with constant multiplicity. A real root
stays real, since its conjugate lies in the same disk. Two members sharing a
root cannot separate, by the same argument for their product. Thus the
distinct real roots of the family are continuous functions on $sigma$, in a
fixed order, each a root of a fixed set of members. The two roots of the
ball polynomial are among them. The roots in the closed interval between
these, the _sections_, and the open _bands_ between consecutive sections
give at most $2 s D + 1$ cells over $sigma$. Every member has constant sign
on each of them by connectedness.

_Extension to faces._ At a point of $partial Delta$, the cluster set of a
section is connected: it is the intersection of the nested compact connected
closures of its values over $sigma$ inside shrinking balls about the point.
Values are bounded by $R$. Every limit is a root of the specialized family,
a finite set by the leading coefficient condition. So each cluster set is a
point, and the section extends continuously to $Delta$. On each relatively
open face of $Delta$ the extension agrees with a single section there, since
the sections over the face are continuous and distinct. Further roots may
appear over the face.

_Bands are regular cells._ The closure of a section is its extended graph.
For a band let $l, u$ denote its extended bottom and top. Its closure is the
union of the intervals $[l(x), u(x)]$ over $Delta$, by approximation with a
fixed interpolation fraction. The set $Z = {l = u}$ is a union of closed
proper faces of $Delta$ by the preceding paragraph. Let $a$ be a nonnegative
concave piecewise affine function on $Delta$ vanishing exactly on $Z$: for
$Z = emptyset$ take $a = 1$, and otherwise, with barycentric coordinates
$lambda_v$, take
$ a(x) = min_(F subset.eq Z) sum_(v in.not F) lambda_v (x), $
the minimum over the nonempty faces $F$ of $Delta$ contained in $Z$. The
convex polytope ${(x, v) : x in Delta, 0 <= v <= a(x)}$ maps onto the
closed band, over the parametrization of $Delta$, by sending $v$ to
$l(x) + (u(x) - l(x)) v \/ a(x)$ where $a(x) > 0$ and to $l(x)$ elsewhere.
This map is continuous, by squeezing at points of $Z$, and bijective, so it
is a homeomorphism from a compact space onto a Hausdorff one. Its relative
interior maps onto the open band. The boundary is the union of the closed
top and bottom sections and of the cells over proper faces of $Delta$ lying
between their extensions. So new real roots over boundary faces cause no
difficulty.

_Counting._ These closed cells, with their specified interiors, form a
finite regular cell decomposition of $B_R^h$. Triangulate it by coning the
already triangulated boundary of each cell from an interior point, in
increasing dimension, radially in the simplex or polytope just described.
This gives one simplex for each nonempty chain of incident cells. A chain
whose largest cell lies over the open simplex $sigma$ uses only cells over
faces of $Delta$. There are at most $2^h (2 s D + 1)$ of these, and the chain
has length at most $h + 1$. If the base triangulation has $N$ faces, the new
triangulation therefore has at most
$ N (1 + 2^h (2 s D + 1))^(h+1) $
faces.

#proof(name: [Proof of @thm-upper])[
  Start with $s_0 = 2$ and $D_0 = max(d, 2)$ in dimension $m$, and let
  $s_j, D_j$ be the parameters after $j$ projections, in dimension $m - j$.
  From $D_(j+1) <= C D_j^2$ we get $log D_j = O(2^j)$. From
  $s_(j+1) <= C s_j^2 D_j$ we get $log s_(j+1) <= 2 log s_j + O(2^j)$, hence
  $log s_j = O((j + 1) 2^j)$. The constants depend only on $d$. Summing the
  logarithms of the lifting factors with $h = m - j$ gives
  $ log_2 tau_d (m) <= sum_(j=0)^(m-1) (m - j + 1)(m - j + log_2 (2 s_j D_j + 1) + 1)
    = O(m^3) + O(sum_(j=0)^(m-1) (m - j + 1)(j + 1) 2^j) = O(m 2^m). $
  Taking logarithms gives the second claim.
]

The lower bound of @cor-explicit and @thm-upper confine the lower and upper
limits of $log_2 log_2 tau_d (m) \/ m$ to $[(log_2 3)\/3, 1]$ for every
$d >= 4$. This proves @cor-exponent except for the case $d <= 3$, treated in
@prop-low-degree. Whether the two limits coincide is open.

= Covers and homology of the examples <sec-covers>

The sets of @thm-quad force doubly exponentially many vertices, but they
are small in every other respect we know. Let $X$ be the set of
@con-system for some $n >= 0$, and $k = 3n + 3$.

#proposition[
  + $X$ has a cover by $O(m_n^5)$ closed semialgebraic sets such that every
    nonempty intersection of cover sets is contractible. Each cover set is
    the realization of a closed formula with polynomially many polynomials
    in $m_n$, of degree bounded by an absolute constant.
  + The nerve of this cover is a simplicial complex with $2^(O(m_n))$ simplices
    and is homotopy equivalent to $X$.
  + For every $i$,
    $ H_i (X; ZZ) tilde.equiv H_i (S^(k+1); ZZ) plus.o
      plus.big_lambda H_(i-1)(A_lambda; ZZ), $
    and all these groups are torsion-free.
] <prop-covers>

The same holds for the quartic zero sets $Z(g) = X times {0}$ of
@thm-main, since the cover can be transported by the homeomorphism.

#proof[
  _Cube models._ Radially identify $Sigma$ with the boundary of the cube
  $Q_(k+2)$ in the coordinates $(x, z, w)$. This restricts to the radial
  identification of $E$ with $partial Q_k times {0}$, and it preserves every
  $A_lambda$ by homogeneity of the tests. Likewise identify the circle
  $Gamma$ with $partial Q_2$, by centring at $(1\/2, 0)$, rescaling and
  projecting radially, so that the pole is sent to the centre of a
  distinguished side $F_0$. Call the other three sides $F_1, F_2, F_3$. They
  do not contain the pole. By @lem-structure, $X$ becomes $Sigma$ with the
  products $A_lambda times partial Q_2$ attached along
  $A_lambda times {"pole"}$.

  _Local covers of the bases._ Fix $lambda$, let $I$ be the set of indices
  occurring in $alpha(lambda)$, so $1 <= |I| <= 4$, and let $J$ be the
  complementary indices. In the cube model the base is
  $ A_lambda = (L_I times Q_J) inter partial Q_k, $
  where $L_I subset Q_I$ is the zero set of the test in the coordinates
  $I$. Triangulate $L_I$ compatibly with its intersections with the facets
  of $Q_I$. Up to relabelling only finitely many such problems occur, so we
  fix triangulations of bounded size once and for all. For each vertex $v$
  let $D_v$ be the closed set where the barycentric coordinate of $v$ is
  maximal, transported to $L_I$. Any nonempty intersection of such sets,
  further restricted to any subcomplex, is contractible. Indeed, at each of
  its points the support simplex contains all listed vertices $V'$ and lies
  in the subcomplex, and the straight segment to the barycentre of $V'$ stays
  in this simplex and preserves the defining weak inequalities. As base
  pieces of $A_lambda$ take the nonempty sets among
  $ (D_v inter F) times Q_J quad (F "a facet of" Q_I) quad "and" quad
    D_v times F' quad (F' "a facet of" Q_J). $
  There are $O(k)$ of them, and they cover $A_lambda$ because every point of
  $partial Q_k$ has a coordinate $plus.minus 1$. Every nonempty intersection
  of base pieces, further cut by any facets of $Q_k$, is the product of an
  intersection of sets $D_v$ restricted to a subcomplex and a face of $Q_J$,
  hence contractible.

  _The cover._ The cover consists of sets of two kinds.
  + For each of the $2k + 4$ facets $Phi$ of $Q_(k+2)$, the set
    $T_Phi = Phi union union.big_lambda (A_lambda inter Phi) times F_0$.
  + For each $lambda$, each base piece $beta$ of $A_lambda$ and each
    $i in {1, 2, 3}$, the set $beta times F_i$.
  These sets are closed and cover $X$. An intersection of sets of the first
  kind is $Phi' union union.big_lambda (A_lambda inter Phi') times F_0$
  with $Phi'$ a face of $Q_(k+2)$, or empty. It deformation retracts onto
  $Phi'$ by contracting $F_0$ straight to its centre in every product. These
  contractions agree on the poles and paste over the finitely many closed
  pieces. So it is contractible when nonempty. Sets of the second kind avoid
  $Sigma$, so sets of the second kind from different products are disjoint.
  An intersection involving sets of the second kind therefore lies in a
  single product $A_lambda times partial Q_2$. There it is the product of
  an intersection of base pieces, cut by the facets of $Q_k$ coming from the
  first-kind sets involved, and a face of $partial Q_2$, cut by $F_0$ if
  first-kind sets are involved. Both factors are contractible when nonempty.
  This proves the Leray property.

  _Size and descriptions._ There are $r^8 = O(k^4)$ labels, so there are
  $O(k^5)$ cover sets. In the original coordinates, a set of the second kind
  is described by the equations $Eqs_n$, the linear equations
  $R^a = t e_(i_a)$ and $C^a = t e_(j_a)$ fixing $lambda$, and conditions
  on the fibre and the base. For the pieces $(A_lambda inter Phi) times F_0$
  of the first-kind sets we add the test $G_(alpha(lambda))(x) = 0$, which
  is needed at $t = 0$. The fibre conditions and the sets $D_v$ are
  fixed-dimensional closed semialgebraic sets from a finite list, so they
  have closed formulas of bounded complexity @BCR98[Thm.~2.7.2]. For the
  radial identification, split into the cases $plus.minus x_j >= |x_i|$ for
  all $i$, substitute $x_i \/ x_j$ in the cube conditions and clear the
  positive denominators. A set of the first kind is a union over the
  $O(k^4)$ labels of such sets together with a facet of $Sigma$. All
  descriptions use polynomially many polynomials of bounded degree.

  _Nerve._ A face of the nerve consists of first-kind sets only, or of
  first-kind sets and second-kind sets from a single product. There are
  $2k + 4$ first-kind sets and $O(k)$ second-kind sets per product, so the
  nerve has at most $2^(2k+4) (1 + O(k^4) 2^(O(k))) = 2^(O(m_n))$ faces. It
  is homotopy equivalent to $X$ by the nerve theorem for finite closed
  semialgebraic covers @BKRR23. No size estimate for the triangulation used
  in that theorem is needed.

  _Homology._ By @lem-structure(4), $X$ retracts onto $Sigma$, so
  $H_i (X) tilde.equiv H_i (Sigma) plus.o H_i (X, Sigma)$. Triangulate $X$
  compatibly with $Sigma$ and all products. Since distinct products meet
  only in $Sigma$, the relative chain complex splits as the direct sum over
  $lambda$ of the chains of $(C_lambda, C_lambda inter Sigma)$. By the
  relative Künneth theorem for
  $A_lambda times (Gamma, {"pole"})$, the summand has homology
  $H_(i-1)(A_lambda)$.

  It remains to show that each $A_lambda$ has torsion-free homology. Let
  $s = |I|$. If the test vanishes identically on $RR^I$, then
  $A_lambda = S^(k-1)$. Otherwise let $L subset S^(s-1)$ be the zero set of
  the test on the unit sphere of $RR^I$, a proper compact semialgebraic
  subset. It is nonempty, because the test is an odd form and $s >= 2$
  (for $s = 1$ the test is $G_(a a a a) = 0$). If $s = k$ then
  $A_lambda = L$. If $s < k$, resolving a unit vector into its components
  in $RR^I$ and $RR^J$ identifies $A_lambda$ with the join
  $L * S^(k-s-1)$, which is the $(k - s)$-fold suspension of $L$. In either
  case it suffices to show that $L$ has torsion-free homology. Now $L$
  embeds as a proper compact semialgebraic subset of $S^3$, since $s <= 4$.
  Alexander duality gives
  $H^2 (L; ZZ) tilde.equiv tilde(H)_0 (S^3 without L; ZZ)$, which is free,
  and $H^3 (L; ZZ) = 0$. By the universal coefficient theorem and finite
  generation, $H_1 (L)$ and $H_2 (L)$ are torsion-free. The group $H_0 (L)$
  is free, $H_3 (L)$ is free as the top homology of a complex of dimension at
  most three, and higher groups vanish.
]

So none of the following can, by itself, yield a bound on triangulation
size: the number of sets in a closed Leray cover of polynomial complexity,
the size of a homotopy model, or the integral homology. For the
contractible sets of @thm-contr this is immediate.

= Further consequences <sec-consequences>

== The singly exponential triangulation conjectures

@cor-sexp refutes both the existence form and the effective form of the
singly exponential triangulation conjecture (stated formally in @sec-lean). The effective form also bounds
the complexity of the homeomorphism's graph, so it implies the existence
form. In particular, no algorithm can explicitly list the simplices of a
triangulation of every compact semialgebraic set in time $(s d)^(m^(O(1)))$.
The output alone may need
$2^(2^(Omega(m)))$ simplices, even for the zero set of a single quartic.

== Minimal degree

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
  Let $Y$ be a finite regular CW complex. Every point of $Y$ fixed by
  motions is a zero-cell. In particular, every finite regular CW complex
  homeomorphic to one of the sets of Theorems @thm-main[], @thm-quad[] or
  @thm-contr[] has at least $2^(3^n)$ zero-cells.
] <cor-cw>

#proof[
  Let $p$ lie in an open cell of dimension $j > 0$. Identify its closure
  with a closed ball by regularity. For a point $p'$ of the open ball there
  is a homeomorphism of the ball fixing the boundary and sending $p$ to
  $p'$: map the segments from $p$ to the boundary linearly onto the segments
  from $p'$ to the same boundary points. Moving $p'$ along a short segment
  starting at $p$ gives a motion of the ball fixing the boundary. Extend by
  the identity on the rest of the $j$-skeleton.

  In a regular CW complex the boundary of each cell is a subcomplex
  @Bjo84. Thus a homeomorphism of the skeleton preserving each cell
  preserves the boundary of every cell of the next dimension. Extend over
  each such closed ball by coning its boundary homeomorphism. Coning
  preserves continuity in the parameter. These maps agree on overlaps and
  glue to homeomorphisms since the complex is finite. Induction gives a
  motion of $Y$ that moves $p$. The second claim follows from
  @prop-forced-X and @lem-half, transported by the given homeomorphisms.
]

In particular the vertex bound holds for every finite polyhedral complex
whose underlying space is homeomorphic to one of these sets.

== Whitney stratifications

Recall that a Whitney stratification of a closed set $S subset RR^m$ is a
locally finite partition of $S$ into connected smooth submanifolds
(_strata_) that satisfies the frontier condition and Whitney's condition (b).

#proposition[
  Let $S subset RR^m$ be compact with a Whitney stratification, and let $p$
  lie in a stratum of positive dimension. Then some motion of $S$ moves $p$.
  Consequently every point of $S$ fixed by motions is a 0-dimensional
  stratum.
] <prop-whitney>

#proof[
  Let $Y$ be the stratum containing $p$ and $j = dim Y >= 1$. By the
  Thom--Mather local structure theorem @Mat12, @GM88[Part I, §1.4], $p$ has an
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
  $S$. Extending the parameter constantly outside $[0, s_0]$ gives a motion
  of $S$. It sends $p$ to $theta^(-1)(s nu, *)$, which differs from $p$ for
  $s in (0, s_0]$.
]

The argument only uses the conical local structure along strata. It
therefore also applies to locally cone-like stratifications @Sie72.
Connectedness ensures that each zero-dimensional stratum consists of a
single point.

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
of a single quartic. This does not conflict with the singly exponential
stratification scheme of Chazelle, Edelsbrunner, Guibas and Sharir
@CEGS91. Their bound of $O(s^(2m-2))$ connected smooth cells for $s$
polynomials assumes fixed dimension and degree, and its constant depends
on both @CEGS91[§1]. So it is singly exponential in the dimension only as
a function of $s$.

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
supported in a coordinate ball move its centre along any short path, so
no point is fixed by motions. Thus our method does not apply to smooth
compact hypersurfaces $Z(g)$ with $m >= 2$ and $nabla g != 0$ on $Z(g)$.

= Formal verification <sec-lean>

The formalization is written in Lean 4 (toolchain `v4.34.1`) against a
pinned revision of Mathlib. The source is available at
#link("https://github.com/anj1/SemialgebraicTriangulation"). The definitions are fixed in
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
homeomorphism to be at most `singlyExp C k φ.size`. The results of this
paper are in the namespace `SemialgebraicTriangulation.Lower.Triple`. The
file `Problems/tripleTriangulationLowerBound.lean` spells out the
quantifiers over complexes and homeomorphisms. The formal statements write
$r_n = ceil(sqrt(3n+3))$ as `Nat.sqrt (3*n+2) + 1`, which is the same
integer. For @thm-main the statement is

```lean
example (n m : ℕ) (h : 3*n+13+12*(Nat.sqrt (3*n+2)+1) ≤ m) :
    ∃ g : Poly m, g.totalDegree = 4 ∧
      let S := {x : RSpace m | eval x g = 0}
      (∀ x ∈ S, ∀ i, |x i| ≤ 1) ∧ IsCompact S ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ S) → 2^(3^n) ≤ K.vertices.ncard
```

In the following statements, `Hard3 n X` says that every finite geometric
simplicial complex homeomorphic to `X` has at least `2^(3^n)` vertices,
`budget n` is $m_n$, and `locus g` is $Z(g)$. The homeomorphism can be an
arbitrary `≃ₜ`.

```lean
theorem quadratic_inputs (n : ℕ) :              -- Theorem 3
    ∃ F : Fin (12*(Nat.sqrt (3*n+2)+1)+19) → Poly (budget n),
      (∀ i, (F i).totalDegree ≤ 2) ∧ zeroSet F ⊆ cube _ ∧
      IsCompact (zeroSet F) ∧ Hard3 n (zeroSet F)

theorem contractible_inputs (n : ℕ) :           -- Theorem 4
    ∃ φ : ClosedFormula (budget n), φ.clauses.length = 1 ∧
      φ.size ≤ 48*(Nat.sqrt (3*n+2)+1)+82 ∧
      (∀ g ∈ φ.polys, g.totalDegree ≤ 2) ∧ φ.realization ⊆ cube _ ∧
      IsCompact φ.realization ∧ ContractibleSpace φ.realization ∧
      Hard3 n φ.realization

theorem face_bound (m : ℕ) (hm : 37 ≤ m) :      -- Corollary 2, faces
    ∃ g : Poly m, g.totalDegree = 4 ∧ locus g ⊆ cube m ∧ IsCompact (locus g) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ locus g) →
        (logb 2 3 / 3) * ((m : ℝ) - 27 - 12*(Nat.sqrt m : ℝ)) ≤
          logb 2 (logb 2 K.faces.ncard)

theorem lower_coefficient (c : ℝ) (hc : c < logb 2 3 / 3) :
    ∀ᶠ m : ℕ in atTop, ∃ g : Poly m, g.totalDegree = 4 ∧ locus g ⊆ cube m ∧
      IsCompact (locus g) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ locus g) → c ≤ logb 2 (logb 2 K.vertices.ncard) / m

theorem not_singlyExpTriangulation : ¬ SinglyExpTriangulation
theorem not_singlyExpEffectiveTriangulation : ¬ SinglyExpEffectiveTriangulation
```

The vertex form of @cor-explicit follows from @thm-main and the
arithmetic lemma `fit` used to prove `face_bound`. In @thm-contr the use
of only $p >= 0$ atoms follows from the definition of `conjunction` in
`Hemisphere.lean`. The formal proof of exact degree four avoids the
leading-form argument by adding the square of one quadratic equation a
second time if necessary. The formal version of @prop-vertices
(`motion_bound` in `Motion.lean`) assumes only that every motion maps the
finite set into itself, and derives @lem-finite-fixed.

The two negative theorems are in the parent namespace
`SemialgebraicTriangulation`. They were proved first, from an earlier and
weaker construction `Lower.hard_inputs`, with sets in dimension $O(n^9)$
defined by polynomials of degree at most $3$. This suffices for the
refutations. In the paper, @cor-sexp follows directly from @thm-main.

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
    [`InvariantVertices`], [barycentric coordinates and scaling homeomorphisms], [@prop-vertices],
    [`Motion`], [motions; finite sets preserved by motions are vertices], [@prop-vertices],
    [`Iteration`], [roots of Chebyshev iterates], [@lem-roots],
    [`Triple`], [marks, coordinate zero sets, tripling, forced set], [@sec-forcing],
    [`Skeleton`, `Dimension`], [skeleta with nonzero top homology; continuous injections], [@lem-dim],
    [`Selector`], [one-hot selectors, readouts, stability of labels], [@lem-structure, @lem-stable],
    [`SelectorEquations`], [the system $Eqs_n$ and its zero set], [@con-system],
    [`SelectorTopology`], [local dimension; homeomorphisms preserve $Sigma$], [@lem-sigma],
    [`SelectorHard`], [tests on the equator, induced maps, vertex bound], [@prop-forced-X],
    [`TripleQuartic`], [quadratic system, sum of squares and padding], [Theorems @thm-main[], @thm-quad[]],
    [`TripleHemisphere`], [half version, contraction, single clause], [@thm-contr],
    [`TripleCoefficient`], [choice of $n$, explicit coefficient], [@cor-explicit],
  ),
  caption: [Files of the lower-bound development. The nine files `Motion`,
    `Triple`, `Selector*` and `Triple*` have about 1,300 lines. They reuse
    the other files listed, a few auxiliary lemmas from the earlier
    development, and a library on simplicial and singular homology.],
) <tab-files>

To build the library and check the results, run

```sh
lake exe cache get && lake build
lake env lean Problems/tripleTriangulationLowerBound.lean
lake env lean Problems/not_singlyExpTriangulation.lean
lake env lean Problems/not_singlyExpEffectiveTriangulation.lean
```

= Open problems <sec-open>

+ _Constants._ By @cor-exponent,
  $ (log_2 3)/3 <= liminfop_(m -> infinity) (log_2 log_2 tau_4 (m))/m
    <= limsupop_(m -> infinity) (log_2 log_2 tau_4 (m))/m <= 1. $
  Does the limit exist, and what is it? The lower constant is optimal for
  our rule of composition (@rem-scope), and the upper constant reflects the
  squaring of degrees in each projection step.
+ _Homotopy models._ Is every compact semialgebraic set homotopy
  equivalent to a finite simplicial complex with $(s d)^(m^(O(1)))$
  simplices? A quasi-singly exponential bound $(s d)^(m^(O(log m)))$ would
  already be new. Our examples have homotopy models with $2^(O(m))$
  simplices (@prop-covers).
+ _Torsion._ For compact semialgebraic $S subset RR^m$, is
  $log_2 |"Tors" H_i (S; ZZ)| <= (s d)^(m^(O(1)))$ uniformly in $i$?
  A negative answer would also rule out singly exponential homotopy models.
  Indeed, for a complex with $M$ faces the torsion order is bounded by
  $(2 M^2 + 1)^M$ in every degree (`Chains.torsion_count` in `Triang/Torsion.lean`).
  Our examples have torsion-free homology.
+ _Smooth hypersurfaces._ Is there a family of smooth compact hypersurfaces
  $Z(g_m) subset RR^m$ of bounded degree, or even of degree polynomial in
  $m$, whose triangulations need doubly exponentially many simplices? Such a lower
  bound in positive dimension would require a different argument.
+ _Leray covers._ Does every compact semialgebraic set admit a cover by
  $(s d)^(m^(O(1)))$ closed semialgebraic sets of complexity
  $(s d)^(m^(O(1)))$, such that all nonempty intersections are contractible?
  Such covers do not require a triangulation. Our examples have such covers
  with $O(m^5)$ sets (@prop-covers), so a negative answer would need
  different examples.

#heading(numbering: none)[AI Disclosure]
Generative AI tools were used extensively in this work. GPT-6.3 Astra
(OpenAI) @OpenAI26 was used to explore the conjectures, develop proof
strategies and derive intermediate results. Claude Opus 5.5 (Anthropic)
@Ant26 was used to draft the manuscript. The author checked the arguments and takes
full responsibility for the manuscript's correctness and originality.

#set text(size: 10pt)
#bibliography("refs.bib", style: "springer-mathphys", title: [References])
