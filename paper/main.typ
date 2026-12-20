// Semialgebraic triangulations are doubly exponential.
// Compile with:  typst compile main.typ

#set document(
  title: "Triangulating semialgebraic sets requires doubly exponentially many simplices",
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

// ---------- title ----------
#align(center)[
  #block(text(size: 16pt, weight: "bold")[
    Triangulating semialgebraic sets requires \ doubly exponentially many simplices
  ])
  #v(0.6em)
  #text(size: 12pt)[Alireza Nejati]
  #v(0.2em)
  // TODO: affiliation and contact address.
  #text(size: 10pt, style: "italic")[Affiliation to be added]
  #v(0.4em)
  #text(size: 10pt)[Draft of 19 December 2026]
]

#v(1em)
#pad(x: 2.2em)[
  #set text(size: 10pt)
  #set par(justify: true)
  *Abstract.* For every $n >= 10$ we construct a compact semialgebraic set
  $S_n subset RR^m$ with $m = O(n^9)$. It is defined by a quantifier-free
  formula in $O(m)$ polynomials of degree at most three, and every finite
  simplicial complex homeomorphic to $S_n$ has at least $2^(2^n)$ vertices.
  Consequently the number of simplices needed to triangulate a compact
  semialgebraic set in $RR^m$ defined by $s$ polynomials of degree at most $d$
  is not bounded by $(s d)^(m^(O(1)))$. This answers in the negative the
  question of whether such sets admit triangulations of singly exponential
  size, and shows that the doubly exponential size produced by cylindrical
  algebraic decomposition cannot be improved beyond a polynomial change in the
  exponent. The lower bound holds for arbitrary homeomorphisms, not only
  semialgebraic ones. Each $S_n$ is contractible, so the obstruction is not
  homological. The proof forces a finite set of points to be fixed setwise by
  every self-homeomorphism. Such points must be vertices of every
  triangulation. Invariance under all homeomorphisms works like a universal
  quantifier. It allows a repeated-squaring construction in the spirit of
  Fischer--Rabin and Davenport--Heintz, here with a quantifier-free input. As a
  corollary, every Whitney stratification of $S_n$ has at least $2^(2^n)$
  strata. The main theorem and the refutation of the singly exponential
  conjectures are formally verified in Lean 4 with Mathlib.
]

#v(0.8em)

= Introduction <sec-intro>

== Background

Every compact semialgebraic set $S subset RR^m$ is homeomorphic, by a
semialgebraic homeomorphism, to the underlying space of a finite simplicial
complex @Loj64 @Hir75 @BCR98. Effective versions of this theorem go through
cylindrical algebraic decomposition @Col75. If $S$ is described by $s$
polynomials of degree at most $d$, the resulting triangulation has
$(s d)^(2^(O(m)))$ simplices @BPR06[Ch.~5].

Many other invariants of $S$ obey much smaller, _singly exponential_ bounds of
the form $(s d)^(m^(O(1)))$. These include the sum of the Betti numbers
@OP49 @Mil64 @Tho65 @Bas99 @GV05, the number of connected components, the
complexity of roadmaps @BPR06, and the number of homotopy types of fibres of
a polynomial map @BV07. Basu and Karisani @BK23 construct simplicial complexes
of singly exponential size that are homologically equivalent to $S$ up to any
fixed degree. They describe a singly exponential triangulation algorithm as a
"holy grail" of algorithmic real algebraic geometry. They also note that even
the _existence_ of triangulations of singly exponential size was not known
(see also @Bas14). Since the Betti numbers are singly exponential, there was
no known obstruction to such triangulations.

Doubly exponential lower bounds are known for problems involving quantifiers.
Real quantifier elimination is doubly exponential @DH88 @Wei88, and so is the
number of cells of a cylindrical algebraic decomposition @BD07. These bounds
concern quantified formulas, or decompositions adapted to a fixed coordinate
order. They say nothing about triangulations, which are coordinate-free and
may use any homeomorphism. They also do not apply to quantifier-free inputs.

== Results

All formulas in this paper are _closed formulas_. They are finite
disjunctions of conjunctions of atoms $p >= 0$ and $p <= 0$ with
$p in RR[x_1, dots, x_m]$. We use Basu's complexity measure: if the formula
contains $s$ distinct polynomials of maximal total degree $d$, its complexity
is $s dot max(1, d)$. Following the formalization, we write
$ "size"(phi) = s dot max(1, d) + 2 $
for the base of all exponential bounds. The $+2$ only rules out bases $0$ and $1$.

#theorem(name: [Main theorem])[
  For every integer $n >= 10$ there are $m in NN$ and a closed formula $phi$
  in $m$ variables such that:
  + the set $S = {x in RR^m : phi(x)}$ is contained in $[-1, 1]^m$, and so is compact;
  + every polynomial occurring in $phi$ has total degree at most $3$;
  + $m + 1 <= n^25$ and $"size"(phi) <= n^25$. In fact $m = O(n^9)$ and
    $"size"(phi) = O(m)$;
  + for every $N$, every finite geometric simplicial complex $K$ in $RR^N$
    whose underlying space $|K|$ is homeomorphic to $S$ has at least
    $2^(2^n)$ vertices.
] <thm-main>

Item (4) holds for arbitrary homeomorphisms $|K| -> S$; they need not be
semialgebraic. Every geometric simplicial complex has at least as many
simplices as vertices, so we obtain:

#corollary(name: [No singly exponential triangulations])[
  For every constant $C$ there is a closed formula $phi$ in $m$ variables
  with bounded realization $S$ such that every triangulation of $S$ has more
  than $"size"(phi)^((m+1)^C)$ simplices. In particular, there is no
  triangulation bound of the form $(s d)^(m^(O(1)))$, even if the
  homeomorphism need not be semialgebraic and its complexity is not bounded.
] <cor-sexp>

#proof[
  Choose $n >= 10$ with $n^(25(C+1)) < 2^n$, and take $phi$ from
  @thm-main. Then
  $ "size"(phi)^((m+1)^C) <= (2^(n^25))^((n^25)^C) = 2^(n^(25(C+1))) < 2^(2^n), $
  and $2^(2^n)$ is at most the number of vertices.
]

In terms of the dimension alone, @thm-main gives:

#corollary[
  There are constants $c, m_0 > 0$ such that for every $m >= m_0$ there is a
  compact semialgebraic set $S subset RR^m$ with the following properties. It
  is defined by a closed formula with $O(m)$ polynomials of degree at most
  $3$, and every finite simplicial complex homeomorphic to $S$ has at least
  $2^(2^(c m^(1 \/ 9)))$ vertices.
] <cor-m>

#proof[
  Let $m_n = O(n^9)$ be the dimension in @thm-main. Given $m$, take the
  largest $n$ with $m_n <= m$. Embed $S_n$ as $S_n times {0}$, adding the
  coordinate equations $x_j = 0$ for the $m - m_n$ new coordinates. Then
  $n = Omega(m^(1\/9))$, because $m_(n+1) = O(m_n)$.
]

For inputs of complexity $s d = O(m)$, the optimal triangulation size
$tau$ therefore satisfies
$ c m^(1\/9) <= log_2 log_2 tau <= C' m, $
where the upper bound comes from cylindrical decomposition. So
triangulation is inherently doubly exponential in the dimension. The gap
between $m^(1\/9)$ and $m$ is a polynomial change of the exponent (see
@sec-open).

The proof yields more than a count. Every triangulation must place vertices
at the images of $2^(2^n)$ explicit points. These are
$(cos((2j - 1) pi \/ 2^(2^n + 1)), 1, 0, dots, 0)$ for
$1 <= j <= 2^(2^n)$, the roots of a Chebyshev polynomial
(@rem-chebyshev). These points are fixed setwise by every self-homeomorphism
of $S$. Points with this property must be 0-dimensional strata of every
Whitney stratification (@prop-whitney). Hence:

#corollary[
  Every Whitney stratification of the set $S$ of @thm-main has at least
  $2^(2^n)$ zero-dimensional strata. The same holds for every regular CW
  structure on $S$ (@cor-cw).
] <cor-whitney-intro>

The set $S$ is contractible (@rem-contractible). A single point is therefore
a homotopy model of it, and all of its homology groups are trivial. Our
lower bound thus separates triangulations from homotopy models. Whether
every compact semialgebraic set is _homotopy equivalent_ to a simplicial
complex of singly exponential size remains open. So does the weaker question
of whether the torsion in its integral homology has singly exponential order
(@sec-open).

== The idea

There are three steps.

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
Where $x_b x_d != 0$, the equation $G_(a b c d) = 0$ says $f(x_a \/ x_b) = x_c \/ x_d$.
Such a $g$ therefore preserves this relation between ratios of pairs of coordinates.
Now take a point where two spare coordinates vanish. Perturb them to
$(t z, t)$ with $t > 0$ small. Their ratio is then $z$, an arbitrary
intermediate value. This lets us apply an already preserved relation
$f^([N])(x_a \/ x_b) = x_c \/ x_d$ twice and pass to the limit $t -> 0$.
The relation $f^([2N])(x_a \/ x_b) = x_c \/ x_d$ is then preserved as well.
Each new pair of coordinates doubles the length of the iterate. With
$k = 2n + 3$ coordinates, every such $g$ maps the set
${(xi, 1, 0, dots, 0) : f^([2^n])(xi) = 0}$, which has $2^(2^n)$ points, into
itself (@prop-forced).

This is the topological counterpart of the repeated-squaring trick of
Fischer and Rabin @FR74, which Davenport and Heintz @DH88 used for real
quantifier elimination. A formula $R_(j+1)(u, w) <-> exists v thin R_j (u, v) and R_j (v, w)$
uses $R_j$ twice. A universal quantifier lets one write a single copy. Here
the shared copy comes from invariance under _all_ admissible maps.

_Step 3: making the marks topological._ It remains to build a compact
semialgebraic set $S$ whose self-homeomorphisms restrict to admissible maps
of a copy of $Q$. Over the zero locus of each test polynomial, attach a
product with a cube of a dimension reserved for that test. The dimensions
are spaced by more than $k$. The invariance of domain then shows that every
self-homeomorphism of $S$ preserves each attached piece. The base cube is
recovered as the intersection of two pieces attached over all of $Q$
(@sec-markers).

The set $S$ uses $O(n^4)$ test polynomials and $O(n^9)$ coordinates. All
polynomials have degree at most $3$, so its complexity is polynomial in $n$.
The invariant set, however, has $2^(2^n)$ points.

== Formal verification

The main theorem and @cor-sexp are formally verified in Lean 4 @MU21 with
Mathlib @Mathlib20. The formal statements of the singly exponential
triangulation conjectures were written before the proof was found. They
appear in @sec-lean together with the corresponding theorems. The proofs
depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The Lean development also proves the dimension lemma we need
from scratch, using singular homology (@lem-dim). The remark on economy
(@rem-economy) and the Whitney stratification corollary
(@prop-whitney) have not been formalized.

== Organization

@sec-setting fixes conventions. @sec-rigid proves that rigid points are
vertices. @sec-forcing carries out the Chebyshev forcing argument.
@sec-markers builds the topological markers. @sec-proof assembles the
proof of @thm-main. @sec-consequences derives consequences.
@sec-lean describes the formalization, and @sec-open lists open problems.

= Setting and conventions <sec-setting>

Points of $RR^m$ are functions ${0, dots, m-1} -> RR$. We use the sup norm;
boundedness does not depend on the norm.

#definition[
  A _closed atom_ is $p >= 0$ or $p <= 0$ with $p in RR[x_0, dots, x_(m-1)]$.
  A _closed formula_ $phi$ is a finite list of clauses, each a finite list of
  closed atoms. Its _realization_ is the set of points satisfying every atom
  of at least one clause. If $phi$ contains $s$ distinct polynomials with
  maximal total degree $d$, then the _complexity_ of $phi$ is $s dot max(1,d)$
  and $"size"(phi) = s dot max(1,d) + 2$.
]

Realizations of closed formulas are exactly the closed semialgebraic sets.
Repeated occurrences of a polynomial are counted once. The number of
clauses, the number of monomials and the sizes of the coefficients are not
part of the measure. This is the standard convention @BPR06. It only
strengthens our lower bound, since the inputs we construct are
small in every reasonable measure: there are $O(m^2)$ clauses, the
polynomials have integer coefficients of absolute value at most $2$, and the
polynomials have at most three monomials each.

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

The triangulation theorem gives triangulations with $h$ semialgebraic. Our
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
  intersection axiom. Since $W$ is compact and $|K|$ is Hausdorff, $beta$ is a
  homeomorphism.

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
  $1 <= j <= 2^N$.
] <rem-chebyshev>

Fix $k >= 1$, let $Q_k = [-1,1]^k$, and index coordinates by
${0, dots, k-1}$. For indices $a, b, c, d$ let
$ G_(a b c d) = (2 x_a^2 - x_b^2) x_d - x_c x_b^2. $

#definition[
  The _test set_ $Tests_k$ consists of the polynomials $x_i$, $x_i - 1$
  ($0 <= i < k$) and $G_(a b c d)$ ($0 <= a, b, c, d < k$). A map
  $g : Q_k -> RR^k$ is _admissible_ if it is continuous, $g(Q_k) subset Q_k$,
  and for all $x in Q_k$ and $p in Tests_k$
  $ p(x) = 0 <==> p(g(x)) = 0. $
]

We have $|Tests_k| <= k^4 + 2k$, and every test has degree at most $3$.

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

The limit is taken only in coordinates that stay bounded away from zero.
The intermediate ratio $y(t)_u \/ y(t)_v$ may behave arbitrarily as
$t -> 0$, but it has been eliminated before the limit is taken.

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

#remark(name: [Economy])[
  The proof of @lem-doubling only uses $G_(a b c d)$ for quadruples in which
  both $(a, b)$ and $(c, d)$ belong to the list
  $(0,1), (2,1), (3,4), (5,6), dots, (2n+1, 2n+2)$. It also only uses the test
  $x_i - 1$ for $i = 1$. Restricting $Tests_k$ to these $O(n^2)$ polynomials
  reduces the dimension in @thm-main from $O(n^9)$ to $O(n^5)$. The exponent
  $1\/9$ in @cor-m then improves to $1\/5$. We have not formalized this
  variant.
] <rem-economy>

= Topological markers <sec-markers>

We now make the test loci intrinsic to the topology of a single compact set.
We need one fact from dimension theory.

#lemma(name: [Dimension])[
  If $u : RR^a -> RR^b$ is continuous and injective, then $a <= b$.
] <lem-dim>

This is a classical consequence of Brouwer's invariance of domain. Since
Mathlib does not contain the invariance of domain, the formalization proves
@lem-dim directly. We sketch the argument.

#proof(name: [Sketch of the formal proof])[
  Suppose $a > b$. Restricting $u$ gives a continuous injection
  $RR^(b+1) -> RR^b$. Composing $(x_0, x') |-> (x_0, u_(M-1)(x'))$ repeatedly
  gives continuous injections $u_M : RR^M -> RR^b$ for every $M$. Take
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

  Choose a finite polyhedron $P subset RR^b$ with
  $u_M (Delta) subset P subset beta^(-1)("dom" rho)$. Then
  $rho compose beta compose u_M = "id"_Delta$ factors through $P$. Hence
  $H_(b+1)(Delta)$ is a direct summand of $H_(b+1)(P) = 0$, which is a
  contradiction. The vanishing of homology of polyhedra in $RR^b$ above
  degree $b$ is proved in the Lean library by comparing singular and
  simplicial homology.
]

#lemma(name: [Rigid covers])[
  Let $X$ be a topological space covered by closed sets
  $T_0, dots, T_(l-1)$. Assume:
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

#construction(name: [Marked cubes])[
  Let $k, l >= 1$ and $P_0, dots, P_(l-1) in RR[x_0, dots, x_(k-1)]$. Put
  $D_i = (k+1)(i+1)$ and $t = (k+1) l^2$. Choose pairwise disjoint sets
  $B_i subset {0, dots, t-1}$ with $|B_i| = D_i$. Write points of $RR^(k+t)$
  as $(x, y)$ with $x in RR^k$, $y in RR^t$, and define
  $ Pi_i = {(x, y) in [-1,1]^(k+t) : P_i (x) = 0 "and" y_j = 0 "for all" j in.not B_i}, quad
    S = union.big_(i < l) Pi_i. $
  So $Pi_i$ is a copy of $(Z(P_i) inter Q_k) times [-1,1]^(D_i)$, and these
  pieces are glued along $Q_k times {0}$. The block sizes satisfy
  $k < D_i$ and $k + D_i < D_j$ for $i < j$.
] <con-marked>

#lemma[
  In @con-marked:
  + each $Pi_i$ is closed, and $Pi_i inter Pi_j subset Q_k times {0}$ for $i != j$;
  + for every open $U subset S$ meeting $Pi_i$ there is a continuous injection
    $iota : RR^(D_i) -> U inter Pi_i$ whose image has constant $x$-coordinate;
  + $Pi_i$ admits a continuous injection into $RR^(k + D_i)$, namely
    $(x, y) |-> (x, y|_(B_i))$.
] <lem-pieces>

#proof[
  For (1), a point of $Pi_i inter Pi_j$ has $y_r = 0$ for $r in.not B_i$ and
  for $r in.not B_j$. Since $B_i inter B_j = emptyset$, this covers all $r$.

  For (2), let $(x, y) in U inter Pi_i$ and choose $delta in (0, 1\/2]$ so that
  the sup-ball of radius $2 delta$ around $(x, y)$ meets $S$ only inside $U$.
  For $w in RR^(D_i)$ let $iota(w) = (x, y')$, where
  $y'_j = (1 - delta) y_j + delta \/ (1 + e^(w_j))$ for $j in B_i$ (with
  $B_i$ identified with ${0, dots, D_i - 1}$) and $y'_j = 0$ otherwise.
  Then $iota(w) in Pi_i$, $|iota(w) - (x,y)| < 2 delta$, and $iota$ is
  continuous and injective. Item (3) is clear.
]

#proposition[
  Every $h in Homeo(S)$ satisfies $h(Pi_i) = Pi_i$ for all $i$.
] <prop-preserved>

#proof[
  We check the hypotheses of @lem-rigid for $X = S$ and $T_i = Pi_i$.

  _Purity._ Let $U$ be open and meet $Pi_i$. Let $A$ be the union of the
  pieces $Pi_j$ with $j != i$; it is closed. Put $V = U without A$; it is
  open and contained in $Pi_i$. Suppose $V$ were empty. Take $iota$ from
  @lem-pieces(2). Its image would lie in $A inter Pi_i$, and hence in
  $Q_k times {0}$ by @lem-pieces(1). There the $y$-coordinates vanish and the
  $x$-coordinate is constant, so $iota$ would be constant. This contradicts
  injectivity, since $D_i >= 1$.

  _Monotonicity._ Let $U subset Pi_i$ be open and nonempty with
  $h(U) subset Pi_j$. Composing $iota : RR^(D_i) -> U$ from @lem-pieces(2)
  with $h$ and the injection $Pi_j -> RR^(k + D_j)$ of @lem-pieces(3) gives a
  continuous injection $RR^(D_i) -> RR^(k + D_j)$. By @lem-dim,
  $D_i <= k + D_j$. If $j < i$ we would have $k + D_j < D_i$. Hence $i <= j$.
]

#proposition[
  Assume in @con-marked that $P_0 = P_1 = 0$ and that every $p in Tests_k$
  equals some $P_i$. For $h in Homeo(S)$ there is an admissible
  $g : Q_k -> Q_k$ with $h(x, 0) = (g(x), 0)$ for all $x in Q_k$.
] <prop-restrict>

#proof[
  Since $P_0 = 0$, we have $Q_k times {0} subset Pi_0$, so
  $Q_k times {0} subset S$. Let $x in Q_k$. The point $(x, 0)$ lies in
  $Pi_0 inter Pi_1$, so by @prop-preserved so does $h(x, 0)$. By
  @lem-pieces(1), $h(x, 0) = (g(x), 0)$ for some $g(x) in Q_k$. The map $g$
  is continuous. For $p = P_i in Tests_k$, @prop-preserved gives
  $ p(x) = 0 <==> (x, 0) in Pi_i <==> h(x, 0) in Pi_i <==> p(g(x)) = 0. $
  So $g$ is admissible.
]

= Proof of the main theorem <sec-proof>

Let $n >= 10$ and $k = 2n + 3$. List the polynomials of $Tests_k$ as
$q_0, dots, q_(r-1)$, where $r = |Tests_k| <= k^4 + 2k$. Apply
@con-marked with $l = r + 2$, $P_0 = P_1 = 0$ and $P_(i+2) = q_i$. Let $S$
be the resulting set and $m = k + t$, where $t = (k+1) l^2$.

_Description._ Let $z = (x, y)$ denote the coordinates of $RR^m$. Then $S$
is the realization of the closed formula with one clause for each $i < l$:
$ and.big_(j < m) (1 - z_j^2 >= 0) and (P_i >= 0) and (P_i <= 0)
  and and.big_(j in.not B_i) (y_j >= 0 and y_j <= 0). $
The polynomials occurring are among the $1 - z_j^2$, the $z_j$ and the
$P_i$. There are at most $s <= 2m + l$ of them, of degree $d <= 3$. Hence
$"size"(phi) <= 3(2m + l) + 2$, and $S subset [-1,1]^m$.

_Estimates._ We have $l <= k^4 + 2k + 2$ and $m = k + (k+1) l^2 = O(k^9) = O(n^9)$.
Also $"size"(phi) = O(m)$. For $n >= 10$, a crude estimate gives
$m + 1 <= n^25$ and $"size"(phi) <= n^25$. These are the inequalities
checked in Lean.

_Lower bound._ Let $K$ be a finite geometric simplicial complex and
$e : |K| -> S$ a homeomorphism. Let $P = F_n times {0} subset S$, with $F_n$
from @prop-forced. Then $|P| = 2^(2^n)$. Let $h in Homeo(S)$. By
@prop-restrict there is an admissible $g$ with $h(x, 0) = (g(x), 0)$ on
$Q_k$. By @prop-forced, $g(F_n) subset F_n$, so $h(P) subset P$. By
@prop-vertices, $K$ has at least $2^(2^n)$ vertices. #h(1fr) $square$

#remark[
  Every piece $Pi_i$ deformation retracts onto $Pi_i inter (Q_k times {0})$
  by scaling $y$ to $0$. These retractions agree on overlaps, which lie in
  $Q_k times {0}$. So $S$ deformation retracts onto the cube
  $Q_k times {0}$ and is contractible.
] <rem-contractible>

= Consequences <sec-consequences>

== The singly exponential triangulation conjectures

@cor-sexp refutes both the existence form and the effective form of the
singly exponential triangulation conjecture. The effective form also bounds
the complexity of the homeomorphism's graph, so it implies the existence
form. In particular, no algorithm can output a triangulation of a compact
semialgebraic set in time $(s d)^(m^(O(1)))$. The output alone may need
$2^(2^(Omega(m^(1\/9))))$ simplices, even when $d = 3$ and $s = O(m)$.

== Regular CW complexes

#corollary[
  Every finite regular CW complex homeomorphic to $S$ has at least
  $2^(2^n)$ cells.
] <cor-cw>

#proof[
  A finite regular CW complex is homeomorphic to the order complex of its
  face poset @Bjo84. This is a finite abstract simplicial complex whose
  vertices are the cells. It has a geometric realization in some $RR^N$, so
  @thm-main applies.
]

The same bound therefore holds for every polyhedral complex with convex
cells homeomorphic to $S$. This includes all regular cell decompositions
produced by subdivision-based algorithms.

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
  Let $X$ be the stratum containing $p$ and $j = dim X >= 1$. By the
  Thom--Mather local structure theorem @Mat12 @GM88[Part I, §1.4], $p$ has an
  open neighbourhood $U$ in $S$ with a homeomorphism
  $theta : U -> B times "cone"^circle.small (L)$. Here $B$ is the open unit
  ball of $RR^j$ and $L$ is a compact space. The open cone is
  $"cone"^circle.small (L) = L times [0, 1) \/ L times {0}$ with apex $*$, and
  $theta(p) = (0, *)$.

  Fix a unit vector $nu in RR^j$ and a smooth bump function
  $chi : RR^j -> [0, 1]$ supported in the ball of radius $1\/2$ with
  $chi(0) = 1$. For $s in [0, s_0]$, with $s_0 > 0$ so small that
  $s_0 dot "Lip"(chi) < 1$, the map $phi_s (y) = y + s chi(y) nu$ is a
  homeomorphism of $RR^j$ supported in the ball of radius $1\/2$. It depends
  continuously on $s$, and so does its inverse. Define
  $ Psi(y, [ell, r]) = (phi_(lambda(r)) (y), [ell, r]), quad
    lambda(r) = s max(0, 1 - 2r). $
  This is well defined at the apex, continuous, and invertible with
  continuous inverse. It equals the identity outside the compact set
  $theta^(-1)(overline(B)_(1\/2) times L times [0, 1\/2] \/ tilde)$. So
  $theta^(-1) Psi theta$ extends by the identity to a self-homeomorphism of
  $S$. It sends $p$ to $theta^(-1)(s nu, *)$. Different values of
  $s in (0, s_0]$ give different images.
]

The argument only uses the conical local structure along strata. It
therefore applies to every stratification that is locally cone-like in the
sense of Siebenmann @Sie72.

Together with @thm-main, this proves @cor-whitney-intro. For semialgebraic
sets, the standard construction of Whitney stratifications is recursive: one
repeatedly takes singular loci and loci where condition (b) fails. Each step
can raise degrees polynomially, and there are up to $m$ steps. This is the
source of the known doubly exponential bounds; see @HN23 for a discussion.
@cor-whitney-intro shows that some doubly exponential growth is unavoidable
for the _number_ of strata. This contrasts with the singly exponential
stratification scheme of Chazelle, Edelsbrunner, Guibas and Sharir @CEGS91,
whose cells do not satisfy local topological triviality.

== What the construction does not do

The set $S$ is contractible, so our argument gives no information about
homotopy models, Betti numbers or torsion. In particular, it is consistent
with our results that every compact semialgebraic set is homotopy
equivalent to a simplicial complex with $(s d)^(m^(O(1)))$ simplices. It is
also consistent that the torsion subgroups of its integral homology have
order $2^((s d)^(m^(O(1))))$.

= Formal verification <sec-lean>

The formalization is written in Lean 4 (toolchain `v4.34.1`) against a
pinned revision of Mathlib. The statements below are quoted from the file
`Triang/Statements.lean`, which fixes the definitions before any proof. A
triangulation is a finite geometric simplicial complex in some
$RR^N$ (Mathlib's `Geometry.SimplicialComplex`) together with a
homeomorphism onto the set whose graph is semialgebraic. Its size
`numSimplices` counts all faces.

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
homeomorphism to be at most `singlyExp C k φ.size`. The main results are:

```lean
theorem Lower.hard_inputs (n : ℕ) (hn : 10 ≤ n) :
    ∃ (m : ℕ) (φ : ClosedFormula m), Bornology.IsBounded φ.realization ∧
      m+1 ≤ n^25 ∧ φ.size ≤ n^25 ∧ (∀ p ∈ φ.polys, p.totalDegree ≤ 3) ∧
      ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (RSpace N)), K.faces.Finite →
        (K.space ≃ₜ φ.realization) → 2^(2^n) ≤ K.vertices.ncard

theorem not_singlyExpTriangulation : ¬ SinglyExpTriangulation
theorem not_singlyExpEffectiveTriangulation : ¬ SinglyExpEffectiveTriangulation
```

The homeomorphism in `hard_inputs` is an arbitrary `≃ₜ`; it is not required
to be semialgebraic. The command `#print axioms` reports only `propext`,
`Classical.choice` and `Quot.sound` for both negative theorems. No `sorry`,
additional axioms, `native_decide` or `implemented_by` are used.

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
    [`Markers`], [rigid covers, marked cubes, preservation of pieces], [@sec-markers],
    [`MarkedFormula`], [closed formula, size bound, restriction to the base], [@prop-restrict],
    [`LowerBound`], [`hard_inputs`, estimates, refutations], [@thm-main, @cor-sexp],
  ),
  caption: [Files of the lower-bound development (about 1,340 lines). They rely
    on earlier parts of the library: the comparison between simplicial and
    singular homology and the vanishing of homology above the ambient
    dimension.],
) <tab-files>

To check the proofs, run `lake exe cache get && lake build`, followed by
`lake env lean Problems/not_singlyExpTriangulation.lean`.

= Open problems <sec-open>

+ _Optimal exponent._ For $s d = O(m)$ the optimal triangulation size
  $tau(m)$ satisfies $m^(1\/9) lt.tilde log log tau(m) lt.tilde m$
  (or $m^(1\/5)$ with @rem-economy). Is $log log tau(m) = Theta(m)$? It
  might be possible to share marker coordinates, or to replace the
  dimension markers with cheaper local invariants.
+ _Homotopy models._ Is every compact semialgebraic set homotopy
  equivalent to a finite simplicial complex with $(s d)^(m^(O(1)))$
  simplices? A quasi-singly exponential bound $(s d)^(m^(O(log m)))$ would
  already be new.
+ _Torsion._ Is $log_2 |"Tors" H_i (S; ZZ)| <= (s d)^(m^(O(1)))$ for all
  $i$? A negative answer would also refute singly exponential homotopy
  models.
+ _Degree two._ Does @thm-main hold with quadratic polynomials only?
  Introducing auxiliary coordinates for products is the natural approach.
  The auxiliary values must then be kept in the cube and kept compatible
  with the perturbations used in @lem-doubling.
+ _Algebraic sets._ Is there a compact real _algebraic_ set of polynomial
  complexity whose triangulations require doubly exponentially many
  simplices? Our sets are unions of products of algebraic sets with cubes.
+ _Leray covers._ Does every compact semialgebraic set admit a cover by
  $(s d)^(m^(O(1)))$ closed semialgebraic sets of complexity
  $(s d)^(m^(O(1)))$, such that all nonempty intersections are contractible?
  Such covers do not require a triangulation, so our argument does not
  apply.

#heading(numbering: none)[AI Disclosure]
Generative AI tools were used extensively in this work. GPT-6.3 Astra
(OpenAI) @OpenAI26 was used to explore the conjectures, develop proof
strategies and derive intermediate results. Claude Opus 5.5 (Anthropic)
@Ant26 was used to draft the manuscript. The author independently verified
all mathematical arguments and references, revised the manuscript, and takes
full responsibility for its correctness and originality.

#heading(numbering: none)[Acknowledgements]
// TODO: acknowledgements. Check the target journal's policy on disclosing
// the use of AI tools in preparing the manuscript and the formal proof.
To be added.

#bibliography("refs.bib", style: "springer-mathphys", title: [References])
