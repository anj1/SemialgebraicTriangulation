// Compile independently with typst compile paper/quadratic.typ
#set document(title: "Quadratic equations and the optimal triangulation exponent")
#set page(paper: "a4", margin: (x: 2.5cm, y: 2.4cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.7pt)
#set par(justify: true, leading: 0.6em)
#set heading(numbering: "1.")
#show link: set text(fill: rgb("#1f3f8f"))
#let Q = math.op("Q")

#align(center)[
  #text(size: 16pt, weight: "bold")[Quadratic equations and the optimal\ triangulation exponent]
  #v(4pt)
  Research note accompanying `main.typ`
]

*Theorem.* For every integer $n >= 0$ there is a compact real algebraic set in
$[-1,1]^(88n+279)$ defined by $98n+307$ equations of degree at most two.
Every finite geometric simplicial complex homeomorphic to it has at least
$2^(2^n)$ vertices. There is also a contractible example in linear dimension
defined by a conjunction of linearly many weak polynomial inequalities
of degree at most two.

This addresses three questions in the draft concerning the optimal exponent,
quadratic predicates and algebraic sets. The proof below uses its doubling, rigid covers,
dimension and invariant vertices results. Lean verifies all three lower bounds below, including the linear counts and
the contractibility assertion. The comparison with the classical upper
bound uses the cited result from the literature.

= Recovering all the cubic tests

Set $k = 2n+3$, $q = k+7$, and $Q_j = [-1,1]^j$. Write
$z=(x,A,B,C,D,t,U,V) in Q_q$, with $x in Q_k$. Use the following list
of polynomials, including two copies of the zero polynomial.
$ 0, quad 0, quad z_j, quad z_j - 1 quad (0 <= j < q), $
$ R-t x_i quad (R in {A,B,C,D}, 0 <= i < k), $
$ U-A^2, quad V-B^2, quad (2U-V)D-C V. $
Its length is $ell = 2 + 2q + 4k + 3 = 12n + 37$.
Each polynomial uses at most four coordinates. Write $P_1,dots,P_ell$
for the list, and let $E$ be the copy of $Q_k$ where all seven extra
coordinates vanish.

Fix any $a,b,c,d < k$, allowing repetitions. Impose
$ A=t x_a, quad B=t x_b, quad C=t x_c, quad D=t x_d,
  quad U=A^2, quad V=B^2. $
On this locus we have the identity
$ (2U-V)D-C V = t^3 G_(a b c d) (x), quad
  G_(a b c d) (x) = (2x_a^2-x_b^2)x_d-x_c x_b^2. $
Let $W$ be the part of this locus with $t != 0$ and $(2U-V)D-C V=0$.
Then
$ E inter overline(W) = {(x,0) in E : G_(a b c d) (x)=0}. $
Indeed $G$ vanishes throughout $W$, hence on its closure. Conversely
take $0<t<=1$ and use the six displayed assignments at any such $x$.
All coordinates stay in the cube, and the result tends to $(x,0)$.
This construction works separately for every quadruple using the same list.

Every self-homeomorphism of $Q_q$ preserving the listed zero sets
preserves $E$, each $W$ and its closure. It therefore induces on $E$
an admissible map in the sense of the draft. By the forced set proposition,
it preserves the set
$ F = {((xi,1,0,dots,0),0) in E : f^([2^n]) (xi)=0}, quad f(u)=2u^2-1, $
of cardinality $2^(2^n)$. All perturbations in the doubling lemma can now be made inside $E$.

#pagebreak()
= A compact algebraic base

Take $M=(S^1)^q$, with equations $z_j^2+w_j^2=1$ and projection
$pi(z,w)=z$. Mark the inverse images of the listed zero sets.
Every point of $M$ lies on a continuous section of $pi$ given by
$ w_j = epsilon_j sqrt(1-z_j^2), quad epsilon_j in {-1,1}. $
In particular, for every subset $H subset Q_q$,
$ overline(pi^(-1) (H)) = pi^(-1) (overline(H)). $
Continuity gives one inclusion. For the other, take a section through
the point in question and lift a sequence from $H$.

Let $h$ be a self-homeomorphism of $M$ preserving the marks. By Section 1
and this closure identity, $h$ preserves $pi^(-1) (E)$ and every lifted
cubic zero set on it. For each section $sigma$ above, the map
$ x |-> "pr"_x pi h sigma(x,0) $
is continuous into $Q_k$ and preserves all the draft's tests in both
directions. Apply the forced set proposition separately to each section.
Since the sections cover $M$, this gives
$ h(pi^(-1) (F)) = pi^(-1) (F) $
by also using $h^(-1)$. The set is finite and has at least $2^(2^n)$ points.
This argument requires no assertion that $h$ descends to the cube.

= Sharing the sphere coordinates

Put $D_i=5i$ for $1<=i<=ell$ and $D_"max" = 5ell$. Introduce
$r,u in RR^ell$ and $y in RR^(D_"max")$, with $y$ indexed from one.
Write $s=sum_i u_i$, a linear form. In addition to the $q$ circle
equations impose
$ 4r_i = P_i (z), quad u_i r_i = 0, quad u_i (s-u_i)=0
  quad (1<=i<=ell), $
$ y_j sum_(i:D_i < j) u_i = 0 quad (1<=j<=D_"max"), quad
  sum_j y_j^2 + sum_i u_i^2 = s. $
Each equation has degree at most two. They use
$ 2q+2ell+D_"max" = 88n+279 $
variables and, including the circle equations, give
$q+3ell+D_"max"+1 = 98n+307$ equations (counting empty sums).
The coordinates $r$ form a graph over $M$ and satisfy $|r_i|<=1$ since $|P_i (z)|<=4$.

If $u_i != 0$, then $u_i=s != 0$. Summing over the nonzero entries
shows there is exactly one such entry. In this case $P_i (z)=0$,
$y_j=0$ for $j>D_i$, and
$ (u_i-1/2)^2 + sum_(j=1)^(D_i) y_j^2 = 1/4. $
If $u=0$, then $y=0$, and all base points occur. Thus the solution
set $X$ lies in the unit cube and is compact. It is exactly the union
of the closed pieces
$ T_i approx (M inter {P_i (z)=0}) times S^(D_i) $
given by the sphere equation, the indicated test and the vanishing
of all other $u$ entries and unused $y$ entries. Here the product
identification simply drops the graph and zero coordinates. The converse
follows by substitution. Two different pieces can meet only at the
common pole $u=y=0$, and the two dummy pieces meet in the entire base.

#pagebreak()
= Why the labels are intrinsic

We verify the two hypotheses of the draft's rigid covers lemma.
The part of $T_i$ with $u_i != 0$ is open in $X$ and dense in $T_i$,
since in each sphere the omitted pole is a limit point. This gives purity.

For the dimension comparison suppose a self-homeomorphism sends a
nonempty open set $O subset T_i$ of $X$ into $T_j$. Shrink $O$ so
its image lies in one product chart of $M times S^(D_j)$ under the
identification above. Thus $O$ admits a continuous injection into
$RR^(q+D_j)$. This only needs a chart of the ambient product, even
at singular points of the test.

On the source side fix a point of $O$. Freeze the circle factors
involved in $P_i$, and if necessary freeze additional ones to make
exactly four. This leaves a full product of $q-4$ circles and the
$D_i$-sphere through the point inside $T_i$, with $r$ determined by
the graph equations. Its intersection with $O$ contains a coordinate
ball, hence a copy of $RR^(q-4+D_i)$. The dimension lemma gives
$ q-4+D_i <= q+D_j. $
Since $D_i-D_j=5(i-j)$ this forces $i<=j$. This is why a constant
spacing suffices even for a test whose zero set has several local dimensions.

By rigid covers every self-homeomorphism preserves every $T_i$. Intersecting
the two dummy pieces recovers $M$, and intersecting $M$ with each piece
recovers the corresponding mark. Section 2 now gives a finite invariant
set in $X$ of at least $2^(2^n)$ points. The draft's invariant vertices
proposition proves the assertion for arbitrary triangulations.

= Consequences and checks

*One polynomial suffices.* Sum the squares of the defining equations
after moving everything to the left. This gives the same real zero set
with one polynomial of degree four. To reach any sufficiently large
ambient dimension $m$, take $n=floor((m-279)/88)$ and add the squares of
the unused coordinates to this polynomial. Then $n=m/88-O(1)$.
Thus even for a single quartic equation the worst-case logarithm of the
logarithm of the minimum triangulation size grows at least linearly in $m$.
The #link("https://www.math.purdue.edu/~sbasu/ams_final_submission.pdf#page=14")[classical triangulation upper bound]
$(s d)^(2^(O(m)))$ gives the matching $O(m)$ when $s d = O(m)$.
For the quadratic system one can instead add linear equations for padding.

*Contractible version.* Impose $w_j >= 0$ for each circle. Projection
identifies this base with $Q_q$. Add $u_i <= 1/2$ for every $i$. Each marker is
now a closed hemisphere, a ball via projection to $y_1,dots,y_(D_i)$,
with the pole at its center. Purity still holds. In the dimension
comparison use the free cube coordinates and ball coordinates, which
contain interior patches in every relative neighbourhood. The base
argument is exactly Section 1. Contract each ball linearly in its
projected coordinates to the pole. These contractions agree on overlaps,
so the union retracts by deformation to the cube. Splitting equalities
into pairs of weak inequalities gives a single closed clause.

*Lean verification.* In `Lower.Quadratic`, `linear_quadratic_inputs`
proves the theorem for systems. The proof of `quartic_inputs` permits
counting one squared equation twice to certify exact degree four.
The theorem `quartic_formula` gives formula size exactly six.
The theorem `contractible_inputs` gives size at most $420n+1324$ for
the single clause. See `Problems/linearTriangulationLowerBound.lean`
for the expanded statements and axiom checks.
