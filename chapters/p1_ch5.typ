#import "@preview/ctheorems:1.1.3": *
#show: thmrules

#let remark = thmbox("remark", "Remark", fill: rgb("#f7fdb7"))
#let claim = thmbox("claim", "Claim")
#let lemma = thmbox("lemma", "Lemma")
#let theorem = thmbox("theorem", "Theorem", fill: rgb("#eeffee"))
#let property = thmbox("property", "Property", fill: none, stroke: 1pt + black, radius: 0.5em, inset: 1em)
#let corollary = thmplain(
  "corollary",
  "Corollary",
  base: "theorem",
  titlefmt: strong
)
#let definition = thmbox("definition", "Definition", inset: (x: 1.2em, top: 1em))

#let example = thmplain("example", "Example")
#let proof = thmproof("proof", "Proof")

#set math.equation(numbering: "(1)")

== Chapter 5: The polynomial hierarchy and alternations

The #emph[polynomial hierarchy] captures the family of natural problems whose essence is not captured by nondeterminism
alone.
It is denoted by *PH* and generalizes *P, NP* and *coNP*.
It consists of an infinite number of subclasses (called levels).
These subclasses are conjectured to be distinct, and this conjecture is a stronger form of $#strong[P] != #strong[NP]$.

There are three equivalent definitions of the polynomial hierarchy:
+ Languages defined via polynomial-time predicates combined with a constant number of alternating $forall$
  and $exists$ quantifiers, generalizing the definitions of *NP* and *coNP*.
+ Using #emph[alternating] Turing machines.
+ Using #emph[oracle] Turing machines.
+ Using uniform families of circuits.

Using polynomial hierarchy we can show that SAT cannot be solved using simultaneously linear time and logarithmic space.

=== The class $Sigma_2^p$

Motivation for *PH*, we focus on some computational problems that seem to not be captured by *NP*-completeness.
Let's start with the following *NP* problem INDSET, for which we *do* have a short certificate of membership:
$
"INDSET" = {chevron G, k chevron.r : "graph" G "has an independent set of size" >= k}
$

Consider a slight modification to this problem, namely, determining the largest independent set in a graph
(phrased as a decision problem):
$
"EXACT INDSET" = {chevron G, k chevron.r : "the largest independent set in" G "has size exactly" k}
$

There seems to be no short certificate for membership $chevron G, k chevron.r in "EXACT INDSET"$ iff there *exists*
and independent set of size $k$ in $G$ and *every other* independent set has size at most $k$.

Now consider the problem of determining the smallest Boolean formulas equivalent to a given formula.
We state it as a decision problem.
$
"MIN-EQ-DNF" = {chevron phi, k chevron.r : exists "DNF formula" psi "of size" <= k\
  "that is equivalent to the DNF formula" phi }
$

Where a DNF formula is a Boolean formula that is an OR of ANDs and
we say that two formulas are equivalent if they agree on all possible assignments.
Now let's look at the complement of this language, which represents those instances where
there is no simplification of size $<= k$.

$
overline("MIN-EQ-DNF") = {chevron phi, k chevron.r : forall"DNF formula" psi "of size" <= k\
  exists "assignment" u "s.t." phi(u) != psi(u) }
$<p1c5_mineq>

#remark([Watch out when reading definitions such as @p1c5_mineq])[
  When reading the definition of a language that contains quantifiers make sure to read them in the correct order.
  At first you might think that the member condition for this language says the following:

  #emph["For all $psi$ there exists some $u$ assignment for which $psi$ and $phi$ differ."]

  But this is not actually what it means, consider the following quantifier structure:
  + $forall phi exists u: phi(u) != psi(u)$:
    For each $psi$, there exists a witness $u$ showing $psi$ is not equivalent to $phi$.
    I.e. $u$ depends on the choice of $psi$ and it does not need to hold for all $psi$.
  + $exists u forall psi:phi(u) != psi(u)$:
    There exists a single assignment $u$ that differs from all formulas $psi$ of size $<=k$ simultaneously.
]

There is no obvious notion of a certificate of membership for MIN-EQ-DNF.
Ti capture languages such as EXACT INDSET and MIN-EQ-DNF,
we seem to need to allow not only a single "exists" quantifier, (as in definition @p1c2_d1 of *NP*) or
"for all" quantifier (as in definition @p1c2_d4 of *coNP*) but a combination of both quantifiers.

#definition[
  The class $Sigma^p_2$ is the set of all languages $L$ for which there exists a polynomial-time TM $M$
  and a polynomial $q$ such that
  $ x in L <=> exists u in {0,1}^q(|x|) forall v in {0,1}^q(|x|) M(x,u,v) = 1, $
  for every $x in {0,1}^*$.
]<p1c5_d1>

#remark([What @p1c5_d1 means:])[
  $x in L$ iff there exists a certificate $u$ such that for all possible certificates $v$,
  the predicate $M(x,u,v)$ evaluates to true.

  The components are:
  - $exists u:$ There exists a "proof" $u$ of polynomial length that, if chosen correctly, demonstrates $x in L$.
  - $forall v:$ The validity of the proof $u$ most hold against all possible counter-proofs or
    challenges $v$ of polynomial length.
  - $q(|x|):$ A polynomial that bounds the length of the witnesses to ensure the process remains in polynomial time.

  $v$ acts as a challenge or a configuration that the witness $u$ must withstand or satisfy.
]

Note that $Sigma_2^p$ contains both the classes *NP* and *coNP*.

#example[
  The language EXACT INDSET is in $Sigma_2^P$,
  since, as we noted previously a pair $chevron G, k chevron.r$ is in EXACT INDSET
  iff *there exists* a size-k subset $S$ of $G$'s vertices such that *for every* $S'$ that is a $(K+1)$-sized subset,
  $S$ is an independent set in $G$ and $S'$ is not independent set in $G$.

  The language MIN-EQ-DNF is also in $Sigma_2^p$, since a pair $chevron phi, k chevron.r$ is in MIN-EQ-DNF iff
  *there exists* a DNF formula $psi$ such that *for every* assignment $u, phi(u) = psi(u)$.
  It is known to be $Sigma_2^p$-complete.
]<p1c5_e1>

=== The polynomial hierarchy

The definition of polynomial hierarchy generalizes those of *NP, coNP* and $Sigma_2^p$.
This class consists of every language that can be defined via a combination of a polynomial time computable predicate
and a constant number of $forall \/ exists$ quantifiers.

#definition([Polynomial hierarchy])[
  For $i >= 1$, a language $L$ is in $Sigma_i^p$ if there exists a polynomial-time TM $M$
  and a polynomial $q$ such that
  $ x in L <=> exists u_1 in {0,1}^q(|x|) forall u_2 in {0,1}^q(|x|) .. Q_i u_i in {0,1}^q(|x|) M(x,u_1,...,u_i) = 1 $
  where $Q_i$ denotes $forall$ or $exists$ depending on whether $i$ is even or odd, respectively.

  The #emph[polynomial hierarchy] is the set $#strong[PH] = union_i Sigma_i^p$.
]<p1c5_d2>

Note that $Sigma_1^p = #strong[NP]$.
For every $i$, define $Pi_i^p = "co"Sigma^p_i = {overline(L) : L in Sigma_i^p}$.
Thus $Pi_1^p = #strong[coNP]$.
Also, for every $i$,
note that $Sigma_i^p subset.eq Pi_(i+1)^p subset.eq Sigma^p_(i+2)$, and hence $#strong[PH] = union_(i>0) Pi_i^p$.
*TODO: Prove these last claims*

==== Properties of the polynomial hierarchy

We believe that *P* $!=$ *NP* and *NP* $!=$ *coNP*.
An appealing generalization of these conjectures is that for every $i$,
$Sigma_i^p$ is strictly contained in $Sigma^p_(i+1)$.
This is often used in complexity theory, states as #emph["the polynomial hierarchy does not collapse"],
where the polynomial hierarchy is said to collapse if there is some $i$ such that $Sigma_i^p = Sigma^p_(i+1)$.
As we will see below, this would imply $Sigma_i^p = union_(i >= j) Sigma^p_j = #strong[PH]$.
In this case, we say that the polynomial hierarchy #emph[collapsed to the $i$-th level].
The smaller $i$ is, the weaker and hence more believable.
It is to conjecture that *PH* does not collapse to the $i$-th level.

#theorem[

]<p1c5_t1>

