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
]<p1c5_r1>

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
]<p1c5_r2>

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
  1. For every $i >= 1$, if $Sigma_i^p = Pi_i^p$ then $#strong[PH] = Sigma_i^p$; that is,
    the hierarchy collapses to the $i$th level.
  2. If $#strong[P] = #strong[NP]$ then $#strong[PH] = #strong[P]$; that is, the hierarchy collapses to *P*.
]<p1c5_t1>

#proof([of @p1c5_t1])[
  We only do the second part here, the first part is similar.

  Assuming $#strong[P] = #strong[NP]$, we prove by induction on $i$ that $Sigma_i^p$, $Pi_i^p subset.eq #strong[P]$.
  Clearly this is true for $i = 1$ by assumption since $Sigma_i^p = #strong[NP]$ and $Pi_i^p = #strong[coNP]$.
  We assume it is true for $i-1$ and prove that $Sigma_i^p subset.eq #strong[P]$.
  Since $Pi_i^p$ consists of complements of languages in $Sigma_i^p$ and *P* is closed under complementation,
  it would also then follow that $Pi_i^p subset.eq #strong[P]$.

  Let $L in Epsilon_i^p$. By definition, there is a polynomial-time Turing machine $M$ and a polynomial $q$ such that
  $ x in L <=> exists u_1 in {0,1}^q(|x|) forall u_2 in {0,1}^q(|x|) .. Q_i u_i in {0,1}^q(|x|) M(x,u_1,...,u_i) = 1 $<p1c5_t1_eq1>
  where $Q_i$ is $exists\/forall$ as in @p1c5_d2. Define the language $L'$ as follows:
  $ chevron x,u_1 chevron.r in L' <=> forall u_2 in {0,1}^q(|x|) ... Q_i u_i in {0,1}^q(|x|) M(x,u_1,u_2,...,u_i) = 1 $

  Clearly, $L' in Pi_(i-1)^p$ and so under our assumption $L'$ is in *P*.
  This implies that there is a polynomial-time TM $M'$ computing $L'$.
  Plugging $M'$ in @p1c5_t1_eq1, we get
  $ x in L <=> exists u_1 in {0,1}^q(|x|) M'(x,u_1) = 1. $

  But this means $L in #strong[NP]$ and hence under our assumption that *P* = *NP*, $L in #strong[P].$
]

==== Complete problems for levels of PH

We know that a language $B$ reduces to a language $C$ via polynomial-time Karp reduction denoted by $B <=_p C$,
if there is a polynomial-time computable function $f$ etc. as per @p1c2_d5.
We say that a language $L$ is $Sigma_i^p$-complete if $L in Sigma_i^p$ and for every $L' in Sigma_i^p$, $L' <=_p L$.

We define $Pi_i^p$-completeness and *PH*-completeness in the same way.
In this section, we show that for every $i in NN$, both $Sigma_i^p$ and $Pi_i^p$ have complete problems.
By contrast, the polynomial hierarchy itself is believed not to have a complete problem,
as is shown by the following claim.

#claim[
  If there exists a language $L$ that is *PH*-complete, then there exists an $i$ such that *PH* = $Sigma_i^p$,
  and hence the hierarchy collapses to its $i$th level.
]<p1c5_c1>

#proof([(sketch) of @p1c5_c1])[
  Since $L in #strong[PH] = union_i Sigma_i^p$, there exists $i$ such that $L in Sigma_i^p$.
  Since $L$ is *PH*-complete, we can reduce every language of *PH* to $L$.
  But every language that is polynomial-time reducible to a language in $Sigma_i^p$ (in this case to $L$)
  is itself in $Sigma_i^p$ and so we have shown *PH* $subset.eq Sigma_i^p$.

  And since *PH* $subset.eq Sigma_i^p$ and by definition $Sigma_i^p subset.eq $ *PH* it follow that *PH* = $Sigma_i^p$.
]

It is not hard to see that just like *NP* and *coNP*, *PH* is also contained in *PSPACE*.
A simple corollary of @p1c5_c1 is that unless the polynomial hierarchy collapses, $#strong[PH] != #strong[PSPACE].$
Otherwise the *PSPACE*-complete problem TQBF in @p1c4_s2 would be *PH*-complete.

#example([Complete problems for different levels])[
  For every $i >= 1$, the class $Sigma_i^p$ has the following complete problem involving quantified Boolean expression
  of the following type with a limited number of alternations:
  $ Sigma_i "SAT" = exists u_1 forall u_2 exists ... Q_i u_i phi(u_1, u_2, ..., u_i) = 1 $
  where $phi$ is a Boolean formula not necessarily in CNF form,
  each $u_i$ is a vector of Boolean variables, and $Q_i$ is
  $forall$ or $exists$ depending on whether $i$ is even or odd respectively.

  Notice that for every $i$, $Sigma_i "SAT"$ is a special case of the TQBF problem of @p1c4_s2.
  $Sigma_i "SAT"$ is indeed $Sigma_i^p$-complete.

  One can similarly define that $Pi_i "SAT"$ is $Pi_i^p$-complete.

  In the SUCCINCT SET COVER problem we are given a collection
  $S = { phi_1, phi_2, ..., phi_m}$ of 3-DNF formulas on $n$ variables, and an integer $k$.
  We need to determine whether there *exists* a subset $S' subset.eq {1,2,...,m}$ of size at most $k$ for which
  $or_(i in S') phi_i$ is a tautology (i.e., evaluates to 1 for every assignment to the variables).
  By its definition it's clear that SUCCINCT SET COVER in in $Sigma_2^p$.
  It is also $Sigma_2^p$-complete.
]<p1c5_e2>

#remark([Why SUCCINCT SET COVER is in $Sigma_2^p$])[
  A language $L$ is in $Sigma_2^p$ if it can be expressed as:
  $ x in L <=> exists u forall v M(x,u,v) = 1. $

  SUCCINCT SET COVER with input $chevron S, k chevron.r$:
  + Existential $exists u$: Certify a subset $S' subset.eq {1, ..., m}$ such that $|S'| <= k$.
    This is a certificate of size polynomial in the input.
  + Universal $forall v$: Verify that for every assignment $v in {0,1}^n$,
    the formula $or_(i in S') phi_i$ evaluates to $1$.
  + verifier $M$: Given $S'$ and $v$, the machine evaluates $phi(v)$ for each $i in S'$.
    Since each $phi_i$ is a 3-DNF, evaluating the union is possible in polynomial time.

  How to create the logical classification:
  + The existential quantifier is the *candidate solution*, the witness/proof that the answer to the problem is "yes".
    In general to prove $x in L$, you must find one $u$ such that for every possible $v$, the test $M(x,u,v) = 1$ passes.
  + The universal quantifier is the *stress test* and defines the scope of all possible scenarios, inputs, configurations
    that $u$ must survive.
    If you choose a bad $u$ there exists $v$ for which the test fails (counter example).
    If you choose a good $u$ there is no such counter-case $v$.
  + The TM $M$ is the *verifying algorithm*, it takes the candidate $u$ and a scenario $v$ and
    checks if $u$ functions correctly for that specific case.

  In terms of game theory, this is like a two-player game:
  - Player 1 (*Existential*) tries to pick a $u$ to win.
  - Player 2 (*Universal*) tries to pick a $v$ to make you lose.
  - The language $Sigma_2^p$ includes all instances where Player 1 has a winning strategy.
    I.e., there exists a $u$ such that Player 2 cannot find a $v$ to make the verifier return $0$.
]<p1c5_r3>

=== Alternating Turing Machines

#emph[Alternating Turing Machines] (ATMs) are generalizations of non-deterministic Turing machines.
NDTMs are not a realistic computational model,
but are used to study differences between *guessing* and *verifying* an answer.
ATMs play a similar role for certain languages for which there is no obvious short #emph[certificate] for membership,
and, hence, that cannot be characterized using nondeterminism alone.

ATMs are similar to NDTMs in the sense that they have *two* transition functions that they can choose from each step,
buy they also have the additional feature that every internal state except
$q_"accept"$ and $q_"halt"$ is labeled with either $exists\/forall$.
Like NDTM an ATM can evolve at every step in two possible ways.
Recall that a non-deterministic TM accepts its input if there *exists* some sequence of choices that leads it
to the state $q_"accept"$.
In an ATM, this existential quantifier over each choice is replaced with the appropriate quantifier according to the
labels at each state.
The name "alternating" refers to the fact that the machine can *alternate* between states labeled with $exists\/forall$.

#definition([Alternating time])[
  For every $T: NN -> NN$, we say that an alternating TM $M$ runs in $T(n)$-time if for every input
  $x in {0,1}^*$ and for every possible sequence of transition function choices,
  $M$ halts after at most $T(|x|)$ steps.

  We say that a language $L$ is in *ATIME*($T(n)$) if there is a constant $c$ and $c dot T(n)$-time ATM $M$
  such that for every $x in {0,1}^*$, $M$ accepts $x$ iff $x in L$.
  The definition of accepting an input is as follows.

  Recall that $G_(M,x)$ denotes the directed acyclic configuration graph of $M$ on input $x$,
  where there is an edge from a configuration $C$ to configuration $C'$ iff $C'$ can be obtained from $C$
  by one step of $M$'s transition function see @p1c4_s1_1.
  We label some of the vertices in this graph by "ACCEPT" by repeatedly applying the following rules until
  they cannot be applied anymore:
  - The configuration $C_"accept"$ where the machine is in $q_"accept"$ is labeled "ACCEPT".
  - If a configuration $C$ is in a state labeled $exists$ and there is an edge from $C$ to a configuration $C'$
    labeled "ACCEPT", then we label $C$ "ACCEPT".
  - If a configuration $C$ is in state labeled $forall$ and both the configurations $C'$,
    $C''$ reachable form it in one step are labeled "ACCEPT" then we label $C$ "ACCEPT".

  We say that $M$ accepts $x$ if at the end of this process the starting configurations $C_"start"$ is labeled "ACCEPT".
]<p1c5_d3>

We will also be interested in ATMs that are restricted to a fixed number of alternations.

#definition[
  For every $i in NN$, we define $Sigma_i #strong[TIME] (T(n))$ (resp. $Pi_i#strong[TIME] (T(n))$)
  to be the set of languages accepted by a $T(n)$-time ATM $M$ whose initial state is labeled $exists$ (resp. $forall$)
  and on which every input and on every (directed) path from the starting configuration in the configuration graph,
  $M$ can alternate at most $i-1$ times from states with one label to states with the other label.
]<p1c5_d4>

#proof([of @p1c5_d4])[TODO]

#claim[
  For every $i in NN$, $Sigma_i^p = union_c Sigma_i#strong[TIME] (n^c)$ and
  $Pi_i^p = union_c Pi_i#strong[TIME] (n^c)$
]<p1c5_c2>

==== Unlimited number of alternations

@p1c5_d4 for *PH* restricted attention to ATMs whose number of alternations is some fixed constant $i$
independent of the input size.
Let us now consider polynomial-time alternating Turing machines with no a priori bound on the number of qualifiers.
Letting $#strong[AP] = union_c #strong[ATIME] (n^c)$, we have the following theorem.

#theorem[
  *AP* = *PSPACE*.
]<p1c5_t2>

#proof([(sketch) of @p1c5_t2])[
  $#strong[PSPACE] subset.eq #strong[AP]$ follows since TQBF is trivially in *AP*,
  just "guess" values for each existentially quantified variable using an $exists$ state and
  for universally quantified variable using a $forall$ state,
  and do a deterministic polynomial-time computation at the end.
  And every *PSPACE* language reduces to TQBF.
  To show that $#strong[AP] subset.eq #strong[PSPACE]$,
  we can use a recursive procedure similar to the one used to show that TBQF $in #strong[PSPACE]$.
]

Similarly, one can consider alternating Turing machines that run in polynomial space.
The class of languages accepted by such machines is called *APSPACE*, and we can prove *APSPACE* = *EXP*.
Similarly, the set of languages accepted by alternating logspace machines is equal to *P*.

=== Time versus alternations: Time-space tradeoffs for SAT

SAT is believed to require exponential (or at least super-polynomial) time to solve,
and linear (or at least super-algorithmic) space, we have no way to prove these conjectures.
But we can rule out at least the most trivial algorithm:
One that runs *simultaneously* in linear time and logarithmic space,
this claim does not hold for respectively, only simultaneously,
In fact we can prove the following stronger theorem.

#theorem([Time/space tradeoff for SAT])[
  For every two functions $S,T : NN -> NN$, define $#strong[TISP]\(T(n), S(n))$ to be the set of languages decided
  by a TM $M$ that on every input $x$ takes at most $O(T(|x|)$ steps and
  uses at most $O(S(|x|)$ cells of its read-write tapes.
  Then, $"SAT" in.not #strong[TISP]\(n^1.1, n^0.1)$.

]<p1c5_t3>

Most texts define the class *TISP*$(T(n), S(n)$ with respect to TMs with RAM memory,
i.e., TMs with random access to their tapes, defined similarly to oracle TM's in @p1c3_s4.
Theorem @p1c5_t3 and its proof carry over for that model as well.
WE also note that stronger results are known for both models.

#proof([of @p1c5_t3])[
  We will show that $ #strong[NTIME]\(n) subset.eq.not #strong[TISP]\(n^1.2, n^0.2). $<p1c5_proof_eq>

  This implies the result for SAT by following the idea of the proof of the Cook-Levin Theorem @p1c2_t4,
  since a careful analysis of that proof yields a reduction from the task of deciding membership in an
  $#strong[NTIME]\(T(n))$-language to the task of deciding whether an $O(T(n) log T(n))$-sized formula is satisfiable,
  where every output bit of this reduction can be computed in polylogarithmic time and space.
  Hence if $"SAT" in #strong[TISP] (n^1.1, n^0.1)$ then
  $#strong[NTIME]\(n) subset.eq #strong[TISP] (n^1.1 "polylog"(n), n^0.1 "polylog"(n)).$
  Out main step in proving @p1c5_t3 is the following claim, showing how to replace time alternations:

  #claim[$#strong[TISP]\(n^12, n^2) subset.eq Sigma_2#strong[TIME]\(n^8).$]<p1c5_c3>

  #proof([of @p1c5_c3])[
    The proof is similar to the proofs of Savitch's Theorem and the *PSPACE*-completeness of TQBF (@c4_t3 and @c4_t4).
    Suppose that $L$ is decided by a machine $M$ using $n^12$ time and $n^2$ space.
    For every $x in {0,1}^*$, consider the configuration graph $G_(M,x)$ of $M$ on input $x$.
    Each configuration in this graph can be described by a string of length $O(n^2)$ and
    $x$ is in $L$ iff there is a path of length $n^12$ in this graph from starting configuration $C_"start"$ to
    an accepting configuration.

    There is such a path iff there exists $n^6$ configurations $C_1, ..., C_(n^6)$
    (requiring a total of $O(n^8)$ bits to specify)
    such that if we let $C_0 = C_"start"$ then $C_(n^6)$ is accepting and *for* every $i in [n^6]$
    the configuration $C_i$ is computed from $C_(i-1)$ within $n^6$ steps.
    Because the latter condition can be verified in, say, $O(n^7)$ time,
    we get an $O(n^8)$-time $Sigma_2$-TM for deciding membership in $L$.
  ]

  Our next step will show that, under the assumption that @p1c5_proof_eq does not hold,
  and hence $#strong[NTIME]\(n) subset.eq #strong[TISP]\(n^1.2, n^0.2) subset.eq #strong[DTIME]\(n^1.2)$,
  we can replace alternations with time.

  #claim[
    Suppose that $#strong[NTIME]\(n) subset.eq #strong[DTIME]\(n^1.2).$
    Then $Sigma_2#strong[TIME]\(n^8) subset.eq #strong[NTIME]\(n^9.6)$.
  ]<p1c5_c4>

  #proof([of @p1c5_c4])[
    Using the equivalence between alternating time and the polynomial hierarchy, see @p1c5_c2,
    $L$ is in $Sigma_2#strong[TIME]\(n^8)$ iff there is an TM $M$ such that
    $ x in L <=> exists u in {0,1}^(c|x|^8) forall v in {0,1}^(d|x|^8) M(x,u,v) = 1, $
    for some constants $c,d$, where $M$ runs in time $O(|x|^8)$.

    Yet if $#strong[NTIME]\(n) subset.eq #strong[DTIME]\(n^1.2)$, then by a simple padding argument
    (like proof of @p1c2_t9),
    we have a deterministic algorithm $D$ that on inputs $x,u$ with $|x| = n$ and $|u| = c n^8$ runs in time
    $O((n^8)^1.2) = O(n^9.6)$-time and returns $1$ iff there exists some $v in {0,1}^(d n^8)$ such that $M(x,u,v) = 0$.
    Thus
    $ x in L <=> exists u in {0,1}^(c|x|^8) D(x,u) = 0, $
    implying that $L in #strong[NTIME]\(n^9.6).$
  ]

  Together, @p1c5_c3 and @p1c5_c4 show that the assumption that
  $#strong[NTIME]\(n) subset.eq #strong[TISP]\(n^1.2, n^0.2)$ leads to contradiction:
  The assumption plus a simple padding argument implies that $#strong[NTIME]\(n^10) subset.eq #strong[TISP]\(n^12,n^2)$,
  which by claim @p1c5_c3 implies that $#strong[NTIME]\(n^10) subset.eq Sigma_2#strong[TIME]\(n^8)$.
  But together with @p1c5_c4, this implies that $#strong[NTIME]\(n^10) subset.eq #strong[NTIME]\(n^9.6),$
  contradicting the nondeterministic Time Hierarchy Theorem @c3_t1.
]

=== Defining the hierarchy via oracle machines

Recall the definition of *oracle machines* from @p1c3_s4.
These are machines with access to a special tape they can use to make queries of the form "is $q in O$" for
language $O$.
For every $O subset.eq {0,1}^*$, oracle TM $M$ and input $x$, we denote by $M^O(x)$ the output of $M$ on $x$ with
access to $O$ as an oracle.
We have the following characterization of the polynomial hierarchy.

#theorem[
  For every $i >= 2, Sigma_i^p = #strong[NP]^(Sigma_(i-1) "SAT")$,
  where the latter class denotes the set of languages decided by polynomial-time NDTMs with access to the oracle
  $Sigma_(i-1) "SAT"$.
]<p1c5_t4>

#proof([of @p1c5_t4])[
  We showcase the proof idea by showing that $Sigma_2^p = #strong[NP]^"SAT"$.
  Suppose that $L in Sigma_2^p$.
  Then, there is a polynomial-time TM $M$ and a polynomial $q$ such that
  $ q in L <=> exists u_1 in {0,1}^q(|x|) forall u_2 in {0,1}^q(|x|) M(x, u_1, u_2) = 1. $

  Yet for every fixed $u_1$ and $x$, the statement "for every $u_2$, $M(x,u_1,u_2) = 1$" is the negation
  of an *NP*-statement and hence its truth can be determined using an oracle for SAT.

  *Negation of *NP*-statement claim:* consider the complement of $forall u_2 in {0,1}^q(|x|) M(x,u_1,u_2)=1$:
  $ not(forall u_2, M(x, u_1, u_2) = 1) equiv exists u_2, M(x, u_1, u_2) != 1. $
  By definition an language is in *NP* if there exists a polynomial time verifier and
  a witness $u$ such that the verifier accepts.
  The expression $exists u_2, M(x,u_1,u_2) = 0$ fits this structure.
  We have an existential quantifier $forall u_2$ and $M$ the polynomial verifier.
  Because the negation is an *NP*-statement, the original statement is a *coNP*-statement.
  Since SAT is *NP*-complete, its complement is *coNP*-complete,
  therefore an oracle for SAT can determine the truth of this *coNP*-statement.

  Thus there is a simple NDTM $M$ that given an oracle for SAT can decide $L$:
  On input $x$, nondeterministically guess $u_1$ and use the oracle to decide if $forall u_2 M(x,u_1,u_2) = 1.$
  We see that $x in L$ iff there exists a choice $u_1$ that makes $N$ accept.

  On the other hand, suppose that $L$ is decidable by a polynomial-time NDTM $N$ with oracle access to SAT.
  Notice, $N$ could make polynomially many queries from the SAT oracle,
  and every query could depend upon all preceding queries.
  At first this seems to give $N$ more power than a $Sigma_2^p$ machine, which, as we saw earlier,
  has the capability to nondeterministically make a *single* query to a *coNP* language.
  The main idea of replacing $N$ by an equivalent $Sigma_2^p$ machine is to nondeterministically guess all
  future queries as well as the SAT oracle's answers and then make a single *coNP* query whose answer verifies that
  all this guessing was correct.

  More precisely, $x$ is in $L$ iff there exists a sequence of nondeterministic choices and
  correct oracle answers that makes $N$ accept $x$.
  That is, there is a sequence of choices $c_1,...,c_m in {0,1}$ and answers to oracle queries $a_1, ..., a_k in {0,1}$
  such that on input $x$, if the machine $N$ uses the choices $c_1,...,c_m$ in its execution and receives $a_i$ as the
  answer to its $i$-th query, then:
  + $M$ reaches the accepting state $q_"accept"$,
  + all the answers are correct.

  Let $phi_i$ denote the $i$-th query that $M$ makes to its oracle when executing on $x$ using choices
  $c_1, ..., c_m$ and receiving answers $a_1, ..., a_k$.
  Then, the condition 2. can be rephrased as follows:
  if $a_1 = 1$, then there exists an assignment $u_i$ such that $phi_i(u_i) = 1$, and if $a_i = 0$,
  then for every assignment $v_i, phi_i(v_i) = 0$.
  Thus, we have that
  $ x in L <=> &exists c_1,...,c_m,a_1,...,a_k,u_1,...,u_k forall v_1,...,v_k "such that"\
    & N "accepts" x "using choices" c_1, ..., c_m "and answers" a_1, ..., a_k "AND"\
    & forall i in [k] "if" a_i = 1 "then" phi_i(u_i) = 1 "AND"\
    & forall i in [k] "if" a_i = 0 "then" phi_i(v_i) = 0
  $
  implying that $L in Sigma_2^p$.
]

Because having oracle access to a complete language for a class allows us to solve every language in that class,
some texts use the class name instead of the compete language in the notation for the oracle,
and so denote the class $Sigma_2^p = #strong[NP]^"SAT"$ by $#strong[NP]^(#strong[NP])$,
the class $Sigma_3^p$ by $#strong[NP]^#strong[NP]^(#strong[NP])$, and so on.
