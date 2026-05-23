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

== Chapter 2: NP and NP completeness

We define a complexity class *NP* that aims to capture the set of problems whose solutions can be efficiently verified.
By contrast, the class *P* contains decision problems that can be efficiently solved.
The famous *P* vs *NP* problem asks if these classes are the same.

Each *NP*-complete problem has a polynomial algorithm if and only if $"P" = "NP"$.
The implications of $"P" = "NP"$ means that computers would be able to quickly find proofs for every true
mathematical statements for which a proof exists.

=== The class *NP*

We now formalize the intuitive notion of *efficiently verifiable solutions* by defining a complexity class *NP*.
Since we said that problems are "efficiently solvable" if they can be solved by a Turing machine in
polynomial time, we can say that problems are "efficiently verifiable" if they can be verified in polynomial time.
Since Turing machines read one bit in a step,
this means also that the presented solution has to be at most polynomial in the length of the input.

#definition([The class *NP*])[
  A language $L subset.eq {0,1}^*$ is in *NP* if there exists a polynomial $p : NN -> NN$ and
  a polynomial-time TM $M$ (called the #emph[verifier] for $L$) such that for every $x in {0,1}^*$,
  $ x in L <=> exists u in {0,1}^(p(|x|)) quad "s.t." M(x,u) = 1. $

  If $x in L$ and $u in {0,1}^(p(|x|))$ satisfy $M(x,u) = 1$, then we call $u$ a *certificate* for $x$
  (with respect to the language $L$ and machine $M$).
]<p1c2_d1>

Clearly $"P" subset.eq "NP"$ since the polynomial $p(|x|)$ is allowed to be $0$,
i.e., $u$ can be an empty string.

#example([INDSET $in$ *NP*])[
  Recall that the INDSET language contains all pairs $chevron G, k chevron.r$ such that the graph $G$
  has a subgraph of at least $k$ vertices with no edges between them (i.e. and independent set).
  Consider the following polynomial-time algorithm $M$:
  Given a pair $chevron G, k chevron.r$ and a string $u in {0,1}^*$, output 1 iff $u$ encodes a list of
  $k$ vertices of $G$ such that there is no edge between any two members of the list.
  Clearly, $chevron G,k chevron.r$ is in INDSET iff there exists a string $u$ such that
  $M(chevron G,k chevron.r, u) = 1$ and hence "INDSET" is in *NP*.
  The list $u$ of $k$ vertices forming the independent set in $G$ serves as the certificate
  that $chevron G,k chevron.r$ is in INDSET.
  Note that if $n$ is the number of vertices in $G$, then a list of $k$ vertices can be encoded
  using $O(k log n)$ bits. Thus, $u$ is a string of at most $O(n log n)$ bits,
  which is polynomial in the size of the representation of $G$.
]

#example([Various *NP* problems])[
  #emph[Travelling salesperson:] Given a set of $n$ nodes, $binom(n,2)$ numbers $d_(i,j)$ denote the
  distances between all pairs of nodes, and a number $k$, decide if there is a closed circuit,
  that visits every node exactly once and has total length at most $k$.
  The certificate is the sequence of nodes in such a tour.

  #emph[Subset sum:] Given a list of $n$ numbers $A_1, ..., A_n$ and a number $T$,
  decide if there is a subset of the numbers that sums up to $T$.
  The certificate is the list of members in such a set.

  #emph[Linear programming:] Given a list of $m$ linear inequalities with rational coefficients over $n$ variables
  $u_1, ..., u_n$, decide if there is an assignment of rational numbers to the variables $u_1, ..., u_n$
  that satisfies all the inequalities.
  The certificate is the assignment.
  This problem is also in *P*.

  #emph[0/1 integer programming:] Given a list of $m$ lin. inequalities with rational coefficients over $n$ variables
  $u_1, ..., u_m$, find out if there is an assignment of zeroes to ones to $u_1, ..., u_n$ satisfying all the ineq.
  The certificate is the assignment.

  #emph[Graph isomorphism:] Given two graphs as adjacency matrices, decide if they define the same graph,
  up to renaming the vertices.
  The certificate is the permutation function $pi : [n] -> [n]$ such that $M_2$ is equal to $M_1$ after reordering
  $M_1$'s indices according to $pi$.

  #emph[Composite numbers:] Given a number $N$ decide if $N$ is non-prime.
  The certificate is the factorization of $N$.
  This problem is also in *P*.

  #emph[Factoring:] Given three numbers $N,L,U$ decide if $N$ has a prime factor $p$ in the interval
  $[L, U]$. The certificate is the factor $p$.

  #emph[Connectivity:] Given a graph $G$ and two vertices $s,t$ in $G$,
  decide if $s$ is connected to $t$ in $G$. The certificate is a path from $s$ to $t$.
  This problem is also in *P*.
]

All the other problems in the list are not known to be in *P*.
Independent set, Traveling Salesperson, Subset sum, and Integer programming problems are known to be *NP*-complete,
this implies that they are not in *P*, unless $"P" = "NP"$.
The Graph isomorphism and Factoring problems are not known to be either in *P* nor *NP*-complete.

==== Relation between *NP* and *P*

#claim([Relationship between *NP* and *P* and *DTIME*$(T(n))$])[
  Let *EXP*$=union_(c>1)#strong[DTIME] (2^n^c)$, Then $#strong[P] subset.eq #strong[NP] subset.eq #strong[EXP].$
]<p1c2_c1>

#proof([of @p1c2_c1])[

  ($#strong[P] subset.eq #strong[NP]$):
  Suppose $L in #strong[P]$ is decided in polynomial-time by a TM $N$.
  Then $L in "NP"$, since we can take $N$ as the machine $M$ in @p1c2_d1 and make $p(x)$
  the zero polynomial (i.e., $u$ is an empty string).

  ($#strong[NP] subset.eq #strong[EXP]$): If $L in #strong[NP]$ and $M, p$ are as in @p1c2_d1,
  then we can decide $L$ in time $2^O(p(n)$ by enumerating all possible string $u$ and
  using $M$ to check whether $u$ is a valid certificate for the input $x$.
  The machine accepts iff such a $u$ is ever found.
  Since $p(n) = O(n^c)$ for some $c > 1$, the number of choices for $u$ is $2^O(n^c)$,
  and the running time of the machine is similar.
]

Currently there is no stronger relation between *NP* and deterministic time classes.

==== Nondeterministic Turing machines

The class of *NP* can also be defined using a variant of the Turing machine,
called the *nondeterministic* Turing machines.
This is the reason behind the name *NP*, which stands for nondeterministic polynomial time.

NDTM has two transition functions $delta_0$ and $delta_1$, and a special state denoted by $q_"accept"$.
When NDTM $M$ computes a function, we envision that each computational step $M$ makes an arbitrary choice as to
which of its two transition functions to apply.
For every input $x$, we say that $M(x) = 1$ of there exists some sequence of these choices (nondeterministic choices),
that would make $M$ reach $q_"accept"$ on input $x$.
Otherwise, if every sequence of choices makes $M$ halt without reaching $q_"accept"$, then we say $M(x) = 0$.
We say that $M$ runs in $T(n)$ time for every input $x in {0,1}^*$ and every sequence of nondeterministic choices,
$M$ reaches either the halting state or $q_"accept"$ within $T(|x|)$ steps.

#definition([*NTIME*])[
  For every function $T: NN -> NN$ and $L subset.eq {0,1}^*$, we say that $L in #strong[NTIME] (T(n))$
  if there is a constant $c > 0$ and a $c dot T(n)$-time NDTM $M$ such that for every
  $ x in {0,1}^*, x in L <=> M(x) = 1. $
]<p1c2_d2>

The following is an alternative characterization of *NP* as the set of languages computed by polynomial-time
nondeterministic Turing machines.

#theorem([Alternative definition of *NP*])[
  $#strong[NP] = union_(c in NN) #strong[NTIME] (n^c).$
]<p1c2_t1>

#proof([of @p1c2_t1])[
  The sequence of nondeterministic choices made by an accepting computation of an NDTM can be viewed
  as a certificate that the input is in the language, and vice versa.

  Suppose $p: NN -> NN$ is a polynomial and $L$ is decided by a NDTM $N$ that runs in time $p(n)$.
  For every $x in L$, there is a sequence of nondeterministic choices that makes $N$ reach $q_"accept"$ on input $x$.
  We can use this sequence as a certificate of $x$.
  This certificate has length $p(|x|)$ and can be verified in polynomial time by a deterministic machine,
  which simulates the action on $N$ using these nondeterministic choices and verifites that
  it would have entered $q_"accept"$ after using these nondeterministic choices.
  Thus, $L in #strong[NP]$ according to @p1c2_d1.

  Conversely, if $L in #strong[NP]$ according to @p1c2_d1, then we describe a polynomial time NDTM $N$ that decides $L$.
  On input $x$, it uses the ability to make nondeterministic choices to write down a string $u$ of length $p(|x|)$.
  This can be done by having transition $delta_0$ correspond to writing a 0 on the tape and transition $delta_1$
  correspond to writing a 1.
  Then it runs the deterministic verifier $M$ of definition @p1c2_d1 to verify that $u$ is a valid certificate for $x$,
  and if so, enters $q_"accept"$.
  Clearly, $N$ enters $q_"accept"$ on $x$ if and only if a valid certificate exists for $x$.
  Since $p(n) = O(n^c)$ for some $c > 1$, we conclude that $L in #strong[NTIME] (n^c)$.
]

NDTMs can be representation as strings, and there exists a universal nondeterministic Turing machine.
Nondeterministic allows us to make the simulation of a universal TM even more efficient.

=== Reducibility and NP-completeness

The independent set problem is at least as hard as any other language in *NP*:
If it has a polynomial-time algorithm then so do all the problems in *NP*.
This property is called *NP*-hardness.
This can be viewed as evidence that it cannot be decided in polynomial time.

#definition([Reductions, *NP*-hardness and *NP*-completeness])[
  A language $L subset.eq {0,1}^*$ is polynomial-time Karp reducible to a language $L' subset.eq {0,1}^*$,
  denoted by $L <=_p L'$, if there is a polynomial time computable function $f : {0,1}^* -> {0,1}^*$ such that
  for every $x in {0,1}^*, x in L$ if and only if $f(x) in L'$.

  We say that $L'$ is *NP*-hard if $L<=_p L'$ for every $L in$ *NP*.
  We say that $L'$ is *NP*-complete if $L'$ is *NP*-hard and $L' in$ *NP*.
]<p1c2_d5>

#figure(
  image(
    "../res/reduction.png",
    width: 70%
  ),
  caption: [
    A Karp reduction from $L$ to $L'$ is a polynomial-time function $f$ that maps strings in $L$ to strings in $L'$
    and strings in $hat(L)={0,1}^* \\ L$ to strings in $hat(L^')$.
    It can be used to transform from a polynomial-time TM $M'$ that decides $L'$ into
    a polynomial-time TM $M$ for $L$ by settings $M(x) = M'(f(x))$.
  ]
)

The important property of polynomial-time Reducibility is that if $L <=_p L'$ and $L' in "P"$ then $L in "P"$.
This is why we say in this case that $L'$ is at least as hard as $L$,
as far as polynomial-time algorithms are concerned.

The reason for the term *NP*-hard is that an *NP*-hard languages are at least as hard as any other *NP* language.

#theorem[
  1. (Transitivity): If $L <=_p L'$ and $L' <=_p L''$, then $L <=_p L''$.
  2. If language $L$ is *NP*-hard and $L in "P"$, then *P* $=$ *NP*.
  2. If language $L$ is *NP*-complete, then $L in "P"$ iff then *P* $=$ *NP*.
]<p1c2_t2>

#proof([of @p1c2_t2])[
  The main observation underlying all three parts in is that if $p,q$ are two functions
  that grow at most as $n^c$ and $n^d$, respectively, then compositing $p(q(n))$ grows at most $n^(c d)$,
  which is also polynomial.
  We now prove part 1 and leave the rest as exercises.

  If $f_1$ is polynomial-time reduction from $L$ to $L'$ and $f_2$ is a reduction from $L'$ to $L''$,
  then mapping $x |-> f_2(f_1(x))$ is a polynomial-time reduction from $L$ to $L''$ since
  $f_2(f_1(x))$ takes polynomial time to compute given $x$. Finally, $f_2(f_1(x)) in L''$ iff $f_1(x) in L'$,
  which holds iff $x in L$.
]

Do *NP*-complete languages exist?
In other words, does *NP* contain a single languages that is as hard as any other languages in the class?

#theorem[
  The following language is *NP*-complete:
  $ "TMSAT" = {chevron alpha, x, 1^n, 1^t chevron.r : exists u in {0,1}^n "s.t." M_alpha "outputs" 1 "on input"
    chevron x,u chevron.r "within" t "steps."} $
]<p1c2_t3>

$1^k$ is the string consisting of $k$ bits, each of them 1.
We include the string $1^k$ in the input to allow a polynomial TM to run in time polynomial in $k$.

#proof([of @p1c2_t3])[
  Let $L$ be an *NP*-language.
  By definition @p1c2_d1, there is a polynomial $p$ and a verifier TM $M$ such that $x in L$
  iff there is a string $u in {0,1}^p(|x|)$ satisfying $M(x,u) = 1$ and $M$ runs in time $q(n)$
  for some polynomial $q$.
  To reduce $L$ to TMSAT, we simply map every string $x in {0,1}^*$ to the tuple
  $chevron corner.b M corner.b.r, x, 1^p(|x|), 1^q(m) chevron.r$, where $m = |x| + p(|x|)$
  and $chevron corner.b M corner.b.r$ denotes the representation of $M$ as a string.
  This mapping can be performed in polynomial time and by the definition of TMSAT and the choice of $M$,
  $ chevron corner.b M corner.b.r, x, 1^p(|x|), 1^q(m) chevron.r in "TMSAT" &<=>\
    & exists_(u in {0,1}^p(|x|)) "s.t" M(x,u) "outputs 1 within" q(m) "steps" <=> x in L. $
]

TMSAT is not a very useful NP-complete problem since its definition is tied to the notion of the Turing machine.

=== The Cook-Levin Theorem: Computation is local

Cook-Levin provided another definition of NP-completeness that does not involve Turing machines.

==== Boolean formulas, CNF, and SAT

Simplest NP-complete problems come from propositional logic.

If $phi$ is a Boolean formula over variables $u_1, ..., u_n$, and $z in {0,1}^n$,
then $phi(z)$ denotes the value of $phi$ when variables of $phi$ are assigned the values of $z$.
A formula $phi$ is satisfiable if there exists some assignment of $z$ such that $phi(z)$ is true,
otherwise it is unsatisfiable.

A Boolean formula over variables $u_1, ..., u_n$ is in CNF form if it is an AND of OR's of variables or their negations.
Generally CNF formula has the form $ and.big_i (or.big _j v_i_j), $
where each $v_i_j$ is either a variable $u_k$ or its negation $overline(u)_k$.
The terms $v_i_j$ are called the *literals* of the formula and the terms $or_j v_i_j$ are called its *clauses*.
A $k$CNF is a CNF formula in which all clauses contain at most $k$ literals.
We denote by SAT the language of all satisfiable CNF formulae and by 3SAT the language of all 3CNF formulae.

==== The Cook-Levin Theorem

#theorem([Cook-Levin Theorem])[
  1. SAT is *NP*-complete.
  2. 3SAT is *NP*-complete.
]<p1c2_t4>

Both SAT and 3SAT are clearly in *NP*, since a satisfying assignment can serve as the certificate that
a formula is satisfiable.
Thus we need to prove that they are *NP*-hard.
We first prove it for SAT and then reduce SAT to 3SAT.

#lemma[
  SAT is *NP*-hard.
]<p1c2_l1>

To prove @p1c2_l1, we have to show how to reduce every *NP* language $L$ to SAT.
In other words, we need a polynomial-time transformation that turns any $x in {0,1}^*$ into a CNF formula
$phi_x$ such that $x in L$ iff $phi_x$ is satisfiable.
Since we know nothing about the language $L$, this reduction has to rely only upon the definition of computation
and express it in some way using a Boolean formula.

==== Warmup: Expressiveness of Boolean formulas

#example([Expressing equality of strings])[
  The formula $(x_1 or overline(y)_1) and (overline(x)_1 or y_1)$ is in CNF form.
  It is satisfied by only those values of $x_1,y_1$ that are equal.
  Thus, the formula
  $ (x_1 or overline(y)_1) and (overline(x)_1 or y_1) and ... and
     (x_n or overline(y)_n) and (overline(x)_n or y_n) $
  is satisfied by an assignment iff each $x_i$ is assigned the same values as $y_i$.

  Thus the $=$ operator will be a shorthand, since the formula $phi_1 = phi_2$ is equivalent to
  (has the same satisfying assignments as) $(phi_1 or overline(phi)_2) and (overline(phi)_1 or phi_2)$
]

In fact a CNF formulae of exponential size can express every Boolean function.

#claim([Universality of AND, OR, NOT])[
  For every Boolean function $f: {0,1}^l -> {0,1}$,
  there is an $l$-variable CNF formula $phi$ of size $l 2^l$, such that $phi(u) = f(u)$ for every $u in {0,1}^l$,
  where the size of a CNF formula is defined to be the number of $or \/ and$ symbols it contains.
]<p1c2_c2>

#proof([of @p1c2_c2])[
  For every $v in {0,1}^l$, it is not hard to see that there exists a clause
  $C_v (z_1, ..., z_l$ in $l$ variables such that $C_v(v) = 0$ and $C_v(u) = 1$ for every $v != u$.
  For example, if $v = chevron 1, 1, 0, 1 chevron.r$, the corresponding clause is
  $overline(z)_1 or overline(z)_2 or z_3 or overline(z)_4$.

  We let $phi$ be the AND of all the clauses $C_v$ for $v$ such that $f(v) = 0$.
  In other words, $ phi = and.big_(v:f(v)=0) C_v (z_1,...,z_l) $.

  Note that $phi$ has size at most $l 2^l$.
  For every $u$ such that $f(u) = 0$ it holds that $C_u (u) = 0$ and hence $phi(u)$ is also equal to 0.
  On the other hand if $f(u) = 1$, then $C_v (u) = 1$ for every $v$ such that $f(v) = 0$
  and hence $phi(u) = 1$. We get that for every $u$, $phi(u) = f(u)$.
]

==== Proof of @p1c2_l1

Let $L$ be an *NP* language.
By definition there is a polynomial-time TM $M$ such that for every $x in {0,1}^*, x in L <=> M(x,u) = 1$
for some $u in {0,1}^p(|x|)$, where $p ; NN -> NN$ is some polynomial.
We show $L$ is a polynomial reduction to SAT by describing a polynomial-time transformation $x |-> phi_x$
from strings to CNF formulae such that $x in L$ iff $phi_x$ is satisfiable.
Equivalently, $ phi_x in "SAT" "iff" exists u in {0,1}^p(|x|) "s.t." M(x compose u) = 1, $
where $compose$ denotes concatenation
(and since we know the length of $x$ and $u$ we don't even need a marker between them).

How to construct a formula $phi_x$? We will use the fact that a basic step of a Turing machine is highly local and
that $M$ runs in polynomial time.

We will make the following assumptions about TM $M$:
+ $M$ has only two tapes, input and work/output tape.
+ $M$ is an oblivious TM in the sense that its head movement does not depend on the contents of its tapes.
  That is, $M$'s computation takes the same time for all input of size $n$,
  and for every $i$ the location of $M$'s heads at the $i$-th step depends only on $i$ and the length of the input.

We can make these assumptions without loss of generality because of for every $T(n)$-time TM $M$
there exists a oblivious TM $tilde(M)$ computing the same function in $O(T(n)^2)$ time.
Thus if $L$ is in *NP*, then there exists a two-tape oblivious polynomial-time TM $M$ and
a polynomial $p$ such that $ x in L <=> exists u in {0,1}^p(|x|) "s.t." M(x compose u) = 1. $<eq1>

Due to $M$ being oblivious, we can run it on the trivial input $(x, 0^p(|x|)$ to determine the precise head position
of $M$ during its computation on every other input of the same length.

Denote by $Q$ the set of $M$'s possible states and by $Gamma$ its alphabet.
The snapshot of $M$'s execution on some input $y$ at a step $i$ is the triple
$chevron a,b,q chevron.r in Gamma times Gamma times Q$ such that $a,b$ are the symbols read by $M$'s heads from
the two tapes and $q$ is the state $M$ is in the $i$th step.
The snapshot can be encoded as a binary string.
Let $c$ denote the length of this string, which is some constant depending upon $|Q|$ and $|Gamma|$.

For every $y in {0,1}^*$, the snapshot of $M$'s execution on input $y$ at the $i$th step
depends on:
- its state in the $(i-1)$th step and
- the contents of the current cells of its input and work tapes.

Suppose we claim the existence of $u$ satisfying $M(x compose u) = 1$ and,
as evidence, present you with the sequence of the snapshots that arise during execution.
How can you tell that the snapshots present a valid computation that was actually performed by $M$?

It suffices to check that for each $i <= T(n)$,
the snapshot $z_i$ is correct given the snapshots for the previous $i -1$ steps.
Since the TM can only read/write one snapshot at a time,
it suffices to look at only two of the previous snapshots.
It suffices to look at $z_(i-1), y_("inputpos"(i)), z_"prev"(i)$, where $y = x compose u$.

$"inputpos"(i)$ denotes the location of M's input tape head at the $i$th step,
$"prev"(i)$ is the last step before $i$ when $M$'s head was in the same cell on its work tape that is is on during $i$
#footnote[If $i$ is the first step that $M$ visits a certain location, then we define $"prev"(i) = 1$].
The reason this suffices to check the correctness of $z_i$ is that the contents of the current cell
have not been affected between step $"prev"(i)$ and step $i$.

Since $M$ is a deterministic TM, for every triple of those values, there is at most one value of $z_i$ that is correct.
Thus there is some function $F$ (derived from $M$'s transition function) that maps ${0,1}^(2c + 1)$ to ${0,1}^c$
such that a correct $z_i$ satisfies: $ z_i = F(z_(i-1), z_"prev"(i), y_("inputpos"(i))). $

Because $M$ is oblivious, the values $"inputpos"(i)$ and $"prev"(i)$ do not depend on particular input $y$.
Also the indices were computed in polynomial time by simulating $M$ on a trivial input.

Now we can use reduction.
By @eq1 An input $x in {0,1}^n$ is in $L$ if and only if $M(x compose u) = 1$ for some $u in {0,1}^p(|x|)$.
This letter condition occurs iff there exists a string $y in {0,1}^(n + p(n)$ and a sequence of strings
$z_1, ..., z_T(n) in {0,1}^c$ satisfying the following conditions:
1. The first $n$ bits of $y$ are equal to $x$.
2. The string $z_1$ encodes the initial snapshot of $M$.
  That is, $z_1$ encodes the triple $chevron triangle.r, square, q_"start" chevron.r$.
3. For every $i in {2,..., T(n)}, z_i = F(z_(i-1), z_"prev"(i), y_("inputpos"(i))). $
4. The last string $z_T(n)$ encodes a snapshot in which the machine halts and outputs 1.

The formula $phi_x$ will take variables $y in {0,1}^(n + p(n)$ and $z in {0,1}^(c T(n))$
and will verify that $y,z$ satisfy the AND of these four conditions.
Thus $x in L <=> phi_x in "SAT"$ and so all that remains is to show that we can express $phi_x$ as
a polynomial-sized CNF formula.

Condition 1 can be expressed as a CNF formula of size $4n$.
Conditions 2 and 4 each depend on $c$ variables hence by @p1c2_c2 can be expressed by CNF of size $c 2^c$.
Condition 3, which is an AND of $T(n)$ conditions each depending on at most $3c + 1$ variables,
can be expressed as a CNF formula of size at most $T(n)(3c + 1)2^(3c + 1)$.
Hence the AND of all these conditions can be expressed as a CNF formula of size $d(n + T(n))$ where $d$
is some constant depending only on $M$.
This CNF formula can be computed in time polynomial in the running time of $M$.

==== Reducing SAT to 3SAT

To complete the proof of @p1c2_t4, it suffices to prove the following lemma:

#lemma[SAT $<=_p$ 3SAT.]<p1c2_l2>

#proof([of @p1c2_l2])[
  We give a transformation that maps each CNF formula $phi$ into a 3CNF formula $psi$
  such that $psi$ is satisfiable iff $phi$ is.
  We demonstrate first the case that $psi$ is a 4CNF.
  Let $C$ be a clause of $psi$, say $C = u_1 or overline(u_2) or overline(u)_3 or u_4$.
  We add a new variable $z$ to the $psi$ and replace $C$ with the pair of clauses $C_1 = u_1 or overline(u_2) or z$
  and $C_2 = overline(u_3) or u_4 or overline(z)$.
  Clearly if $C$ is true, then there is an assignment to $z$ that satisfies both $C_1$ and $C_2$ and vice versa.
  If $C$ is false, then no matter what value is assigned to $z$ either $C_1$ or $C_2$ will be false.

  Same idea can be applied to every clause $C$ of size $k$ (for $k > 3$) into an equivalent pair of
  clauses $C_1$ of size $k-1$ and $C_2$ of size 3 that depend on the $k$ variables of $C$ and
  an additional auxiliary variable $z$.
  Applying this transformation repeatedly yields a polynomial-time transformation of CNF formula $phi$ into an
  equivalent 3CNF formula $psi$.
]

==== More thoughts on the Cook-Levin Theorem

Proof of Cook-Levin Theorem yields a result that is stronger than the theorem's statement:
1. We can reduce the size of the output formula $phi_z$,
  using an efficient simulation of a standard TM by an oblivious TM.
  The size of the formula $psi_x$ is then $O(T log T)$,
  where $T$ is the number of steps the machine $M$ takes on input $x$.
2. The reduction $f$ from an NP-language $L$ to SAT in @p1c2_l1 not only satisfied that $x in L <=> f(x) in "SAT"$
  but actually the proof yields an efficient way to transform a certificate for $x$ to a satisfying
  assignment for $f(x)$ and vice versa.
  Such a reduction is called a Levin reduction.
  A reduction with the ability to one-to-one mapping between the set of certificate for $x$ and
  the set of satisfying assignments for $f(x)$, implying they are the same size, has the property of *parsimonious*.

#strong[Why 3SAT?]

3SAT can be used to prove the NP-completeness of other problems.
It has a minimal combinatorial structure and thus is easy to use in reductions.
3SAT is also an example of constraint satisfaction problems.

=== The web of reductions

It suffices to reduce SAT or 3SAT to $L$ to prove NP-completeness.
Once we known that $L$ is NP_compete,
we can shot that an NP-language $L'$ is in fact NP-complete by reducing $L$ to $L'$.

#theorem[INDSET is *NP*-complete.]<p1c2_t5>

#proof([of @p1c2_t5])[
  We know that INDSET is NP-hard. We just need to reduce 3SAT to INDSET.

  Transform every $m$-clause 3CNF formula $phi$ into a $7m$-vertex graph $G$ such that $phi$
  is satisfiable iff $G$ has an independent set of size at least $m$.
  TODO
]

#theorem[0/1 IPROG is *NP*-complete]<p1c2_t6>
#theorem[dHAMPATH is *NP*-complete]<p1c2_t7>

=== Decision versus search

Clearly, the search problem is harder than the corresponding decision problem,
and so if P $!=$ NP, neither can be solved for an NP-complete problem.

#theorem[
  Suppose that P=NP. Then, for every NP language $L$ and a verifier TM $M$ for $L$ as per @p1c2_d1
  there is a polynomial-time TM $B$ that on input $x in L$ outputs a certificate for $x$,
  with respect to the language $L$ an TM $M$.
]<p1c2_t8>

=== CONP, EXP and NEXP

Now we define some additional complexity classes related to P and NP.

==== coNP

If $L subset.eq {0,1}^*$ is a language, then we denote by $overline(L)$ the complement of $L$.
That is, $overline(L)={0,1}^* \\ L.$ We make the following definition.

#definition[
  $#strong[coNP] = { L : overline(L) in #strong[NP] }.$
]<p1c2_d3>

*coNP* is *NOT* the complement of the class NP, in fact they have a nonempty intersection,
since every language in *P* is in $#strong[NP] inter #strong[coNP]$.

An example of a coNP language is: $overline("SAT") = {phi : phi "is not satisfiable"}$.

#definition([*coNP*, alternative definition])[
  For every $L subset.eq{0,1}^*$, we say that $L in$ *coNP* if there exists a polynomial $p: NN -> NN$
  and a polynomial-time TM $M$ such that for every $x in {0,1}^*$,
  $ x in L <=> forall u in {0,1}^p(|x|), M(x,u) = 1. $
]<p1c2_d4>

Note the use of the $forall$ quantifier in this definition where in @p1c2_d1 used $exists$.

We can define *coNP*-completeness in analogy to *NP*-completeness:
A language is *coNP*-complete if it is in *coNP* and every *coNP* language is polynomial-time Karp reducible to it.

#example[
  The following language is coNP-complete:
  $ "TAUTOLOGY" = {phi: phi "is a tautology - a Boolean formula that is satisfied by every assignment" } $

  It is clearly coNP by definition, we just need to prove that for every $L in "coNP", L <=_p "TAUTOLOGY"$.

  Just modify the Cook-Levin reduction from $overline(L)$ which is in NP to SAT.
  For every input $x in {0,1}^*$ that reduction produces a formula $phi_x$ that is satisfiable iff $x in overline(L)$.
  Now consider the formula $not phi_q.$ It is in TAUTOLOGY iff $x in L$,
  and this completes the description of the reduction.
]

If we can shot that *NP* $!=$ *coNP*, then we have shown *P* $!=$ *NP*.

==== EXP and NEXP

In @p1c2_c1 we encountered the class EXP, which is the exponential-time analog of $P$.
The exponential-time analog of NP is the class NEXP, defined as $union_(c>=1) #strong[NTIME] (2^n^c)$.

Since every problem in NP can be solved in exponential time by brute force search for the certificate:
$"P" subset.eq "NP" subset.eq "EXP" subset.eq "NEXP"$.
Is it worth to study classes involving exponential running times?

#theorem[
  If *EXP* $!=$ *NEXP*, then *P* $!=$ *NP*.
]<p1c2_t9>

#proof([of @p1c2_t9])[
  We prove the contra positive:
  Assuming P = NP, we show that EXP = NEXP.
  Suppose $L in "NTIME"(2^n^c)$ and NDTM $M$ decides it.
  We claim that then the language $ L_"pad" = {chevron x, 1^2^(|x|)^c chevron.r : x in L} $
  is in NP.

  Here is an NDTM for $L_"pad"$: Given $y$,
  first check if there is a string $z$ such that $y = chevron z, 1^2^(|z|)*c chevron.r$.
  If not, output 0. If $y$ is of this form, then simulate $M$ on $z$ for $2^(|z|)^c$ steps and output its answer.
  Clearly the running time is polynomial in $|y|$, and hence $L_"pad" in$ NP.
  Hence if P = NP, then $L_"pad"$ is in P.
  But if $L_"pad"$ is in P then $L$ is in EXP: To determine whether an input $x$ is in $L$,
  we just pad the input and decide whether it is in $L_"pad"$ using the polynomial-time machine for $L_"pad"$.
]

The padding technique is also used in several other results in complexity theory.
It can be used to show that equalities between complexity classes scale up;
that is, if two different types of resources solve the same problems within bound $T(n)$,
then this also holds for functions $T'$ larger than $T$.
Viewed contrapositively, padding can be used to show that inequalities between complexity classes involving resource
bound $T'(n)$ scale down to resource bound $T(n)$.

=== TODO: The philosophical importance of NP

=== TODO: Exercises
