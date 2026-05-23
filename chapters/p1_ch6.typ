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

== Chapter 6: Boolean circuits

*Boolean circuits* are a model of computation, which is a generalization of Boolean formulas and
a simplified model of the silicon chips used to make modern computers.
It is a natural model for *nonuniform* computation, which crops up in complexity theory.
In contrast to the standard (uniform) TM model where the same TM is used on all the infinitely many input sizes,
a nonuniform model allows a different algorithm to be used for each input size.

Another motivation for studying Boolean circuits is that they seem mathematically simpler than Turing machines.
Hence proving *lower bounds* might be easier for circuits that for Turing machines.
Circuit lower bound could let us prove *P* $!=$ *NP*.

We will define Boolean circuits and the class $#strong[P]_(\/#strong[poly])$ of languages
computed by polynomial-sized circuits.
We also show that $#strong[P]_#strong[/poly]$ contains the class *P* of languages computed by
polynomial-time Turing machines and use them to given an alternative proof of the Cook-Levin Theorem.
Furthermore we will study *uniformly generated* circuit families and show that such families give rise to an
alternative characterization of *P*.
Then going in the reverse direction we will show that a characterization of $#strong[P]_#strong[/poly]$
using TMs that take "advice".

We also study that if the polynomial hierarchy *PH* does not collapse, then
$#strong[NP] subset.eq.not #strong[P]_#strong[/poly]$.
Of course proving that is difficult since that would imply *NP* != *P*.
However it is even an open problem to find a function in *NEXP* that is not in $#strong[P]_#strong[/poly]$!
The one thing we do know is that *almost all* Boolean functions require exponential-sized circuits.

Towards the end we will provide another characterization of the *PH*,
using exponential-sized uniformly generated circuits of constant depth.
Finally we will study subclasses of $#strong[P]_#strong[/poly]$ such as *NC* and *AC* and
show their relation to parallel computing.
We introduce *P*-completeness as a way to study whether or not a computational problem has efficient parallel algorithms.


=== Boolean circuits and $#strong[P]_#strong[/POLY]$<p1c6_s1>

A Boolean circuit is a procedural diagram showing how to derive an output from a binary input string
by applying a sequence of basic Boolean operations OR ($or$), AND ($and$), and NOT ($not)$ on the input bits.
For convenience we assume the circuit produces 1 bit of output;
it is trivial to generalize the definition to circuits with more than one bit of output,
though we typically will not need this generalization.

#definition([Boolean circuits])[
  For every $n in NN$, an $n$-input, single-output Boolean circuit is a directed acyclic graph with $n$ sources
  (vertices with no incoming edges) and one sink (vertex with no outgoing edges).
  All nonsource vertices are called *gates* and are labeled with one of $or,and,not$.
  The vertices labeled with $or$ and $and$ have fan-in (i.e., number of incoming edges) equal to 2
  and the vertices labeled with $not$ have fan-in 1.
  The size of $C$, denoted by $|C|$, is the number of vertices in it.

  If $C$ is a Boolean circuit, and $x in {0,1}^n$ is some input, then the output of $C$ on $x$,
  denoted by $C(x)$, is defined in the natural way.
  More formally, for every vertex $v$ of $C$, we give it a value `val(v)` as follows:
  If $v$ is the $i$-th input vertex then $"val"(v) = x_i$ and otherwise `val(v)` is defined recursively by
  applying $v$'s logical operation on the values of the vertices connected to $v$.
  The output $C(x)$ is the value of the output vertex.
]<p1c6_d1>

#figure(
  image(
    "../res/xor_circ.png",
    width: 20%
  ),
  caption: [
    A circuit $C$ computing the XOR function (i.e., $C(x_1,x_2) =1$ iff $x_1 != x_2$). 
  ]
)

Thought this definition restricts fan-in to 2,
this is essentially without loss of generality since a $or$ and
$and$ gate with fan-in $f$ can be easily refaced with a subcircuit consisting of $f-1$ gates of fan-in 2.
Fan-in will become important when we study circuits with restricted *depth*.

Note also that the Boolean formulas studied in earlier chapters are circuits where the fan-out of each vertex is 1.
The advantage of fan-out 2 over fan-out 1 is that it allows an intermediate value inside the circuit
to be rested many times, note also that fan-out 2 can implement arbitrary fan-out.

One motivation for this definition is that it models the silicon chips used in modern computers.
Thus if something can be solved by a small circuit, it can be implemented efficiently on a silicon chip.
As usual we use asymptotic analysis to study the complexity of deciding a language by circuits.

#definition([Circuit families and language recognition])[
  Let $T: NN -> NN$ be a function.
  A $T(n)$-size circuit family is a sequence ${C_n}_(n in NN)$ of Boolean circuits,
  where $C_n$ has $n$ inputs and a single output, and its size $|C_n| <= T(n)$ for every $n$.

  We say that a language $L$ is in $#strong[SIZE]\(T(n))$ if there exists a $T(n)$-size circuit family
  ${C_n}_(n in NN)$ such that for every $x in {0,1}^n, x in L <=> C_n (x) = 1$.
]<p1c6_d2>

#example[
  The language ${1^n : n in ZZ}$ can be decided by a linear-sized circuit family.
  The circuit is simply a tree of AND gates that computes the AND of all input bits.
  The language ${<m,n,m+n>: m,n in ZZ}$ also has linear-sized circuits that implement the grade-school algorithm for addition.
  Recall that this algorithm adds two numbers bit by bit.
  Addition of two bits is done by a circuit of $O(1)$ size,
  this produces a carry bit that is used as input for the addition of the bits in the next position.
]<p1c6_e1>

Since a CNF formula is a special type of a circuit, Claim 2.13? shows that every function $f$ from
${0,1}^n$ to ${0,1}$ can be computed by a Boolean circuit size $n 2^n$.
In fact, we can show that size $O(2^n /n)$ also suffices.
Therefore, interesting complexity classes arise when we consider small circuits such as the following case:

#definition([The class $#strong[P]_#strong[/POLY]$])[
  $#strong[P]_#strong[/POLY]$ is the class of languages that are decidable by polynomial-sized circuit families.
  That is, $#strong[P]_#strong[/POLY] = union_c #strong[SIZE]\(n^c).$
]<p1c6_d3>

One can make the same kind of objection to practicality of $#strong[P]_#strong[/poly]$ as for *P*:
namely, in what sense is a circuit family of size $n^100$ practical, even though it has polynomial size.
We also wish to show that languages such as SAT are not in $#strong[P]_#strong[/poly]$.
Thus the result will only be stronger if we allow even such large circuits in the definition of
$#strong[P]_#strong[/poly]$.

#remark([Straight-line programs])[
  We can also model circuits as *straight-line programs* instead of graphs.
  A program $P$ is a straight-line if it contains no branching or loop operations (such as `if` or `goto`),
  and hence $P$'s running time is bounded by the number of instructions it contains.

  The equivalence between Boolean circuits and straight-line programs is fairly general and
  holds (up to polynomial) factors for essentially any reasonable programming language.

  However it is most obviously demonstrated using straight-line programs with *Boolean operations*.
  A *Boolean straight-line program* of length $T$ with inputs variables $x_1, .., x_n in {0,1}$ is
  a sequence of $T$ statements of the form $y_i = z_i_1 #strong[OP] z_i_2$ for $i=1,2,..., T$,
  where *OP* is either $or "or" and$ and each $z_i_1, z_i_2$ is either an input variable,
  or the negation of an input variables,
  the straight-line computation consists of executing these simple statements in order,
  thereby finding values for $y_1, y_2, ..., y_T$.
  The *output* of the computation is the value of $y_T$.

  A function of $f$ on $n$ bits can be computed by an S-line straight-line program of this form iff
  it can be computed by an S-sized Boolean circuit.
  The following is an straight-line program with input variables $x_1, x_2$ for the XOR circuit graph:
  $
  y_1 &= not x_1;\
  y_2 &= not x_2;\
  y_3 &= y_1 and x_2;\
  y_3 &= x_1 and y_2;\
  y_5 &y_3 or y_4
  $
]<p1c6_r1>

==== Relation between $#strong[P]_#strong[/POLY]$ and *P*<p1c6_s1_1>

We show that $#strong[P] subset.eq #strong[P]_#strong[/poly].$

#theorem[$#strong[P] subset.eq #strong[P]_#strong[/poly].$]<p1c6_t1>

#proof([of @p1c6_t1])[
  The proof is similar to proof for the Cook-Levin theorem, in fact it can be used to provide an alternative proof of CL.

  By `@p1c1_r1` we can simulate every time $O(T(n))$ TM $M$ by an *oblivious* TM $tilde(M)$,
  whose head movement is independent of its input, running in time $O(T(n)^2)$
  (or even $O(T(n) log T(n))$ time if we are more careful).
  Thus is suffices to show that for every oblivious $T(n)$-time TM $M$,
  there exists an $O(T(n))$-sized circuit family ${C_n}_(n in NN)$ such that $C_n (x) = M(x), forall x in {0,1}^n.$

  Let $M$ be such an OTM, let $x in {0,1}^*$ be some input for $M$ and
  define the *transcript* of $M$'s execution on $x$ to be the sequence $z_1, ..., z_T(n)$ of *snapshots*,
  which are the machine's state and symbols read by all the heads), of the execution at each step in time.
  Each snapshot $z_i$ can be encoded by a constant-sized binary string, and we can compute the string $z_i$ based on $x$.
  The previous snapshot $z_(i-1)$ and snapshots $z_i_1, ..., z_i_k$,
  where $z_i_j$ denotes the last step that $M$'s $j$th head was in the position as it is in the $i$th step.
  Since there are a constant number of strings of constant length,
  this means we can compute $z_i$ from these previous snapshots using a constant-sized circuit.

  The composition of all these constant-sized circuits gives rise to a circuit that computes from the input $x$
  the snapshot $z_T(n)$ of the last step of $tilde(M)$'s execution on $x$.
  There is a simple constant-sized circuit that, given $z_T(n)$ outputs 1 iff $z_T(n)$ is an accepting snapshot,
  in which $M$ outputs 1 and halts.
  Thus there is an $O(T(n))$-sized circuit $C_n$ such that $C_n (x) = M(x)$ for every $x in {0,1}^n.$
]

#remark[
  The proof of Theorem @p1c6_t1 gives a stronger result than its statement:
  The circuit is not only of polynomial size but can also be computed in polynomial time,
  and even in logarithmic space.
  One only needs to observe that it's possible to simulate every TM $M$ by an oblivious TM $tilde(M)$
  such that the function that maps $n,i$ to the $tilde(M)$'s position on $n$-length inputs in the $i$th tape
  can be computed in logarithmic space.
]<p1c6_r2>

The inclusion $#strong[P] subset.eq #strong[P]_#strong[/poly]$ is proper.
For instance there are unary languages that are undecidable and hence are not in *P* (or for that matter in *EXP*),
whereas every unary language is in $#strong[P]_#strong[/poly]$.

#claim[
  Let $L subset.eq {0,1}^*$ be a unary language, i.e., $L subset.eq {1^n: n in NN}$.
  Then, $L in #strong[P]_#strong[/poly]$.
]<p1c6_c1>

#proof([of @p1c6_c1])[
  We describe a circuit family of linear size.
  If $1^n in L$, then the circuit for inputs of size $n$ is the circuit from @p1c6_e1,
  and otherwise it is the circuit that always outputs $0$.
]

And here is a unary language that is undecidable.
It is just the unary version of the halting problem.

$ "UHALT" = {1^n; n"'s binary expansion encodes a pair" chevron M,x chevron.r "such that" M "halts on input" x} $

==== Circuit satisfiability and an alternative proof of the Cook-Levin Theorem <p1c6_s1_2>

Boolean circuits can be used to provide an alternative proof for the Cook-Levin Theorem using the following language.

#definition([Circuit satisfiability or CKT-SAT])[
  The language CKT-SAT consists of all (strings representing) circuits that produce a single bit of output and
  that have a satisfying assignment.
  That is, a string representing an $n$-input circuit $C$ is in CKT-SAT iff there exists $u in {0,1}^n$
  such that $C(u)=1$.
]<p1c6_d4>

CKT-SAT is clearly in *NP* because the satisfying assignment can serve as the certificate.
The Cook-Levin Theorem follows immediately from the next two lemmas.

#lemma[CKT-SAT is *NP*-hard.]<p1c6_l1>

#proof([of @p1c6_l1])[
  If $L in #strong[NP]$ then there is a polynomial-time TM $M$ and a polynomial $p$ such that $x in L$ iff
  $M(x,u)=1$ for some $u in {0,1}^p(|x|)$.
  But the proof of @p1c6_t1 yields a polynomial-time transformation from $M,x$ to a circuit $C$ such that
  $M(x,u) = C(u)$ for every $u in {0,1}^"poly"(|x|)$.
  Thus, $x$ is in $L$ iff $C in "CKT-SAT"$.
]

#lemma[$"CKT-SAT" <=_p "3SAT".$]<p1c6_l2>

#proof([of @p1c6_l2])[
  If $C$ is a circuit, we map it to a 3CNF formula $phi$ as follows:
  For every node $v_i$ of $C$, we will have a corresponding variable $z_i$ in $phi$.
  If the node $v_i$ is an AND of the nodes $v_j$ and $v_k$,
  then we add to $phi$ clauses that are equivalent to the condition "$z_i = (z_j or z_k)$".
  That is, we add the clauses
  $ (overline(z)_i or overline(z)_j or overline(z)_k) and
    (overline(z)_i or z_j or overline(z)_k) and
    (overline(z)_i or z_j or z_k) and
    (z_i or overline(z)_j or overline(z)_k)
  $

  Similarly, if $v_i$ is an OR of $v_j$ and $v_k$, then we add clauses equivalent to "$z_i = (z_j or z_k)$",
  and if $v_i$ is the NOT of $v_j$, then we add the clauses $(z_i or z_j) and (overline(z)_i or overline(z)_j)$.
  Finally, if $v_i$ is the output node of $C$, then we add the clause $z_i$ to $phi$,
  i.e., we add the clause that is true iff $z_i$ is true).
  It is not hard to see that the formula $phi$ is satisfiable iff the circuit $C$ is.
  Clearly, the reduction also runs in time polynomial in the input size.
]

=== Uniformly generated circuits <p1c6_s2>

The class $#strong[P]_#strong[/poly]$ fits rather awkwardly in the complexity world since it contains even
undecidable languages such as UHALT defined in `@p1c6_s1_1`.
The root of the problem is that for a language $L$ to be in $#strong[P]_#strong[/poly]$,
it suffices that a circuit family for $L$ *exists* even if we have no way of actually constructing the circuits.
Thus we may shall restrict our attention to circuits that can be built, say using a fairly efficient Turing machine.

#definition([*P*-uniform circuit families])[
  A circuit families ${C_n}$ is *P*-uniform if there is a polynomial-time TM that on input
  $1^n$ outputs the description of the circuit $C_n$.
]<p1c6_d5>

However, restricting circuits to be *P*-uniform "collapses" $#strong[P]_#strong[/poly]$ to the class *P*.

#theorem[
  A language $L$ is computable by a *P*-uniform circuit family iff $L in #strong[P]$.
]<p1c6_t2>

#proof([(sketch) of @p1c6_t2])[
  If $L$ is computable by a circuit family ${C_n}$ that is generated by a polynomial-time TM $M$,
  then we can come up with a polynomial-time TM $tilde(M)$ for $L$ as follows:
  On input $x$, the TM $tilde(M)$ will run $M(1^|x|)$ to obtain the circuit $C_|x|$,
  which it will then evaluate on the input $x$.

  The other direction is obtained by following closely the proof of @p1c6_t1 and
  noting that it actually yields a *P*-uniform circuit family for any $L in #strong[P]$.
]

==== Logspace-uniform families <p1c6_s2_1>

We can impose an even stricter notation of uniformity: generation by logspace machines.
Recall that a function $f : {0,1}^* -> {0,1}^*$ is *implicitly logspace computable* if the mapping
$x,i |-> f(x)_i$ can be computed in logarithmic space, see the following definition.

#definition([logspace-uniform circuit families])[
  A circuit family ${C_n}$ is logspace-uniform if there is an implicitly logspace computable function
  mapping $1^n$ to the description of the circuit $C_n$.
]<p1c6_d6>

Since logspace computations run in polynomial time, logspace-uniform circuits are also *P*-uniform.
We note that @p1c6_d6 is robust to variations in how we represent circuits using strings.
A concrete way is to represent a circuit of size $S$ by the $S times S$ adjacency matrix of its underlying directed
graph and an array of size $S$ that provides the labels (gate type) of each vertex.
Identifying the vertices with numbers in $[S]$, we let the first $n$ vertices be the input vertices and
the last vertex be the output vertex.
In other words, the family ${C_n}$ is logspace-uniform iff the following functions are computable in $O(log n)$ space:
- SIZE$(n)$ returns the size $S$ (in binary representation) of the circuit $C_n$.
- TYPE$(n,i)$, where $i in [m]$, returns the label of the $i$th vertex of $C_n$.
  That it, it returns one of ${or, and, not, "NONE"}$.
- EDGE$(n,i,j)$ returns 1 if there is a directed edge in $C_n$ from the $i$th vertex to the $j$th vertex.

Note that both the inputs and the outputs of these functions
can be encoded using a logarithmic (in $|C_n|$) number of bits.
The class of languages decided by such circuits does not change if we use the adjacency list representation.

#theorem[
  A languages has logspace-uniform circuits of polynomial size iff it is in *P*.
]<p1c6_t3>

=== Turing machines that take advice <p1c6_s3>

We can define $#strong[P]_#strong[/poly]$ in an equivalent way using Turing machines that "take advice".
Such a machine has, for each $n$, an *advice string* $alpha_n$,
which it is allowed to use in its computation whenever the input has size $n$.

#definition[
  Let $T,a : NN -> NN$ be functions.
  The class of languages decidable by time-$T(n)$ TMs with $a(n)$ bits of advice, denoted *DTIME*$(T(n))\/a(n)$,
  contains every $L$ such that that there exists a sequence ${alpha_n}_(n in NN)$ of strings with
  $alpha_n in {0,1}^a(n)$ and a TM $M$ satisfying
  $ M(x, alpha_n) = 1 <=> x in L, $
  for every $x in {0,1}^n$, where on input $(x, alpha_n)$ the machine $M$ runs for at most $O(T(n))$ steps.
]<p1c6_d7>

#example[
  Every unary language can be decided by a polynomial time Turing machine with $1$ bit of advice.
  The advice string for inputs of length $n$ is the single bit indicating whether or not $1^n$ is in the language.
  In particular, this is true of the language UHALT defined in `@p1c6_s1_1`.
]<p1c6_e2>

Turing machines with advice yield the following characterization of $#strong[P]_#strong[/poly]$.

#theorem([Polynomial-time TM's with advice decided $#strong[P]_#strong[/poly]$])[

  $#strong[P]_#strong[/poly] = union_(c,d) #strong[DTIME]\(n^c)\/n^d.$
]<p1c6_t4>

#proof([of @p1c6_t4])[
  If $L in #strong[P]_#strong[/poly]$, then it's computable by a polynomial-sized circuit family ${C_n}$.
  We can just use the description of $C_n$ as an advice string on inputs of size $n$,
  where the TM is simply the polynomial-time TM $M$ that on input of a string $x$ and a string representing an $n$-input
  circuit $C$ outputs $C(x)$.

  Conversely, if $L$ is decidable by a polynomial-time Turing machine $M$ with access to an advice family
  ${alpha_n}_(n in NN)$ if size $a(n)$ for some polynomial $a$,
  then we can use the construction of @p1c6_t1 to construct for every $n$ a polynomial-sized circuit $D_n$
  such that on every $x in {0,1}^n, alpha in {0,1}^a(n), D_n(x,alpha)=M(x,alpha).$
  We let the circuit $C_n$ be the polynomial circuit that given $x$ computes the value $D_n(x, alpha_n)$.
  That is, $C_n$ is equal to the circuit $D_n$ with the string $alpha_n$ "hard-wired" as its second input.

  Hard-wiring an input into a circuit means taking a circuit $C$ with two inputs $x in {0,1}^n, y in {0,1}^m$ and
  fixing the inputs corresponding to $y$.
  This gives the circuit $C_y$ that for every $x$ returns $C(x,y)$.
  It is easy to do so while ensuring that the size of $C_y$ is not greater than the size of $C$.
  This idea is often used in complexity.
]

=== $#strong[P]_#strong[/POLY]$ AND NP <p1c6_s4>

Karp and Liption formalized the question of whether or not SAT has small circuits as:
"Is SAT in $#strong[P]_#strong[/poly]$?" 
They showed that the answer is "NO" if the polynomial hierarchy does not collapse.

#theorem([Karp-Lipton Theorem])[
  If $#strong[NP] subset.eq #strong[P]_#strong[/poly]$, then $#strong[PH] = Sigma_2^p$.
]<p1c6_t5>

#proof([of @p1c6_t5])[
  By Theorem 5.4, to show $#strong[PH] = Sigma_2^p$, it suffices to show that $Pi_2^p subset.eq Sigma_2^p$ and
  in particular it suffices to show that $Sigma_2^p$ contains the $Pi_2^p$-complete language $Pi_2"SAT"$
  consisting of all true formulas of the form
  $ forall u in {0,1}^n exists v in {0,1}^n phi(u,v) = 1, $<p1c6_equa1>
  where $phi$ is an unquantified Boolean formula.

  If $#strong[NP] subset.eq #strong[P]_#strong[/poly]$, then there *exists* a polynomial $p$ and
  a $p(n)$-sized circuit family ${C_n}_(n in NN)$ such that for every Boolean formula $phi$ and
  $u in {0,1}^n, C_n (phi, u) = 1$ iff there exists $v in {0,1}^n$ such that $phi(u,v) = 1$.
  Thus the circuit solves the decision problem for SAT.
  However, out algorithm of Theorem 2.18 converts any decision algorithm for SAT into an algorithm that actually
  outputs a satisfying assignment whenever one exists.
  Thinking of this algorithm as a circuit, we obtain from the family ${C_n}$ a $q(n)$-sized circuit family
  ${C'_n}_(n in NN)$, where $q(dot)$ is a polynomial, such that for every such formula $phi$ and $u in {0,1}^n$,
  if there is a string $v in {0,1}^n$ such that $phi(u,v)=1$, then $C'_n (phi, u)$ outputs such a string $v$.
  Note that we did not formally define circuits with more than one bit of output,
  but it's an obvious generalization of @p1c6_d1.

  Of course,
  the assumption $#strong[NP] subset.eq #strong[P]_#strong[/poly]$ only implies the *existence* of such circuits.
  The main idea of Karp-Lipton is that this circuit can be "guessed" using $exists$ quantification.
  Since the circuit outputs a satisfying assignment if one exists, this answer can be checked directly.
  Formally, since $C'_n$ can be described using $10 q(n)^2$ bits,
  if @p1c6_equa1 holds then the following quantified formula is true:
  $ exists w in {0,1}^(10 q(n)^2) forall u in {0,1}^n "s.t." w "describes a circuit" C' "and"
    phi(u, C'(phi,u)) = 1. $<p1c6_equa2>

  Furthermore, if @p1c6_equa1 is false, the for some $u$, no $v$ exists such that $phi(u,v)=1$,
  and hence @p1c6_equa2 is false as well.
  Thus @p1c6_equa2 holds iff @p1c6_equa1 does.
  Finally, since evaluating a circuit on an input can be done deterministically in polynomial time,
  the truth of @p1c6_equa2 can be verified in $Sigma_2^p$.
]

Similarly, the following theorem shows that $#strong[P]_#strong[/poly]$ is unlikely to contain *EXP*.

#theorem([Meyer's Theorem])[
  If $#strong[EXP] subset.eq #strong[P]_#strong[/poly]$ then $#strong[EXP] = Sigma_2^p.$
]<p1c6_t6>

#proof([of @p1c6_t6])[
  Let $L in #strong[EXP]$.
  Then $L$ is computable by an $2^p(n)$-time-oblivious TM $M$, where $p$ is some polynomial,
  Let $x in {0,1}^n$ be some input string.
  For every $i in [2^p(n)]$, we denote by $z_i$ the encoding of the $i$th snapshot of $M$'s execution on input x,
  see proof of Theorem 6.6.
  If $M$ has $k$ tapes, then $x in L$ iff for every $k+1$ indices $i, i_1, ...,i_k$, the snapshots $z_i,z_i_1,...,z_i_k$
  satisfy some easily checkable criteria:
  If $z_i$ is the last snapshot, then it should encode $M$ outputting 1,
  and if $i_1, ..., i_k$ are the last indices where $M$'s heads were in the same locations as in $i$,
  then the values read in $z_i$ should be consistent with the input and the values written in $z_i_1, ..., z_i_k$.
  Note that these indices can be represented in polynomial time.
  But if $#strong[EXP] subset.eq #strong[P]_#strong[/poly]$,
  then there is a $q(n)$-sized circuit $C$ (for some polynomial $q$) that computes $z_i$ from $i$.
  Now the main point is that the correctness of the transcript implicitly computed by this circuit can be expressed as
  a *coNP* predicate (namely, one that checks that the transcript satisfies all local criteria).
  Hence, $x in L$ iff the following condition is true
  $ exists C in {0,1}^q(n) forall i,i_1,...,i_k in {0,1}^p(n) T(x, C(i),C(i_1),...,C(i_k)) = 1, $
  where $T$ is some polynomial-time TM checking these conditions.

  This implies that $L in Sigma_2^p$.
]

@p1c6_t6 implies that if *P = NP*, then $#strong[EXP] subset.eq.not #strong[P]_#strong[/poly]$.
Indeed, by Theorem 5.4 if *P = NP*, then $#strong[P] = Sigma_2^p$,
and so if $#strong[EXP] subset.eq #strong[P]_#strong[/poly]$, we'd get *P = EXP*,
contradicting the Time Hierarchy Theorem.
Thus upper bounds, in this case $#strong[NP] subset.eq #strong[P]$,
can potentially be used to prove circuit lower bounds.

=== Circuit lower bounds <p1c6_s5>

Since $#strong[P] subset.eq #strong[P]_#strong[/poly]$, if we ever prove
$#strong[NP] subset.eq.not #strong[P]_#strong[/poly]$, then we will have shown $#strong[P] != #strong[NP]$.
The Karp-Liption Theorem gives evidence that $#strong[NP] subset.eq.not #strong[P]_#strong[/poly]$.
Can we resolve *P* versus *NP* by proving $#strong[NP] subset.eq.not #strong[P]_#strong[/poly]$?
There is reason to invest hope in this approach as opposed to proving direct lower bounds on Turing machines.
By representing computation using circuits,
we seem to actually peer into the guts of it rather than treating it as a black box.
Thus we may be able to get around the limitations of relativizing methods shown in Chapter 3.
Indeed, it is easy to show that *some* functions do require very large circuits to compute.

#theorem([Existence of hard functions])[
  For every $n > 1$,
  there exists a function $f: {0,1}^n -> {0,1}$ that cannot be computed by a circuit $C$ of size $2^n\/(10n)$.
]<p1c6_t7>

#proof([of @p1c6_t7])[
  The proof uses a simple counting argument:
  - The number of functions from ${0,1}^n$ to ${0,1}$ is $2^2^n$.
  - Since every circuit of size at most $S$ can be represented as a string of $9 dot S log S$ bits,
  e.g. using the adjacency list representation, the number of such circuits is at most $2^(9 S log S).$

  Setting $S = 2^n\/(10n)$, we see that the number of circuits of size $S$ is at most
  $2^(9 S log S) <= 2^((9 S log S)\/10n) < 2^2^n.$
  Hence the number of functions computed by such circuits is smaller than $2^2^n$,
  implying that there exists a function that is not computed by circuits of that size.
  We note that using a more careful calculation,
  one can obtain a bound of $(1 - epsilon)2^n\/n$ for every $epsilon > 0$ and
  even $2^n (1+ log n\/n - O(1\/n))$.
]

There is another way to phrase this proof.
Suppose that we pick a function $f: {0,1}^n -> {0,1}$ at random by picking for every one of the $2^n$ possible inputs
$x in {0,1}^n$ the value of $f(x)$ in ${0,1}$ uniformly and independently.
Then, for every fixed circuit $C$ and input $x$,
the probability that $C(x) = f(x)$ is $1\/2$, and since these choices are independent,
the probability that $C$ computes $f$, i.e., $C(x) = f(x) forall x in {0,1}^n$, is $2^(-2)^n$.
Since there are at most $2^0.92^n$ circuits of size at most $2^n\/(10n)$,
we can apply the union bound to conclude that the probability that *there exists*
such a circuit $C$ computing $f$ is at most:
$ 2^0.92^n / 2^2^n = 2^(-0.1 dot 2^n), $
a number that tends very fast to zero as $n$ grows.
In particular, since this number is smaller than one,
it implies that there exists a function $f$ that is not computed by any circuit of size at most $2^n\/(10n).$
This proof technique (using an object with a particular property exists by showing a random object
satisfies this property with nonzero probability) is called the *probabilistic method*,
and it is widely used in theoretical computer science and combinatorics.
Note that it yields a stronger result than @p1c6_t7:
Not only does there exist a hard function (not computable by $2^n/(10n)$-sized circuits),
but in fact the vast *majority* of the functions from ${0,1}^n$ to ${0,1}$ are hard.
This gives hope that we should be able to find one such function that also happens to lie in *NP*,
thus proving $#strong[NP] subset.eq.not #strong[P]_#strong[/poly].$
Sadly, such hopes have not yet come to pass.
After two decades, the best circuits size lower bound for an *NP* language is only $(5-o(1))n$.
There are better lower bounds for languages in *PH*.
On the positive side, we had notable success in proving lower bound for more restricted circuit models.

=== Nonuniform hierarchy theorem <p1c6_s6>

Just like time-bounded Turing machines (deterministic or nondeterministic),
and space bounded machines, Boolean circuits also have a hierarchy theorem.
That is, larger circuits can compute strictly more functions that smaller ones.

#theorem([Nonuniform Hierarchy Theorem])[
  For every functions $T, T' : NN -> NN$ with $2^n\/n > T'(n) > 10 T(n) > n,$
  $ #strong[SIZE]\(T(n)) subset.neq #strong[SIZE]\(T'(n)). $
]<p1c6_t8>

#proof([of @p1c6_t8])[
  The diagonalization method does not seem to apply in this setting.
  Nevertheless we are able to prove @p1c6_t8 using the counting argument of @p1c6_t7.
  To show the idea, we prove that $#strong[SIZE]\(T(n)) subset.neq #strong[SIZE]\(n^2).$

  By @p1c6_t7, for every $cal(c)$,
  there is a function $f: {0,1}^cal(c) -> {0,1}$ that is not computable by $2^cal(l)\/(10cal(l))$-sized circuits.
  On the other hand, by Claim 2.13, every function from ${0,1}^l$ to ${0,1}$ is computable by a
  $2^cal(l)\/(10cal(l))$-sized circuit.

  Therefore, if we set $cal(l) = 1.1 log n$ and let $g : {0,1}^n -> {0,1}$ be the function that applies $f$
  on the first $cal(l)$ bits of its input, then
  $ g in #strong[SIZE]\(2^cal(l) 10cal(l)) = #strong[SIZE]\(11n^1.1 log n) subset.eq #strong[SIZE]\(n^2)\
    g in.not #strong[SIZE]\(2^cal(l)\/ (10cal(l))) = #strong[SIZE]\(n^1.1 \/ (11 log n)) supset.eq #strong[SIZE]\(n) $
]

=== Finer gradations among circuit classes <p1c6_s7>

This section introduces some subclasses of $#strong[P]_#strong[/poly]$, which are interesting for two reasons.
First, separating *NP* from these subclasses may give insight into how to separate *NP* from $#strong[P]_#strong[/poly].$
Second, these subclasses correspond to interesting computational models in their own right.

One such connection is to *massively parallel computers*.
In a parallel computer, one uses simple off-the-shelf microprocessors and
links them using an *interconnection network* that allows them to send messages to each other.
Usual interconnection networks such as the *hypercube* allows linking $n$ processors such that interprocesor
communication is possible (assuming some upper bounds on the total load on the network) in $O(log n)$ steps.
The processors compute in lock-step (e.g. to the ticks of a global clock) and
are assumed to do a small amount of computation in each step, say an operation on $O(log n)$ bits.
Thus each processor has enough memory to remember its own address in the interconnection network and
to write down the address of any other processor, and thus send messages to it.

We will say that a computational problem has an *efficient parallel algorithm* if
it can be solved for inputs of size $n$ using a parallel computer with $n^O(1)$ processors in time $log^O(1) n$.

#example[
  Given two $n$ bit numbers $x,y$, we wish to compute $x + y$ fast in parallel.
  The grade-school algorithm proceeds from the least significant bit and maintains a *carry* bit.

  The most significant bit is computed after $n$ steps.
  The algorithm does not take advantage of parallelism.
  A better algorithm *carry lookahead* assigns each bit position to a separate processor and
  then uses interprocessor communication to propagate carry bits.
  It takes $O(n)$ processor and $O(log n)$ time.

  There are also efficient algorithms for integer multiplication and division.

  Many matrix computations can be done in parallel.

  Some graph theoretic algorithms such as shortest paths and min spanning tree also have fast parallel implementations.

  However well-known polynomial-time problems such as max flows and linear programming are not known to have any
  good parallel implementations and are conjectured not to have any.
]<p1c6_e2>

==== The classes NC and AC <p1c6_s7_1>

Now we relate parallel computation to circuits.
The *depth* of a circuit is the length of the longest directed path from an input node to the output node.

#definition([The class *NC*])[
  For every $d$, a language $L$ is in $#strong[NC]^d$ if $L$ can be decided by a family of circuits ${C_n}$ where
  $C_N$ has $"poly"(n)$ size and depth $O(log^d n)$.
  The class *NC* is $union_(i>=1) #strong[NC]^i.$
]<p1c6_d8>

One can also define *uniform NC*, by requiring the circuits to be logspace-uniform.
A related class is the following.

#definition([*AC*])[
  The class $#strong[AC]^i$ is defined similarly to $#strong[NC]^i$ except gates are allowed to have unbounded fan-in,
  i.e., the OR and AND gates can be applied to more than two bits.
  The class *AC* is $union_(i>=0) #strong[AC]^i.$
]<p1c6_d9>

Since unbounded (but $"poly"(n)$) fan-in can be simulated using a tree of ORs/ANDs of depth $O(log n)$,
$#strong[NC]^i subset.eq #strong[AC]^i subset.eq #strong[NC]^(i+1)$.
The inclusion is known to be strict for $i=0$.
Note that $#strong[NC]^0$ is extremely limited since the circuit's output depends upon a constant number of input bits,
but $#strong[AC]^0$ does not suffer from this limitation.

#example[
  The language $"PARITY" = {x: x "has an odd number of 1s"}$ is in $#strong[NC]^1$.
  The circuit computing it has the form of a binary tree.
  The answer appears as the root; the left subtree computes the parity of the first $|x|\/2$ bits,
  and the right computes the parity of the remaining bits.
  The gate at the top computes the parity of these two bits.
  Clearly, unwrapping the recursion implicit in our description gives a circuit of depth $O(log n)$.
  It is also logspace-uniform.
  PARITY is not in $#strong[AC]^0$.
]<p1c6_e3>

#theorem([*NC* and parallel algorithms])[
  A language has efficient parallel algorithms iff it is in *NC*.
]<p1c6_t9>

#proof([(sketch) pf @p1c6_t9])[
  Suppose a language $L in #strong[NC]$ and is decidable by a circuit family ${C_n}$ where $C_n$ has size $N=O(n^c)$ and
  depth $D = O(log^d n)$.
  Take a general-purpose parallel computer with $N$ nodes and configure it to decide $L$ as follows.
  Compute a description of $C_n$ and allocate the role of each circuit node to a distinct processor.
  Each processor, after computing the output at its assigned node,
  sends the resulting bit to every other circuit that needs it.
  Assuming the interconnection network delivers all messages in $O(log N)$ time,
  the total running time is $O(log^(d+1) N)$.
  Note that if the circuit is nonuniform, so is this parallel algorithm.
  On the other hand, if the circuit is logspace-uniform, then so its the parallel algorithm.

  The reverse direction is similar, with the circuit having $N dot D$ nodes arranged in $D$ layers,
  and the $i$th node in the $t$th layer performs the computation of processor $i$ at time $t$.
  The role of interconnection network is played in the circuit wires.
]

==== P-completeness <p1c6_s7_2>

A major open question is whether every polynomial-time algorithm has an efficient parallel implementation,
or in other words, whether *P = NC*.
We believe that the answer is NO, thought we currently cannot even separate *PH* from $#strong[NC]^1$.
This motivates the theory of *P*-completeness,
which can be used to study which problems are likely to be efficiently parallelizable,
i.e., are in *NC* and which are not.

#definition[
  A language is *P*-completen if it is in *P* and every language in *P* is logspace-reducible to it
  (as per Definition 4.6).
]<p1c6_d10>

#theorem[
  If language $L$ is *P*-complete then:
  + $L in #strong[NC]$ iff *P = NC*.
  + $L in #strong[L]$ iff *P = L*.
    Where *L* is the set of languages decidable in logarithmic space, see Definition 4.5.
]<p1c6_t10>

The following is a fairly natural *P*-complete language.

#theorem[
  Let CIRCUIT-EVAL denote the language consisting of all pairs $chevron C, x chevron.r$
  where $C$ is an $n$-input single-output circuit and $x in {0,1}^n$ is such that $C(x) = 1$.
  Then CIRCUIT-EVAL is *P*-complete.
]<p1c6_t11>

#proof([(sketch) of @p1c6_t11])[
  The language is clearly in *P*.
  A logspace-reduction form any other language in *P* to this language is implicit in the proof of @p1c6_t3.
]

=== Circuits of exponential size <p1c6_s8>

Every language has circuits of size $O(2^n\/n)$, but finding these circuits may be difficult, sometimes even undecidable.
If we place a uniformity condition on the circuits, that is, require them to be efficiently computable,
then the circuit complexity of some languages could exceed $2^n$.
In fact it is possible to give alternative definitions of some familiar complexity classes,
analogous to the definition of *P* in @p1c6_t3.

#definition([DC-uniform])[
  Let ${cal(C)_n}_(n>=1)$ be a circuit family.
  We say that it is a Direct Connect uniform or DC uniform family if there is a polynomial-time algorithm that,
  given $chevron n, i chevron.r$, can compute in polynomial time the $i$th bit of,
  the adjacency matrix representation of, the circuit $C_n$.
  More precisely, a family ${C_n}_(n in NN)$ is DC uniform iff the functions SIZE, TYPE and EDGE
  defined in `@p1c6_s2_1` are computable in polynomial time.
]<p1c6_d11>

Note that the circuits may have exponential size, but they have a succinct representation in terms of a TM,
which can systematically generate any required vertex of the circuit in polynomial time.
Now we give another characterization of the class *PH*,
this time as languages computable by uniform circuit families of bounded depth.

#theorem[
  $L in "PH"$ iff $L$ can be computed by a DC uniform circuit family ${cal(C)_n}$ that satisfies the following:
  + That uses AND, OR, NOT gates.
  + That has size $2^n^O(1)$ and constant depth.
  + Its gates can have unbounded (exponential) fan-in.
  + Its NOT gates appear only at the input level, i.e.,
    they are only applied directly to the input and not to the result of any other gate.
]<p1c6_t12>

#proof([of @p1c6_t12])[TODO]

If we drop the restriction that the circuits have constant depth, then we obtain exactly *EXP*.
