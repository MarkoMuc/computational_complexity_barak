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

== Chapter 4: Space complexity

Here we study the *memory requirements* of computational tasks.
To do this we define *space-bounded computation*,
which places limits on the number of tape cells a TM can use during its computation.

=== Definition of space-bounded computation

#definition([Space-bounded computation])[
  Let $S: NN -> NN$ and $L subset.eq {0,1}^*$.
  We say that $L in #strong[SPACE] (s(n))$ if there is a constant $c$
  and a TM $M$ deciding $L$ such at most $c dot s(n)$ locations on $M$'s work tapes (excluding the input tape)
  are ever visited by $M$'s head head during its computation on every input of length $n$.

  Similarly, we say that $L in #strong[NSPACE] (s(n))$ if there is an NDTM $M$ deciding $L$
  that never uses more than $c dot s(n)$ nonblank tape locations on length $n$ inputs,
  regardless of its nondeterministic choices.
]

None of the machines in this chapter use their output tapes,
so the space bound should be thought of as applying only to the work tape.
Like in time complexity we will restrict ourselves to space bounds $S : NN -> NN$
that are space-constructible by which we mean that there is a TM that computes $S(|x|)$
in $O(S(|x|))$ space given $x$ as an input.
If $S$ is space-constructible, then the machine knows the space bounds it is operating under.
All functions of interest are space-constructible.

Since the input and work tapes are separated, we also consider space-bounded machines with $S(n) < n$.
This does would not make sense in time complexity, since the TM couldn't read the input.
We require that $S(n) > log n$ since the work tape has length $n$,
and we would like the machines to at least remember the index of the cell of the input tape that it's currently reading.

$#strong[DTIME] (S(n) subset.eq #strong[SPACE] (S(n))$ since a TM can access only one tape cell per step.
But a $#strong[SPACE] (S(n))$ machine can run for much longer than $S(n)$ steps,
since space can be reused: A cell on the work tape can be overwritten an arbitrary number of times.
In fact, a space $S(n)$ machine can easily run for as much as $2^Omega(S(n))$ steps,
e.g. a machine that uses its work tape of size $S(n)$ to maintain a counter that it increments to from 1 to
$2^Omega(S(n))$.
This claim is tight, i.e. any languages in $#strong[SPACE] (S(n))$, even *NSPACE*$(S(n))$ is in *DTIME*$(S^O(S(n)))$.

Surprisingly the following theorem is the only relationship we know between the power of space and time bounded
computation.

#theorem[
  For every space constructible $S: NN -> NN$,
  $ #strong[DTIME] (S(n)) subset.eq #strong[SPACE] (S(n)) subset.eq #strong[NSPACE] (S(n))
  subset.eq #strong[DTIME] (2^O(S(n))) $
]<c4_t1>

#remark[
  Sometimes a space-bounded NDTM is defined with the additional restriction that it has to halt and
  produce an answer on every input regardless of the sequence of nondeterministic choices.
  However, if we focus on $#strong[NSPACE] (S(n))$ where $S(n)$ is space-constructible,
  this restriction is unnecessary since the NDTM can be easily modified to always halt:
  It simply keeps a counter and halts if the computation runs for more than $2^(c S(n))$ steps for some
  suitable constant $c$.
]

==== Configuration graphs <p1c4_s1_1>

To prove @c4_t1 we use the notion of a *configuration graph* of a Turing machine.
Let $M$ be a (D or ND)TM.
A *configuration* of a TM $M$ consists of the contents of all nonblank entries of $M$'s tapes,
along with its state and head position, at a particular point in execution.
For every space $S(n)$ TM $M$ and input $x in {0,1}^*$, the *configuration graph* of $M$ on input $x$,
denoted $G_(M,x)$, is a direction graph whose nodes correspond to all possible configurations of $M$
where the input contains the value $x$ and the work tapes have at most $S(|x|)$ nonblank cells.
The graph has a directed edge from a configuration $C$ to a configuration $C'$ if $C'$ can be reached from $C$ in
one step according to $M$'s transition function.
If $M$ is deterministic then the graph has out-degree at most one, if NDTM then at most two.
By modified $M$ to erase all its work tapes before halting,
we can assume that there is only a single configuration $C_"accept"$ on which $M$ halts and outputs 1.
That means that $M$ accepts the input $x$ iff there exists a directed path in $G_(M,x)$ from $C_"start"$
to $C_"accept"$.

#claim[
  Let $G_(M,x)$ be the configuration graph of a space-$S(n)$ machine $M$ on some input $x$ of length $n$.
  Then:
  1. Every vertex in $G_(M,x)$ can be described using $c S(n)$ bits for some constant $c$,
    depending on $M$'s alphabet size and number of tapes,
    and in particular, $G_(M,x)$ has at most $2^(c S(n)$ nodes.
  2. There is an $O(S(n))$-size CNF formula $phi_(M,x)$ such that for every two strings $C, C'$,
    $phi_(M,x) (C, C') = 1$ iff $C$ and $C'$ encode two neighboring configuration in $G_(M,x)$.
]<c4_c1>

#proof([of @c4_c1])[
  Part 1 follows from the definition of a configuration graph.
  Consists of the current state and symbol, encoding the sequence of the nonblank cells and
  marking the current locations of the heads.

  Part 2 follows using similar ideas as in the proof of the Cook-Levin Theorem.
  There we showed that deciding if two configurations are neighboring can be expressed as the AND of many checks,
  each depending on only a constant number of bits, and such checks can be expressed by a constant-sized CNF formulas.
  The number of variables is proportional to the workspace.
]

Now we can prove @c4_t1.

#proof([of @c4_t1])[
  Clearly $#strong[DTIME] (S(n)) subset.eq #strong[SPACE] (S(n)) subset.eq #strong[NSPACE] (S(n))$,
  so we just need to show that $#strong[NSPACE] (S(n)) subset.eq #strong[DTIME] (2^O(S(n)))$.
  By enumerating over all possible configurations, we can construct the graph $G_(M,x)$ in $2^O(S(n))$-time and
  check whether $C_"start"$ is connected to $C_"accept"$ in $G_(M,x)$ using the standard (linear in size of the graph)
  BFS algorithm for connectivity.
]

==== Some space complexity classes

#definition[
  $ #strong[PSPACE] = union_(c>0) #strong[SPACE] (n^c) $
  $ #strong[NPSPACE] = union_(c>0) #strong[NSPACE] (n^c) $
  $ #strong[L] = #strong[SPACE] (log n) $
  $ #strong[NL] = #strong[NSPACE] (log n) $
]<c4_d1>

We can think of *PSPACE* and *NPSPACE* as the space analogs of the time complexity classes *P* and *NP*, respectively.
Since time bounds shorter than the input length don't make much sense, there are no time analogs for *L* or *NL*.

#example[
  We show how 3SAT $in$ PSPACE by describing a TM that decides 3SAT in linear space.
  The machine uses the linear space to cycle through all $2^k$ assignments in order,
  where $k$ is the number of variables.
  Once an assignment is checked it can be erased from the tape.
  Similar idea of recycling applies to any *NP* language,
  so in fact $#strong[NP] subset.eq #strong[PSPACE].$
]

#example[
  Using the grade school method for arithmetic and the fact that a logspace machine has enough
  space to keep a counter up to $n$, it is easily checked that the following languages are in *L*:
  $ "EVEN" = {x: x "has an even number of 1's"} $
  $ "MULT" = {(corner.b n corner.b.r, corner.b m corner.b.r, corner.b n m corner.b.r): n in NN} $
]

It seems difficult to conceive of any complicated computations apart from elementary arithmetic
that use only $O(log n)$ space.
Nevertheless, we currently cannot even say that $"3SAT" in.not L$.
In other words, it is open whether NP $!=$ L.
Space-bounds computations with space $S(n) << n$ seem relevant to computational problems such as web crawling.
The WWW can be seen as a directed graph, whose nodes are pages and edges are links.
Web crawlers seek to explore such graphs.
The following problem is natural in this context:
$ "PATH" = {chevron G,s,t chevron.r: G "is a directed graph in which there is a path from" s "to" t}. $

We show that $"PATH" in #strong[NL]$.
If there is a path from $s$ to $t$, then there is one of length at most $n$.
Thus a ND machine can take a ND walk starting at $s$, always keep track of the index of the current vertex,
and using ND to select a neighbor of this vertex to go to next.
The machine accepts iff the walk ends at $t$ in at most $n$ steps, where $n$ is the number of nodes.
If $n$ steps have been made and we haven't reached $t$, the machine rejects.
The work tape only needs to hold $O(log n)$ bits of information at any step,
namely, the number of steps that the walk has run for, and the identity of the current vertex.

Is PATH in *L* as well? This is an open problem, equivalent to "is *L* = *NL*".
Thus PATH captures the essence of NL, we will show that it is *NL*-complete.
Surprisingly restricting the graph to undirected paths results in PATH $in$ L.

==== Space Hierarchy Theorem

#theorem([Space Hierarchy Theorem])[
  If $f,q$ are space-constructible functions satisfying $f(n) = o(g(n))$, then
  $ #strong[SPACE] (f(n)) subset.neq #strong[SPACE] (g(n)). $
]<c4_t2>

The proof is analogous to the proof of the Time Hierarchy Theorem except that one can have a universal TM using
only a constant factor of space overhead, and hence we don't need the logarithmic term of the theorem.

=== PSPACE completeness <p1c4_s2>

We do not know if *P* = *PSPACE*.
Indeed, since $#strong[NP] subset.eq #strong[PSPACE], #strong[P] = #strong[PSPACE]$ implies *P* = *NP*.
Recall $L <=_p L'$ if $L$ is polynomial-time reducible to $L'$.

#definition[
  A languages $L'$ is *PSPACE*-hard if for every $L in #strong[PSPACE], L <=_p L'$.
  If in addition $L in #strong[PSPACE]$ then $L'$ is *PSPACE*-complete.
]<c4_d2>

We can see that any *PSPACE*-complete languages is in *P* then so is every other languages in *PSPACE*.
Using the contrapositive, if PSPACE $!=$ P then a PSPACE-complete languages is not in P.
Intuitively speaking, PSPACE-complete languages is the most difficult problem of PSPACE.
The following language can be easily shown to be PSPACE-complete:
$ "SPACETMSAT" = { chevron M, w, 1^n chevron.r : "DTM" M "accepts" w "in space" n } $

Now we show another PSPACE-complete problem that is more interesting.
It uses the following notion.

#definition([Quantified Boolean Formula])[
  A *quantified Boolean formula* QBF is a formula of the from $Q_1x_1Q_2x_2 ... Q_n x_n phi(x_1,...,x_n)$
  where each $Q_i$ is one of the two quantifier $forall, exists$, $x_1, ..., x_n$ range over ${0,1}$,
  and $phi$ is a plain (unquantified) Boolean formula.
  The quantifiers $forall$ and $exists$ have their standard meanings.
]<c4_d3>

This definition restricts the attention to quantified Boolean formulae in *prenex normal form*,
i.e., all quantifiers appear all the way to the left.
We can transform any quantified formula into an equivalent formula in prenex form in polynomial-time
using identities such as $not forall x psi(x) = exists x not psi(x)$ and
$tau or exists x phi(x) = exists x psi or phi (x)$ where $tau$ does not contain $x$.
We do not require $phi$ in CNF or 3CNF form.
However this choice is also not important.

Since all the variables of a QBF are bound by some quantifier,
the QBF is always either true or false.

#example[
  Consider the formula $forall x exists y (overline(x) and overline(y)) or (x and y)$
  where $forall$ and $exists$ quantify over the universe ${0, 1}$.

  Some reflection shows that this is saying "for every $x in {0, 1}$ there is a $y in {0, 1}$ that is equal to $x$,"
  which we can also informally represent as $forall x exists y (x = y)$.
  This formula is true.
  (The symbols $=$ and $!= $ are not logical symbols per se,
  but are used as informal shorthand to make the formula more readable).
  However, switching the second quantifier to $forall$ gives
  $forall x forall y (x and y) or (overline(x) and overline(y))$, which is false.
]

#example[
  Recall that the SAT problem is to decide,
  given a Boolean formula $phi$ that has $n$ free variables $x_1, dots, x_n$,
  whether or not $phi$ has a satisfying assignment $x_1, dots, x_n in {0, 1}^n$ such that $phi(x_1, dots, x_n)$ is true.
  An equivalent way to phrase this problem is to ask whether the quantified Boolean formula
  $psi = exists x_1, dots, x_n phi(x_1, dots, x_n)$ is true.
  You should also verify that the negation of the formula $Q_1 x_1 dots Q_n x_n phi(x_1, dots, x_n)$ is the same as
  $Q'_1 x_1 dots Q'_n x_n not phi(x_1, dots, x_n)$, where $Q'_i$ is $exists$ if $Q_i$ was $forall$ and vice versa.
  The switch of $exists$ to $forall$ in case of SAT gives instances of TAUTOLOGY,
  the coNP-complete language we encountered in Chapter 2.
]

We define the language TQBF to be the set of quantified Boolean formulae that are true.

#theorem[
  TQBF is *PSPACE*-complete.
]<c4_t3>

#proof[TODO]

==== Savitch's Theorem

Since @c4_t3 uses a configuration graph, but does not require to have out-degree one,
it actually yields a stronger statement: That TBQF is not just hard for *PSPACE* but in fact even for *NPSPACE*!
Since TBQF $in$ *PSPACE*, this implies that *PSPACE* = *NSPACE*.
This result is quite surprising, since this doesn't seem to hold for the corresponding classes for time.
Using the same ideas one can obtain the following theorem:

#theorem([Savitch's Theorem])[
  For any space-constructible $S : NN -> NN$ with $S(n) >= log n$,
  $#strong[NSPACE] (S(n)) subset.eq #strong[SPACE] (S(n)^2).$
]<c4_t4>

#proof[TODO]

We remark that the running time of the algorithm obtained from the proof of @c4_t4 can be as high as $2^Omega(s(n)^2)$.
This is in contrast with the upper bound of $2^O(s(n))$ (for a different algorithm) given in @c4_t1.

==== The essence of PSPACE: Optimum strategies for game playing

In NP-complete problems getting a yes means that it has a short certificate.
In PSPACE-complete problems this feature seems to be that of a winning strategy for a two-player game with perfect
information.
The first player has a winning strategy iff there is a first move for player 1 such that for every possible first move
of player 2 there is a second move of player 1 such that ... (etc.) such that at the end player 1 wins.
This requires searching the tree of all possible moves.
The crucial remark is that there is a lack of a short certificate, the only certificate is the winning strategy itself.

The use of quantifiers in the definition of a winning strategy motivates us to invent the following game.

#example([The QBF game])[
  The "board" for the QBF game is a Boolean formula $phi$ whose free variables are $x_1, x_2, dots, x_(2n)$.
  The two players alternately make moves, which involve picking values for $x_1, x_2, dots,$ in order.
  Thus player 1 will pick values for the odd-numbered variables $x_1, x_3, x_5, dots$ (in that order),
  and player 2 will pick values for the even-numbered variables $x_2, x_4, x_6, dots$.
  We say player 1 wins iff at the end $phi(x_1, x_2, dots, x_(2n))$ is true.

  In order for player 1 to have a winning strategy he must have a way to win for all possible sequences of moves
  by player 2, namely, if $ exists x_1 forall x_2 exists x_3 forall x_4 dots forall x_(2n) phi(x_1, x_2, dots, x_(2n)), $
  which is just saying that this quantified Boolean formula is true.

  Thus deciding whether player 1 has a winning strategy for a given board in the QBF game is PSPACE-complete.
]

For most common games, determining which player has a winning strategy in the $n times n$ version is PSPACE-complete.
Thus if NP $!=$ PSPACE, then there is no short certificate for that either player has the winning strategy.

=== NL completeness

Now lets consider problems that are complete in *NL* (nondeterministic logarithmic space computation).

What kind of reduction should we use?
We need to keep in mind the complexity phenomena we seek to understand.
In this case the complexity question is whether or not *NL* = *L*.
We cannot use the polynomial-time reduction since $"L" subset.eq "NL" subset.eq "P"$
The reduction should be no more powerful than the weaker class *L*.
We will use logspace reductions, which are computed by a deterministic TM running in logarithmic space.
We need to tackle the issue of a logspace machine not having enough memory to even be able to write down its output.
The way out is to require that the reduction should be able to compute any desired bit of the output in logarithmic space.
In other words, the reduction $f$ is *implicitly computable* in logarithmic spcae,
in the sense that there is an $O(log|x|)$-space machine that on input $chevron x, i chevron.r$ outputs $f(x)_i$,
provided that $i <= |f(x)|$.

#definition([Logspace reduction and NL-completeness])[
  A function $f:{0,1}^* -> {0,1}^*$ is implicitly logspace computable, if $f$ is polynomially bounded,
  i.e., there's some $c$ such that $|f(x)| <= |x|^c$ for every $x in {0,1}^*$
  and the languages $L_f = {chevron x, i chevron.r | f(x)_i = 1}$ and
  $L_f' = {chevron x, i chevron.r | i <= |f(x)|}$ are in *L*.

  A language $B$ is logspace reducible to language $C$, denoted $B <=_l C$,
  if there is a function $f:{0,1}^* -> {0,1}^*$ that is implicitly logspace computable and
  $x in B$ iff $f(x) in C$ for every $x in {0,1}^*$.

  We say that $C$ is *NL*-complete if it is in *NL* and for every $B in #strong[NL], B <=_l C$.
]

Another way to think of logspace reductions is to imagine that the reduction is given a separate write-once output tape,
one which it can either write a bit or more to the right but never move left or read the bits it wrote down previously.

The next lemma shows that logspace reducibility satisfies the usual properties one expects.
It also implies that an *NL*-complete language is in *L* iff *NL*=*L*.

#lemma[
  1. If $B <=_l C$ and $C <=_l D$ then $B <=_l D$.
  2. If $B <=_l C$ and $C in #strong[L]$ then $B in #strong[L]$.
]<c4_l1>

#proof[TODO]

#theorem[
  PATH is *NL*-complete.
]<c4_t5>

#proof[TODO]

==== Certificate definition of NL: Read-once certificates

We wish to define *NL* using certificates instead of nondeterministic TMs.
This was already shown in Chapter 2 and the definition of *NP*.

There is one issue, the certificate may be polynomially long,
so a logspace machine may not have the space to store it.
Thus we assume that the logspace machine is supplied with a read once separate tape containing the certificate.
At each step, the machine's head can either stay on that cell of the tape or move to the right.
It's easily seen that the following is an alternative definition of NL,
since read-once access to bits in a certificate is just an alternative way to view nondeterministic choices
during a computation.

#definition([NL-alternative definition])[
  A language $L$ is in NL if there exists a deterministic TM $M$ called the *verifier*
  with an addition special read-once input tape, and a polynomial $p : NN->NN$ such that for every $x in {0,1}^*$,
  $ x in L <=> exists u in {0,1}^p(|x|) "s.t." M(x,u) = 1, $

  where by $M(x,u)$ we denote the output of $M$ where $x$ is placed on its input tape and
  $u$ is placed on its special read-once tape, and $M$ uses at most $O(log|x|)$ space on its read-write tapes
  for every input $x$.
]<c4_d4>

If we remove the read-once restriction on @c4_d4 the class changes from *NL* to *NP*.

==== NL = coNL

Analogously to *coNP*, we define *coNL* as the set of languages that are complements of *NL* languages.
A simple example of such a language is $overline("PATH")$.
A decision procedure for this language must access the tuple $chevron G, s, t chevron.r$ where
there is no path from $s$ to $t$ in the graph.
It is easy to see that $overline("PATH")$ is not only in *coNL* but is in fact *coNL*-complete,
which means every *coNL* language is logspace reducible to it.
Since there is no natural certificate for the nonexistence of a path from $s$ to $t$,
it was thought that $overline("PATH") in.not #strong[NL]$.
This was proven wrong with the following theorem.

#theorem([Immerman-Szelepcsényi Theorem])[
  $overline("PATH") in #strong[NL].$
]<c4_t6>

#proof[TODO]

Using the notion of the configuration graph we can modify the proof of @c4_t6 to prove the following.

#corollary[
  For every space consider $S(n) > log n, #strong[NSPACE] (S(n)) = #strong[coNSPACE] (S(n)).$
]<c4_cor1>

#strong[Our understanding of space-bounded complexity]

The following is our understanding of the relations between the variables space-bounded
and time-bounded complexity classes:
$ #strong[L] subset.eq #strong[NL] subset.eq #strong[P] subset.eq #strong[NP] subset.eq #strong[PSPACE]
  subset.eq #strong[EXP]. $

Since the hierarchy theorems imply that
$#strong[L] subset.neq  #strong[PSPACE] "and" #strong[P] subset.neq #strong[EXP]$,
we know that at least some of these inclusions are strict, but we don't know which ones.
Most researchers believe all of the inclusions are strict.

=== TODO: Exercises
