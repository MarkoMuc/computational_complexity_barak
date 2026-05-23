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

== Chapter 3: Diagonalization

A basic goal of complexity theory is to prove that certain complexity classes are not the same.
To do so, we need to exhibit a machine in one class that differs from every machine in the other class
in the sense that their answers are different on at least one input.
This chapter describes *diagonalization*, the only general technique known for constructing such a machine.

#strong[Machines as string and the universal TM]

Diagonalization proofs use TMs represented as strings.
We already know that such a representation is effective in the sense there is a universal TM, that given any string $x$,
can simulate the machine represented by $x$ with a small overhead.
In this representation every string $x in {0,1}^*$ represents some TM $M_x$,
and every TM is represented by infinitely many strings.
We also use the notation $M_i, i in NN$,
for the machine represented by the string that is the binary expansion of the number $i$,
without the leading 1.

=== Time hierarchy theorem

The Time Hierarchy Theorem shows that allowing TMs more computation time strictly increases the set of languages
that they can decide.
Recall that for $f : NN -> NN, "DTIME"(f(n))$ is the set of languages decided by a TM running in time $O(f(n))$.

As usual, we restrict attention to time-constructible functions $f$,
which means that the mapping $x |-> f(|x|)$ can be computed in $O(f(n))$ time.

#theorem([Time Hierarchy Theorem])[
  If $f,g$ are time-constructible functions satisfying $f(n) log f(n) = o(g(n))$, then
  $ #strong[DTIME] (f(n)) subset.neq #strong[DTIME] (g(n)). $
]<c3_t1>

#proof([of @c3_t1])[
  We will prove the simpler statement DTIME$(n) subset.neq "DTIME" (n^1.5)$

  Consider the following TM $D$:
  On input $x$, run for $|x|^1.4$ steps the Universal TM $cal(U)$ of Theorem @p1c1_eff_tm to simulate the execution
  of $M_x$ on $x$. If UTM outputs some bit $b in {0,1}$ in this time, then output the opposite answer $1-b$.
  Else output 0.
  Here $M_x$ is represented by the string $x$.

  By definition, $D$ halts within $n^1.4$ steps and hence the language $L$ decided by $D$ is in $"DTIME"(n^1.5)$.
  We claim that $L in.not "DTIME"(n)$.
  For contradiction's sake, assume that there is some TM $M$ and constant $c$ such that TM $M$,
  given any input $x in {0,1}^*$, halts within $c|x|$ steps and outputs $D(x)$.

  The to simulate $M$ by UMT on every input $x$ is at most $c'c|x| log|x|$ for some number $c'$ that depends on
  the alphabet size and number of tapes and states of $M$ but is independent of $|x|$.
  There is some number $n_0$ such that $n^1.4 > c' c n log n$ for every $n >= n_0$.
  Let $x$ be a string representing the machine $M$ whose length is at least $n_0$
  (such a string exists since $M$ is representing by infinitely many strings).
  Then, $D(x)$ will obtain the output $b = M(x)$ within $|x|^1.4$ steps,
  but by definition of $D$, we have $D(x) = 1 - b != M(x)$. Thus we have derived a contradiction.

  The proof of @c3_t1 for general $f,g$ is similar and uses the observation that the slowdown in
  simulating a machine using $cal(U)$ is at most logarithmic.
]

=== Nondeterministic time hierarchy theorem

#theorem([Nondeterministic Time Hierarchy Theorem])[
  If $f,g$ are time-constructible functions satisfying $f(n+1) = o(g(n))$, then
  $ #strong[NTIME] (f(n)) subset.neq #strong[NTIME] (g(n)). $
]<c3_t2>

#proof([of @c3_t2])[
  We showcase the idea for $#strong[NTIME] (n) subset.neq #strong[NTIME] (n^1.5).$
  We cant just duplicate the proof of @c3_t1, since we need to flip the answer.
  In other words, to efficiently compute, given the description of an NDTM $M$ and input $x$,
  the value $1 - M(x)$.
  This is hard since as we discussed, $"NP" != "coNP"$, since we don't know how to just flip the answer.
  We do not expect that the complement of an NTIME$(n)$ language will be in NTIME$(n^1.5)$.

  The complement of every NTIME$(n)$ language is trivially decidable in exponential time (even deterministically)
  by examining all the possibilities for the machine's nondeterministic choices,
  but on first sight this seems to be completely irrelevant to proving
  $#strong[NTIME] (n) subset.neq #strong[NTIME] (n^1.5).$

  The key idea is lazy diagonalization, because the new machine $D$ is no hurry to diagonalize and
  only ensures that it flips the answer of each linear-time NDTM $M_i$ in only one string out of a sufficiently
  large (exponential) set of strings.

  Define the function $f: NN -> NN$ as follows: $f(1) = 2$ and if $f(i+1) = 2^f(i)^1.2$.
  Given $n$, it's not hard to find in $O(n^1.5)$ time the number $i$ such that $n$ is sandwiched
  between $f(i)$ and $f(i+1)$.
  Our diagonalization machine $D$ will try to flip the answer of $M_i$ on some input in the set
  ${1^n:f(i) < n <= f(i+1)}$. $D$ is defined as follows:

  On input $x, "if" x in.not 1^*, "reject".$ If $x = 1^n$, then compute $i$ such that $f(i) < n <= f(i+1)$ and
  1. If $f(i) < n < f(i+1)$ then simulate $M_i$ on input $1^(n+1)$ using nondeterminism in $n^1.1$
    time and output its answer. (If $M_i$ has not halted in this time, then halt and accept.)
  2. If $n = f(i+1)$, accept $1^n$ iff $M_i$ rejects $1^(f(i)+1)$ in $(f(i) + 1)^1.1$ time.

  Part 2 required going through all possible $2^(f(i)+1)^1.1$ branches of $M_i$ on input $1^(f(i)+1)$,
  but that is fine since the input size $f(i+1)$ is $2^(f_i)^1.2$. Hence the NDTM $D$ runs in $O(n^1.5)$ time.

  Let $L$ be the language decided by $D$. We claim that $L in.not "NTIME"(n)$.
  For contradiction sake suppose that $L$ is decided by an NDTM $M$ running in $c n$ steps (for some constant $c$).
  Since each NDTM is represented by infinitely many strings, we can find $i$ large enough such that $M = M_i$
  and on inputs of length $n >= f(i)$, $M_i$ can be simulated in less than $n^1.1$ steps.
  This means that two steps in the description of $D$ ensure, respectively, that
  $ 
    "If" f(i) < n < f(i+1), &"then" D(1^n) = M_i (1^(n+1))
  $<equation_p1>
  $
    "whereas" D(1^f(i+1)) != M_i (1^(f(i) + 1))
  $<equation_p2>
  By our assumption $M_i$ and $D$ agree on all inputs $1^n$ for $n$ in the semi-open interval $(f(i),f(i+1)]$.
  Together with @equation_p1, this implies that $D(1^(f+1)) = M_i (1^(f(i)+1))$, contradicting @equation_p2.
]

=== Ladner's Theorem: Existence of NP-intermediate problems

Every problem in NP is either in P- or NP-complete.
If P $!=$ NP then this conjecture is false, there is a language $L in "NP" \\ "P"$ that is not NP-complete.

#theorem([NP-intermediate languages])[
  Suppose that *P* $!=$ *NP*.
  Then there exists a language $L in #strong[NP] \\ #strong[P]$ that is not *NP*-complete.
]<c3_t3>

#proof([of @c3_t3])[
  For every function $H : NN -> NN$, we define the language $"SAT"_H$ to contain all length-$n$ satisfiable formuale
  that are padded with $n^H(n)$ 1's.
  That is, $"SAT"_H = {psi 0 1^n^H(n): psi in "SAT" "and" n = |psi|}.$

  We now define a function $H: NN->NN$ as follows:

  $H(n)$ is the smallest number $i < log log n$ such that for every $x in {0,1}^*$ with $|x| <= log n, M_i$
  outputs $"SAT"_H (x)$ within $i|x|^i$ steps.
  If there is no such number $i$ then $H(n) = log log n$.

  $H$ is well defined since $H(n)$ determines membership in $"SAT"_H$ of strings whose length is greater than $n$,
  and the definition of $H(n)$ only relies upon checking the status of strings of length at most $log n$.
  The definition of $H$ directly implies an $O(n^3)$-time recursive algorithm that computes $H(n)$ from $n$.
  We defined $H$ in this way to ensure the following claim.

  #claim[
    $"SAT"_H in "P"$ iff $H(n) = O(1)$, i.e., there's some $C$ such that $H(n) <= C$ for every $n$.
    Moreover, if $"SAT"_H in.not "P"$ then $H(n)$ tends to infinity with $n$.
  ]<c3_c1>

  #proof([of @c3_c1])[
    ($"SAT"_H in "P" => H(n) = O(1)$): Suppose there is a machine $M$ solving $"SAT"_H$ in at most $c n^c$ steps.
    Since $M$ is represented by infinitely many strings, there is a number $i >c$ such that $M = M_i$.
    The definition of $H(n)$ implies that for $n > 2^2^i, H(n) <= i.$
    Thus $H(n) = O(1)$.

    ($H(n) = O(1) => "SAT"_H in "P"$): If $H(n) = O(1)$ then $H$ can take only one finitely many values,
    and hence there exists an $i$ such that $H(n) = i$ for infinitely many $n$'s.
    But this implies that the TM $M_i$ solves $"SAT"_H$ in $i n^i$-time,
    otherwise, if there was an input $x$ on which $M_i$ fails to output the right answer within this bound,
    then for every $n > 2^|x|$ we would have $H(n) != i$.
    Note that this holds even if we only assumed that there's some constant $C$ such that $H(n) <= C$
    for infinitely many $n$'s, hence proving the moreover part of the claim.
  ]

  Using this claim we can show that if P $!=$ NP then $"SAT"_H$ is neither in P nor NP complete:
  - Suppose that $"SAT"_H in$ P: Then by the claim, $H(n) <= C$,
    implying that $"SAT"_H$ is simply SAT padded with at most a polynomial ($n^C$) number of $1$'s.
    But then a polynomial-time algorithm for $"SAT"_H$ can be used to solve SAT in polynomial time, implying that P = NP.
  - Suppose that $"SAT"_H$ is NP-complete: This means that there is a reduction $f$ from SAT to $"SAT"_H$ that
    runs in time $O(n^i)$ for some constant $i$. Since we concluded that $"SAT"_H$ is not in P,
    the claim above implies that $H(n)$ tends to infinity.
    Since the reduction works in $O(n^i)$ time only, for large enough $n$ it must map SAT instances of size $n$ to
    $"SAT"_H$ instances of size smaller than $n^H(n)$.
    Thus for large enough formulae $phi$, the reduction $f$ must map it to a string of the type
    $psi 0 1^H(|psi|)$ where $psi$ is smaller by some fixed polynomial factor, say, smaller than $root(3,n)$.
    But the existence of such a reduction yields a simply polynomial-time recursive algorithm for SAT,
    contradicting the assumption P $!=$ NP.
]

Though we proved the existence of some non-NP-complete language in NP,
the it does currently not yield a natural language.

==== Oracle machines and the limits of diagonalization <p1c3_s4>

Diagonalization is any technique that relies solely upon the following properties of Turing machines:
1. The existence of an effective representation of Turing machines by strings.
2. The ability of one TM to simulate any other without much overhead in running time or space.

Arguments using these properties treat the machines as black boxes, whose internal workings do not matter.
We will now show how to define *oracle Turing machines* that still satisfy these two properties.
Since one way to define them results in TMs for which P = NP and one where it doesn't,
we conclude that we need more properties to show if P = NP.

Oracle machines are TMs that are given to a black box (oracle) that can solve the decision problem
for some language $O subset.eq {0, 1}^*$.
The machine has a special oracle tape on which it can write a string $q in {0,1}^*$ and
in one step gets an answer to a query of the form "Is $q$ in $O$?"
This can be repeated arbitrarily often with different queries.
It $O$ is a difficult language (undecidable, or undecidable in polynomial time),
then this oracle gives an added power to the TM.

#definition([Oracle Turing Machines])[
  An oracle Turing machines is a special TM $M$ that has a special r/w tape we call $M$'s oracle tape and
  the special states $q_"query", q_"yes", q_"no"$.
  To execute $M$, we specify in addition to the input a language $O subset.eq {0,1}^*$ that is used as an oracle for $M$.
  Whenever $M$ enters the state $q_"query"$, the machine moves into the state $q_"yes"$ if $q in O$ and
  $q_"no"$ if $q in.not O$, where $q$ denotes the contents of the special oracle tape.

  Regardless of the choice of $O$, a membership query to $O$ counts only as a single computational step.
  If $M$ is an oracle machines, $O subset.eq {0,1}^*$ a language, and $x in {0,1}^*$,
  then we denote the output of $M$ on input $x$ and with oracle $O$ by $M^O (x)$.

  Nondeterministic oracle TMs are defined similarly.
]<c3_d1>

#definition[
  For every $O subset.not {0,1}^*, #strong[P]^O$ is the set containing every language that can be decided by
  a polynomial-time deterministic TMs with oracle access to $O$ and
  $#strong[NP]^O$ is the set of every language that can be decided by a polynomial-time nondeterministic TM
  with oracle access to $O$.
]<c3_d2>

#example[
  1. Let $overline("SAT")$ denote the language of unsatisfiable formulae.
    Then $overline("SAT") in "P"^"SAT"$.
    Indeed, given an oracle access to SAT, to decide whether a formula $phi$ is in $overline("SAT")$,
    a polynomial-time oracle TM can ask its oracle if $phi in "SAT"$, and then gives the opposite answer as its output.
  2. Let $O in "P"$. Then $P^O = P$.
    Indeed, allowing an oracle can only help compute more languages so $"P" subset.eq "P"^O$.
    If $O in "O"$m then it is redundant as an oracle, since we can transform any polynomial-time oracle TM using $O$
    into a standard TM by simply replacing each oracle call with the computation of $O$. Thus $"P"^O subset.eq "P"$.
  3. Let EXPCOM be the following language:
    $ {chevron M, x, 1^n chevron.r : M "outputs 1 on" x "within" 2^n "steps"}. $

    Then $"P"^"EXPCOM" = "NP"^"EXPCOM" = "EXP"$. Recall that $"EXP" = union_c "DTIME"(2^n^c)$.
    Clearly, an oracle to EXPCOM allows one to perform an exponential-time computation at the cost of one call,
    and so $"EXP" subset.eq "P"^"EXPCOM"$.
    On the other hand, if $M$ is a nondeterministic polynomial-time oracle TM,
    we can simulate its execution with a EXPCOM oracle in exponential time:
    Such time suffices both to enumerate all of $M$'s nondeterministic choices and to answer the EXPCOM oracle queries.
    Thus $"EXP" subset.eq "P"^"EXPCOM" subset.eq "NP"^"EXPCOM" subset.eq "EXP"$,
]

The key fact about oracle TMs is that regardless of what the oracle $O$ is,
the set of all TM's with access to $O$ satisfy Properties 1 and 2.
This is because we can represent TMs with oracle $O$ as strings,
and use this representation to simulate such TMs using a universal TM (that itself also has access to $O$).
Thus any result about TMs or complexity classes that uses only 1 and 2. property also holds for the set of all TMs
with oracle $O$.
Such results are called relativizing results.

The next theorem implies that whichever of P = NP or P $!=$ NP is true,
it cannot be a relativizing result.

#theorem([Baker, Gill, Solovay])[
  There exists oracles $A, B$ such that $#strong[P]^A = #strong[NP]^A$ and $#strong[P]^B != #strong[NP]^B$.
]<c3_t4>

#proof([of @c3_t4])[
  We set $A$ to be the language EXPCOM, implying that $#strong[P]^A = #strong[NP]^A = #strong[EXP]$.

  For any language $B$, let $U_B$ be the unary language $ U_B = {1^n: "some string length" n "is in" B}. $

  For every oracle B, the language $U_B$ is clearly in $#strong[NP]^B$,
  since a nondeterministic TM can make a nondeterministic guess for the string $x in {0,1}^n$ such that $x in B$.
  We now construct an oracle $B$ such that $U_B in.not #strong[P]^B$, implying that $#strong[P]^B != #strong[NP]^B$.
]

#strong[Construction of $B$]

For every $i$, we let $M_i$ be the OTM representation by the binary expansion of $i$.
We construct $B$ in stages, where stage $i$ ensures that $M_i^B$ does not decide $U_B$ in $2^n \/ 10$ time.
Initially we let $B$ be empty and gradually add strings to it.
Each stage determines the status of a finite number of strings (whether they will be in $B$).

*Stage $i$*: So far, we have declared whether or not a finite number of strings are in $B$.
Choose $n$ large enough so it exceeds the length of any such string, and run $M_i$ on input $1^n$ for $2^n \/10$ steps.
Whenever $M_i$ queries the oracle about strings whose status has been determined, we answer consistently.
When $M_i$ queries strings whose status is undetermined, we declare that the string is not in $B$.
After letting $M_i$ finish computing on $1^n$,
we now wish to ensure that the answer of $M_i$ on $1^n$ (whatever it was) is incorrect.
The main point is that we have only decided the fate of at most $2^n \/10$ strings in ${0, 1}^n$,
and all of them were decided to be not in $B$.
So if $M_i$ accepts $1^n$, we declare that all remaining strings of length $n$ are also not in $B$,
thus ensuring $1^n in.not U_B$.
Conversely, if $M_i$ rejects $1^n$ we pick any string $x$ of length $n$ that $M_i$ has not queried
(such a string exists because $M_i$ made at most $2^n \/10$ queries) and
declare that $x$ is in $B$, thus ensuring $1^n in B_u$.
In either case, the answer of $M_i$ is incorrect.
Since every polynomial $p(n)$ is smaller than $2^n \/10$ for large enough $n$,
and every TM $M$ is represented by infinitely many strings,
our construction will ensure that $M$ does not decide $U_B$.
Thus we have shown $U_B$ is not in $"P"^B$ (and in fact the same proof shows it is not in $"DTIME"^B(f (n))$
for every $f (n) = o(2^n )$).

Let us now answer the question "Can diagonalization or any simulation method resolve P vs NP?"
Answer: Possibly, but it has to use some fact about TMs that does not hold in presence of oracles,
i.e., a nonrelativizing fact.
Many results in complexity relativize, there are some exception such as IP = SPACE
and the PCP theorem.

#remark[
  Oracle TMs are widely useful.
  The oracle provided to a TM can also be a Boolean function, and not a language.
  This can be a general function $f:{0,1}^* -> {0,1}^*$.
  Generally OTM is a useful abstraction of an algorithm that uses another function as a black-box substitute,
  without caring how it is implemented.
]

===== TODO: Logical independence versus relativization

=== TODO: Exercises
