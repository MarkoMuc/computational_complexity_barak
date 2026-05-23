#import "@preview/ctheorems:1.1.3": *
#show: thmrules

#let remark = thmbox("remark", "Remark", fill: rgb("#f7fdb7"))
#let claim = thmbox("claim", "Claim")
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

== Chapter 1: The computational model -- and why it doesn't matter

The problem of mathematically modeling computation (in all of its forms) seems insurmountable.
The problem is even further exacerbated since we are also interested in #emph[computational efficiency].
At first glance it seems like we need to be very careful about our choice of the computational model,
when performing analysis.

Surprisingly enough there is a simple mathematical model that suffices for studying many questions about
computation and its efficiency: the #emph[Turing machine].
The Turing machine is capable of #emph[simulating] all physically realizable computational methods with little loss
of efficiency.

Thus the set of efficiency solvable computational tasks is at least as large for the Turing machine
as for any other method if computation (at least the physically realizable ones).

=== Modeling computation: what you really need to know

An informal definition of the Turing machine model goes as follows.
Let $f$ be a function that takes a string of bits (i.e., a member of the set ${0,1}^*$) and outputs either $0$ or $1$.
An #emph[algorithm] for computing $f$ is a set of mechanical rules,
such that by following them we can compute $f(x)$ given any input $x in {0,1}^*$.
The set of rules being followed is fixed (i.e. the same rules must work for all possible inputs)
though each rule in this set may be applied arbitrarily many times.
Each rule involves one or more of the following elementary operations:
+ Read a bit of the input.
+ Read a bit (or possibly a symbol from a slightly larger alphabet, say a digit in the set ${0, ..., 9}$)
  from the scratch pad or working space we allow the algorithm to use.

Based on the values read,
+ Write a bit/symbol to the scratch pad.
+ Either stop and output 0 or 1, or choose a new rule from the set that will be applied next.

Finally, the #emph[running time] is the number of these basic operations performed.
We measure it in asymptotic terms, so we can say a machine runs in time $T(n)$ if it performs at most $T(n)$ basic
operations time on inputs of length $n$.
The following are simple facts about this model:
+ The model is robust to almost any tweak in the definition such as changing the alphabet from ${0, ..., 9}$ to ${0,1}$,
  or allowing multiple scratchpads, and so on.
  The most basic version of the model can simulate the most complicated version with at most polynomial (quadratic)
  slowdown. Thus $t$ steps on the complicated model can be simulated in $O(t^c)$ steps on the weaker model
  where $c$ is a constant depending only on the two models.
+ An algorithm (i.e. a machine) can be represented as a bit string once we decide on some canonical encoding.
  Thus an algorithm/machine can be viewed as a possible input to another algorithm.
  This makes the boundary between #emph[input, software, and hardware] very fluid.
  We denote by $M_alpha$ as the machine whose representation as a bit string is $alpha$.
+ There is a #emph[universal] Turing machine $cal(U)$ that can simulate any other Turing machine
  given its bit representation.
  Given a pair of bit strings $(x, alpha)$ as input, this machines simulates the behavior of $M_alpha$ on input $x$.
  This simulation is efficient: If the running time of $M_alpha$ was $T(|x|)$,
  then the running time of $cal(U)$ is $O(T(|x|) log T(|x|)).$
+ The previous facts can be used to prove the existence of functions that are not computable by any Turing machine.
  Uncomputability has an intimate connection to Godel's famous Incompleteness Theorem.

=== The Turing machine

The $k$-tape Turing machine (TM) concretely realizes the above informal notion in the following easy way @p1c1_tm.

#figure(
  image("../res/turing1.png", width:80%,fit:"contain"),
  caption: [
    Snapshot of the execution of a three-tape Turing machine M with an input tape, a work tape and an output tape
  ],
)<p1c1_tm>

#strong[Scratch pad]

The scratch pad consists of $k$ tapes.
A #emph[tape] is an infinite
#footnote[Since in complexity theory we work with finite time and space complexity,
the infinite part is not an issue.] one-directional line of cells,
each of which can hold a symbol from a finite set $Gamma$ called the #emph[alphabet] of the machine.
Each tape is equipped with a #emph[tape head] that can read/write symbols to the tape one cell at a time.
The machine's computation is divided into discrete time steps, and the head can move one cell right/left each step.

The first tape is the #emph[input tape], the head can only read symbols from it.
The $k-1$ read-write tapes are called #emph[work tapes], the last one of them is the #emph[output tape] of the machine.
The final answers is written on the output tape before halting its computation.

There are also variants of Turing machine with #emph[random access memory],
it turns out their computation powers are equivalent to standard Turing machines.

#strong[Finite set of operations/rules]

The machine has a finite set of #emph[states], denoted $Q$.
The machine contains a register that can hold a single element of $Q$, this is the state of the machine at that instant.
This state determines its action at next computational step, which consists of:
+ Read the symbols in the cells directly under the $k$ heads.
+ For the $k -1 $ read-write tapes, replace each symbol with a new symbol (or the same one).
+ Change its register to container another state from the set $Q$ (or the same state).
+ Move each head one cell to the left or right or stay in place.

Turing machines should be thought of as a formal way to describe algorithms.

#definition([Turning machine:])[
  Formally, a TM $M$ is described by a tuple $(Gamma, Q, delta)$ containing:
  - A finite set $Gamma$ of the symbols that $M$'s tapes can contain.
    We assume that $Gamma$ contains a designated "blank" symbol, denoted as $square$.
    A designated "start" symbol, denoted $triangle.r$,
    and the numbers $0$ and $1$. We call $Gamma$ the *alphabet* of $M$.
  - A finite set $Q$ of possible states $M$'s register can be in.
    We assume that $Q$ contains a designated start state, denoted $q_"start"$, and a designated halt state,
    denoted $q_"halt"$.
  - A function $delta: Q times Gamma^k -> Q times Gamma^(k-1) times {L, S, R}^k$, where $k >= 2$,
    describing the rules of $M$ use in performing each step.
    This function is called the *transition function* of $M$.
    The $Gamma^k-1$ is due to the first tape being read only.
]

All tapes except for the input are initialized in their first location to the *start* symbol,
and in all other locations to the *blank* symbol.
The input tape contains initially the start symbol, a finite nonblank string $x$,
and the blank symbol on the rest of its cells.
All heads start at the left ends of the tapes and the machines in the special starting state $q_"start"$.
This is called the *start configuration* of $M$ on input $x$.

Once the machine is in the special halting state $q_"halt"$,
the transition function $delta$ does not allow it to further modify the tape or change the states.
Thus the machine is *halted*.

In complexity theory we are interested in machines that halt for every input in a finite number of steps.

Fully specifying a Turing machine is tedious and not always informative.

==== The expressive power of Turing machines

You can translate a program in your favorite programming language into a Turing machine
(and vice versa for most languages).

#example([Simulating a programming language using Turing machines])[
  We give a hand-wavy proof that for any program written in languages such as C or Java,
  there is an equivalent Turing machine.

  First recall that programs in these programming languages can be translated (compiled) into an
  equivalent *machine language* program.
  This is a sequence of instructions, each of one of a few simple types, for example:
  - Read from memory into one of a finite number of registers.
  - Write a register's contents to memory.
  - Add the contents of two registers and store the result in a third.
  - Perform the same for multiplication.

  All of these operations can be simulated with a Turing machine.
  The memory and registers can be implemented using the machine's tapes,
  while the instructions can be encoded by the machine's transition function.

  To simulate the computer's memory, a two-tape TM can use one tape for the simulated memory and the other tape to do
  binary-to-unary conversion that allows it,
  for a number $i$ in binary representation, to read or modify the $i$th location of its first tape.
]

=== Efficiency and running time

Since every nontrivial computational task requires at least reading the entire input,
we count the number of basic steps as #emph[a function of the input length.]

#definition([Computing a function and running time])[

  Let $f: {0,1}^* -> {0,1}^*$ and let $T: NN -> NN$ be some functions,
  and let $M$ be a Turing machine.
  We say that $M$ *computes* $f$ if for every $x in {0,1}^*$, whenever $M$ is initialized to the start configuration
  on input $x$, then it halts with $f(x)$ written on its output tape.
  We say $M$ computes $f$ in $T(n)$-time #footnote[Formally we should write $T$-time]
  if its computation on every input $x$ requires at most $T(|x|)$ steps.
]

#example([Running time of TM for palindrome recognition])[

  TM for palindrome passes once through input $|x|$ to copy it,
  then goes back to the start on the input head meaning $|x|$,
  and finished by checking $|x|$ symbols. Thus the TM runs in $3n$ time.
]

#strong[Time-constructible functions]

A function $T: NN -> NN$ is #emph[time constructible] if $T(n) >= n$ and
there is a TM $M$ that computes function $x |-> corner.b.l T(|x|) corner.b.r$ in time $T(n)$.
As usual, $corner.b.l T(|x|) corner.b.r$ denotes the binary representation of the number $T(|x|)$.

Examples of time constructible functions are $n log n, n^2, 2^n$.
We will restrict our attention to time constructible functions with time bounds of this form.
Allowing time bounds that are not time constructible can be lead to anomalous results.
The restriction $T(n) >= n$ is to allow the algorithm time to read its input.

#remark[What exactly is a non time constructible function. Look into it.]

==== Robustness of our definition

We have shown that various models of TM can simulate each other,
but have yet to show that they can do it efficiently enough.
This will lead to the result that the exact model is unimportant,
if we are willing to ignore polynomial factors in the running time.

Variations on the model studies include restricting the alphabet $Gamma$ to be ${0,1,square, triangle.r}$,
restring the machine to a single tape,
allowing the tapes to be infinite in both directions, etc.

#claim([Alphabet change])[
  For every $f: {0,1}^* -> {0,1}$ and time-constructible $T: NN -> NN$,
  if $f$ is computable in time $T(n)$ by a TM $M$ using alphabet $Gamma$,
  then it is computable in time $4 log |Gamma| T(n)$ by a TM $M$ using the alphabet ${0,1,square,triangle.r}$.
]<p1c1_claim1>

#proof([of @p1c1_claim1])[
  Let $M$ be a TM with alphabet $Gamma$, $k$ tapes and state set $Q$ that computes function $f$ in $T(n)$ time.
  We describe an equivalent TM $tilde(M)$ computing $f$ with alphabet ${0,1,square,triangle.r}$, k tapes and set $Q'$.

  The idea behind the transformation is as follows: One can encode any member of $Gamma$ using $log|Gamma|$ bits.
  Thus, each of $tilde(M)$ work tapes will simply encode one of $M$'s tapes:
  For every cell in $M$'s tape we will have $log|Gamma|$ cells in the corresponding tape of $tilde(M)$.

  To simulate one step of $M$, the machine $tilde(M)$ will:
  + Use $log|Gamma|$ steps to read each tape the $log|Gamma|$ bits encoding a symbol of $Gamma$.
  + Use its state register to store the symbols read.
  + Use $M$'s transition function to compute the symbols $M$ writes and $M$'s new state given this information.
  + Store this information in its register.
  + Use $log|Gamma|$ steps to write the encodings of these symbols on its tapes.

  This can be carried out if $tilde(M)$ has access to registers that can store $M$'s state,
  $k$ symbols in $Gamma$, and a counter from $1$ to $log |Gamma|$.

  Thus, there is such machine $tilde(M)$ utilizing no more than $c |Q| |Gamma|^(k+1)$ states for some absolute constant $c$.

  (In general, we can always simulate several registers using one register with a larger state space,
  e.g.: We can simulate three registers taking values in the sets $A$, $B$ and $C$, respectively,
  with one register taking a value in the set $A times B times C$, which is of size $|A| |B| |C|$).

  This arises from the fact that $tilde(M)$ needs to know in which state $q in Q$ the original machine is in.
  It needs to buffer $k$ symbols it is currently reading from $k$ tapes.
  Each tape has alphabet the size of $|Gamma|$, there are thus $|Gamma|^k$ combinations of symbols under the heads.
  Since $tilde(M)$ simulates each cell of $M$ with $ceil(log|Gamma|)$ bits,
  it needs a counter to track which bit is it currently reading/writing within the block.
  The required state set is as such $Q' = Q times Gamma^k gamma {1,...,log|Gamma|}$,
  and the number of states is $|Q| dot |Gamma|^k dot log |Gamma|$ and since $log |Gamma| <= |Gamma|$,
  we can set the upper bound to $c |Q| |Gamma|^(k+1)$, where $c$ accounts for implementation specific details,
  such as moving the heads etc.

  It is not hard to see that for every input $x in {0,1}^n$,
  if on input $x$ the TM $M$ outputs $f(x)$ within $T(n)$ steps,
  then $tilde(M)$ will output the same value within less than $4 log|Gamma|T(n)$ steps.
  The $4$ stems from the fact we seek and read the encoded block which is $2$ passes of $log|Gamma|$
  and then seek and write the encoded block again doing 2 passes of $log|Gamma|$.
]<proof_claim1>

Now lets restrict to a *single read write tape*, this at most squares the running time.

#claim([Single tape])[
  Define a single tape Turing machine to be a TM that has only one read-write tape,
  that is used as input, work, and output tape.
  For every $f: {0,1}^* -> {0,1}$ and time-constructible $T: NN -> NN$,
  if $f$ is computable in time $T(n)$ by a TM $M$ using $k$ tapes,
  the it is computable in time $5k T(n)^2$ by a single-tape TM $M$.
]<p1c1_claim2>

#proof([of @p1c1_claim2])[
  The TM $tilde(M)$ encodes $k$ tapes of $M$ on a single tape by using locations $1, k+1, 2k+1, ...$
  to encode the first tape, locations $2, k+1, 2k+2, ...$ for the second tape and so on.

  For every symbol $a$ in $M$'s alphabet, $tilde(M)$ will contain both the symbol $a$ and the symbol $hat(a)$.
  In the encoding of each tape, exactly one symbol will be of the hat $hat(space)$ type,
  indicating that the corresponding head of $M$ is positioned in that location.
  $tilde(M)$ will not touch the first $n+1$ locations of its tape (where the input is located),
  but rather start by taking $O(n^2)$ steps to copy the input bit by bit into the rest of the tape,
  while encoding it in the above way.

  To simulate one step of $M$, the machine $tilde(M)$ makes two sweeps of its work tapes:
  First it sweeps the tape in the left-to-right direction and records to its register the $k$ symbols
  that are marked by a hat.
  Then $tilde(M)$ uses $M$'s transition function to determine the new state, symbols, and head movements and
  sweeps the tape back in the right-to-left direction to update the encoding accordingly.
  Clearly, $tilde(M)$ will have the same output as $M$.
  Also since on $n$-length inputs $M$ never reaches more than location $T(n)$ of any of its tapes,
  $tilde(M)$ will never need to reach more than location $2n + k T(n) <= (k+2) T(n)$ of its work tape,
  meaning that for each of the at most $T(n)$ steps of $M$, $tilde(M)$ performs at most $5 dot k dot T(n)$ work.

  Sweeping back and forth requires about $4 dot k dot T(n)$ steps,
  and some additional steps may be needed for updating head movement and book keeping.
]

#remark([Oblivious Turing machines])[
  One can ensure that the proof of @p1c1_claim2 yields a TM $tilde(M)$ with the following property:

  Its head movements do not depend on the input but only depend on the input length.
  That is, every input $x in {0,1}^*$ and $i in NN$,
  the location of each of $M$'s heads at the $i$th step of execution on input $x$ is only a function of $|x|$ and $i$.

  A machine with this property is *oblivious*, and the fact that every TM can be simulated by an oblivious TM
  will simplify some proofs later on.
]<p1c1_r1>

#claim([Bidirectional (infinite) Turing machine])[
  Define a bidirectional TM to be a TM whose tapes are infinite in both directions.
  For every $f:{0,1}^* -> {0,1}*$ and time-constructible $T:NN -> NN$,
  if $f$ is computable in time $T(n)$ by a bidirectional TM $M$,
  then it is computable in time $4T(n)$ by a standard (unidirectional) TM $tilde(M)$.
]<p1c1_claim3>

#proof([of @p1c1_claim3])[
  If $M$ uses the alphabet $Gamma$, the $tilde(M)$ will use the alphabet $Gamma^2$,
  i.e. each symbol in $tilde(M)$ corresponds to a pair of symbols in $M$'s alphabet.

  We encode a tape of $M$ that is infinite in both direction using a standard (infinite in one direction)
  tape by "folding" it in an arbitrary location,
  with each location of $tilde(M)$'s tape encoding two locations of $M$'s tape.
  At first $tilde(M)$ will ignore the second symbol in the cell it reads and act according to $M$'s transition function.

  However, if this transition function instructs $tilde(M)$ to go over the edge of its tape,
  then instead it will start ignoring the first symbol in each cell and use only the second symbol.
  When is in this mode, it will translate left movements into right movements and vice versa.
  If it needs to go over the edge again, then it will go back to reading the first symbol of each cell and
  translating movements normally.
]

Other changes that do not have a very significant effect include having two or three dimensional tapes,
allowing the machine *random access* to its tape, and making the output tape *write only*.
None of these modifications will change the class *P* of polynomial-time computable decision problems.

=== Machines as strings and the universal Turing machine

The behavior of a Turing machine is determined by its transition function,
we will thus use the list of inputs and outputs of this function (encoded as a string of  ${0,1}^*$)
as the encoding of the Turing machine.

We assume our representation scheme satisfies the following properties:
+ Every string in ${0,1}^*$ represents *some* Turing machine.
  This is ensured by mapping strings that are not valid encodings into some canonical trivial TM,
  such as a TM that immediately halts and outputs zero on any input.
+ Every TM is represented by infinitely many strings.
  This can be ensured by specifying that the representation can end with an arbitrary numbers of 1s,
  that are ignored.
  This is similar to comments in programming languages.

We denote by $corner.b.l M corner.b.r$ the TM $M$'s representation as a binary string.
If $alpha$ is a string then $M_alpha$ denotes the TM that $alpha$ represents.
We will often just use $M$ to denote both the TM and its string representation.

==== The universal Turing machine

The *universal* Turing machine can *simulate* the execution of every other TM $M$ given $M$'s description as input.
This was a bit counter-intuitive, due to the fixed nature of Turing machines,
but its a hurdle we can overcome with the use of encodings.

We will state a computationally efficient version of Turing's construction.
We first prove a slightly relaxed variant where the term $T log T$ below is replaced with $T^2$.

#theorem([Efficient universal Turing machine])[
  There exists a TM $cal(U)$ such that for every $x, alpha in {0,1}^*, cal(U)(x, alpha) = M_alpha (x)$,
  where $M_alpha$ denotes the TM represented by alpha.

  Moreover, if $M_alpha$ halts on input $x$ within $T$ steps then $cal(U)(x, alpha)$ halts within $C T log T$ steps,
  where $C$ is a number independent of $|x|$ and depending only on $M_alpha$'s alphabet size,
  number of tapes, and number of states.
]<p1c1_eff_tm>

@p1c1_eff_tm can be considered a variant of the exercise,
where we implement an interpreter for language $P$ in language $P$.

#proof([of relaxed version of @p1c1_eff_tm])[
  $cal(U)$ is given an input $x,alpha$ where $alpha$ represents some TM $M$, and needs to output $M(x)$.
  Crucially we may assume that $M$:
  + has a single work tape (in addition to the input and output tape), and
  + uses the alphabet ${triangle.r, square, 0, 1}$.

  The reason is that $cal(U)$ can transform a representation of every TM $M$ into a representation of an equivalent
  TM $tilde(M)$ that satisfies these properties as shown in @p1c1_claim1 and @p1c1_claim2.
  Note that these transformation may introduce a quadratic slowdown,
  i.e. transform $M$ running in $T$ time to running in $C'T^2$ time where $C'$ depends on $M$'s alphabet size and
  number of tapes.

  The TM $cal(U)$ uses the alphabet ${triangle.r, square, 0, 1}$ and three work tapes in addition to its input and
  output tape. $cal(U)$ uses its input tape, output tape, and one of the work tapes in the same way $M$ uses its three.
  In addition, $cal(U)$ will use its first extra work tape to store the table of values of $M$'s transition function,
  after applying transformations, and its other extra work tape to store the current state of $M$.

  To simulate one computational step of $M$, $cal(U)$ scans the table of $M$'s transition function and
  the current state to find out the new state, symbols to be written and head movements, which it then executes.
  We see that each computational step of $M$ is simulated using $C$ steps of $cal(U)$,V
  where $C$ is some number depending on the size of the transition function's table.
]

#strong[Universal TM with time bound]

Sometimes we consider another variant of the universal TM $cal(U)$ that gets a number $T$ as an extra input,
and outputs $M_alpha (x)$ if and only if $M_alpha$ halts on $x$ within $T$ steps (otherwise outputs special failure symbol).
By adding a time counter to $cal(U)$, the proof of @p1c1_eff_tm can be easily modified to give such a universal TM.
The time counter is used to keep track of the number of steps that the computation has taken so far.

=== Uncomputability: An introduction

There do exist functions that cannot be computed within any finite number of steps!

The next theorem shows the existence of uncomputable functions.
In fact it shows the existence of such functions whose range is ${0,1}$, i.e. *languages*.
Such uncomputable functions with range ${0,1}$ are also known as *undecidable languages*.
The proof uses a technique called *diagonalization*.

#theorem([Uncomputable functions])[
  There exists a function $"UC" : {0,1}^* -> {0,1}$ that is not computable by any TM.
]<p1c1_uc>

#proof([of @p1c1_uc])[
  The function UC is defined as follows:

  For every $alpha in {0,1}^*$, if $M_alpha (alpha) = 1$, then $"UC"(alpha) = 0$,
  otherwise (if $M_alpha (alpha)$ outputs a different value or enters an infinite loop),
  $"UC"(alpha) = 1$.

  Suppose for the sake of contradiction that UC is computable and hence there exists a TM $M$
  such that $M(alpha) = "UC" (alpha)$ for every $alpha in {0,1}^*$.
  Then, in particular, $M(corner.b.l M corner.b.r) = "UC"(corner.b.l M corner.b.r)$.
  But this is impossible: By the definition of UC,
  $ "UC"(corner.b.l M corner.b.r) = 1 <=> M(corner.b.l M corner.b.r) != 1. $
]

==== The Halting problem (first encounter with reductions)

A more natural uncomputable function is *HALT* which takes as input a pair $chevron alpha, x chevron.r$ and
outputs $1$ if and only if TM $M_alpha$ represented by $alpha$ halts on input $x$ within a finite number of steps.
This is an actually useful function we wish to compute.
Unfortunately we cannot compute this function.

#theorem([Computability of *HALT* ])[
  *HALT* is not computable by any TM.
]<p1c1_halt>

#proof([of @p1c1_halt])[
  For the sake of contradiction, suppose that a TM $M_"HALT"$ does exist.
  We will use $M_"HALT"$ to show a TM $M_"UC"$ computing UC, contradicting @p1c1_uc.

  The TM $M_"UC"$ is simple: On input $alpha$, $M_"UC"$ runs $M_"HALT" (alpha, alpha)$.
  If the result is 0 (meaning that $M_alpha$ does not halt on $alpha$),
  then $M_"UC"$ outputs 1.
  Otherwise, $M_"UC"$ uses the universal TM $cal(U)$ to compute $b = M_alpha (alpha)$.
  If $b = 1$, then $M_"UC"$ outputs 0, otherwise it outputs 1.

  Under the assumption that $M_"HALT" (alpha, alpha)$ outputs *HALT*$(alpha, alpha)$ within a finite number of steps,
  the TM $M_"UC" (alpha)$ will output UC$(alpha)$.
]

The proof technique used here is called a *reduction*.
We showed that computing UC is educable to computing *HALT*, i.e,
if there exists an algorithm for *HALT* then there exists one of UC.

==== Godel's Theorem

For every sound system $cal(S)$ of axioms and rules of inference,
there exists true number theoretic statements that cannot be proven in $cal(S)$.

Let us sketch a proof of this theorem.
The main observation is the following:
In any sufficiently powerful axiomatic system, for any input $chevron.l alpha, x chevron.r$ we can write a
mathematical statement $phi_(chevron.l alpha, x chevron.r)$ that is true iff *HALT*$(chevron.l alpha, x chevron.r)=1$.
If the system is complete, it must prove at least one of $phi_(chevron.l alpha, x chevron.r)$ or
$not phi_(chevron.l alpha, x chevron.r)$, and if it is sound, it cannot prove both.

Now if the system is both complete and sound, then the following definition of the Halting problem is
guaranteed to terminate in finite time for all inputs:
#emph[
  Given an input $chevron.l alpha, x chevron.r$, start enumerating all strings of finite length, and check
  for each generated string whether it represents a proof in the axiomatic system for either
  $phi_(chevron.l alpha, x chevron.r)$ or its $not phi_(chevron.l alpha, x chevron.r)$.
  If one waits long enough, a proof of one of the two statements will appear in the enumeration,
  at which points the correct answer 1 or 0 is revealed, which you then output.
]

This definition uses the implicit notion that proof can be easily verified by a TM,
since each step in the proof has to follow mechanically from previous steps by applying the axioms.

Now we sketch the construction of the desired statement $phi_(chevron.l alpha, x chevron.r)$.
Assume the axiomatic system has the ability to express statements about the natural number using the operator
plus $plus$ and times $times$, equality and comparison relations $=, <, >$, and
logical operators such as and, or and not $and, or, not$.
The language also includes quantifiers for-all $forall$ and exists $exists$ and the constant 1
(i.e. any constant $c$, since $c = 1 + 1 + ... + 1$).
For example, the formal expression for "x divided y" will be $"DIVIDES"(x,y) = exists_k : y = x times k$,
and the expression for "y is prime" will be $"PRIME"(y) = forall_x (x=1) or (x=y) or not "DIVIDES"(x,y)$.

We can encode strings (and hence also TMs and their inputs) as numbers.
Then one notes that a basic operation of the Turing machine only influences one (or a few,
if the machine has multiple tapes) of bits on its tape,
which can be viewed as simple arithmetic operation on the string/number representing the tape contents.
With some work, one obtains an expression $phi_(alpha, x) (t)$ that is true iff the TM $M_alpha$ halts on
input $x$ within $t$ steps. Hence, $M_alpha$ halts on $x$ iff $exists_t phi_(alpha,x) (t)$ is true,
which is the desired mathematical statement.

As pointed out by Turing, this construction implies that the set of true mathematical statements is undecidable,
which is showed that Hilbert's famous #emph[Entscheidungsproblem] has no solution.
Since Hilbert asked for a mechanical (today algorithmic) procedure for deciding truth of mathematical statements.

=== The class P

A *complexity class* is a set of functions that can be computed within given resource bounds.

Boolean functions, namely those that have only one bit of output define #emph[decision problems or languages].
We say that a machine *decides* a language $L subset.eq {0,1}^*$ if it computes the function
$f_L : {0,1}^* -> {0,1}$, where $f_L (x) = 1 <=> x in L$.

#definition([The class *DTIME*])[
  Let $T : NN -> NN$ be some function.
  A language $L$ is in *DTIME*$(T(n))$ iff there is a Turing machine that runs in time $c dot T(n)$ for some
  constant $c > 0$ and decides $L$.
]

The *D* in *DTIME* refers to deterministic.
Such a Turing machine is more precisely called a deterministic Turing machine,
since for any given input $x$, the machine's computation can proceed in exactly one way.

We will equate "efficient computation" with #emph[polynomial] running time,
which means it is at most $n^c$ for some constant $c > 0$.
The following class captures this notion, where *P* stands for polynomial.

#definition([The class *P*])[
  $P = union_(c>=1) #strong[DTIME] (n^c)$
]

#example[
  The class *P* contains only decision problems, thus we cannot say that "integer multiplication is in *P*".
  Instead, we may say that its decision version is in $P$, namely, the following language:
  $ { chevron x, i chevron.r : "The" i"th bit of "x y" is equal to 1"}. $

  Also the running time is a function of the number of bits in the input.
  Consider solving a system of linear equations over the rational numbers.
  In other words, given a pair $chevron A, b chevron.r$ where $A$ is an $m times n$ rational matrix and
  $b$ is an $m$ dimensional rational vector, find out if there exists and $n$-dimensional vector $x$
  such that $A x = b$. The standard G.E. solves this in $O(n^3)$ arithmetic operations.
  But in Turing machine, this needs to be done bit by bit, thus to prove this decision problem is in *P*,
  we have to verify that G.E. runs on a Turing machine in time that is polynomial in the number of bits required
  to represent $a_1, ..., a_n$. In case of G.E. we need to verify that all the intermediate numbers involved in the
  computation cab e represented by polynomially many bits.
  Fortunately, this does turn out to be the case.
]

==== Why the model may not matter

The *Church-Turing thesis* states that every physically realizable computation device can be simulated by a Turing machine.
Thus this implies that the no computational model has a larger set of computable problems as the Turing machine.

However, when it comes to efficient computable problems, the situation is less clear.
The *strong form CT thesis* states that every physically realizable computation model can be simulated by a
Turing machine with polynomial overhead.
In other words $t$ steps in the model can be simulated in $t^c$ steps on the TM,
where $c$ is a constant that depends upon the model.
This strong form is more controversial, since quantum models may contradict it.

==== On the philosophical importance of P

In practice when we show a problem is in *P*, we usually find an $n^3$ or $n^5$ time algorithm,
with reasonable constants, and not $n^100$ time algorithm.
It doesn't reflect running times on hardware, but can classify problems.

==== Criticism of *P* and some efforts to address them

#emph[Worst-case exact computation is too strict.]
This can be partially addressed by using average-case complexity and approximations.

#emph[Other physically realizable models.]
- Use of randomness and the *BPP* class, which is an analog of *P* for random Turing machines.
- Quantum mechanics and the *BQP* class, which generalizes *P* and contains some extra problems,
  but it might be that $"P"="QBP"$, the extra problems also seem to be quite few.
- Issue of precision. TMs use discrete symbols, wheres physical quantities may be real numbers.

#emph[Decision problems are too limited.]
Some problems are not easily expressed as decision problems.

=== TODO: Proof of the Universal simulation in $O(T log T)$-time

#pagebreak()

=== TODO: Exercises
