#import "@preview/ctheorems:1.1.3": *
#show: thmrules

#let remark = thmbox("remark", "Remark", fill: rgb("#f7fdb7"))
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

== Chapter 0: Notational conventions

#strong[Standard notation]

The following are some notations we will use with numerals:
- If $n>1$ then $[n]$ will denote the set ${1,...,n}$.
- If $x in RR$ is used in an integer context then the operator $ceil(space)$ is implied.
- We say that condition $P(n)$ holds for #emph[sufficiently large] $n$ if there exists
  some number $N$ such that $P(n)$ holds for $n > N$, e.g. $2^n > 100n^2$ for sufficiently large $n$).
- If $u$ is a vector (or a string) then $u_i$ denotes the $i$-th symbol/coordinate of $u$.

#strong[Strings]

A string over a finite alphabet $S$ is a finite ordered tuple of elements from $S$.
For any integer $n >= 0$, we denote $S^n$ the set of length-$n$ strings over $S$,
where $S^0$ denotes the singleton consisting of the empty tuple.

We denote $S^*$ the set of all strings: $S^* = union_(n>=0)S^n$.

If $x$ any $y$ are strings their concatenation is denoted as $x compose y$ or as $x y$,
where the first elements of the tuple are from $x$ followed by the elements from $y$.

If $x$ is a string and $k>=1 in NN$, then $x^k$ denotes the concatenation of $k$ copies of $x$.
The length of a string is denoted as $|x|$.

#strong[Additional notation]

If $S$ is a distribution then we use $x in_R S$ to say that $x$ is a random variable that is distributed according to $S$.
If $S$ is a set then this denotes that $x$ is distributed uniformly over the members of $S$.
We denote by $U_n$ the uniform distribution over ${0,1}^n$.

For two length-$n$ strings $x,y in {0,1}^n$, we denote by $x dot.o y$ their dot product modulo $2$;
that is $x dot.o y = sum_i x_i y_i (mod 2)$.

The inner product of two $n$-dimensional real or complex vectors $u,v$ is denoted by $chevron u,v chevron.r$.

For any object $x$, we use $corner.l.b x corner.r.b$ to denote the representation of $x$ as a string.

=== Representing objects as strings

The basic computational task considered in this book is #emph[computing a function].
In fact we will typically restrict ourselves to functions whose inputs and outputs are finite #emph[strings of bits].

#strong[Representation]

Considering only functions that operate on bit strings is not a real restriction since simple encodings
can be used to #emph[represent] general objects (integers, graphs, vectors, matrices),

For example a integer can be represented as a string using binary expansions, a graph as its adjacency matrix etc.

We will typically avoid dealing explicitly with such low-level issues of representation and will use
$corner.b.l x corner.b.r$ to denote some canonical (and unspecified) binary representation of the object $x$.
Often we will drop $corner.b.l space corner.b.r$ and simply use $x$ to denote both the object and its representation.

#strong[Representing pairs and tuples]

We use the notation $chevron x,y chevron.r$ to denote the ordered pair consisting of $x$ and $y$.
A canonical representation for $chevron x,y chevron.r$ can be easily obtained from the representation of $x$ and $y$.

For example we first encode $chevron x,y chevron.r$ as the string $corner.b.l x corner.b.r \# corner.b.l y corner.b.r$
over the alphabet ${0, 1, \#}$ and then use the mapping $0 |-> 00, 1 |-> 11, \# |-> 01$
to convert this representation into a string of bits.

To reduce notional clutter we instead of $corner.b.l chevron x,y chevron.r corner.b.r$ use $chevron x, y chevron.r$
to denote not only the pair consisting of $x$ and $y$ but also the representation of this part is a binary string.
Similarly for $n$-tuples.

#[Computing functions with nonstring inputs or outputs]

With the idea representation we can talk about computing functions whose inputs are not strings.
In these cases we implicitly define any function $f$ whose domain and range are not strings with the function
$g: {0,1}^* -> {0,1}^*$ that given a representation of an object $x$ as input, outputs the representation of $f(x)$.

#remark[
  Let $S$ be the domain and $T$ the codomain of $f:S -> T$.

  Let $"rep"_S: S -> {0,1}^*$ and $"rep"_T: T -> {0,1}^*$ be injective encoding functions.

  Then the function $g: {0,1}^* -> {0,1}^*$ is defined such that for every $x in S$:
  $ g("rep"_S (x)) = "rep"_T (f(x)). $

  The input to $g$ is the string $"rep"_S (x)$, not an object $x$ that is then transformed into a string.
  The computation occurs entirely on the string representation.

  The algorithm implementing $g$ parses the bits of the string to interpret the input $x$,
  computes $f(x)$, and produces the encoded output $"rep"_T (f(x)).$

  In short $g$ is defined by the composition $g = "rep"_T compose f compose "rep"_S^(-1)$ on the subset ${0,1}^*$
  containing valid encodings.
  The function $g$ thus maps a valid encoding of an input $x$ to the valid encoding of the output $f(x)$.
]

Using the representation of pairs and tuples enables us to talk about computing functions that have more than one
output or input.

=== Decision problems/languages

An important special case of functions mapping strings to strings is the case of #emph[Boolean functions],
whose output is a single bit.
Such a function $f$ with the subset $L_f = {x in {0,1}^* : f(x)=1}$ and
call such sets #emph[languages] or #emph[decision problems].

We identify the computational problem of computing $f$ (i.e., given $x$ compute $f(x)$) with the problem
of deciding the language $L_f$, i.e., given $x$ decide whether $x in L_f$.

=== BIG-OH Notation

Computational efficiency of an algorithm will be measured as the number of basic operations it
performs as #emph[a function of its input length].
That is, the efficiency of an algorithm can be captured by a function $T$ from the set $NN$ of natural numbers
to itself, such that $T(n)$ is equal to the maximum number of basic operations that the algorithm performs on
inputs of length $n$.

However, this function of $T$ is sometimes overly dependent on the low-level details of
our definition of a basic operation.
To help us ignore these low-level details, the following well-known notation is very useful.

#definition([Big-Oh notation])[
  If $f,g$ are two functions from $NN$ to $NN$, then we say:
  1. $f = O(g)$ if there exists a constant $c$ such that $f(n) <= c dot g(n)$ for every sufficiently large $n$.
  2. $f = Omega(g)$ if $g = O(f)$.
  3. $f = Theta(g)$ is $f= O(g)$ and $g = O(f)$.
  4. $f = o(g)$ if for every $epsilon > 0, f(n) <= epsilon g(n)$ for every sufficiently large $n$.
  5. $f = omega(g)$ if $g = o(f)$.
]<def-bigoh>

#remark([for @def-bigoh])[
  + $f = O(g)$: if $f$ is bounded above by $g$ up to a constant factor. $f$ grows no faster than $g$.
  + $f = Omega(g)$: $f$ is bounded below by $g$ up to a constant factor. $f$ grows at least as fast as $g$.
  + $f = Theta(g)$: $f$ is bounded both above and below by $g$. $f$ and $g$ grow at the same rate.
  + $f = o(g)$: $f$ grows strictly slower than $g$. For any $c>0, f(n) < c dot g(n)$ for sufficiently large $n$.
    Equivalently $lim_(n -> infinity) f(n)/g(n) = 0$.
  + $f = omega(g)$: $f$ grows strictly faster than $g$. Equivalently $lim_(n -> infinity) f(n)/g(n) = infinity$.
]

To emphasize the input parameter, we often write $f(n) = O(g(n))$ instead of $f = O(g)$,
and similarly for $o, Omega, omega, Theta$.

#example[
  Some examples of Big-Oh notation:
  1. If $f(n) = 100n log n$ and $g(n) = n^2$ then we have the relations $f = O(g), g= Omega(f), f=o(g), g=omega(f)$.
  2. If $f(n) = 100 n^2 + 24n + 2log n$ and $g(n) = n^2$ then $f = O(g)$. Written as $f(n) = O(n^2)$.
     We also have the relation $g = O(f)$ and hence $f = Theta(g)$ and $g = Theta(f)$.
  3. If $f(n) = min{n, 10^6} "and" g(n) = 1$ for every $n$ then $f = O(g)$. Thus $f = O(1)$.
      - Since $f(n) <= 10^6$ for all $n$, we choose constant $c = 10^6$.
        Thus for all $n >= 1: f(n) <= 10^6 dot 1 = c dot g(n).$
    Similarly, if $h$ is a function that tends to infinity with $n$, i.e. for every $c$ it holds $h(n) > c dot 1$ for $n$
    sufficiently large, then we write $h = omega(1)$.
  4. If $f(n) = 2^n$ then for every number $c in NN$, if $g(n) = n^c$ then $g = o(f)$.
    This is also written as $2^n = n^omega(1)$. Similarly, we also write $h(n) = n^(O(1))$ to denote the fact
    that $h$ is bounded from above by some polynomial.
    That is, there exists a number $c > 0$ such that for sufficiently large $n, h(n) <= n^c$.
    Sometimes this is also written as $h(n) = "poly"(n)$ in this case.
      - Notation $2^n = n^omega(1)$ indicated that the exponent of $n$ is not a constant,
        but a function $h(n)$ such that $h(n) = omega(1)$ (i.e., $h(n) -> "as" n -> infinity$).
        It means that $2^n$ exceeds $n^c$ for any constant $c$.
]

#pagebreak()

=== Exercises

1. For each of the following pairs of functions $f,g$ determine whether $f=o(g), g=o(f)$ or $f=Theta(g)$.
  If $f = o(g)$ then find the first number $n$ such that $f(n) < g(n)$.
  #set enum(numbering: "(a)")
  + $f(n) = n^2, g(n) = 2n^2 + 100 sqrt(n)$.
    *Solution:* $f = Theta(g)$.
  + $f(n) = n^100, g(n) = 2^(n/100)$.
    *Solution:* $f = o(g), n >= 174081$.
  + $f(n) = n^100, g(n) = 2^n^(1/100)$.
    *Solution:* $f = o(g), n > = 174081^100$ (solve with $m = n^(1/100)$).
  + $f(n) = sqrt(n), g(n) = 2^(sqrt(log n))$.
    *Solution:* $g = o(f)$ (solve with $log_2: n=2^(log_2 n))$.

    Then $f(n) = sqrt(n) = n^(1/2) = (2^(log_2 n))^(1/2) = 2^(1/2 log n)$.
    Then we just have to compare the exponents $1/2 log n "and" sqrt(log n)$.
    Let $u = sqrt(log_2 n)$. For $n > 16 -> log_2 n > 4 -> u > 2$, comparing $(u^2)/2$ and $u$:
    since $u> 2: (u^2)/2 > u.$ Therefore $1/2 log n > sqrt(log n) $
  + $f(n) = n^100, g(n) = 2^(log n)^2$.
    *Solution :* $f = o(g), n >= 2^100 + 1$ (solve with $100log n > (log n)^2$).
  + $f(n) = 1000n, g(n) = n log n$.
    *Solution :* $f = o(g), n>= 2^1000 + 1$.
  #set enum(numbering: "1.")

2. For each of the following recursively defined functions $f$, find a closed (nonrecursive)
  expression for a function $g$ such that $f(n) = Theta(g(n))$, and prove that this is the case.
  (Note: Below we only supply the recursive rule, you can assume that $f(1) = f(2) =
  dots = f(10) = 1$ and the recursive rule is applied for $n > 10$; in any case, regardless
  of how the base case is defined it won't make any difference to the answer. Can you
  see why?).

  *Base case independence:* The base case defines the starting value of the function.
  For asymptotic growth $Theta$) we look at the behavior as $n -> infinity$.
  The contribution of the base case is a constant $C$.
  When solving recurrences, this constant is either added or
  multiplied by a factor determined by the depth of the recursion.
  As $n$ grows, this additive or multiplicative constant becomes insignificant relative to the growing terms
  of the function, and thus does not affect the asymptotic complexity class.
  #set enum(numbering: "(a)")
  + $f(n) = f(n - 1) + 10$.
    *Solution*: $Theta(n)$.

    #emph[Proof:]
    - Unroll: $f(n) = f(n-1) + 10 = (f(n - 2) + 10) + 10 = f(n-3) + 3 dot 10 = ... = f(n-k) + k dot 10$.
    - Base case is when: $n - k = 1 => k = n - 1$, insert into equation.
    - Substitute: $f(n) = f(n - (n - 1)) - (n - 1) dot 10 = f(1) - 10n - 10$.
    - Using $f(1) = 1$: $f(n) = 10n - 9$.
  + $f(n) = f(n - 1) + n$.
    *Solution*: $Theta(n^2)$.

    #emph[Proof:]
    - Unroll:
      $f(n) = f(n-1) + n = f(n - 2) + (n-1) + n = f(n-3) + (n-3) + (n - 2) + n = ... = f(n-k) + sum_(i=0)^(k-1)(n-i)$.
    - Base case is when: $n - k = 1 => k = n - 1$.
    - $f(n) = 1 + sum_(i=0)^(n-2)(n-i) = 1 + 2 + 3 + ... + n$.
    - $f(n)=(n^2+n)/2$.
  + $f(n) = 2f(n - 1)$.
    *Solution*: $Theta(2^n)$.

    #emph[Proof:]
    - Unroll: $f(n) = 2^2f(n-1) = ... = 2^k dot f(n-k)$.
    - Base case: $f(n) = 2^(n-1) dot 1$.
    - $f(n)=2^(n-1)$.
  + $f(n) = f(n/2) + 10$.
    *Solution*: $Theta(log n)$.

    #emph[Proof:]
    - Unroll: $f(n) = f(n/2) + 10 = f(n/4) + 2 dot 10 = ... = f(n/2^k) + k dot 10$.
    - Base case: $n/2^k = 1 -> k = log n$.
    - $f(n)=f(n/2^(log_2 n)=1) + log n dot 10 = 1 + 10 log n$.
  + $f(n) = f(n/2) + n$.
    *Solution*: $Theta(n)$.

    #emph[Proof:]
    - Unroll: $f(n) = f(n/2) + n = f(n/4) + (n/2) + n = ... = f(n/2^k) + sum_(i=0)^k n/2^i$.
    - $f(n)=f(1) + sum_i^(log n) n/2^i = 1 + n dot sum_i^(log n) (1/2)^i approx 2n + 1$.
  + $f(n) = 2f(n/2) + n$.
    *Solution*: $Theta(n log n)$.

    #emph[Proof:]
    - Unroll: $f(n) = 2f(n/2) + n = 4f(n/4) + 2(n/2) + n = ... = 2^k f(n/2^k) + sum_(i=0)^(k-1) 2^i dot n/2^i$.
    - $f(n) = 2^k f(n/2^k) + sum_(i=0)^(k-1) n = 2^k f(n/2^k) + k dot n$.
    - $f(n) = 2^(log n) f(n/2^(log n)) + log n dot n = n + n log n$
  + $f(n) = 3f(n/2)$.
    *Solution*: $Theta(n^(log_2 3))$.

    #emph[Proof:]
    - Unroll: $f(n) = 3f(n/2) = ... = 3^k f(n/2^k).$
    - $f(n) = 3^(log_2 n) f(1) = 3^(log_2 n)$.
    - Using $a^(log_b c) = c^(log_b a)$: $f(n) = 3^(log_2 n) = n^(log_2 3)$.
  + $f(n) = 2f(n/2) + O(n^2)$.
    *Solution*: $Theta(n^2)$.

    #emph[Proof:]
    - Unroll: $f(n) = 2f(n/2) + c dot n^2 = ... = 2^k f(n/2^k) + sum_(i=0)^(k-1) 2^i dot c dot (n/2^i)^2$.
    - $f(n) = n f(1) + c dot n^2 sum_(i=0)^(log n-1) 2^i/4^i =
      n + c dot n^2 dot sum_(i=0)^(log n-1) (1/2)^i approx n + c dot n^2 dot 2$.
  #set enum(numbering: "1.")

#remark([General recurrence expansion])[
  For $f(n) = a dot f(n/b) + g(n)$ the general recurrence expansions is:
  $ f(n) = a^k f(n/b^k) + sum_(i=0)^(k-1) a^i dot g(n/b^i). $
]

3. The MIT museum contains a kinetic sculpture by Arthur Ganson called Machine with Concrete.
  It consists of 13 gears connected to one another in a series such that
  each gear moves 50 times slower than the previous one.
  The fastest gear is constantly rotated by an engine at a rate of 212 rotations per minute.
  The slowest gear is #emph[fixed] to a block of concrete and so apparently cannot move at all.
  Explain why this machine does not break apart.

  *Solution:* The machine does not break because the reduction rate of this gear train is
  $50^13 approx 1,22 times 10^22.$
  Because of the massive reduction rate, the microscopic twisting of each shaft, when compounded across the 13 stages,
  absorbs the entire rotation of the motor without the final gear needing to move.
  The system is locked in a state of static tension.
