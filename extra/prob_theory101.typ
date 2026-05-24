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

== Probability Theory 101

To analyse probabilistic algorithms, we need some basic understanding of probability.

=== Random coins

We will be looking at the setting of tossing $n$ random, unbiased and independent coins.
In this setting we will look at *events* and *random variables*.
They can be further defined in more general probabilistic experiments or *sample spaces*.
However, the $n$-coin case is sufficient for almost everything we'll need for analysis.

First encode each side of the coin by zero and one,
then we can encode the result of tossing $n$ coins as a string in ${0,1}^n$.
Each particular outcome $x in {0,1}^n$ is obtained with probability $2^(-n)$.
For example, if we toss three coins,
then we obtain each of the 8 outcomes `000, 001, ..., 111` with probability $2^(-3) = 1/8$.
We can describe the experiment of tossing $n$ coins as choosing a string $x$ uniformly at random from ${0,1}^n$,
and hence we'll use the shorthand $x tilde {0,1}^n$ for $x$ that is chosen according to this experiment.

#remark[
  Each toss can be pictured as a growing binary tree.
  The leaves represent the possible results.
]<pe1_r1>

An *event* is simply a subset $A$ of ${0,1}^n$.
The *probability of $A$*, denoted by $Pr_(x tilde {0,1}^n)[A]$,
or $Pr[A]$ for short, when the sample space is understood from the context,
is the probability that an $x$ chosen uniformly at random will be contained in $A$.
This is the same as $|A|\/2^n$, where $|A|$ as usual denotes the number of elements in the set $A$.
For example, the probability that $x$ has an even number of ones is $Pr[A]$,
where $A = {x : sum_(i=0)^(n-1) x_i = 0 mod 2}$.
In the case $n=3$, $A={000, 011, 101, 110}$, and hence $Pr[A] = 4/8 = 1/2$.
It turns out this is true for every $n$:

#lemma[
  For every $n> 0,$
  $ Pr_(x tilde {0,1}^n) [sum_(i=0)^(n-1) x_i "is even"] = 1/2. $
]<pe1_l1>

#proof([of @pe1_l1])[
  Prove by induction on $n$.
  For $n = 1$ it is clear since $x = 0$ is even and $x = 1$ is odd,
  hence the probability of $x in {0,1}$ is even is $1/2$.

  Let $n > 1$. We assume the lemma is true for $n - 1$ and we will prove it for $n$.

  Split the set ${0,1}^n$ into four disjoint sets $E_0, E_1, O_0, O_1,$ where for $b in {0,1}$,
  $E_b$ is defined as the set of $x in {0,1}^n$ such that $x_0 ... x_(n-2)$ has even number of ones and $x_(n-1) = b$ and
  similarly $O_b$ the set of $x in {0,1}^n$ such that $x_0...x_(n-2)$ had odd number of ones and $x_(n-1) = b$.

  Since $E_0$ is obtained by simply extending $n-1$-length string with even number of ones by the digit 0,
  the size of $E_0$ is simply the number of such $n-1$-length strings which by the induction hypothesis is
  $2^(n-1)/2 = 2^(n-2)$.
  The same reasoning applies for $E_1, O_0, and O_1$.

  Hence each one of the four sets $E_0, E_1, O_0, O_1$ is of size $2^(n-2$.
  Since $x in {0,1}^n$ has an even number of ones iff $x in E_0 union O_1$,
  i.e., either the first $n-1$ coordinates sum up to an even number and the final coordinate is $0$ or
  the first $n-1$ coordinates sum up to an odd number and the final coordinate is 1,
  we get that the probability that $x$ satisfies this property is
  $ (|E_0 union O_1|)/2^n = (2^(n-2) + 2^(n-2))/2^n = 1/2, $
  using the fact that $E_0$ and $O_1$ are disjoint and hence $E_0 union O_1 = |E_0| + |O_1|$.
]

*Intersection* and *union* can also be used to talk about the probability of both event $A$ *and* $B$ happening,
or the probability of event $A$ *or* $B$ happening.
E.g., the probability $p$ that $x$ has an *even* number of ones *and* $x_0 = 1$ is the same as
$ Pr[A inter B]$ where $A = {x in {0,1}^n: sum_(i=0)^(n-1)} = 0 mod 2$ and $B = {x in {0,1}^n: x_0 = 1}.$
This probability is equal to $1/4$ for $n > 1$.

The intersection corresponds to logical AND of the conditions that two event happen,
while union corresponds to considering the logical OR.
Thus sometimes we will use $or, and$ operators instead of $union, inter$,
and so write this probability $p = Pr[A inter B]$ defined as above also as:
$ Pr_(x tilde {0,1}^n) [sum_(i=0)^(n-1) x_i = 0 mod 2 and x_0 = 1]. $

If $A subset.eq {0,1}^n$ is an event,
then $overline(A) = {0,1}^n without A$ corresponds to the event that $A$ does *not* happen.
Since $|overline(A)| = 2^n - |A|$, we get that
$ Pr[overline(A)] = (|overline(A)|)/2^n = (2^n-|A|)/2^n = 1 - Pr[A]. $

Thus probability of $A$ not happening is one minus the probability of $A$.

#remark([Sample space.])[
  When trying to calculate probability statements try to always ask yourself the following:
  + Do I understand what is the *sample space* that this probability is taken over?
  + Do I understand what is the definition of the *event* that we are analyzing?

  For example:
  We randomize seating in a classroom,
  then it turns out students sitting in row 7 performed better on the final,
  how surprising is this?
  If we start out with the hypothesis that there is something special about the number 7 and
  chose it ahead of time, then the event that we are discussing is the event $A$ that students sitting in num. 7
  had better performance on the final, and we might find that interesting.
  However, if we first looked at the results and then chose the row whose average performance is best,
  then the event we are discussing is the event $B$ that there exists *some* row where the performance is higher.
  $B$ is a superset of $A$, and its probability (even if it does not correlate) can be quite significant.
]<pe1_r2>

==== Random variables

*Events* correspond to Yes/No questions, but often we wish to analyze finer questions.
E.g. not just if we win at roulette, but also *how much* we gained.
A *random variable* is simply a way to associate a number with the result of probabilistic experiment.
Formally, a random variable is a function $X : {0,1]^n -> RR$ that maps every outcome $x in {0,1}^n$
to an element $X(x) in RR$.
For example, the function $"SUM": {0,1}^n -> RR$ that maps $x$ to the sum of its coordinates is a random variable.

The *expectation* of a random variable $X$, denoted by $EE[X]$, is the average value that this number takes,
taken over all draws from the probabilistic experiment.
In other words, the expectation of $X$ is defined as follows:
$ EE[X] = sum_(x in {0,1}^n) 2^(-n) X(x). $

If $X$ and $Y$ are random variables, then we can define $X + Y$ as simply the random variable that maps a point
$x in {0,1}^n$ to $X(x) + Y(x)$.
This holds regardless if $X$ and $Y$ are *independent*.
One basic and very useful property of the expectation is that it is *linear*:

#lemma([Linearity of expectation])[
  $ EE[X + Y] = EE[X] + EE[Y]. $
]<pe1_l2>

#proof([of @pe1_l2])[
  $
    EE[X+Y] = sum_(x in {0,1}^n) 2^(-n)(X(x) + Y(x)) =\
    sum_(x in {0,1}^n) 2^(-n)X(x) + sum_(x in {0,1}^n) 2^(-n) Y(x) = \
    EE[X] + EE[Y].
  $

  Similarly, $EE[k X] = k EE[X]$ for every $k in RR$.
]

#example([Expectation of sum])[
  Let $X : {0,1}^n -> RR$ be the random variable that maps $x in {0,1}^n$ to $x_0+x_1+...+x_(n-1)$.
  Prove that $EE[X] = n/2$.

  We can define random variables $X_0, ..., X_(n-1)$ such that $X_i(x) = x_i$.
  Since each $x_i$ equals $1$ with $p_1= 1/2$ and $0$ with $p_0 = 1/2$,
  $EE[X_i] = 1/2$.
  Since $X = sum_(i=0)^(n-1) X_i$, by the linearity of expectation:
  $ EE[X] = EE[X_0] + ... EE[X_(n-1)] = n/2. $
]

If $A$ is an event, then $1_A$ is the random variable such that $1_A (x)$ equals $1$ if $x in A$,
and $1_A (x) = 0$ otherwise.
Note that $Pr[A] = EE[1_A]$, since $EE[1_A] = sum_(x in A) 2^(-n) 1 = 2^(-n) dot |A|$.
Using this and the linearity of expectation,
we can show one of the most useful bounds in probability theory:

#lemma([Union bound.])[
  For every two events $A, B, Pr[A union B] <= Pr[A] + Pr[B]$.
]<pe1_l3>

#proof([of @pe1_l3])[
  For every $x$, the variable $1_(A union B) (x) <= 1_A (x) + 1_B (x)$.
  Hence, $Pr[A union B] = EE[1_(A union B)] <= EE[1_A + 1_B] = Pr[A] + Pr[B].$
]

This is used to argue, for example, that if there is a list of 100 bad events that can happen,
and each of them happens with probability at most $1\/1000$,
then with probability at least $1 - 100\/10000 = 0.99$, no bad even happens.

==== Distributions over strings

Sometimes random variables output a *string* instead of a real number.
That is a mapping $Y: {0,1}^n -> {0,1}^*$, the probability that $Y$ outputs $y$ is equal to
$1/2^n | {x in {0,1}^n | Y(x) = y|.$
Such *string* values random variables are called *distributions* over strings.
So a *distribution* $Y$ over strings ${0,1}^*$ can be thought of as a finite collection of strings
$y_0, ..., y_(M-1) in {0,1}^*$ and probabilities $p_0, ..., p_(M-1)$ (which are non-negative and sum up to one),
so that $Pr[Y=y_i] = p_i$.

Two distributions are identical if they assign the same probability to every string.
For example $Y(x) = x$ and $Y'(x) = x_0(x_0 xor x_1)$ are identical,
since $Y'$ is just a permutation of $Y$.

==== More general sample spaces

We can generalize the claims to sampling $x$ from a more general finite or countable set $S$.
A *probability distribution* over a finite set $S$ is simply a function $mu: S-> [0,1]$ such that
$sum_(x in S) mu(x) = 1$.
We think of this as an experiment where we obtain every $x in S$ with probability $mu(x)$,
and sometimes denote this as $x tilde mu$.
In particular tossing $n$ random coins corresponds to the probability distribution $pi : {0,1}^n -> [0,1]$
defines as $mu(x) = 2^(-n)$ for every $x in {0,1}^n$.
An *event* $A$ is a subset of $S$, and the probability of $A$, which we denote by $Pr_mu [A]$, is $sum_(x in A) mu(x)$.
A *random variable* is a function $X : S-> RR$, where the probability that $X = y$ is equal to
$sum_(x in S "s.t." X(x) = y) mu(x)$.

=== Correlations and independence

*independence* is the opposing notion to *correlations*.
Two events $A$ and $B$ are independent if the fact that $A$ happens makes $B$ neither more nor less likely to happen.
If $A: x_0 = 1$ and if $B: x_0 + x_1 +x_2 > 2$ then they are not independent.
But if $C: x_1 = 1$ then $A$ and $C$ are independent.

Formal definition is that events $A$ and $B$ are *independent* if $Pr[A inter B] = Pr[A] dot Pr[B]$.
If $Pr[A inter B] > Pr[A] dot Pr[B]$ then we say that $A$ and $B$ are *positively correlated*,
while if $Pr[A inter B] < Pr[A] dot Pr[B]$ they are *negatively correlated*.

#remark([Disjointness vs independence])[
  Two events $A$ and $B$ are *disjoint* if $A inter B = emptyset$,
  i.e., if $A$ happens then $B$ definitely does not happen.
  They are *independent* if $Pr[A inter B] = Pr[A] Pr[B]$ which means that knowing that $A$ happens gives us no
  information about whether $B$ happened or not.

  If $A$ and $B$ have non-zero probability, then being disjoint implies that they are *NOT* independent,
  in particular they are negatively correlated.
]<pe1_r3>

*Conditional probability*: If $A$ and $B$ are events,
and $A$ happens with non-zero probability then we define the probability that $B$ happens *conditioned* on $A$
to be $Pr[B|A] = Pr[A inter B]\/Pr[A]$.
This corresponds to calculating the probability that $B$ happens if we know that $A$ happened.
$A$ and $B$ are independent iff $Pr[B | A] = Pr[B]$.

*More than two events*:
We can generalize conditional probability to more than two events.
$A_1, ..., A_k$ are *mutually independent* if knowing that any set of them occurred or didn't occur does not
change the probability that an event outside the set occurs.
Formally the condition is that for every subset $I subset.eq [k]$,
$ Pr[and_(i in I) A_i] = Pi_(i in I) Pr[A_i]. $

For example, if $x tilde {0,1}^3$, then the events ${x_0 = 1}$, ${x_1 = 1}$ and ${x_2 = 1}$ are mutually independent.
But if the third event is ${x_0 + x_1 = 0 mod 2}$ they are *not* mutually independent,
even thought every pair of these events is independent.

==== Independent random variables

Two random variables $X: {0,1}^n -> RR$ and $Y: {0,1}^n -> RR$ are independent if for every $u,v in RR$,
the events ${X = u}$ and ${Y = v}$ are independent.
In other words, $X$ and $Y$ are independent if $Pr[X = u and Y = v] = Pr[X=u]Pr[Y=v]$ for every $u,v in RR$.
For example, if two random variables depend on the result of tossing different coins then they are independent.

#lemma[
  Suppose that $S = {s_0, ..., s_(k -1)}$ and $T = {t_0, ..., t_(m - 1)}$ are disjoint subsets of ${0, ..., n-1}$
  and let $X,Y : {0,1}^n -> RR$ be random variables such that $X=F(x_s_0, ..., x_s_(k-1))$ and
  $Y = G(y_t_0, ..., y_t_(m-1))$ for some functions $F: {0,1}^k -> RR$ and $G: {0,1}^m -> RR$.
  Then $X$ and $Y$ are independent.
]<pe1_l4>

#remark([of @pe1_l4])[
  The lemma says that if $X$ and $Y$ are random variables that depend on two disjoint sets $S$ and $T$ of coins,
  then they are independent.

  For example, $X$ is the sum of first $n/2$ coins and
  $Y$ is the largest consecutive stretch of zeros in the second $n/2$,
  they are independent.
]<pe1_r4>

#proof([of @pe1_l4])[TODO]

If $X$ and $Y$ are independent random variables then,
letting $S_X, S_Y$ denote the sets of all numbers that have positive probability of being the output of $X$ and $Y$:
$
  EE[X Y] = sum_(a in S_X, b in S_Y) Pr[X = a and Y = b] dot a b =\
  sum_(a in S_X, b in S_Y) Pr[X = a] Pr[Y = b] dot a b =\
  (sum_(b in S_Y) Pr[X = a] dot a) (sum_(b in S_Y) Pr[Y = b] dot b)=\
  EE[X] EE[Y].
$

The first equality follows from the independence of $X$ and $Y$,
the second follows by opening the parentheses or the right-hand size,
and the third follows from the definition of expectation.

If $X$ and $Y$ are independent random variables, then so are $F(X)$ and $G(Y)$ for all functions $F,G: RR -> RR$.
$ 
  "TODO FULL PROOF"\
  Pr[F(X) = a and G(Y) = b] = Pr[F(X) = a]Pr[G(Y) = b].
$

==== Collections of independent random variables

We say that random variables $X_0, ..., X_(n-1)$ are *mutually independent* if for every $a_0, ..., a_(n-1) in RR$,
$ Pr[X_0 = a_0 and ... and X_(n-1) = a_(n-1)] = Pr[X_0 = a_0]...Pr[X_(n-1) = a_(n-1)]. $

Similarly we have

#lemma([Expectation of product of independent random variables])[
  If $X-0, ..., X_(n-1)$ are mutually independent then
  $ EE[Pi_(i=0)^(n-1) X_i] = Pi_(i=0)^(n-1) EE[X_i]. $
]<pe1_l5>

#lemma([Functions preserve independence])[
  If $X-0, ..., X_(n-1)$ are mutually independent, and $Y_0, ..., Y_(n-1)$ are defined as
  $Y_i = F_i (X_i)$ for some functions $F_0, ..., F_(n-1) : RR -> RR$,
  then $Y_0, ..., Y_(n-1)$ are mutually independent as well.
]<pe1_l6>


=== Concentration and tail bounds

If we have 10 tosses of a coin, we bet 100,000 dollars if all are 1's, otherwise payout is 10,
then $ EE[X : {0,1}^10 -> RR] = 2^(-10) dot 100000 - (1- 2^(-10)) 10 tilde 90. $

But we don't actually expect the result of this experiment to be for you to gain 90 dollars.
Rather, 99.9% of the time you will pay me 10 dollars, and you will hit jackpot 0.1% of the times.

If we repeat this experiment with fresh (thus independent) coins,
then in the long run we do expect your average earning to be close to 90 dollars.
For example, if we toss $n$ independent and unbiased coins, then as $n$ grows,
the number of coins that come up ones will be more and more *concentrated* around $n\/2$ according to the bell curve.

Thus we are concerned with so called *concentration* or *tail* bounds,
which are upper bounds on the probability that a random variable $X$ deviates too much from its expectation.
The first one of them is Markov's inequality:

#theorem([Markov's inequality])[
  If $X$ is a non-negative random variable then for every $k > 0, Pr[X >= k EE[X]] <= 1/k.$
]<pe1_t1>

*The averaging principle.*
We can show that $X$ is guaranteed to achieve a value that is at least its expectation with positive probability.
E.g., if the average grade is 87 points, then we know that at least one student got a grade of 87 or more on the exam.
This is the *averaging principle*.

#lemma[
  Let $X$ be a random variable, then $Pr[X >= EE[X]] > 0$.
]<pe1_l7>

#proof([of @pe1_l7])[TODO.]

==== Chebyshev's inequality

Markov's inequality says that a random non-negative variable $X$ can't go too crazy and be, say,
a million times its expectation, with significant probability.
We would like to say that with high probability, $X$ should be very close to its expectation,
in the range $[0.99mu, 1.01 mu]$, where $mu = EE[X]$.
In such a case we say that $X$ is *concentrated*, and hence its expectation (i.e., mean)
will be close to its *median* and other ways of measuring $X$'s typical value.
*Chebyshev's inequality* can be thought of as saying that $X$ is concentrated if it has a small *standard deviation*.

A standard way of measuring the deviation of a random variable from its expectation is by using its *standard deviation*.
For a random variable $X$, we define the *variance* of $X$ as $"Var"[X] = EE[(X-mu)^2]$, where $mu = EE[X]$.
I.e.m the variance is the average squared distance of $X$ from its expectation.
The standard deviation of $X$ is defined as $sigma[X] = sqrt("Var"[X])$.

Using Chebyshev's inequality, we can control the probability that a random variance is too many standard deviation
away from its expectation.

#theorem([Chebyshev's inequality.])[
  Suppose that $mu = EE[X]$ and $omicron^2 = "Var"[X].$
  Then for every $k >0, Pr[|X - mu| >= k omicron] <= 1\/k^2.$
]<pe1_t2>

#proof([of @pe1_t2])[TODO]

One example of Chebyshev's inequality is the setting when $X = X_1, ..., X_n$ where $X_i$'s are independent and
identically distributed variables (i.i.d) with values in $[0,1]$ where each has expectation 1/2.
Since $EE[X] = sum_i EE[X] = n\/2$, we would like to say that $X$ is very likely to be in,
say, the interval $[0.499 n, 0.501n]$.
Using Markov's inequality directly will not help, since it only tells us that $X$ is very likely to be at most $100 n$.
However, since $X_1,...,X_n$ are independent,
$ "Var"[X_1 + ... + X_n] = "Var"[X_1] + ... + "Var"[X_n]. $<extra_eq_181>

For every random variable $X_i$ in $[0,1]$, $"Var"[X_i] <= 1$, and hence @extra_eq_181 implies that
$"Var"[X] <= n$ and hence $omicron[X] <= sqrt(n)$.
For large $n, sqrt(n) << 0.001n$, and in particular if $sqrt(n) <= 0.001n\/k$,
we can use Chebyshev's inequality to bound the probability that $X$ is not in $[0.499 n, 0.501 n]$ by $1\/k^2$.


==== The Chernoff bound

Chebyshev's inequality already shows a connection between independence and concentration,
but we hope for a quantitatively much stronger result.
If, as in the example above $X = X_1, ..., X_n$ where $X_i$'s are bounded i.i.d random variables of mean 1/2,
then as $n$ grows, the distribution of $X$ would be roughly the *normal* or *Gaussian* distribution,
that is, distributed according to the *bell curve*.
This distribution is *very* concentrated, thus deviating $k$ standard deviations from the mean is not merely 1/$k^2$,
as is guaranteed by Chebyshev, but rather roughly $e^(-k^2)$.
Specifically, for a normal random variable $X$ of expectation $mu$ and standard deviations $omicron$,
the probability that $|X - mu| >= k omicron$ is at most $e^((-k^2)/2)$.
That is we have an *exponential decay* of the probability of the deviation.

The following extremely useful theorem shows that such exponential decay occurs every time we have a sum of
independent and bounded variables.

#theorem([Chernoff/Hoeffding bound.])[
  If $X_0, ..., X_(n-1)$ are i.i.d random variables such that $X_i in [0,1]$ and $EE[X_i] = p$
  for every $i$, then for every $epsilon > 0$
  $ Pr[ | sum_(i=0)^(n-1) X_i - p n | > epsilon n] <= 2 dot e^(-2 epsilon^2 n). $
]<pe1_t3>

#remark([Slight simplification of Chernoff])[
  Since $e$ is roughly 2.7, the formula in @pe1_t3 would still be true if we replaced its right-hand side with
  $e^(-2 e^2 n + 1)$.
  For $n > 1\/epsilon^2$, the equation will still be true if we replaced the right-hand side with the simpler
  $e^(-2 epsilon^2 n)$.
  Hence we will sometimes use the Chernoff bound as stating that for $X_0, ..., X_(n-1)$ and $p$ as above,
  $n > 1\/epsilon^2$ then
  $ Pr[ | sum_(i=0)^(n-1) X_i - p n | > epsilon n] <= e^(-epsilon^2 n). $
]<pe1_r5>

==== Application: Supervised learning and empirical risk minimization

Consider the task of *supervised learning*.
Given a set $S$ of $n$ samples of the form $(x_0, y_0),...,(x_(n-1), y_(n-1))$ drawn from some unknown distribution $D$
over pairs $(x,y)$.
Lets assume that $x_i in {0,1}^m$ and $y_i in {0,1}$.
We wish to find the classifier $h : {0,1}^m -> {0,1}$ that will minimize the *test error* which is the probability
$L(h)$ that $h(x) != y$ where $(x,y)$ is drawn from the distribution $D$.
That is, $L(h) = Pr_((x,y) tilde D) [h(x) != y].$

One way to find such a classifier is to consider a *collection* $cal(C)$ of potential classifiers and
look at the classifier $h$ in $cal(C)$ that does best on the *training set* $S$.
The classifier $h$ is known as the *empirical risk minimizer*.
The Chernoff bound can be used to show that as long as the number $n$ of samples is sufficiently larger that the
logarithm of $|cal(C)|$, the test error $L(h)$ will be close to its *training error* $hat(L)_S (h)$,
which is defined as the fraction of pairs $(x_i, y_i) in S$ that it fails to classify.
Equivalently, $hat(L)_S (h) = 1/n sum_(1 in [n]) |h(x_i) - y_i|.$

#theorem([Generalization of ERM.])[
  Let $D$ be any distribution over pairs $(x,y) in {0,1}^(m+1)$ and $cal(C)$ be any set of functions mapping
  ${0,1}^m$ to ${0,1}$.
  Then for every $epsilon, delta > 0$, if $n > (log |cal(C)| log(1\/delta))/epsilon^2$ and
  $S$ is a set of $(x_0, y_0),...,(x_(n-1), y_(n-1))$ samples that are drawn independently from $D$ then
  $ Pr_S [forall_(h in cal(l)) |L(h) - hat(L)_S (h) <= epsilon] > 1 - delta, $

  In particular if $|cal(C)| <= 2^k$ and $n > (k log (1\/delta))/epsilon^2$ then with probability at least
  $1-delta$, the classifier $h_* in cal(C)$ that minimizes the empirical test error $hat(L)_S (C)$
  satisfies $L(h_*) <= hat(L)_S (h_*) + epsilon$, and hence its test error is at most $epsilon$ worse
  than its training error.
]<pe1_t4>

#proof([of @pe1_t4])[TODO]
