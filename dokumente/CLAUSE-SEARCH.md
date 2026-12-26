# How the checker searches

A design of the search for the clauses of [SYNTAX.md](SYNTAX.md), section 22.7. It binds nobody: SYNTAX.md says what a
clause means and what a checker owes, and this search may be replaced by any that is faster or finds more. Nothing of it
is trusted, since every proof it finds is a certificate that `confirm`, a proved function of the checker, accepts, and
every counterexample is computed. What it does not find is refused as not decided, and that is all it can do wrong. A
new search is taken when it accepts all of `std`, the examples and the tests under the limits they have. "Rule 3" with
facts about products is the side condition 3 of section 22.7.

## The search

A verification condition is one goal with the facts known at its place. There is one for each goal,
never one for each way to it: where ways meet, a variable that they leave with different values becomes a new unknown
`x` with the fact `p ==> same_bits(x, v)` for each way, `p` its condition, and the other facts of a way stand under its
`p`. One search decides it, whatever kinds of terms it mixes. It looks for values that make the facts
true and the goal false. The comparisons, equalities, properties and bits of words in the condition are its *literals*;
it keeps the literals chosen so far, a list of *clauses*, each of which needs one true literal, and a table of linear
sums with their bounds.

1. *The start.* A formula is entered part by part, in the order of the text. Each `&&`, `||`, `==>` and `!` over
   literals gets a literal of its own with the clauses that define it, and a comparison is a bound of a sum without a
   common factor, rounded: `2 * x <= 5` is `x <= 2`. `select(p, a, b)` is a new number `x` with `p ==> x == a` and `!p
   ==> x == b`; `a / n` with `a >= 0` is a new number `q` with `0 <= a - n * q < n`; where the type of `a` has negative
   numbers it is `select(a < 0, -q, q)`, `q` the quotient of `select(a < 0, -a, a)` by `n`. The goal enters first, as
   false, then the conditions on the way to the place. The other facts of the place wait.
2. *What follows.* For each literal that became false, in the order in which they did, the clauses with it are looked at
   in the order in which they were made. One in which a single literal is open and none is true makes that one true; one
   in which all are false is a *contradiction*. Then the new literals give their bounds to the table, one by one, and
   each bound decides the literals over the same sum. At the end the table looks for values: it takes the first sum
   whose value is outside its bounds and moves it to the bound by a number of its row that can move: the one in the
   fewest rows, the first of these, and after 60 moves the first of all, so that this ends. A row in which none can is a
   contradiction, whose clause says that not all bounds used there hold.
3. *A contradiction* is learned. In its clause each literal that became false since the last choice on which the clause
   depends is replaced by the others of the clause that made it false, the latest first, until only one such literal is
   left. This clause is added, every choice after the second latest of its literals is taken back, and the one literal
   is true. When no literal is left, the search ends: *it holds*. Nothing learned is dropped and the search never starts
   anew.
4. *A choice.* The first formula entered that the chosen literals do not make true yet gets its first open literal, in
   the order of the text, chosen so that it helps. Then rule 2 applies again.
5. *The values.* When every formula entered is true, each number has a value in the table. The first of these cases that
   adds a clause leads back to rule 2:
   1. A product or quotient in which the bounds leave one value to a factor or the divisor: it equals the product or
      quotient by this value.
   2. The first number `x` whose value is a fraction `v`: the waiting facts are entered, all at once. After that, of
      every six such times the first four add a Gomory cut of its row where it has one, and the others choose `x <= n`.
      Of every four times that `x` is met here, `n` is `v` rounded down in the first and last, and the middle between
      this and the lower bound of `x`, 0 without one, in the others, so that a long range is not walked step by step.
   3. Two calls of one function with the same arguments and different results: `same_bits(a, b) ==> same_bits(f(a),
      f(b))`, for every such pair. An equality chosen false whose sides have the same value: `x < y || y < x`.
   4. A property chosen false gets a new unknown for each index. One chosen true gets an instance at each choice of
      index terms at which the values break it, at most twelve at a time. Each waiting fact that the values break is
      entered.
   5. A product, quotient or word whose value is not the computed one: when the condition is false with the computed
      ones in place, the search ends with these values. Else the waiting facts as in 2. Then each one that is wrong
      gives a clause, quotients first, then words, then products, and those in the goal before all others: a word that
      of its first wrong bit, or its result for these two values where both sides have at most 64; the others the first
      fact of rule 3 above that the values break, in the order in which they stand there. The smallest and the largest
      of four products are asked only when this gives nothing. No value is guessed for a factor with more than 64.
6. When none does, the condition is computed with these values and exact arithmetic, every product, word and sum in it.

Each kind of term has its part in this. A scalar that is a `number` here and a `word` there, as `x` in `x & 7 == 0 && x
+ 8 <= n`, is for the numbers the sum of its bits, `2^i * b_i`, each 0 or 1, of which the highest of a signed type
counts below 0. Words are compared as the numbers of their type.

| Kind of term | Theory | Procedure | Bound, `m` the size of the condition |
|---|---|---|---|
| comparisons of `x`, `x + n`, `x - y` | difference logic | shortest paths | `m^3` |
| other `number` | linear integer arithmetic | cuts and branching over at most `v` variables | `2^(c * v * log m)` |
| `word` | bit vectors of at most 128 bits | translation to propositional logic | `2^b`, `b` the bits of the unknowns |
| `value`, unknown functions | equality | congruence closure | `m^2` |
| `float` | a property *is a NaN*, and an order | the patterns as whole numbers, the two zeros one of them | as difference logic |
| `property` | array property fragment | one instance per index term and index variable, at most two variables; beside `a[i] <= i + n` also at the places before and after each term | `t^2` instances of the parts above, `t` the index terms |
| `property` with the place above | an order that falls or rises towards place 0 | as before, at the index terms and all places above them, at most 64 each | `64 * t` instances |
| equal `range`s | - | an index term in one range gives its partner in the other, once for each fact and term | `t` times the facts |
| `sum_of` | arrays as powers of the element theory, with cardinalities | one unknown count per kind of element, for each stretch between two bounds of ranges | as linear arithmetic, over `2^p` kinds, `p` the predicates on one element |
| `elements`, `distinct` | multisets with cardinality | reduction to linear arithmetic | as linear arithmetic |
| `ring`, `given` | intervals on a circle of `2^w` places | comparison of end points by bit vectors | `t^2` comparisons |

## Answers and limits

In two cases the values found are no answer, because the goal lies outside what is decided. It is refused with the place
that makes it so. This name says only that: such a goal may hold or be false, and it is never called false without
values that show it.

- The values break a fact that was left out, or an equality of ranges that was followed once: the goal needs facts of
  two kinds together [`clause-undecided`]. An `assert` of one kind between them says what it needs of the other.
- The values break the goal only because a product or quotient of two unknowns has another value than rule 3 knows. A
  clause is refused by [`clause-undecided`], an operation by its own name; an `if` or a `check` in the program supplies
  the fact.

**Why the values exist.** Where no instance contradicts another, the places that no index term names get values. With
two indices each takes that of the nearest term, so the order holds. In a heap each takes that of the nearest place
above it that has one, which place 0 always has, so each place equals the one above. With `a[i] <= i + n` both sides
grow evenly between two terms, so what holds at the ends of a stretch holds in it. Enough steps thus give each condition
one of the first two answers when its facts are of one kind, a heap has no other property over all its places beside it,
each range is equal to one other at most, no `exists` stands in a `forall` or the other way round, and no two unknowns
are multiplied. In the remaining cases [`clause-undecided`] is possible; the values are computed stretch by stretch, so
testing them needs no pass over the places.

**Limits** follow from the text, never from the clock or memory of a checker. The *steps* of a decision are those of the
search, one for each

- literal that is chosen, follows or is taken back, and clause looked at in rule 2;
- literal of a clause that rule 3 replaces in, and part of a formula that rule 4 looks at, a part that occurs twice once
  for each choice;
- coefficient written into a sum, and coefficient or value written into the table; one whose numerator or denominator
  has more than 128 bits counts as the square of the number of 128-bit parts of the longer one;
- term computed with values, for a word each of its bits, and pair of arguments or index term compared.

The number is compared with the limit after rule 2, before a contradiction is learned, and inside it after each row of
the table that is written. It is a function of the condition and nothing else. The effort 1 of SYNTAX.md 7.2 is ten
million steps here. A condition is refused before the search [`clause-undecided`] where, functions unfolded and short
ranges written out, it has more than 10,000 different expressions, 256 unknown numbers, 4096 bits of unknown words, 64
index terms `t` for a property with one index or 32 for one with two, or 8 predicates `p`. These are limits of this
search, far above what SYNTAX.md 22.7 asks of every checker. The report names the most expensive conditions.

**Candidates of loops** (SYNTAX.md 22.8). All that hold before the loop are assumed; a question about one takes at most
a tenth of the effort, and one that is not decided then counts as false. Those that a pass does not keep are removed,
until none is. More candidates than those of the section may be tried. A refusal tells apart what no fact about the loop
would help: a condition that the first three passes break, or one that speaks only of the variable of a `for` and of
what the function was given.

## Bounds in products

The *bounds* of a number, here and for the 64 values above, are taken in one case, that is, after every comparison of
the condition is chosen true or false (section 22.7): the smallest and the largest fraction with which the linear
facts of that case can be met, rounded inwards to a whole number; a number without one has no bound. The linear facts
are the chosen comparisons and what this rule has given before, and it is applied until nothing new follows. So the
answer does not depend on the order in which a checker works. Sums are multiplied out first, so `a * (b + c)` is `a *
b + a * c`. A `*%` of two unknown words is worked bit by bit, after both sides were brought into one normal form of a
ring.
