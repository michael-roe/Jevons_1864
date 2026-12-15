# Pure Logic or the Logic of Quality Apart From Quantity

Lean 4 formalization of Jevons, W. Stanley. Pure Logic
or the Logic of Quality Apart From Quantity.
(London: Edward Stanford, 1864; Public Domain).

## Source & Attribution

## Main Results

## Formalization Notes

- **Associativity.** Jevons says that . and + are commutative, but doesn't
say that they are associative. This formalization defines them to be
associative.

- **Referential transparency of negation.** Jevons says that A.B = C.D if
A = C and B = D, and similarly for +, but doesn't say that referential
transparency also applies to negation. This formalization defines it
as applying to negation too.

- **Law of the Excluded Middle.** Jevon's logic is a classical logic
(rather than intuitionistic) because it has the Law of the Excluded
Middle and double negation as axioms.

- **De Morgans's Law.** In contrast to some more modern approaches
to propositional logic, Jevons defines
not (A.B) = B.(not C) + (not B).C + (not B).(not C)
and then derives De Morgan's Law later.

- **Negative Propositions.** Jevons discusses negative propositions
in chapter VII, only to dismiss them and not use them. Negative
propositions haven't been formalized as they are not part of
the overall argument.

- **'Some' and 'All'.** In Chapter XII, "Of Relation to Common Logic",
Jevons discusses propositions of the form "Every A is B" and "Some A
is B", using an approach inspired by that of William Thomson 
(_Outline of the laws of thought_, 1842) and George Boole. This
chapter has not been Lean formalized; it is not clear that it can be
made mathematically rigorous.
