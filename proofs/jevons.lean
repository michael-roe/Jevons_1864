
--
--  Lean formalization of:
--
--  Jevons, W. Stanley. Pure Logic or the Logic of Quality Apart From Quantity
--  London: Edward Stanford, 1864.
--

--
--  Define a deep embedding from Jevons' logic into Lean's logic
--

inductive Formula : Type
  | equal : Formula → Formula → Formula
  | and   : Formula → Formula → Formula
  | or    : Formula → Formula → Formula
  | not   : Formula → Formula
  | zero  : Formula
  | one   : Formula

def interpret : Formula → Prop
  | Formula.equal a b   => interpret a = interpret b
  | Formula.and a b     => interpret a ∧ interpret b
  | Formula.or  a b     => interpret a ∨ interpret b
  | Formula.not a       => ¬ interpret a
  | Formula.zero        => False
  | Formula.one         => True

--
--  Show that Jevons' axioms are sound relative to Lean's logic
--

--
--  Equality is reflexive
--
--  Chapter II, section 24
--

theorem sound_equal_reflexive (a : Formula) :
    interpret (Formula.equal a a) := by rfl

--
--  Equality is symmetric
--
--  Chapter II, section 22
--

theorem sound_equal_symmetric (a b : Formula) :
    interpret (Formula.equal a b) → interpret (Formula.equal b a) := by
  intro h
  simpa [interpret] using h.symm

--
--  Equality is transitive
--
--  Chapter III, section 27
--
--  This is similar to Euclid's first axiom.
--

--
--  And is commutative
--
--  Chapter IV, section 41
--

--
--  And is idempotent
--
--  Chapter IV, section 42
--

--
--  Referential transparency
--
--  Chapter IV, section 44
--
--  This is similar to Euclid's second axiom
--

--
--  Or is commutative
--
--  Chapter VI, section 65
--

--
--  Distributive law
--
--
--  Chapter VI, section 67
--
--  A(B + C) = AB + AC
--

