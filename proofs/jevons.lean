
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
  | atom  : String  → Formula
  | and   : Formula → Formula → Formula
  | or    : Formula → Formula → Formula
  | not   : Formula → Formula
  | zero  : Formula
  | one   : Formula

structure Equation where
  left  : Formula
  right : Formula

def interpret_f : Formula → Prop
  | Formula.atom s      => False
  | Formula.and a b     => interpret_f a ∧ interpret_f b
  | Formula.or  a b     => interpret_f a ∨ interpret_f b
  | Formula.not a       => ¬ interpret_f a
  | Formula.zero        => False
  | Formula.one         => True

def interpret (e : Equation) : Prop :=
  interpret_f e.left = interpret_f e.right

--
--  Show that Jevons' axioms are sound relative to Lean's logic
--

--
--  Equality is reflexive
--
--  Chapter II, section 24
--

theorem sound_equal_reflexive (a : Formula) :
    interpret {left := a, right := a} := by rfl

--
--  Equality is symmetric
--
--  Chapter II, section 22
--

theorem sound_equal_symmetric (a b : Formula) :
    interpret {left := a, right := b} →
      interpret {left :=  b, right := a} := by sorry

--  intro h
--  simpa [interpret] using h.symm

--
--  Equality is transitive
--
--  Chapter III, section 27
--
--  This is similar to Euclid's first axiom.
--

theorem sound_equal_transitive (a b c : Formula) :
    interpret {left := a, right :=  b} →
      interpret {left := b, right := c} → 
      interpret {left := a, right := c} := by sorry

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

