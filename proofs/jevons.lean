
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

inductive Provable : Equation -> Prop
  | eq_refl (a : Formula) : Provable {left := a, right := a}
  | eq_symm (a b : Formula) : Provable {left := a, right := b}
    -> Provable {left := b, right := a}
  | eq_trans (a b c : Formula) : Provable {left := a, right := b}
    -> Provable {left := b, right := c}
    -> Provable {left := a, right := c}
  | and_ref (a b c d : Formula) : Provable {left := a, right := c}
    -> Provable {left := b, right := d}
    -> Provable {left := Formula.and a b, right := Formula.and c d}
  | and_comm (a b : Formula) : Provable {left := Formula.and a b, right := Formula.and b a}
  | and_idem (a : Formula) : Provable {left := Formula.and a a, right := a}
  | or_ref (a b c d : Formula) : Provable {left := a, right := c}
    -> Provable {left := b, right := d}
    -> Provable {left := Formula.or a b, right := Formula.or c d}
  | or_comm (a b : Formula) : Provable {left := Formula.or a b, right := Formula.or b a}
  | or_idem (a : Formula) : Provable {left := Formula.or a a, right := a}
  | not_ref (a : Formula) : Provable {left := a, right := b}
    -> Provable {left := Formula.not a, right := Formula.not b}
  | not_not (a : Formula) : Provable {left := Formula.not (Formula.not a), right := a}

def U := { _s : String // True }

theorem u_nonempty : Nonempty U := ⟨⟨"", trivial⟩⟩

opaque env (_s : String)(_x : U) : Prop

def interpret_f : Formula → U → Prop
  | Formula.atom s, x    => env s x
  | Formula.and a b, x     => interpret_f a x ∧ interpret_f b x
  | Formula.or  a b, x     => interpret_f a x ∨ interpret_f b x
  | Formula.not a, x       => ¬ interpret_f a x
  | Formula.zero, _x       => False
  | Formula.one, _x        => True

def interpret (e : Equation) : Prop :=
  ∀ x : U, interpret_f e.left x <-> interpret_f e.right x

theorem interpret_contradiction :
    ¬ interpret {left := Formula.one, right := Formula.zero} := by
  unfold interpret
  dsimp
  simp [interpret_f, u_nonempty]

--
--  Show that Jevons' axioms are sound relative to Lean's logic
--

--
--  Equality is reflexive
--
--  Chapter II, section 24
--

theorem sound_equal_reflexive (a : Formula) :
    interpret {left := a, right := a} := by
  unfold interpret
  intro x
  exact Iff.rfl

--
--  Equality is symmetric
--
--  Chapter II, section 22
--

theorem sound_equal_symmetric (a b : Formula) :
    interpret {left := a, right := b} <->
      interpret {left :=  b, right := a} := by
  unfold interpret
  dsimp
  constructor
  · intro h x; exact (h x).symm
  · intro h x; exact (h x).symm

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
      interpret {left := a, right := c} := by
  unfold interpret
  dsimp
  intro hab hbc x
  exact (hab x).trans (hbc x)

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


--
--  Double Negative
--
--  Chapter VIII, section 83
--

theorem sound_not_not (a : Formula) :
    interpret {left := Formula.not (Formula.not a), right := a} := by
  unfold interpret
  dsimp
  intro x
  simp [interpret_f]

--
--  Negation of or
--
--  Chapter VIII, section 85
--
--  not (B + C) = B.not(C) + not(B).C + not(B).not(C)
--

--
--  Law of Contradiction
--
--  Chapter VIII, section 93
--
--  A.not(A) = 0

--
--  0.A = 0
--


--
--  Chapter X, section 105
--
--  If A = B, then A /= not B

--
--  Chapter 10, section 107 isn't sound in my model
--

theorem soundness : ∀ {e : Equation}, Provable e → interpret e := by
  intro e h
  induction h with
  | eq_refl h1 =>
    exact sound_equal_reflexive h1
  | eq_symm h1 h2 h3 h4 =>
    exact (sound_equal_symmetric h1 h2).mp h4
  | eq_trans h1 h2 h3 h4 h5 h6 h7  =>
    have h8 := sound_equal_transitive h1 h2 h3
    exact h8 h6 h7
  | and_ref => sorry
  | and_comm => sorry
  | and_idem => sorry
  | or_ref => sorry
  | or_comm => sorry
  | or_idem => sorry
  | not_ref => sorry
  | not_not h1 =>
    exact sound_not_not h1

theorem consistency :
    ¬ Provable {left := Formula.one, right := Formula.zero} := by
  intro h
  exact interpret_contradiction (soundness h)

