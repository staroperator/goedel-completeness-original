import Std

/-!
# The first-order language and the completeness statement

This is the equality-free relational language of the thesis. A signature gives
each predicate symbol its arity. Terms are individual variables. An
interpretation on a nonempty domain assigns a truth value to each predicate
applied to a tuple of individuals.

`Formula.all` binds one individual. In its body, `none` denotes that individual
and `some x` denotes the previously free variable `x`. For example, for unary
`P`, the body of ∀x P(x) applies P to the one-entry tuple containing `none`.

The theorem proved in Theorem.lean is `Valid p ↔ Provable p`.
-/
namespace Goedel

variable {R D : Type} {arity : R → Nat}

/-- Relational atoms with an arity fixed by the predicate symbol. -/
structure Atom (arity : R → Nat) (V : Type) where
  rel : R
  arg : Fin (arity rel) → V

def Atom.rename (f : V → W) (a : Atom arity V) : Atom arity W :=
  ⟨a.rel, f ∘ a.arg⟩

/-- Intrinsically scoped relational formulas. Under a binder, none is the
bound variable and some v references the surrounding scope. -/
inductive Formula (arity : R → Nat) : Type → Type 1
  | atom (a : Atom arity V) : Formula arity V
  | bot : Formula arity V
  | neg (p : Formula arity V) : Formula arity V
  | conj (p q : Formula arity V) : Formula arity V
  | all (p : Formula arity (Option V)) : Formula arity V

/-- ∃x p is the classical abbreviation ¬∀x ¬p. -/
def Formula.ex (p : Formula arity (Option V)) := (Formula.all p.neg).neg

/-- Material implication p → q, expressed as ¬(p ∧ ¬q). -/
def Formula.imp (p q : Formula arity V) := (p.conj q.neg).neg

/-- Extend a variable assignment with the value of the newly bound variable. -/
abbrev bindVar (d : D) (e : V → D) : Option V → D := fun i => i.elim d e

/-- A relational interpretation assigns truth to each predicate and argument tuple. -/
abbrev Interpretation (arity : R → Nat) (D : Type) := Atom arity D → Prop

/-- Tarski satisfaction under the variable assignment in the last argument. -/
def Formula.eval (I : Interpretation arity D) : Formula arity V → (V → D) → Prop
  | .atom a,e => I (a.rename e)
  | .bot,_ => False
  | .neg p,e => ¬ p.eval I e
  | .conj p q,e => p.eval I e ∧ q.eval I e
  | .all p,e => ∀ d, p.eval I (bindVar d e)

abbrev Sentence (arity : R → Nat) := Formula arity Empty

/-- Truth under every assignment in every nonempty structure. -/
def ValidUnderAllAssignments (p : Formula arity V) :=
  ∀ (D : Type) [Nonempty D] (I : Interpretation arity D) (e : V → D), p.eval I e

/-- A closed formula has a unique assignment of its free variables. -/
def Valid (p : Sentence arity) :=
  ∀ (D : Type) [Nonempty D] (I : Interpretation arity D), p.eval I Empty.elim

/-- Capture-free renaming of free individual variables. -/
def Formula.rename (f : V → W) : Formula arity V → Formula arity W
  | .atom a => .atom (a.rename f)
  | .bot => .bot
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .all p => .all (p.rename (Option.map f))

/-- Γ ⊢ p in classical natural deduction. The quantifier rules introduce one
fresh variable or substitute one individual variable. The structural rules
allow weakening, renaming, and discharging an unused fresh parameter over
nonempty domains. -/
inductive Deduction {R : Type} {arity : R → Nat} :
    {V : Type} → List (Formula arity V) → Formula arity V → Prop where
  | hyp : p ∈ Γ → Deduction Γ p
  | conjI : Deduction Γ p → Deduction Γ q → Deduction Γ (.conj p q)
  | conjEL : Deduction Γ (.conj p q) → Deduction Γ p
  | conjER : Deduction Γ (.conj p q) → Deduction Γ q
  | negI : Deduction (p :: Γ) .bot → Deduction Γ (.neg p)
  | negE : Deduction Γ (.neg p) → Deduction Γ p → Deduction Γ .bot
  | classicalContradiction : Deduction (.neg p :: Γ) .bot → Deduction Γ p
  | allI : Deduction (Γ.map (Formula.rename some)) p → Deduction Γ (.all p)
  | allE (x : V) : Deduction Γ (.all p) → Deduction Γ (p.rename (bindVar x id))
  | weaken : Deduction Γ p → (∀ q ∈ Γ, q ∈ Δ) → Deduction Δ p
  | rename (f : V → W) : Deduction Γ p → Deduction (Γ.map (Formula.rename f)) (p.rename f)
  | fresh : Deduction (Γ.map (Formula.rename some)) (p.rename some) → Deduction Γ p

/-- A closed sentence has a finite deduction from no hypotheses. -/
def Provable (p : Sentence arity) := Deduction [] p

end Goedel
