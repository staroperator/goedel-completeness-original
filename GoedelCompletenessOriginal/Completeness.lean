import GoedelCompletenessOriginal.NormalForm

namespace Goedel

variable {R D : Type} {arity : R → Nat} {s : Blocks}

/-- Eliminate the empty tail of a one-pair prefix. -/
def flatten (p : Matrix (Atom arity (Blocks.bind k m .nil).Vars)) : Body arity k m :=
  p.map (Atom.rename (Sum.elim id Empty.elim))

theorem flatten_correct (p : Matrix (Atom arity (Blocks.bind k m .nil).Vars))
    (I : Atom arity D → Prop) : Holds (flatten p) I ↔ Satisfies p I := by
  apply forall_congr'
  intro x
  apply exists_congr
  intro y
  refine (Matrix.eval_map ..).trans ?_
  have he : Sum.elim x y ∘ Sum.elim id Empty.elim = Blocks.join x y (Empty.elim : Empty → D) := by
    funext j
    rcases j with a | b
    · rfl
    · exact b.elim
  exact Iff.of_eq (congrArg (fun (e : (Blocks.bind k m .nil).Vars → D) => p.eval (fun a => I (Atom.rename e a))) he)

/-- A finite expansion refutation. The degree-lowering step carries the
concrete fresh-letter matrix, so each premise is fixed by the conclusion. -/
inductive PrefixRefutation : {R : Type} → {arity : R → Nat} → {s : Blocks} →
    Matrix (Atom arity s.Vars) → Prop where
  | propositional {R : Type} {arity : R → Nat} {p : Matrix (Atom arity Blocks.nil.Vars)} :
      Derives [] p.neg → PrefixRefutation (s := .nil) p
  | one {R : Type} {arity : R → Nat} {p : Matrix (Atom arity (Blocks.bind k m .nil).Vars)} :
      Refutable (flatten p) → PrefixRefutation (s := .bind k m .nil) p
  | lower {R : Type} {arity : R → Nat} {p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars)} :
      PrefixRefutation (s := Shorter k m u v t) (reduce p) →
      PrefixRefutation (s := .bind k m (.bind u v t)) p

theorem PrefixRefutation.sound [Nonempty D] {p : Matrix (Atom arity s.Vars)}
    (h : PrefixRefutation (s := s) p) : ∀ I : Atom arity D → Prop, ¬ Satisfies p I := by
  induction h with
  | propositional h => intro I; exact h.sound _ (by simp)
  | one h => intro I hp; exact h.sound I ((flatten_correct _ _).mpr hp)
  | lower _ ih =>
    intro I hp
    obtain ⟨Q,hq⟩ := reduce_expand _ I hp
    exact ih (expanded I Q) hq

def Blocks.degree : Blocks → Nat
  | .nil => 0
  | .bind _ _ t => t.degree + 1

theorem prefix_dichotomy {R : Type} {arity : R → Nat} (s : Blocks) (p : Matrix (Atom arity s.Vars)) :
    PrefixRefutation (s := s) p ∨ ∃ I : Atom arity Nat → Prop, Satisfies p I := by
  classical
  cases s with
  | nil =>
    by_cases h : ∃ v, p.eval v
    · obtain ⟨v,hv⟩ := h
      let I (a : Atom arity Nat) := ∃ b : Atom arity Empty, b.rename Empty.elim = a ∧ v b
      right
      refine ⟨I,(p.local_eval v _ ?_).mp hv⟩
      intro a _
      constructor
      · exact fun ha => ⟨a,rfl,ha⟩
      · rintro ⟨b,he,hb⟩
        have ab : b = a := by
          cases b with
          | mk r f =>
            cases a with
            | mk s g =>
              have rs := congrArg Atom.rel he
              change r = s at rs
              cases rs
              exact congrArg (Atom.mk r) (funext fun i => (f i).elim)
        exact ab ▸ hb
    · exact .inl (.propositional (propositional_complete p.neg (fun v hv => h ⟨v,hv⟩)))
  | bind k m tail =>
    cases tail with
    | nil =>
      rcases degree_one (flatten p) with h | ⟨I,h⟩
      · exact .inl (.one h)
      · exact .inr ⟨I,(flatten_correct ..).mp h⟩
    | bind u v t =>
      rcases prefix_dichotomy (Shorter k m u v t) (reduce p) with h | ⟨I,h⟩
      · exact .inl (.lower h)
      · exact .inr ⟨_,reduce_restrict _ I h⟩
termination_by s.degree
decreasing_by subst_vars; simp [Blocks.degree]

abbrev Sentence (arity : R → Nat) := Formula arity Empty

def Valid (p : Sentence arity) :=
  ∀ (D : Type) [Nonempty D] (I : Atom arity D → Prop), p.eval I Empty.elim

def closedMatrix (f : Normal arity Empty) :=
  f.body.map (Atom.rename (Sum.elim Empty.elim id))

theorem closed_correct (f : Normal arity Empty) (I : Atom arity D → Prop) :
    Satisfies (closedMatrix f) I ↔ f.eval I Empty.elim := by
  apply f.blocks.congrRun
  intro z
  refine (Matrix.eval_map ..).trans ?_
  have he : z ∘ Sum.elim Empty.elim id = Sum.elim (Empty.elim : Empty → D) z := by
    funext j; rcases j with a | a
    · exact a.elim
    · rfl
  exact Iff.of_eq (congrArg (fun (e : Empty ⊕ f.blocks.Vars → D) => f.body.eval (fun a => I (Atom.rename e a))) he)

/-- Provability in the finite expansion calculus for closed relational formulas. -/
def ExpansionProof (p : Sentence arity) :=
  PrefixRefutation (s := (prenex p false).blocks) (closedMatrix (prenex p false))

theorem proof_or_countermodel (p : Sentence arity) :
    ExpansionProof p ∨ ∃ I : Atom arity Nat → Prop, ¬ p.eval I Empty.elim := by
  rcases prefix_dichotomy _ (closedMatrix (prenex p false)) with h | ⟨I,h⟩
  · exact .inl h
  · exact .inr ⟨I,(prenex_correct ..).mp ((closed_correct ..).mp h)⟩

theorem expansion_complete (p : Sentence arity) : Valid p ↔ ExpansionProof p := by
  classical
  constructor
  · intro valid
    rcases proof_or_countermodel p with h | ⟨I,h⟩
    · exact h
    · exact False.elim (h (valid Nat I))
  · intro proof D _ I
    apply Classical.byContradiction
    intro h
    exact PrefixRefutation.sound proof I ((closed_correct ..).mpr ((prenex_correct p I Empty.elim false).mpr h))

end Goedel
