import GoedelCompletenessOriginal.DegreeOne

namespace Goedel

/-- A prenex prefix is a list of universal/existential block pairs.
A zero width permits either sort of quantifier at an endpoint. -/
inductive Blocks
  | nil
  | bind (universals existentials : Nat) (tail : Blocks)

namespace Blocks

abbrev Vars : Blocks → Type
  | .nil => Empty
  | .bind k m t => (Fin k ⊕ Fin m) ⊕ t.Vars

abbrev join (x : Fin k → D) (y : Fin m → D) (z : V → D) :=
  Sum.elim (Sum.elim x y) z

def run (s : Blocks) (P : (s.Vars → D) → Prop) : Prop :=
  match s with
  | .nil => P Empty.elim
  | .bind _ _ t => ∀ x, ∃ y, t.run (fun z => P (join x y z))

theorem congrRun (s : Blocks) {P Q : (s.Vars → D) → Prop} (h : ∀ z, P z ↔ Q z) :
    s.run P ↔ s.run Q := by
  induction s with
  | nil => exact h _
  | bind k m t ih =>
    exact forall_congr' fun x => exists_congr fun y => ih (fun z => h (join x y z))

theorem constRun (s : Blocks) [Nonempty D] (p : Prop) :
    s.run (D := D) (fun _ => p) ↔ p := by
  let d : D := Classical.choice ‹Nonempty D›
  induction s with
  | nil => rfl
  | bind k m t ih =>
    constructor
    · intro h
      exact ih.mp (h (fun _ => d)).choose_spec
    · intro h _
      exact ⟨fun _ => d, ih.mpr h⟩

theorem guarded (s : Blocks) [Nonempty D] (a b : Prop) (P : (s.Vars → D) → Prop) :
    s.run (fun z => a ∧ (b → P z)) ↔ a ∧ (b → s.run P) := by
  classical
  by_cases ha : a <;> by_cases hb : b
  · simp [ha,hb]
  · simpa [ha,hb] using s.constRun (D := D) True
  · simpa [ha,hb] using s.constRun (D := D) False
  · simpa [ha,hb] using s.constRun (D := D) False

end Blocks

variable {R D : Type} {arity : R → Nat} {s t : Blocks}

def Satisfies (p : Matrix (Atom arity s.Vars)) (I : Atom arity D → Prop) :=
  s.run (fun e => p.eval (fun a => I (a.rename e)))

/-- The signature grows by exactly one relation letter per degree reduction. -/
abbrev extendArity (arity : R → Nat) (n : Nat) : Option R → Nat
  | none => n
  | some r => arity r

abbrev oldAtom (a : Atom arity V) : Atom (extendArity arity n) V :=
  ⟨some a.rel, a.arg⟩

abbrev marker (e : Fin n → V) : Atom (extendArity arity n) V := ⟨none,e⟩

def expanded (I : Atom arity D → Prop) (Q : (Fin n → D) → Prop) :
    Atom (extendArity arity n) D → Prop
  | ⟨none, e⟩ => Q e
  | ⟨some r,e⟩ => I ⟨r,e⟩

abbrev combine (x : Fin k → D) (y : Fin m → D) : Fin (k+m) → D := Fin.addCases x y

abbrev first (x : Fin (k+m) → D) : Fin k → D := x ∘ Fin.castAdd m
abbrev last (x : Fin (k+m) → D) : Fin m → D := x ∘ Fin.natAdd k

@[simp] theorem first_combine (x : Fin k → D) (y : Fin m → D) :
    first (combine x y) = x := by funext i; simp [first,combine]
@[simp] theorem last_combine (x : Fin k → D) (y : Fin m → D) :
    last (combine x y) = y := by funext i; simp [last,combine]

theorem comp_combine (e : V → D) (x : Fin k → V) (y : Fin m → V) :
    e ∘ combine x y = combine (e ∘ x) (e ∘ y) := by
  funext i
  exact Fin.addCases (fun j => by simp [combine,Function.comp_def])
    (fun j => by simp [combine,Function.comp_def]) i

abbrev Shorter (k m u v : Nat) (t : Blocks) :=
  Blocks.bind (k+((k+m)+u)) (m+v) t

private abbrev ux {k m u v t} (i : Fin (k+((k+m)+u))) : (Shorter k m u v t).Vars :=
  Sum.inl (Sum.inl i)
private abbrev ey {k m u v t} (i : Fin (m+v)) : (Shorter k m u v t).Vars :=
  Sum.inl (Sum.inr i)

def reindex : (Blocks.bind k m (.bind u v t)).Vars → (Shorter k m u v t).Vars :=
  Sum.elim
    (Sum.elim (fun i => ux (Fin.natAdd k (Fin.castAdd u (Fin.castAdd m i))))
      (fun i => ux (Fin.natAdd k (Fin.castAdd u (Fin.natAdd k i)))))
    (Sum.elim (Sum.elim (fun i => ux (Fin.natAdd k (Fin.natAdd (k+m) i)))
      (fun i => ey (Fin.natAdd m i))) Sum.inr)

/-- Gödel's lower-degree matrix Q(x',y') ∧ (Q(x,y) → M). -/
def reduce (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars)) :
    Matrix (Atom (extendArity arity (k+m)) (Shorter k m u v t).Vars) :=
  let qp := Matrix.atom (marker (combine (fun i => ux (Fin.castAdd _ i))
    (fun i => ey (Fin.castAdd _ i))))
  let q := Matrix.atom (marker (fun i => ux (Fin.natAdd k (Fin.castAdd u i))))
  let old := p.map (fun a => oldAtom (a.rename reindex))
  qp.conj ((q.conj old.neg).neg)

theorem comp_reindex (x : Fin (k+((k+m)+u)) → D) (y : Fin (m+v) → D)
    (z : t.Vars → D) :
    Blocks.join x y z ∘ reindex =
      Blocks.join (first (first (last x))) (last (first (last x)))
        (Blocks.join (last (last x)) (last y) z) := by
  funext i
  rcases i with (i | j) | ((i | j) | z) <;> rfl

private theorem reduce_eval (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (I : Atom arity D → Prop) (Q : (Fin (k+m) → D) → Prop)
    (x : Fin (k+((k+m)+u)) → D) (y : Fin (m+v) → D) (z : t.Vars → D) :
    (reduce p).eval (fun a => expanded I Q (a.rename (Blocks.join x y z))) ↔
      Q (combine (first x) (first y)) ∧
      (Q (first (last x)) → p.eval (fun a => I (a.rename
        (Blocks.join (first (first (last x))) (last (first (last x)))
          (Blocks.join (last (last x)) (last y) z))))) := by
  classical
  unfold reduce
  simp only [Matrix.eval, Matrix.eval_map, not_and, Classical.not_not]
  apply and_congr
  · change Q (Blocks.join x y z ∘ combine (fun i => ux (Fin.castAdd _ i)) (fun i => ey (Fin.castAdd _ i))) ↔ _
    exact Iff.of_eq (congrArg Q (comp_combine (Blocks.join x y z) _ _))
  · apply imp_congr_right
    intro _
    apply Iff.of_eq
    apply congrArg (fun w => p.eval w)
    funext a
    change I ⟨a.rel, (Blocks.join x y z ∘ reindex) ∘ a.arg⟩ = _
    rw [comp_reindex]
    rfl


private def remainder (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (I : Atom arity D → Prop) (xy : Fin (k+m) → D) :=
  ∀ a : Fin u → D, ∃ b : Fin v → D, t.run (fun z => p.eval (fun atom =>
    I (atom.rename (Blocks.join (first xy) (last xy) (Blocks.join a b z)))))

/-- The two conjuncts isolated by the fresh predicate. The interpretation of Q
is an ordinary relation on the old domain. -/
private theorem reduced_iff [Nonempty D]
    (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (I : Atom arity D → Prop) (Q : (Fin (k+m) → D) → Prop) :
    Satisfies (reduce p) (expanded I Q) ↔
      (∀ x, ∃ y, Q (combine x y)) ∧ (∀ xy, Q xy → remainder p I xy) := by
  let d := Classical.choice ‹Nonempty D›
  have normal (x : Fin (k+((k+m)+u)) → D) (y : Fin (m+v) → D) :=
    (t.congrRun (fun z => reduce_eval p I Q x y z)).trans (t.guarded _ _ _)
  constructor
  · intro h
    constructor
    · intro x
      let xs := combine x (fun _ : Fin ((k+m)+u) => d)
      obtain ⟨y,hy⟩ := h xs
      exact ⟨first y,by simpa [xs] using ((normal xs y).mp hy).1⟩
    · intro xy hq a
      let xs := combine (fun _ : Fin k => d) (combine xy a)
      obtain ⟨y,hy⟩ := h xs
      have impl := ((normal xs y).mp hy).2
      simp only [xs,last_combine,first_combine] at impl
      exact ⟨last y,impl hq⟩
  · rintro ⟨total,guard⟩ xs
    obtain ⟨yp,hyp⟩ := total (first xs)
    classical
    by_cases hq : Q (first (last xs))
    · obtain ⟨b,hb⟩ := guard _ hq (last (last xs))
      refine ⟨combine yp b,(normal _ _).mpr ?_⟩
      simpa using And.intro hyp (fun _ : Q (first (last xs)) => hb)
    · refine ⟨combine yp (fun _ : Fin v => d),(normal _ _).mpr ?_⟩
      simp [hyp,hq]

theorem reduce_expand [Nonempty D]
    (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (I : Atom arity D → Prop) (h : Satisfies p I) :
    ∃ Q, Satisfies (reduce p) (expanded I Q) := by
  refine ⟨remainder p I,(reduced_iff ..).mpr ⟨?_,fun _ => id⟩⟩
  intro x
  obtain ⟨y,hy⟩ := h x
  exact ⟨y,by simpa [remainder,Blocks.run] using hy⟩

theorem reduce_restrict [Nonempty D]
    (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (J : Atom (extendArity arity (k+m)) D → Prop) (h : Satisfies (reduce p) J) :
    Satisfies p (fun a => J (oldAtom a)) := by
  let I := fun a : Atom arity D => J (oldAtom a)
  let Q := fun xy : Fin (k+m) → D => J (marker xy)
  have eq : expanded I Q = J := by
    funext atom
    obtain ⟨r,e⟩ := atom
    cases r <;> rfl
  obtain ⟨total,guard⟩ := (reduced_iff p I Q).mp (eq ▸ h)
  intro x
  obtain ⟨y,hy⟩ := total x
  exact ⟨y,by simpa [remainder,I,Blocks.run] using guard _ hy⟩

end Goedel
