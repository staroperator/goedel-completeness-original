import GoedelCompletenessOriginal.Prefix

namespace Goedel

variable {R D : Type} {arity : R → Nat}

/-- Intrinsically scoped relational formulas. Under a binder, none is the
bound variable and some v references the surrounding scope. -/
inductive Formula (arity : R → Nat) : Type → Type 1
  | atom (a : Atom arity V) : Formula arity V
  | bot : Formula arity V
  | neg (p : Formula arity V) : Formula arity V
  | conj (p q : Formula arity V) : Formula arity V
  | all (p : Formula arity (Option V)) : Formula arity V

def Formula.ex (p : Formula arity (Option V)) := (Formula.all p.neg).neg

abbrev bindVar (d : D) (e : V → D) : Option V → D := fun i => i.elim d e

def Formula.eval (I : Atom arity D → Prop) : Formula arity V → (V → D) → Prop
  | .atom a,e => I (a.rename e)
  | .bot,_ => False
  | .neg p,e => ¬ p.eval I e
  | .conj p q,e => p.eval I e ∧ q.eval I e
  | .all p,e => ∀ d, p.eval I (bindVar d e)

namespace Blocks

abbrev append : Blocks → Blocks → Blocks
  | .nil,t => t
  | .bind k m s,t => .bind k m (s.append t)

def injL (s t : Blocks) : s.Vars → (s.append t).Vars :=
  match s with
  | .nil => Empty.elim
  | .bind _ _ s => Sum.map id (s.injL t)

def injR (s t : Blocks) : t.Vars → (s.append t).Vars :=
  match s with
  | .nil => id
  | .bind _ _ s => Sum.inr ∘ s.injR t

theorem append_run (s t : Blocks) (P : (s.Vars → D) → (t.Vars → D) → Prop) :
    (s.append t).run (fun z => P (z ∘ s.injL t) (z ∘ s.injR t)) ↔
      s.run (fun x => t.run (P x)) := by
  induction s with
  | nil =>
    apply t.congrRun
    intro z
    have h : z ∘ nil.injL t = (Empty.elim : Empty → D) := funext fun i => i.elim
    rw [h]
    rfl
  | bind k m s ih =>
    apply forall_congr'
    intro x
    apply exists_congr
    intro y
    refine Iff.trans ((s.append t).congrRun ?_) (ih (fun w => P (join x y w)))
    intro z
    have h : join x y z ∘ (bind k m s).injL t = join x y (z ∘ s.injL t) := by
      funext i; cases i <;> rfl
    exact Iff.of_eq (congrArg (fun a => P a (z ∘ s.injR t)) h)

theorem run_and (s : Blocks) [Nonempty D] (P : (s.Vars → D) → Prop) (b : Prop) :
    s.run (fun z => P z ∧ b) ↔ s.run P ∧ b := by
  classical
  by_cases h : b
  · simp [h]
  · simpa [h] using s.constRun (D := D) False

theorem run_or (s : Blocks) [Nonempty D] (P : (s.Vars → D) → Prop) (b : Prop) :
    s.run (fun z => P z ∨ b) ↔ s.run P ∨ b := by
  classical
  by_cases h : b
  · simpa [h] using s.constRun (D := D) True
  · simp [h]

end Blocks

structure Normal (arity : R → Nat) (V : Type) where
  blocks : Blocks
  body : Matrix (Atom arity (V ⊕ blocks.Vars))

def Normal.eval (f : Normal arity V) (I : Atom arity D → Prop) (e : V → D) :=
  f.blocks.run fun z => f.body.eval fun a => I (a.rename (Sum.elim e z))

def simple (p : Matrix (Atom arity V)) : Normal arity V :=
  ⟨.nil,p.map (Atom.rename Sum.inl)⟩

def merge (pos : Bool) (p q : Normal arity V) : Normal arity V :=
  let a := p.body.map (Atom.rename (Sum.map id (p.blocks.injL q.blocks)))
  let b := q.body.map (Atom.rename (Sum.map id (p.blocks.injR q.blocks)))
  ⟨p.blocks.append q.blocks, if pos then a.conj b else (a.neg.conj b.neg).neg⟩

private theorem reval (p : Matrix (Atom arity V)) (f : V → W) (e : W → D)
    (I : Atom arity D → Prop) :
    (p.map (Atom.rename f)).eval (fun a => I (a.rename e)) ↔
      p.eval (fun a => I (a.rename (e ∘ f))) := Matrix.eval_map ..

private theorem simple_eval (p : Matrix (Atom arity V)) (I : Atom arity D → Prop) (e : V → D) :
    (simple p).eval I e ↔ p.eval (fun a => I (a.rename e)) := reval ..

private theorem merge_eval [Nonempty D] (pos : Bool) (p q : Normal arity V)
    (I : Atom arity D → Prop) (e : V → D) :
    (merge pos p q).eval I e ↔ if pos then p.eval I e ∧ q.eval I e else p.eval I e ∨ q.eval I e := by
  classical
  let P := fun z => p.body.eval fun a => I (a.rename (Sum.elim e z))
  let Q := fun z => q.body.eval fun a => I (a.rename (Sum.elim e z))
  let both := fun a b : Prop => if pos then a ∧ b else a ∨ b
  refine Iff.trans ((p.blocks.append q.blocks).congrRun (Q := fun z =>
    both (P (z ∘ p.blocks.injL q.blocks)) (Q (z ∘ p.blocks.injR q.blocks))) ?_) ?_
  · intro z
    have ren {W : Type} (f : W → (p.blocks.append q.blocks).Vars) :
        Sum.elim e z ∘ Sum.map id f = Sum.elim e (z ∘ f) := by
      funext i; cases i <;> rfl
    cases pos <;> simp [merge,Matrix.eval,reval,ren,both,P,Q] <;> grind
  · refine (p.blocks.append_run q.blocks (fun x y => both (P x) (Q y))).trans ?_
    cases pos
    · refine (p.blocks.congrRun (fun x => ?_)).trans (p.blocks.run_or P (q.blocks.run Q))
      simpa [both,or_comm] using q.blocks.run_or Q (P x)
    · refine (p.blocks.congrRun (fun x => ?_)).trans (p.blocks.run_and P (q.blocks.run Q))
      simpa [both,and_comm] using q.blocks.run_and Q (P x)

def quantify (pos : Bool) (p : Normal arity (Option V)) : Normal arity V :=
  let k := if pos then 1 else 0
  let m := if pos then 0 else 1
  let bound : Fin k ⊕ Fin m := if h : pos then Sum.inl ⟨0,by simp [k,h]⟩
    else Sum.inr ⟨0,by simp [m,h]⟩
  ⟨.bind k m p.blocks, p.body.map (Atom.rename (Sum.elim
    (fun i => i.elim (.inr (.inl bound)) Sum.inl) (fun z => .inr (.inr z))))⟩

private theorem quantify_eval [Nonempty D] (pos : Bool) (p : Normal arity (Option V))
    (I : Atom arity D → Prop) (e : V → D) :
    (quantify pos p).eval I e ↔
      if pos then ∀ d, p.eval I (bindVar d e) else ∃ d, p.eval I (bindVar d e) := by
  cases pos
  · let F (x : Fin 0 → D) (y : Fin 1 → D) := Blocks.join x y (V := p.blocks.Vars)
    have he (x : Fin 0 → D) (y : Fin 1 → D) :
        p.blocks.run (fun z => ((quantify false p).body).eval
          (fun a => I (a.rename (Sum.elim e (F x y z))))) ↔ p.eval I (bindVar (y 0) e) := by
      apply p.blocks.congrRun
      intro z
      refine (reval ..).trans ?_
      have ren : (Sum.elim e (F x y z) ∘ Sum.elim
          (fun i : Option V => i.elim (.inr (.inl (.inr 0))) Sum.inl)
          (fun z => .inr (.inr z))) = Sum.elim (bindVar (y 0) e) z := by
        funext i; rcases i with (_ | _) | _ <;> rfl
      exact Iff.of_eq (congrArg (fun f => p.body.eval (fun a => I (a.rename f))) ren)
    constructor
    · intro h
      obtain ⟨y,hy⟩ := h Fin.elim0
      exact ⟨y (0 : Fin 1),(he _ _).mp hy⟩
    · rintro ⟨d,hd⟩ x
      exact ⟨fun _ => d,(he _ _).mpr hd⟩
  · let F (x : Fin 1 → D) (y : Fin 0 → D) := Blocks.join x y (V := p.blocks.Vars)
    have he (x : Fin 1 → D) (y : Fin 0 → D) :
        p.blocks.run (fun z => ((quantify true p).body).eval
          (fun a => I (a.rename (Sum.elim e (F x y z))))) ↔ p.eval I (bindVar (x 0) e) := by
      apply p.blocks.congrRun
      intro z
      refine (reval ..).trans ?_
      have ren : (Sum.elim e (F x y z) ∘ Sum.elim
          (fun i : Option V => i.elim (.inr (.inl (.inl 0))) Sum.inl)
          (fun z => .inr (.inr z))) = Sum.elim (bindVar (x 0) e) z := by
        funext i; rcases i with (_ | _) | _ <;> rfl
      exact Iff.of_eq (congrArg (fun f => p.body.eval (fun a => I (a.rename f))) ren)
    constructor
    · intro h d
      obtain ⟨y,hy⟩ := h (fun _ => d)
      exact (he _ _).mp hy
    · intro h x
      exact ⟨Fin.elim0,(he _ _).mpr (h (x (0 : Fin 1)))⟩

def prenex (p : Formula arity V) (pos : Bool) : Normal arity V :=
  match p with
  | .atom a => simple (if pos then .atom a else .neg (.atom a))
  | .bot => simple (if pos then .bot else .neg .bot)
  | .neg q => prenex q (!pos)
  | .conj p q => merge pos (prenex p pos) (prenex q pos)
  | .all p => quantify pos (prenex p pos)

theorem prenex_correct [Nonempty D] (p : Formula arity V) (I : Atom arity D → Prop)
    (e : V → D) (pos : Bool) :
    (prenex p pos).eval I e ↔ if pos then p.eval I e else ¬ p.eval I e := by
  classical
  induction p generalizing pos with
  | atom a => cases pos <;> exact simple_eval ..
  | bot => cases pos <;> exact simple_eval ..
  | neg p ih => cases pos <;> simp [prenex,Formula.eval,ih]
  | conj p q ih jh =>
    cases pos <;> simp [prenex,merge_eval,ih,jh,Formula.eval] <;> grind
  | all p ih => cases pos <;> simp [prenex,quantify_eval,ih,Formula.eval,Classical.not_forall]

end Goedel
