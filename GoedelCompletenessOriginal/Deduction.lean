import GoedelCompletenessOriginal.Completeness

namespace Goedel

variable {R : Type} {arity : R → Nat}

/-- Auxiliary syntax for Gödel’s degree reduction, which manipulates a whole
quantifier block at a time. The public language and deduction rules are in
Specification.lean. UnaryDeduction.lean expands these blocks into those rules. -/
inductive Expr (arity : R → Nat) : Type → Type 1
  | rel (a : Atom arity V) : Expr arity V
  | bot : Expr arity V
  | neg (p : Expr arity V) : Expr arity V
  | conj (p q : Expr arity V) : Expr arity V
  | all (k : Nat) (p : Expr arity (Fin k ⊕ V)) : Expr arity V
  | ex (k : Nat) (p : Expr arity (Fin k ⊕ V)) : Expr arity V

def Expr.ren (f : V → W) : Expr arity V → Expr arity W
  | .rel a => .rel (a.rename f)
  | .bot => .bot
  | .neg p => .neg (p.ren f)
  | .conj p q => .conj (p.ren f) (q.ren f)
  | .all k p => .all k (p.ren (Sum.map id f))
  | .ex k p => .ex k (p.ren (Sum.map id f))

@[simp] theorem Expr.ren_comp (p : Expr arity V) (f : V → W) (g : W → X) :
    (p.ren f).ren g = p.ren (g ∘ f) := by
  induction p generalizing W X with
  | rel a => rfl
  | bot => rfl
  | neg p ih => simp [ren,ih]
  | conj p q ih jh => simp [ren,ih,jh]
  | all k p ih => simp [ren,ih]
  | ex k p ih => simp [ren,ih]

@[simp] theorem Expr.ren_id (p : Expr arity V) : p.ren id = p := by
  have liftId {U W : Type} : Sum.map (id : U → U) (id : W → W) = id := by
    funext x; cases x <;> rfl
  induction p with
  | rel a => rfl
  | bot => rfl
  | neg p ih => simp [ren,ih]
  | conj p q ih jh => simp [ren,ih,jh]
  | all k p ih => simp [ren,liftId,ih]
  | ex k p ih => simp [ren,liftId,ih]

abbrev At {k : Nat} (p : Expr arity (Fin k ⊕ V)) (x : Fin k → V) :=
  p.ren (Sum.elim x id)

inductive ND {R : Type} {arity : R → Nat} :
    {V : Type} → List (Expr arity V) → Expr arity V → Prop where
  | hyp : p ∈ Γ → ND Γ p
  | pair : ND Γ p → ND Γ q → ND Γ (.conj p q)
  | left : ND Γ (.conj p q) → ND Γ p
  | right : ND Γ (.conj p q) → ND Γ q
  | negI : ND (p :: Γ) .bot → ND Γ (.neg p)
  | absurd : ND Γ (.neg p) → ND Γ p → ND Γ .bot
  | raa : ND (.neg p :: Γ) .bot → ND Γ p
  | allI {k : Nat} {p : Expr arity (Fin k ⊕ V)} : ND (Γ.map (Expr.ren Sum.inr)) p → ND Γ (.all k p)
  | allE (x : Fin k → V) : ND Γ (.all k p) → ND Γ (At p x)
  | exI (x : Fin k → V) : ND Γ (At p x) → ND Γ (.ex k p)
  | exE : ND Γ (.ex k p) → ND (p :: Γ.map (Expr.ren Sum.inr)) (q.ren Sum.inr) → ND Γ q
  | weaken : ND Γ p → (∀ q ∈ Γ, q ∈ Δ) → ND Δ p
  | fresh : ND (Γ.map (Expr.ren (Sum.inr (α := Unit)))) (p.ren Sum.inr) → ND Γ p
  | rename (f : V → W) : ND Γ p → ND (Γ.map (Expr.ren f)) (p.ren f)

def Expr.eval (I : Atom arity D → Prop) : Expr arity V → (V → D) → Prop
  | .rel a,e => I (a.rename e)
  | .bot,_ => False
  | .neg p,e => ¬ p.eval I e
  | .conj p q,e => p.eval I e ∧ q.eval I e
  | .all _ p,e => ∀ x, p.eval I (Sum.elim x e)
  | .ex _ p,e => ∃ x, p.eval I (Sum.elim x e)

@[simp] theorem Expr.eval_ren (p : Expr arity V) (I : Atom arity D → Prop)
    (f : V → W) (e : W → D) : (p.ren f).eval I e ↔ p.eval I (e ∘ f) := by
  have liftEnv {A B C : Type} (u : A → D) (g : B → C) (w : C → D) :
      Sum.elim u w ∘ Sum.map id g = Sum.elim u (w ∘ g) := by funext i; cases i <;> rfl
  induction p generalizing W with
  | rel a => rfl
  | bot => rfl
  | neg p ih => simp [ren,eval,ih]
  | conj p q ih jh => simp [ren,eval,ih,jh]
  | all k p ih => simp [ren,eval,ih,liftEnv]
  | ex k p ih => simp [ren,eval,ih,liftEnv]

theorem ND.sound {Γ : List (Expr arity V)} {p} (h : ND Γ p) [Nonempty D] (I : Atom arity D → Prop) :
    ∀ e, (∀ q ∈ Γ, q.eval I e) → p.eval I e := by
  classical
  have instEnv {A B : Type} (x : A → B) (e : B → D) :
      e ∘ Sum.elim x id = Sum.elim (e ∘ x) e := by funext i; cases i <;> rfl
  induction h with
  | hyp h => exact fun _ hs => hs _ h
  | pair _ _ ih jh => exact fun e hs => ⟨ih e hs,jh e hs⟩
  | left _ ih => exact fun e hs => (ih e hs).1
  | right _ ih => exact fun e hs => (ih e hs).2
  | negI _ ih => exact fun e hs hp => ih e (by simpa using And.intro hp hs)
  | absurd _ _ ih jh => exact fun e hs => ih e hs (jh e hs)
  | raa _ ih =>
    exact fun e hs => Classical.byContradiction fun hn =>
      ih e (by simpa [Expr.eval] using And.intro hn hs)
  | allI _ ih =>
    intro e hs x
    apply ih
    simpa using hs
  | allE x _ ih =>
    intro e hs
    apply (Expr.eval_ren ..).mpr
    simpa [instEnv] using (ih e hs) (e ∘ x)
  | exI x _ ih =>
    intro e hs
    exact ⟨e ∘ x, by simpa [At,instEnv] using ih e hs⟩
  | exE _ _ ih jh =>
    intro e hs
    obtain ⟨x,hx⟩ := ih e hs
    have H := jh (Sum.elim x e) (by simpa using And.intro hx hs)
    simpa using H
  | weaken _ sub ih => exact fun e hs => ih e (fun q hq => hs q (sub q hq))
  | fresh _ ih =>
    let d := Classical.choice ‹Nonempty D›
    intro e hs
    have h := ih (Sum.elim (fun _ => d) e) (by simpa using hs)
    simpa using h
  | rename f _ ih =>
    intro e hs
    apply (Expr.eval_ren ..).mpr
    exact ih _ (fun q hq => (Expr.eval_ren ..).mp (hs _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))

def Matrix.expr (p : Matrix A) (I : A → Expr arity V) : Expr arity V :=
  match p with
  | .atom a => I a
  | .bot => .bot
  | .neg p => .neg (p.expr I)
  | .conj p q => .conj (p.expr I) (q.expr I)

@[simp] theorem Matrix.ren_expr (p : Matrix A) (I : A → Expr arity V) (f : V → W) :
    (p.expr I).ren f = p.expr (fun a => (I a).ren f) := by
  induction p <;> simp [expr,Expr.ren, *]

@[simp] theorem Matrix.map_expr (p : Matrix A) (f : A → B) (I : B → Expr arity V) :
    (p.map f).expr I = p.expr (I ∘ f) := by
  induction p <;> simp [expr,map, *] <;> rfl

theorem Derives.toND {Γ : List (Matrix A)} {p} (h : Derives Γ p) (I : A → Expr arity V) :
    ND (Γ.map (fun q => q.expr I)) (p.expr I) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | pair _ _ ih jh => exact .pair ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | introNeg _ ih => exact .negI ih
  | contra _ _ ih jh => exact .absurd ih jh
  | @cases p Γ q _ _ ih jh =>
    apply ND.raa
    have hn : ND ((p.expr I) :: (q.expr I).neg :: Γ.map (fun b => b.expr I)) .bot := by
      apply ND.absurd (.hyp (by simp)) (ih.weaken ?_)
      simp; grind
    have hp : ND ((q.expr I).neg :: Γ.map (fun b => b.expr I)) (p.expr I).neg := .negI hn
    have hnp : ND ((p.expr I).neg :: (q.expr I).neg :: Γ.map (fun b => b.expr I)) .bot := by
      apply ND.absurd (.hyp (by simp)) (jh.weaken ?_)
      simp [Matrix.expr]; grind
    exact .absurd (.negI hnp) hp

end Goedel
