import GoedelCompletenessOriginal.Instantiation

namespace Goedel

variable {S : Type} {sig : S → Nat}

/-- A change of free variables accompanied by weakening of hypotheses. -/
def Extends (Γ : List (Expr sig V)) (f : V → W) (Δ : List (Expr sig W)) :=
  ∀ p ∈ Γ, p.ren f ∈ Δ

theorem ND.transport {Γ : List (Expr sig V)} (h : ND Γ p) (f : V → W) (he : Extends Γ f Δ) :
    ND Δ (p.ren f) := (h.rename f).weaken (by simpa [Extends] using he)

theorem Extends.refl (Γ : List (Expr sig V)) : Extends Γ id Γ := by simp [Extends]

theorem Extends.comp {Γ : List (Expr sig V)} {f : V → W} {g : W → X}
    (h : Extends Γ f Δ) (j : Extends Δ g Θ) : Extends Γ (g ∘ f) Θ :=
  fun _ hq => (Expr.ren_comp ..) ▸ j _ (h _ hq)

theorem Extends.lift (Γ : List (Expr sig V)) : Extends Γ (Sum.inr (α := U)) (Γ.map (Expr.ren Sum.inr)) :=
  fun _ h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem Extends.cons (h : Extends Γ f Δ) (p) : Extends Γ f (p :: Δ) :=
  fun a ha => List.mem_cons_of_mem _ (h a ha)

namespace Scoped

/-- A quantified matrix can also be written as a function of all the bound
coordinates. This interface avoids redoing binder bookkeeping in each proof. -/
structure Template (sig : S → Nat) (s : Blocks) (W : Type) where
  leaf {X : Type} (f : W → X) (z : s.Vars → X) : Expr sig X
  ren {X Y : Type} (f : W → X) (z : s.Vars → X) (g : X → Y) :
    (leaf f z).ren g = leaf (g ∘ f) (g ∘ z)

def Template.shift (T : Template sig s W) (f : W → X) : Template sig s X where
  leaf g z := T.leaf (g ∘ f) z
  ren g z h := T.ren (g ∘ f) z h

def Template.body (T : Template sig (.bind k m s) W) (x : Fin k → W) (y : Fin m → W) :
    Template sig s W where
  leaf f z := T.leaf f (Blocks.join (f ∘ x) (f ∘ y) z)
  ren f z g := by
    rw [T.ren]
    apply congrArg (T.leaf _)
    funext i; rcases i with (_ | _) | _ <;> rfl

def Template.form {s : Blocks} (T : Template sig s W) : Expr sig W :=
  match s with
  | .nil => T.leaf id Empty.elim
  | .bind k m _ =>
    let f := Sum.inr (α := Fin m) ∘ Sum.inr (α := Fin k) (β := W)
    .all k (.ex m (((T.shift f).body (Sum.inr ∘ Sum.inl) Sum.inl).form))

theorem Template.extensional {P Q : Template sig s W}
    (h : ∀ {X} (f : W → X) z, P.leaf f z = Q.leaf f z) : P = Q := by
  cases P; cases Q
  congr
  funext X f z
  exact h f z

theorem Template.ren_form (T : Template sig s W) (f : W → X) :
    T.form.ren f = (T.shift f).form := by
  induction s generalizing W X with
  | nil =>
    change (T.leaf id Empty.elim).ren f = _
    rw [T.ren]
    apply congrArg (T.leaf _)
    exact funext fun i => i.elim
  | bind k m s ih =>
    simp only [form,Expr.ren,ih]
    apply congrArg (Expr.all k)
    apply congrArg (Expr.ex m)
    apply congrArg form
    apply extensional
    intro Y g z
    apply congrArg (T.leaf _)
    funext i; rcases i with (_ | _) | _ <;> rfl

theorem Template.transport (T : Template sig s W) (h : ND Γ T.form)
    (f : W → X) (he : Extends Γ f Δ) : ND Δ (T.shift f).form :=
  T.ren_form f ▸ h.transport f he

theorem Template.introPair (T : Template sig (.bind k m s) W)
    (step : ∀ {X} (f : W → X) (Δ : List (Expr sig X)), Extends Γ f Δ →
      ∀ x : Fin k → X, ND Δ (.ex m
        ((((T.shift (Sum.inr ∘ f)).body (Sum.inr ∘ x) Sum.inl).form)))) :
    ND Γ T.form := by
  apply ND.allI
  exact step Sum.inr _ (Extends.lift Γ) Sum.inl

theorem Template.give (T : Template sig (.bind k m s) W) (x : Fin k → W) (y : Fin m → W)
    (h : ND Γ (T.body x y).form) :
    ND Γ (.ex m (((T.shift Sum.inr).body (Sum.inr ∘ x) Sum.inl).form)) := by
  apply ND.exI y
  unfold At
  rw [ren_form]
  have eq : (((T.shift Sum.inr).body (Sum.inr ∘ x) Sum.inl).shift (Sum.elim y id)) =
      T.body x y := by
    apply extensional
    intro Y g z
    rfl
  exact eq ▸ h

theorem Template.usePair (T : Template sig (.bind k m s) W) (h : ND Γ T.form)
    (x : Fin k → W) {q : Expr sig W}
    (step : ∀ {X} (f : W → X) (Δ : List (Expr sig X)), Extends Γ f Δ →
      ∀ y : Fin m → X, ND Δ ((T.shift f).body (f ∘ x) y).form → ND Δ (q.ren f)) :
    ND Γ q := by
  have ex := ND.allE x h
  change ND Γ (.ex m (Expr.ren _ (form _))) at ex
  rw [ren_form] at ex
  let T' := (T.shift (Sum.inr (α := Fin m))).body (Sum.inr ∘ x) Sum.inl
  have he : ND Γ (.ex m T'.form) := by
    apply Eq.mp _ ex
    apply congrArg (ND Γ)
    apply congrArg (Expr.ex m)
    apply congrArg form
    apply extensional
    intro Y g z
    rfl
  apply ND.exE he
  exact step Sum.inr _ ((Extends.lift Γ).cons T'.form) Sum.inl (.hyp (.head _))

end Scoped
end Goedel

namespace Goedel
namespace ND
variable {S V : Type} {sig : S → Nat}

theorem add (h : ND Γ p) (a) : ND (a :: Γ) p := h.weaken (fun _ hi => .tail _ hi)

theorem byCases {p q : Expr sig V} (hp : ND (p :: Γ) q) (hn : ND (p.neg :: Γ) q) : ND Γ q := by
  apply ND.raa
  have step {a} (h : ND (a :: Γ) q) : ND (q.neg :: Γ) a.neg := by
    apply ND.negI
    exact .absurd (.hyp (.tail _ (.head _))) (h.weaken (by simp; grind))
  exact .absurd (step hn) (step hp)

theorem exFalso (h : ND Γ (.bot : Expr sig V)) : ND Γ p := .raa (h.add _)

abbrev Imp (p q : Expr sig V) := (p.conj q.neg).neg
abbrev OrF (p q : Expr sig V) := (p.neg.conj q.neg).neg

theorem impI {p q : Expr sig V} (h : ND (p :: Γ) q) : ND Γ (Imp p q) := by
  apply ND.negI
  have both : ND (_ :: Γ) (p.conj q.neg) := .hyp (.head _)
  have cut {a b : Expr sig V} {Δ} (v : ND Δ a) (d : ND (a :: Δ) b) : ND Δ b :=
    byCases d (.exFalso (.absurd (.hyp (.head _)) (v.add _)))
  apply ND.absurd both.right
  exact cut both.left (h.weaken (by simp; grind))

end ND

namespace Scoped.Template

variable {S : Type} {sig : S → Nat}

abbrev goal (T : Template sig (.bind k m s) W) (x : Fin k → W) :=
  Expr.ex m (((T.shift Sum.inr).body (Sum.inr ∘ x) Sum.inl).form)

theorem ren_goal (T : Template sig (.bind k m s) W) (x : Fin k → W) (f : W → X) :
    (T.goal x).ren f = (T.shift f).goal (f ∘ x) := by
  unfold goal
  simp only [Expr.ren,ren_form]
  apply congrArg (Expr.ex m)
  apply congrArg form
  apply extensional
  intro Y g z
  rfl

theorem monotone (P Q : Template sig s W) (h : ND Γ P.form)
    (leaf : ∀ {X} (f : W → X) (Δ : List (Expr sig X)), Extends Γ f Δ →
      ∀ z, ND Δ (P.leaf f z) → ND Δ (Q.leaf f z)) : ND Γ Q.form := by
  induction s generalizing W with
  | nil => exact leaf id Γ (.refl _) Empty.elim h
  | bind k m s ih =>
    apply Q.introPair
    intro X f Δ hf x
    apply (P.shift f).usePair (P.transport h f hf) x
    intro Y g Θ hg y hy
    change ND Θ (((Q.shift f).goal x).ren g)
    rw [ren_goal]
    apply give _ _ y
    apply ih _ _ hy
    intro Z j Ξ hj z hz
    exact leaf _ _ ((hf.comp hg).comp hj) _ hz

/-- A matrix which is derivable for every assignment can be prefixed by any
quantifier string. The supplied variable witnesses vacuous existential blocks. -/
theorem everywhere (Q : Template sig s W) (d : W)
    (leaf : ∀ {X} (f : W → X) (Δ : List (Expr sig X)), Extends Γ f Δ →
      ∀ z, ND Δ (Q.leaf f z)) : ND Γ Q.form := by
  induction s generalizing W with
  | nil => exact leaf id Γ (.refl _) Empty.elim
  | bind k m s ih =>
    apply Q.introPair
    intro X f Δ hf x
    apply give (Q.shift f) x (fun _ => f d)
    apply ih _ (f d)
    intro Y g Θ hg z
    exact leaf _ _ (hf.comp hg) _

end Scoped.Template
end Goedel
