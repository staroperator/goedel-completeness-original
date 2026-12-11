import GoedelCompletenessOriginal.ReductionDeduction

namespace Goedel
open Scoped
variable {R V W D : Type} {arity : R → Nat} {s t : Blocks}

theorem Template.appendIntro (A : Template arity s W) (B : Template arity t W)
    (C : Template arity (s.append t) W) (ha : ND Γ A.form) (hb : ND Γ B.form)
    (leaf : ∀ {X} (f : W → X) (Δ : List (Expr arity X)), Extends Γ f Δ →
      ∀ z, ND Δ (A.leaf f (z ∘ s.injL t)) → ND Δ (B.leaf f (z ∘ s.injR t)) →
        ND Δ (C.leaf f z)) : ND Γ C.form := by
  induction s generalizing W with
  | nil =>
    apply Template.monotone B C hb
    intro X f Δ hf z hz
    apply leaf f Δ hf z _ hz
    have h := A.transport ha f hf
    change ND Δ (A.leaf f Empty.elim) at h
    have eq : (Empty.elim : Empty → X) = z ∘ Blocks.nil.injL t := funext fun i => i.elim
    exact eq ▸ h
  | bind k m s ih =>
    apply C.introPair
    intro X f Δ hf x
    apply (A.shift f).usePair (A.transport ha f hf) x
    intro Y g Θ hg y hy
    change ND Θ (((C.shift f).goal x).ren g)
    rw [Template.ren_goal]
    apply Template.give _ _ y
    apply ih _ (B.shift (g ∘ f)) _ hy (B.transport hb _ (hf.comp hg))
    intro Z j Ξ hj z hx hz
    let zz := Blocks.join (j ∘ g ∘ x) (j ∘ y) z
    apply leaf _ _ ((hf.comp hg).comp hj) zz _ hz
    have eq : zz ∘ (Blocks.bind k m s).injL t =
        Blocks.join (j ∘ g ∘ x) (j ∘ y) (z ∘ s.injL t) := by
      funext i; cases i <;> rfl
    exact eq ▸ hx

def Formula.read {V W : Type} (p : Formula arity V) (e : V → W) : Expr arity W :=
  match p with
  | .atom a => .rel (a.rename e)
  | .bot => .bot
  | .neg p => (p.read e).neg
  | .conj p q => (p.read e).conj (q.read e)
  | .all p => .all 1 (p.read (bindVar (.inl 0) (Sum.inr ∘ e)))

theorem Formula.ren_read (p : Formula arity V) (e : V → W) (f : W → X) :
    (p.read e).ren f = p.read (f ∘ e) := by
  induction p generalizing W X with
  | atom => rfl
  | bot => rfl
  | neg p ih => simp [read,Expr.ren,ih]
  | conj p q ih jh => simp [read,Expr.ren,ih,jh]
  | all p ih =>
    simp only [read,Expr.ren,ih]
    apply congrArg (Expr.all 1)
    apply congrArg p.read
    funext i; cases i <;> rfl

def normalTemplate (p : Normal arity V) (e : V → W) : Template arity p.blocks W where
  leaf f z := p.body.expr fun a => .rel (a.rename (Sum.elim (f ∘ e) z))
  ren f z g := by
    rw [Matrix.ren_expr]
    apply congrArg p.body.expr
    funext a
    apply congrArg Expr.rel
    apply congrArg (Atom.mk a.rel)
    funext i
    cases he : a.arg i <;> simp [Atom.rename,Function.comp_def,he]

private def trivialTemplate (s : Blocks) (arity : R → Nat) (W : Type) : Template arity s W where
  leaf _ _ := .neg .bot
  ren _ _ _ := rfl

private theorem trivialForm (s : Blocks) (d : W) (Γ : List (Expr arity W)) :
    ND Γ (trivialTemplate s arity W).form :=
  Template.everywhere _ d (fun _ _ _ _ => .negI (.hyp (.head _)))

private theorem mergeLeaf (p q : Normal arity V) (pos : Bool) (e : V → W)
    (f : W → X) (z : (p.blocks.append q.blocks).Vars → X) :
    (normalTemplate (merge pos p q) e).leaf f z =
      (if pos then Expr.conj else ND.OrF)
        ((normalTemplate p e).leaf f (z ∘ p.blocks.injL q.blocks))
        ((normalTemplate q e).leaf f (z ∘ p.blocks.injR q.blocks)) := by
  have ren {U : Type} (g : U → (p.blocks.append q.blocks).Vars) :
      Sum.elim (f ∘ e) z ∘ Sum.map id g = Sum.elim (f ∘ e) (z ∘ g) := by
    funext i; cases i <;> rfl
  have h {U : Type} (b : Matrix (Atom arity (V ⊕ U))) (g : U → (p.blocks.append q.blocks).Vars) :
      (b.map (Atom.rename (Sum.map id g))).expr (fun a => Expr.rel (a.rename (Sum.elim (f ∘ e) z))) =
      b.expr (fun a => Expr.rel (a.rename (Sum.elim (f ∘ e) (z ∘ g)))) := by
    rw [Matrix.map_expr]
    apply congrArg b.expr
    funext a
    change Expr.rel (Atom.rename (Sum.elim (f ∘ e) z ∘ Sum.map id g) a) = _
    rw [ren]
  cases pos <;> simp [normalTemplate,merge,Matrix.expr,ND.OrF,-Matrix.map_expr,h]

private theorem mergeAnd (p q : Normal arity V) (e : V → W)
    (hp : ND Γ (normalTemplate p e).form) (hq : ND Γ (normalTemplate q e).form) :
    ND Γ (normalTemplate (merge true p q) e).form := by
  apply Template.appendIntro _ _ _ hp hq
  intro X f Δ _ z a b
  rw [mergeLeaf]
  exact .pair a b

private theorem mergeOrL (p q : Normal arity V) (e : V → W) (d : W)
    (hp : ND Γ (normalTemplate p e).form) :
    ND Γ (normalTemplate (merge false p q) e).form := by
  apply Template.appendIntro _ _ _ hp (trivialForm q.blocks d Γ)
  intro X f Δ _ z a _
  rw [mergeLeaf]
  exact .negI (.absurd (ND.left (.hyp (.head _))) (a.add _))

private theorem mergeOrR (p q : Normal arity V) (e : V → W) (d : W)
    (hq : ND Γ (normalTemplate q e).form) :
    ND Γ (normalTemplate (merge false p q) e).form := by
  apply Template.appendIntro _ _ _ (trivialForm p.blocks d Γ) hq
  intro X f Δ _ z _ b
  rw [mergeLeaf]
  exact .negI (.absurd (ND.right (.hyp (.head _))) (b.add _))

private theorem quantBody (p : Normal arity (Option V)) (e : V → W) (pos : Bool)
    (x : Fin (if pos then 1 else 0) → W) (y : Fin (if pos then 0 else 1) → W) :
    ((normalTemplate (quantify pos p) e).body x y) =
      normalTemplate p (bindVar (if h : pos then x ⟨0,by simp [h]⟩ else y ⟨0,by simp [h]⟩) e) := by
  apply Template.extensional
  intro X f z
  simp only [Template.body,normalTemplate,quantify,Matrix.map_expr]
  apply congrArg p.body.expr
  funext a
  apply congrArg Expr.rel
  apply congrArg (Atom.mk a.rel)
  funext i
  cases pos <;> rcases he : a.arg i with (_ | _) | _ <;>
    simp [Atom.rename,Function.comp_def,Blocks.join,bindVar,he]


private theorem exists_not (B : Expr arity (Fin k ⊕ W)) (h : ND Γ (.neg (.all k B))) :
    ND Γ (.ex k B.neg) := by
  apply ND.raa
  apply ND.absurd (h.add _)
  apply ND.allI
  apply ND.raa
  have hn := (ND.hyp (List.Mem.head Γ) : ND ((Expr.ex k B.neg).neg :: Γ) _).rename
    (Sum.inr (α := Fin k))
  apply ND.absurd (hn.add _)
  apply ND.exI Sum.inl
  change ND _ ((B.ren (Sum.map id Sum.inr)).ren (Sum.elim Sum.inl id)).neg
  rw [Expr.ren_comp]
  have eq : Sum.elim (Sum.inl (β := W)) id ∘ Sum.map (id : Fin k → Fin k) Sum.inr = id := by
    funext i; cases i <;> rfl
  rw [eq,Expr.ren_id]
  exact .hyp (.head _)

private theorem all_instance (p : Formula arity (Option V)) (e : V → W)
    (h : ND Γ ((Formula.all p).read e)) (x : W) : ND Γ (p.read (bindVar x e)) := by
  have hp := ND.allE (fun _ => x) h
  change ND Γ ((p.read _).ren _) at hp
  rw [Formula.ren_read] at hp
  have eq : Sum.elim (fun _ : Fin 1 => x) id ∘ bindVar (.inl (0 : Fin 1)) (Sum.inr ∘ e) =
      bindVar x e := by funext i; cases i <;> rfl
  exact eq ▸ hp

private theorem negativeAll (p : Formula arity (Option V)) (e : V → W) (d : W)
    (h : ND Γ ((Formula.all p).read e).neg)
    (ih : ∀ {X} (e' : Option V → X) (_ : X) (Δ : List (Expr arity X)),
      ND Δ (p.read e').neg → ND Δ (normalTemplate (prenex p false) e').form) :
    ND Γ (normalTemplate (quantify false (prenex p false)) e).form := by
  let T := normalTemplate (quantify false (prenex p false)) e
  apply T.introPair
  intro X f Δ hf x
  have hn := h.transport f hf
  change ND Δ (((Formula.all p).read e).ren f).neg at hn
  rw [Formula.ren_read] at hn
  have ex := exists_not _ hn
  apply ND.exE ex
  change ND _ (((T.shift f).goal x).ren Sum.inr)
  refine (Template.ren_goal (T.shift f) x (Sum.inr (α := Fin 1))).symm ▸ ?_
  apply Template.give _ _ (fun _ => Sum.inl (0 : Fin 1))
  change ND _ ((normalTemplate (quantify false (prenex p false)) (Sum.inr ∘ f ∘ e)).body _ _).form
  rw [quantBody]
  apply ih _ (Sum.inr (f d))
  exact .hyp (.head _)

theorem prenex_toND (p : Formula arity V) (e : V → W) (d : W) (pos : Bool)
    (Γ : List (Expr arity W)) (hp : ND Γ (if pos then p.read e else (p.read e).neg)) :
    ND Γ (normalTemplate (prenex p pos) e).form := by
  induction p generalizing W pos with
  | atom a => cases pos <;> exact hp
  | bot => cases pos <;> exact hp
  | neg p ih =>
    cases pos with
    | true => exact ih e d false Γ hp
    | false => exact ih e d true Γ (.raa (.absurd (hp.add _) (.hyp (.head _))))
  | conj p q ih jh =>
    cases pos with
    | true => exact mergeAnd _ _ _ (ih e d true Γ hp.left) (jh e d true Γ hp.right)
    | false =>
      apply ND.byCases (p := p.read e)
      · apply mergeOrR _ _ _ d
        apply jh e d false
        apply ND.negI
        exact .absurd ((hp.add _).add _) (.pair (.hyp (.tail _ (.head _))) (.hyp (.head _)))
      · exact mergeOrL _ _ _ d (ih e d false _ (.hyp (.head _)))
  | all p ih =>
    cases pos with
    | false => exact negativeAll p e d hp (fun e' d' Δ h => ih e' d' false Δ h)
    | true =>
      let T := normalTemplate (quantify true (prenex p true)) e
      apply T.introPair
      intro X f Δ hf x
      apply Template.give (T.shift f) x Fin.elim0
      change ND Δ ((normalTemplate (quantify true (prenex p true)) (f ∘ e)).body x Fin.elim0).form
      rw [quantBody]
      apply ih _ (f d) true
      apply all_instance
      exact (Formula.ren_read _ e f) ▸ hp.transport f hf

end Goedel
