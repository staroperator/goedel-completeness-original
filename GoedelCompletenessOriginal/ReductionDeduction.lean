import GoedelCompletenessOriginal.Scoped

namespace Goedel

open Scoped
variable {R S : Type} {arity : R → Nat} {sig : S → Nat} {s t : Blocks}

def matrixTemplate (J : Substitution arity sig) (p : Matrix (Atom arity s.Vars)) (W : Type) :
    Template sig s W where
  leaf _ z := instantiate J z p
  ren _ z g := ren_instantiate J z p g

abbrev TailExpr (J : Substitution arity sig) (p : Matrix (Atom arity (Blocks.bind k m s).Vars))
    (x : Fin k → W) (y : Fin m → W) := ((matrixTemplate J p W).body x y).form

theorem ren_tail (J : Substitution arity sig) (p : Matrix (Atom arity (Blocks.bind k m s).Vars))
    (x : Fin k → W) (y : Fin m → W) (f : W → X) :
    (TailExpr J p x y).ren f = TailExpr J p (f ∘ x) (f ∘ y) := by
  rw [TailExpr,Template.ren_form]
  rfl

def replaceMarker (J : Substitution arity sig) (p : Matrix (Atom arity (Blocks.bind k m s).Vars)) :
    Substitution (extendArity arity (k+m)) sig
  | some r => J r
  | none => TailExpr J p (Fin.castAdd m) (Fin.natAdd k)

private theorem reducedLeaf (J : Substitution arity sig)
    (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (x : Fin (k+((k+m)+u)) → W) (y : Fin (m+v) → W) (z : t.Vars → W) :
    instantiate (replaceMarker J p) (Blocks.join x y z) (reduce p) =
      (TailExpr J p (first x) (first y)).conj
        (ND.Imp (TailExpr J p (first (first (last x))) (last (first (last x))))
          (instantiate J (Blocks.join (first (first (last x))) (last (first (last x)))
            (Blocks.join (last (last x)) (last y) z)) p)) := by
  unfold reduce instantiate
  simp only [Matrix.expr,Matrix.map_expr]
  apply congr
  · apply congrArg Expr.conj
    change (TailExpr J p _ _).ren _ = _
    rw [ren_tail]
    apply congr (congrArg (TailExpr J p) ?_) ?_ <;> funext i <;> simp [Function.comp_def,combine,Blocks.join] <;> rfl
  · apply congrArg Expr.neg
    apply congr
    · apply congrArg Expr.conj
      change (TailExpr J p _ _).ren _ = _
      rw [ren_tail]
      rfl
    · apply congrArg Expr.neg
      apply congrArg p.expr
      funext a
      change (J a.rel).ren ((Blocks.join x y z ∘ reindex) ∘ a.arg) = _
      rw [comp_reindex]

private theorem reduce_ND (J : Substitution arity sig)
    (p : Matrix (Atom arity (Blocks.bind k m (.bind u v t)).Vars))
    (d : W) (h : ND Γ (matrixTemplate J p W).form) :
    ND Γ (matrixTemplate (replaceMarker J p) (reduce p) W).form := by
  let P := matrixTemplate J p W
  let Q := matrixTemplate (replaceMarker J p) (reduce p) W
  apply Q.introPair
  intro X f Δ hf xs
  apply (P.shift f).usePair (P.transport h f hf) (first xs)
  intro Y g Θ hg yp hyp
  change ND Θ (((Q.shift f).goal xs).ren g)
  rw [Template.ren_goal]
  let xy := first (last xs)
  let T := (matrixTemplate J p Y).body (g ∘ first xy) (g ∘ last xy)
  apply ND.byCases (p := T.form)
  · let Λ := T.form :: Θ
    apply T.usePair (Γ := Λ) (.hyp (.head _)) (g ∘ last (last xs))
    intro Z j Ξ hj b hb
    change ND Ξ ((((Q.shift f).shift g).goal (g ∘ xs)).ren j)
    rw [Template.ren_goal]
    apply Template.give _ _ (combine (j ∘ yp) b)
    apply Template.monotone _ _ hb
    intro U l Ω hl z hz
    change ND Ω (instantiate _ (Blocks.join _ _ _) (reduce p))
    rw [reducedLeaf]
    let h1 := ((P.shift f).shift g).body (g ∘ first xs) yp
    have hpos := (h1.transport hyp (l ∘ j) (((Extends.refl Θ).cons T.form).comp (hj.comp hl)))
    simp only [comp_combine,first_combine,last_combine]
    apply ND.pair
    · exact hpos
    · exact ND.impI (hz.add _)
  · apply Template.give _ _ (combine yp (fun _ => g (f d)))
    apply Template.everywhere _ (g (f d))
    intro Z j Ξ hj z
    change ND Ξ (instantiate _ (Blocks.join _ _ _) (reduce p))
    rw [reducedLeaf]
    simp only [comp_combine,first_combine,last_combine]
    apply ND.pair
    · exact (((P.shift f).shift g).body (g ∘ first xs) yp).transport hyp j
        (((Extends.refl Θ).cons T.form.neg).comp hj)
    · apply ND.impI
      have hn : ND Ξ ((T.form.neg).ren j) := (ND.hyp (.head Θ)).transport j hj
      have contra := T.ren_form j
      change ND Ξ (T.form.ren j).neg at hn
      rw [contra] at hn
      exact .exFalso (.absurd (hn.add _) (.hyp (.head _)))


theorem PrefixRefutation.toND {p : Matrix (Atom arity s.Vars)}
    (r : PrefixRefutation (s := s) p) (J : Substitution arity sig) (d : W)
    (Γ : List (Expr sig W)) (hp : ND Γ (matrixTemplate J p W).form) : ND Γ .bot := by
  induction r with
  | propositional h =>
    exact .absurd ((h.toND _).weaken (by simp)) hp
  | @one k m R arity p h =>
    apply h.toND J Γ
    have eq : degreeOneExpr J (flatten p) W = (matrixTemplate J p W).form := by
      apply congrArg (Expr.all k)
      apply congrArg (Expr.ex m)
      change instantiate _ _ (p.map _) = instantiate _ _ p
      rw [instantiate_map]
      apply congrArg (fun f => instantiate J f p)
      funext i
      rcases i with (_ | _) | i <;> first | rfl | exact i.elim
    exact eq ▸ hp
  | @lower R arity k m u v t p _ ih =>
    exact ih (replaceMarker J p) (reduce_ND J p d hp)

end Goedel
