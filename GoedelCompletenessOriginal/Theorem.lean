import GoedelCompletenessOriginal.NormalDeduction

namespace Goedel
open Scoped

variable {R V W D : Type} {arity : R → Nat}

/-- Closed-theorem provability in classical first-order natural deduction. -/
def Provable (p : Sentence arity) := ND [] (p.read (id : Empty → Empty))

private def letters (arity : R → Nat) : Substitution arity arity :=
  fun r => .rel ⟨r,id⟩

private theorem closedTemplate (p : Normal arity Empty) (W : Type) :
    matrixTemplate (letters arity) (closedMatrix p) W = normalTemplate p Empty.elim := by
  apply Template.extensional
  intro X f z
  change instantiate _ _ (p.body.map _) = _
  rw [instantiate_map]
  unfold normalTemplate instantiate
  apply congrArg p.body.expr
  funext a
  apply congrArg Expr.rel
  apply congrArg (Atom.mk a.rel)
  funext i
  rcases he : a.arg i with n | n
  · exact n.elim
  · simp [Function.comp_def,he]

/-- Eliminate the auxiliary predicate letters and finite expansion steps from
a certificate, producing an ordinary first-order deduction in the input signature. -/
theorem ExpansionProof.toND {p : Sentence arity} (proof : ExpansionProof p) : Provable p := by
  apply ND.raa
  apply ND.fresh
  let e : Empty → Unit ⊕ Empty := Empty.elim
  have hp : ND [((p.read id).neg).ren (Sum.inr (α := Unit))] (p.read e).neg := by
    have eq : (p.read id).ren (Sum.inr (α := Unit)) = p.read e := by
      rw [Formula.ren_read]
      apply congrArg p.read
      exact funext fun i => i.elim
    exact eq ▸ (ND.hyp (List.Mem.head [] ) : ND [((p.read id).ren Sum.inr).neg] _)
  have normal := prenex_toND p e (Sum.inl ()) false _ hp
  apply PrefixRefutation.toND proof (letters arity) (Sum.inl ()) _
  rw [closedTemplate]
  exact normal

theorem Formula.eval_read (p : Formula arity V) (I : Atom arity D → Prop) (e : V → W) (ρ : W → D) :
    (p.read e).eval I ρ ↔ p.eval I (ρ ∘ e) := by
  induction p generalizing W with
  | atom => rfl
  | bot => rfl
  | neg p ih => exact not_congr (ih ..)
  | conj p q ih jh => exact and_congr (ih ..) (jh ..)
  | all p ih =>
    constructor
    · intro h d
      have hi := (ih _ (Sum.elim (fun _ : Fin 1 => d) ρ)).mp (h (fun _ => d))
      have eq : Sum.elim (fun _ : Fin 1 => d) ρ ∘ bindVar (.inl 0) (Sum.inr ∘ e) =
          bindVar d (ρ ∘ e) := by funext i; cases i <;> rfl
      exact eq ▸ hi
    · intro h x
      apply (ih ..).mpr
      have eq : Sum.elim x ρ ∘ bindVar (.inl (0 : Fin 1)) (Sum.inr ∘ e) =
          bindVar (x 0) (ρ ∘ e) := by funext i; cases i <;> rfl
      exact eq ▸ h (x 0)

/-- Gödel completeness for equality-free first-order relational sentences. -/
theorem goedel_completeness (p : Sentence arity) : Valid p ↔ Provable p := by
  constructor
  · exact fun hp => ((expansion_complete p).mp hp).toND
  · intro h D _ I
    exact (p.eval_read I id (Empty.elim : Empty → D)).mp
      (ND.sound h I Empty.elim (by simp))

theorem unprovable_has_countermodel (p : Sentence arity) (h : ¬ Provable p) :
    ∃ I : Atom arity Nat → Prop, ¬ p.eval I Empty.elim := by
  rcases proof_or_countermodel p with proof | model
  · exact False.elim (h proof.toND)
  · exact model

end Goedel

namespace Goedel
open Scoped

variable {R : Type} {arity : R → Nat}

/-- Existential closure of the free coordinates of a normal form. -/
private def closeFree (p : Normal arity (Fin n)) :
    Matrix (Atom arity (Blocks.bind 0 n p.blocks).Vars) :=
  p.body.map (Atom.rename (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))

private theorem closeFree_model (p : Normal arity (Fin n)) (I : Atom arity D → Prop)
    (h : Satisfies (s := .bind 0 n p.blocks) (closeFree p) I) : ∃ e, p.eval I e := by
  obtain ⟨e,he⟩ := h Fin.elim0
  refine ⟨e,(p.blocks.congrRun ?_).mp he⟩
  intro z
  refine (Matrix.eval_map ..).trans ?_
  have eq : Blocks.join (Fin.elim0 : Fin 0 → D) e z ∘ Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr =
      Sum.elim e z := by funext i; cases i <;> rfl
  exact Iff.of_eq (congrArg (fun f => p.body.eval fun a => I (Atom.rename f a)) eq)

private theorem closeFree_deduction (p : Normal arity (Fin n)) (e : Fin n → W)
    (h : ND Γ (normalTemplate p e).form) :
    ND Γ (matrixTemplate (letters arity) (closeFree p) W).form := by
  let T := matrixTemplate (letters arity) (closeFree p) W
  apply T.introPair
  intro X f Δ hf x
  apply Template.give (T.shift f) x (f ∘ e)
  have eq : (T.shift f).body x (f ∘ e) = (normalTemplate p e).shift f := by
    apply Template.extensional
    intro Y g z
    change instantiate _ _ (p.body.map _) = _
    rw [instantiate_map]
    unfold instantiate
    apply congrArg p.body.expr
    funext a
    apply congrArg Expr.rel
    apply congrArg (Atom.mk a.rel)
    funext i
    cases he : a.arg i <;> simp [Function.comp_def,he]
  exact eq ▸ (normalTemplate p e).transport h f hf

/-- Every formula with a finite free-variable context is provable or fails
under a particular assignment on the natural numbers. -/
theorem open_proof_or_countermodel (p : Formula arity (Fin n)) :
    ND [] (p.read id) ∨ ∃ (I : Atom arity Nat → Prop) (e : Fin n → Nat), ¬ p.eval I e := by
  let A := prenex p false
  rcases prefix_dichotomy (.bind 0 n A.blocks) (closeFree A) with r | ⟨I,h⟩
  · left
    apply ND.raa
    apply ND.fresh
    let e : Fin n → Unit ⊕ Fin n := Sum.inr
    have hp : ND [((p.read id).neg).ren e] (p.read e).neg := by
      change ND [((p.read id).ren e).neg] _
      rw [Formula.ren_read]
      exact .hyp (.head _)
    exact r.toND (letters arity) (Sum.inl ()) _ (closeFree_deduction A e
      (prenex_toND p e (Sum.inl ()) false _ hp))
  · obtain ⟨e,he⟩ := closeFree_model _ I h
    exact .inr ⟨I,e,(prenex_correct p I e false).mp he⟩

theorem open_completeness (p : Formula arity (Fin n)) :
    (∀ (D : Type) [Nonempty D] (I : Atom arity D → Prop) e, p.eval I e) ↔ ND [] (p.read id) := by
  constructor
  · intro valid
    rcases open_proof_or_countermodel p with hp | ⟨I,e,h⟩
    · exact hp
    · exact False.elim (h (valid Nat I e))
  · intro hp D _ I e
    exact (p.eval_read I id e).mp (hp.sound I e (by simp))

end Goedel
