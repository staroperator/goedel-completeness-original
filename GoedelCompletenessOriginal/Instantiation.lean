import GoedelCompletenessOriginal.Deduction

namespace Goedel

variable {R S : Type} {arity : R → Nat} {sig : S → Nat}

/-- A capture-free functional substitution for predicate letters. -/
abbrev Substitution (arity : R → Nat) (sig : S → Nat) :=
  (r : R) → Expr sig (Fin (arity r))

def instantiate (J : Substitution arity sig) (e : V → W) (p : Matrix (Atom arity V)) :=
  p.expr fun a => (J a.rel).ren (e ∘ a.arg)

@[simp] theorem ren_instantiate (J : Substitution arity sig) (e : V → W) (p : Matrix (Atom arity V))
    (f : W → X) : (instantiate J e p).ren f = instantiate J (f ∘ e) p := by
  simp [instantiate,Function.comp_def]

@[simp] theorem instantiate_map (J : Substitution arity sig) (e : W → X)
    (p : Matrix (Atom arity V)) (f : V → W) :
    instantiate J e (p.map (Atom.rename f)) = instantiate J (e ∘ f) p := by
  simp [instantiate]
  rfl

theorem instantiate_agree (J : Substitution arity sig) (p : Matrix (Atom arity V))
    (e f : V → W) (h : ∀ a ∈ p.atoms, ∀ i, e (a.arg i) = f (a.arg i)) :
    instantiate J e p = instantiate J f p := by
  induction p with
  | atom a => exact congrArg (J a.rel).ren (funext fun i => h _ (by simp [Matrix.atoms]) i)
  | bot => rfl
  | neg p ih => exact congrArg Expr.neg (ih h)
  | conj p q ih jh =>
    change (instantiate J e p).conj (instantiate J e q) = (instantiate J f p).conj (instantiate J f q)
    exact congr (congrArg Expr.conj (ih fun a ha => h a (List.mem_append_left _ ha)))
      (jh fun a ha => h a (List.mem_append_right _ ha))

def degreeOneExpr (J : Substitution arity sig) (p : Body arity k m) (V : Type) : Expr sig V :=
  .all k (.ex m (instantiate J (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) p))

private theorem lift_degreeOne (J : Substitution arity sig) (p : Body arity k m) (f : V → W) :
    (degreeOneExpr J p V).ren f = degreeOneExpr J p W := by
  simp [degreeOneExpr,Expr.ren]
  apply congrArg (fun e => instantiate J e p)
  funext i; cases i <;> rfl

/-- Transfer an expansion with arbitrary fresh names to ordinary quantifier rules.
Predicate letters may stand for whole formulas throughout the deduction. -/
theorem Refutes.toND (p : Body arity k m) (J : Substitution arity sig)
    {n q} (r : Refutes p n q) (bounds : ∀ a ∈ q.atoms, ∀ i, a.arg i < n)
    (e : Nat → V) (Γ : List (Expr sig V))
    (hp : ND Γ (degreeOneExpr J p V)) (hq : ND Γ (instantiate J e q)) : ND Γ .bot := by
  induction r generalizing V with
  | close h =>
    have hn := h.toND (fun a => (J a.rel).ren (e ∘ a.arg))
    exact .absurd (hn.weaken (by simp)) hq
  | reserve le _ ih => exact ih (fun a ha i => Nat.lt_of_lt_of_le (bounds a ha i) le) e Γ hp hq
  | @inst n base q x old fresh _ ih =>
    let xs := e ∘ x
    let next (i : Nat) : Fin m ⊕ V :=
      if h : base ≤ i ∧ i-base < m then .inl ⟨i-base,h.2⟩ else .inr (e i)
    have agree {i} (hi : i < base) : next i = .inr (e i) := by simp [next,Nat.not_le.mpr hi]
    have wit (j : Fin m) : next (base+j.val) = .inl j := by simp [next]
    let emb : Fin k ⊕ Fin m → Fin m ⊕ V := Sum.elim (Sum.inr ∘ xs) (Sum.inl (β := V))
    have ex : ND Γ (.ex m (instantiate J emb p)) := by
      have h := ND.allE xs hp
      change ND Γ (.ex m ((instantiate J _ p).ren _)) at h
      rw [ren_instantiate] at h
      have eq : Sum.map id (Sum.elim xs id) ∘ Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl = emb := by
        funext i; cases i <;> rfl
      exact eq ▸ h
    apply ND.exE (q := .bot) ex
    let Δ := instantiate J emb p :: Γ.map (Expr.ren Sum.inr)
    apply ih (V := Fin m ⊕ V) _ next Δ
    · exact ((lift_degreeOne J p Sum.inr) ▸ hp.rename Sum.inr).weaken
        (fun _ h => List.mem_cons_of_mem _ h)
    · apply ND.pair
      · have eq := instantiate_agree J q next (Sum.inr ∘ e)
          (fun a ha i => agree (Nat.lt_of_lt_of_le (bounds a ha i) fresh))
        change ND Δ (instantiate J next q)
        rw [eq,←ren_instantiate]
        exact (hq.rename Sum.inr).weaken (fun _ h => List.mem_cons_of_mem _ h)
      · change ND Δ (instantiate J next (p.map (Atom.rename (Sum.elim x (fun j => base+j.val)))))
        rw [instantiate_map]
        have eq : next ∘ Sum.elim x (fun j : Fin m => base+j.val) = emb := by
          funext i
          cases i with
          | inl j => exact agree (Nat.lt_of_lt_of_le (old j) fresh)
          | inr j => exact wit j
        rw [eq]
        exact .hyp (by simp [Δ])
    · intro a ha i
      rcases List.mem_append.mp ha with ha | ha
      · have := bounds a ha i; omega
      · obtain ⟨atom,_,rfl⟩ := map_atom_mem _ _ _ ha
        change Sum.elim x (fun j : Fin m => base+j.val) (atom.arg i) < _
        cases atom.arg i with
        | inl j => exact Nat.lt_of_lt_of_le (old j) (by omega)
        | inr j => simp

theorem Refutable.toND {p : Body arity k m} (r : Refutable p) (J : Substitution arity sig)
    (Γ : List (Expr sig V)) (hp : ND Γ (degreeOneExpr J p V)) : ND Γ .bot := by
  apply ND.fresh
  exact Refutes.toND p J r (by simp [Matrix.atoms]) (fun _ => Sum.inl ())
    _ ((lift_degreeOne J p Sum.inr) ▸ hp.rename Sum.inr) (.negI (.hyp (.head _)))

end Goedel
