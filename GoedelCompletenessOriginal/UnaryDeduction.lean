import GoedelCompletenessOriginal.NormalDeduction

/-! Elimination of the proof construction's finite quantifier blocks. -/
namespace Goedel
variable {R V W X : Type} {arity : R → Nat}

@[simp] theorem Formula.rename_comp (p : Formula arity V) (f : V → W) (g : W → X) :
    (p.rename f).rename g = p.rename (g ∘ f) := by
  induction p generalizing W X with
  | atom => rfl
  | bot => rfl
  | neg p ih => simp [rename,ih]
  | conj p q ih jh => simp [rename,ih,jh]
  | all p ih => simp [rename,ih,Option.map_comp_map]

@[simp] theorem Formula.rename_id (p : Formula arity V) : p.rename id = p := by
  induction p <;> simp [rename, *] <;> rfl

private structure Family (arity : R → Nat) (V : Type) where
  get {W : Type} (e : V → W) : Formula arity W
  natural {W X : Type} (e : V → W) (f : W → X) : (get e).rename f = get (f ∘ e)

private def Family.pull (P : Family arity V) (f : V → W) : Family arity W where
  get e := P.get (e ∘ f)
  natural e g := P.natural (e ∘ f) g

private def Family.abstractOne (P : Family arity (Option V)) : Family arity V where
  get e := .all (P.get (Option.map e))
  natural e f := by
    apply congrArg Formula.all
    rw [P.natural,Option.map_comp_map]

private def splitHead : Fin (n+1) ⊕ V → Fin n ⊕ Option V :=
  Sum.elim (Fin.cases (.inr none) Sum.inl) (Sum.inr ∘ some)

private def universals {V : Type} (k : Nat) (P : Family arity (Fin k ⊕ V)) : Family arity V :=
  match k with
  | 0 => P.pull (Sum.elim Fin.elim0 id)
  | n+1 => (universals n (P.pull splitHead)).abstractOne

private theorem coords (x : Fin (n+1) → W) (e : V → W) :
    Sum.elim (x ∘ Fin.succ) (bindVar (x 0) e) ∘ splitHead = Sum.elim x e := by
  funext i
  rcases i with j | j
  · exact Fin.cases rfl (fun _ => rfl) j
  · rfl

private theorem tupleE (P : Family arity (Fin k ⊕ V)) (e : V → W)
    (h : Deduction Γ ((universals k P).get e)) (x : Fin k → W) :
    Deduction Γ (P.get (Sum.elim x e)) := by
  induction k generalizing V with
  | zero =>
    have eq : e ∘ Sum.elim Fin.elim0 id = Sum.elim x e := by
      funext i; rcases i with i | i; exact i.elim0; rfl
    exact eq ▸ h
  | succ n ih =>
    let Q := universals n (P.pull splitHead)
    have head := Deduction.allE (x 0) h
    change Deduction Γ ((Q.get (Option.map e)).rename _) at head
    rw [Q.natural] at head
    have eq : bindVar (x 0) id ∘ Option.map e = bindVar (x 0) e := by
      funext i; cases i <;> rfl
    have tail := ih (P.pull splitHead) (bindVar (x 0) e) (eq ▸ head) (x ∘ Fin.succ)
    exact coords x e ▸ tail

private theorem tupleI (P : Family arity (Fin k ⊕ V)) (e : V → W)
    (h : ∀ {Y : Type} (f : W → Y) (x : Fin k → Y),
      Deduction (Γ.map (Formula.rename f)) (P.get (Sum.elim x (f ∘ e)))) :
    Deduction Γ ((universals k P).get e) := by
  induction k generalizing V W with
  | zero =>
    have eq : Sum.elim (Fin.elim0 : Fin 0 → W) (id ∘ e) = e ∘ Sum.elim Fin.elim0 id := by
      funext i; rcases i with i | i; exact i.elim0; rfl
    change Deduction Γ (P.get (e ∘ Sum.elim Fin.elim0 id))
    rw [←eq]
    simpa [show (Formula.rename id : Formula arity W → _) = id from funext Formula.rename_id] using h id Fin.elim0
  | succ n ih =>
    apply Deduction.allI
    apply ih (P.pull splitHead) (Option.map e)
    intro Y f x
    let xs : Fin (n+1) → Y := Fin.cases (f none) x
    have eq : Sum.elim xs ((f ∘ some) ∘ e) =
        Sum.elim x (f ∘ Option.map e) ∘ splitHead := by
      funext i; rcases i with i | i
      · exact Fin.cases rfl (fun _ => rfl) i
      · rfl
    change Deduction _ (P.get _)
    rw [←eq]
    simpa [List.map_map,Function.comp_def] using h (f ∘ some) xs

private def Family.not (P : Family arity V) : Family arity V where
  get e := (P.get e).neg
  natural e f := congrArg Formula.neg (P.natural e f)

private def unpack {V : Type} (p : Expr arity V) : Family arity V :=
  match p with
  | .rel a => ⟨fun e => .atom (a.rename e),fun _ _ => rfl⟩
  | .bot => ⟨fun _ => .bot,fun _ _ => rfl⟩
  | .neg p => (unpack p).not
  | .conj p q =>
    ⟨fun e => ((unpack p).get e).conj ((unpack q).get e),fun e f => by
      change (((unpack p).get e).rename f).conj (((unpack q).get e).rename f) = _
      rw [(unpack p).natural,(unpack q).natural]⟩
  | .all k p => universals k (unpack p)
  | .ex k p => (universals k (unpack p).not).not


private theorem univ_eq (P : Family arity (Fin k ⊕ V)) (Q : Family arity (Fin k ⊕ U))
    (e : V → W) (d : U → W)
    (h : ∀ {Y : Type} (f : W → Y) (x : Fin k → Y),
      P.get (Sum.elim x (f ∘ e)) = Q.get (Sum.elim x (f ∘ d))) :
    (universals k P).get e = (universals k Q).get d := by
  induction k generalizing V U W with
  | zero =>
    have he {A : Type} (a : A → W) : a ∘ Sum.elim Fin.elim0 id =
        Sum.elim (Fin.elim0 : Fin 0 → W) (id ∘ a) := by
      funext i; rcases i with i | i; exact i.elim0; rfl
    change P.get (e ∘ _) = Q.get (d ∘ _)
    rw [he e,he d]; exact h id Fin.elim0
  | succ n ih =>
    apply congrArg Formula.all
    apply ih (P.pull splitHead) (Q.pull splitHead) (Option.map e) (Option.map d)
    intro Y f x
    let xs : Fin (n+1) → Y := Fin.cases (f none) x
    have he {A : Type} (a : A → W) :
        Sum.elim x (f ∘ Option.map a) ∘ splitHead = Sum.elim xs ((f ∘ some) ∘ a) := by
      funext i; rcases i with i | i
      · exact Fin.cases rfl (fun _ => rfl) i
      · rfl
    change P.get _ = Q.get _
    rw [he e,he d]
    exact h _ xs

private theorem unpack_ren (p : Expr arity V) (f : V → W) (e : W → X) :
    (unpack (p.ren f)).get e = (unpack p).get (e ∘ f) := by
  have eq {A B C Y : Type} (x : A → Y) (g : B → C) (d : C → Y) :
      Sum.elim x d ∘ Sum.map id g = Sum.elim x (d ∘ g) := by
    funext i; cases i <;> rfl
  induction p generalizing W X with
  | rel => rfl
  | bot => rfl
  | neg p ih => exact congrArg Formula.neg (ih ..)
  | conj p q ih jh => exact congr (congrArg Formula.conj (ih ..)) (jh ..)
  | all k p ih =>
    apply univ_eq
    intro Y g x
    exact (ih ..).trans (congrArg (unpack p).get (eq ..))
  | ex k p ih =>
    apply congrArg Formula.neg
    apply univ_eq
    intro Y g x
    exact congrArg Formula.neg ((ih ..).trans (congrArg (unpack p).get (eq ..)))

private def context (Γ : List (Expr arity V)) (e : V → W) :=
  Γ.map fun p => (unpack p).get e

private theorem context_ren (Γ : List (Expr arity V)) (f : V → W) (e : W → X) :
    context (Γ.map (Expr.ren f)) e = context Γ (e ∘ f) := by
  simp [context,List.map_map,Function.comp_def,unpack_ren]

private theorem context_map (Γ : List (Expr arity V)) (e : V → W) (f : W → X) :
    (context Γ e).map (Formula.rename f) = context Γ (f ∘ e) := by
  simp [context,List.map_map,Function.comp_def,Family.natural]

private theorem translate {Γ : List (Expr arity V)} {p} (h : ND Γ p) (e : V → W) :
    Deduction (context Γ e) ((unpack p).get e) := by
  induction h generalizing W with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | pair _ _ ih jh => exact .conjI (ih e) (jh e)
  | left _ ih => exact .conjEL (ih e)
  | right _ ih => exact .conjER (ih e)
  | negI _ ih => exact .negI (ih e)
  | absurd _ _ ih jh => exact .negE (ih e) (jh e)
  | raa _ ih => exact .classicalContradiction (ih e)
  | allI _ ih =>
    apply tupleI
    intro Y f x
    have h := ih (Sum.elim x (f ∘ e))
    rw [context_ren] at h
    rw [context_map]; exact h
  | allE x _ ih =>
    unfold At
    rw [unpack_ren]
    have eq : e ∘ Sum.elim x id = Sum.elim (e ∘ x) e := by funext i; cases i <;> rfl
    rw [eq]; exact tupleE _ e (ih e) (e ∘ x)
  | @exI k V Γ p x _ ih =>
    apply Deduction.negI
    have hn := tupleE (unpack p).not e (Deduction.hyp (.head (context Γ e))) (e ∘ x)
    have hp := ih e
    unfold At at hp
    rw [unpack_ren] at hp
    have eq : e ∘ Sum.elim x id = Sum.elim (e ∘ x) e := by funext i; cases i <;> rfl
    rw [eq] at hp
    exact .negE hn (hp.weaken (fun _ hi => .tail _ hi))
  | @exE V Γ k p q _ _ ih jh =>
    apply Deduction.classicalContradiction
    apply Deduction.negE ((ih e).weaken (fun _ hi => .tail _ hi))
    apply tupleI
    intro Y f x
    apply Deduction.negI
    have hq := jh (Sum.elim x (f ∘ e))
    change Deduction (_ :: context (Γ.map (Expr.ren Sum.inr)) _) _ at hq
    rw [context_ren,unpack_ren] at hq
    simp only [List.map_cons,Formula.rename,context_map]
    apply Deduction.negE (Deduction.hyp (.tail _ (.head _)))
    rw [Family.natural]
    apply hq.weaken
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .head _
    · exact .tail _ (.tail _ ha)
  | weaken _ sub ih =>
    apply (ih e).weaken
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨p,sub p hp,rfl⟩
  | rename f _ ih =>
    rw [context_ren,unpack_ren]; exact ih _
  | fresh _ ih =>
    apply Deduction.fresh
    let g := Sum.elim (fun _ : Unit => (none : Option W)) (some ∘ e)
    have h := ih g
    rw [context_ren,unpack_ren] at h
    rw [context_map,Family.natural]; exact h


private theorem unpack_read (p : Formula arity V) (e : V → W) (d : W → X) :
    (unpack (p.read e)).get d = p.rename (d ∘ e) := by
  induction p generalizing W X with
  | atom => rfl
  | bot => rfl
  | neg p ih => exact congrArg Formula.neg (ih ..)
  | conj p q ih jh => exact congr (congrArg Formula.conj (ih ..)) (jh ..)
  | all p ih =>
    apply congrArg Formula.all
    exact (ih ..).trans (congrArg p.rename (funext fun i => by cases i <;> rfl))

/-- Each block-quantifier derivation of an input formula expands to a
derivation using only the single-variable rules in the specification. -/
theorem ND.toDeduction {p : Formula arity V} (h : ND [] (p.read id)) : Deduction [] p := by
  have d := translate h id
  rwa [unpack_read,show (id ∘ id : V → V) = id from rfl, Formula.rename_id] at d

theorem Formula.eval_rename (p : Formula arity V) (I : Atom arity D → Prop) (e : W → D)
    (f : V → W) : (p.rename f).eval I e ↔ p.eval I (e ∘ f) := by
  induction p generalizing W with
  | atom => rfl
  | bot => rfl
  | neg p ih => exact not_congr (ih ..)
  | conj p q ih jh => exact and_congr (ih ..) (jh ..)
  | all p ih =>
    apply forall_congr'
    intro x
    have eq : bindVar x e ∘ Option.map f = bindVar x (e ∘ f) := by funext i; cases i <;> rfl
    exact (ih ..).trans (eq ▸ Iff.rfl)

theorem Deduction.sound {Γ : List (Formula arity V)} {p} (h : Deduction Γ p) [Nonempty D]
    (I : Atom arity D → Prop) : ∀ e, (∀ q ∈ Γ, q.eval I e) → p.eval I e := by
  induction h with
  | hyp h => exact fun _ hs => hs _ h
  | conjI _ _ ih jh => exact fun e hs => ⟨ih e hs,jh e hs⟩
  | conjEL _ ih => exact fun e hs => (ih e hs).1
  | conjER _ ih => exact fun e hs => (ih e hs).2
  | negI _ ih => exact fun e hs hp => ih e (by simpa using And.intro hp hs)
  | negE _ _ ih jh => exact fun e hs => ih e hs (jh e hs)
  | classicalContradiction _ ih =>
    exact fun e hs => Classical.byContradiction fun hn => ih e (by simpa [Formula.eval] using And.intro hn hs)
  | allI _ ih =>
    intro e hs d
    apply ih
    simpa [Formula.eval_rename,Function.comp_def,bindVar] using hs
  | allE x _ ih =>
    intro e hs
    apply (Formula.eval_rename ..).mpr
    have eq : e ∘ bindVar x id = bindVar (e x) e := by funext i; cases i <;> rfl
    exact eq ▸ (ih e hs) (e x)
  | weaken _ sub ih => exact fun e hs => ih e (fun a ha => hs a (sub a ha))
  | rename f _ ih =>
    intro e hs
    apply (Formula.eval_rename ..).mpr
    exact ih _ (fun a ha => (Formula.eval_rename ..).mp (hs _ (List.mem_map.mpr ⟨_,ha,rfl⟩)))
  | fresh _ ih =>
    intro e hs
    have h := ih (bindVar (Classical.choice ‹Nonempty D›) e) (by
      simpa [Formula.eval_rename,Function.comp_def,bindVar] using hs)
    simpa [Formula.eval_rename,Function.comp_def,bindVar] using h

end Goedel
