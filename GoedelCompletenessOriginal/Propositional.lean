import GoedelCompletenessOriginal.Basic

namespace Goedel

/-- Classical natural deduction for the propositional part of the calculus. -/
inductive Derives {A : Type} : List (Matrix A) → Matrix A → Prop where
  | hyp : p ∈ Γ → Derives Γ p
  | pair : Derives Γ p → Derives Γ q → Derives Γ (.conj p q)
  | left : Derives Γ (.conj p q) → Derives Γ p
  | right : Derives Γ (.conj p q) → Derives Γ q
  | introNeg : Derives (p :: Γ) .bot → Derives Γ (.neg p)
  | contra : Derives Γ (.neg p) → Derives Γ p → Derives Γ .bot
  | cases : Derives (p :: Γ) q → Derives (.neg p :: Γ) q → Derives Γ q

theorem Derives.sound {Γ : List (Matrix A)} {p : Matrix A} (h : Derives Γ p) (v : A → Prop)
    (hs : ∀ q ∈ Γ, Matrix.eval (A := A) v q) : p.eval v := by
  classical
  induction h with
  | hyp hp => exact hs _ hp
  | pair _ _ ih jh => exact ⟨ih hs,jh hs⟩
  | left _ ih => exact (ih hs).1
  | right _ ih => exact (ih hs).2
  | introNeg _ ih => exact fun hp => ih (by simpa using And.intro hp hs)
  | contra _ _ ih jh => exact ih hs (jh hs)
  | @cases p _ _ _ _ ih jh =>
    by_cases hp : p.eval v
    · exact ih (by simpa using And.intro hp hs)
    · exact jh (by simpa [Matrix.eval] using And.intro hp hs)

private def signed (p : Matrix A) (b : Prop) [Decidable b] := if b then p else p.neg

private theorem truthRow (v : A → Prop) (p : Matrix A) :
    ∀ Γ, (∀ a ∈ p.atoms, (by classical exact signed (.atom a) (v a)) ∈ Γ) →
      Derives Γ (by classical exact signed p (p.eval v)) := by
  classical
  induction p with
  | atom a => exact fun Γ h => .hyp (h a (by simp [Matrix.atoms]))
  | bot =>
    intro Γ _
    simp [signed, Matrix.eval]
    exact .introNeg (.hyp (by simp))
  | neg p ih =>
    intro Γ h
    by_cases hp : p.eval v
    · simp [signed, Matrix.eval, hp]
      apply Derives.introNeg
      apply Derives.contra (p := p) (.hyp (by simp))
      simpa [signed,hp] using ih (p.neg :: Γ) (fun a ha => List.mem_cons_of_mem _ (h a ha))
    · simpa [signed, Matrix.eval,hp] using ih Γ h
  | conj p q ih jh =>
    intro Γ h
    have lp := fun a (ha : a ∈ p.atoms) => h a (List.mem_append_left _ ha)
    have rq := fun a (ha : a ∈ q.atoms) => h a (List.mem_append_right _ ha)
    by_cases hp : p.eval v
    · by_cases hq : q.eval v
      · simp [signed, Matrix.eval,hp,hq]
        exact .pair (by simpa [signed,hp] using ih Γ lp) (by simpa [signed,hq] using jh Γ rq)
      · simp [signed, Matrix.eval,hq]
        apply Derives.introNeg
        apply Derives.contra (p := q) _ (.right (p := p) (.hyp (by simp)))
        simpa [signed,hq] using jh (p.conj q :: Γ) (fun a ha => List.mem_cons_of_mem _ (rq a ha))
    · simp [signed, Matrix.eval,hp]
      apply Derives.introNeg
      apply Derives.contra (p := p) _ (.left (q := q) (.hyp (by simp)))
      simpa [signed,hp] using ih (p.conj q :: Γ) (fun a ha => List.mem_cons_of_mem _ (lp a ha))

theorem propositional_complete (p : Matrix A) (h : ∀ v, p.eval v) : Derives [] p := by
  classical
  suffices aux : ∀ (l : List A) Γ (v : A → Prop),
      (∀ a ∈ p.atoms, a ∉ l → signed (.atom a) (v a) ∈ Γ) → Derives Γ p by
    exact aux p.atoms [] (fun _ => False) (by simp)
  intro l
  induction l with
  | nil =>
    intro Γ v hv
    simpa [signed, h v] using truthRow v p Γ (by simpa using hv)
  | cons a l ih =>
    intro Γ v hv
    apply Derives.cases (p := .atom a)
    · apply ih _ (fun x => x = a ∨ v x)
      intro x hx hn
      by_cases he : x = a
      · simp [he,signed]
      · simpa [he] using List.mem_cons_of_mem (.atom a) (hv x hx (by simp [he,hn]))
    · apply ih _ (fun x => x ≠ a ∧ v x)
      intro x hx hn
      by_cases he : x = a
      · simp [he,signed]
      · simpa [he] using List.mem_cons_of_mem (.neg (.atom a)) (hv x hx (by simp [he,hn]))

end Goedel
