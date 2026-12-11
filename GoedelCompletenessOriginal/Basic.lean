import Std

namespace Goedel

/-- A propositional matrix over atoms of type A. -/
inductive Matrix (A : Type) where
  | atom (a : A)
  | bot
  | neg (p : Matrix A)
  | conj (p q : Matrix A)

namespace Matrix

def eval (v : A → Prop) : Matrix A → Prop
  | .atom a => v a
  | .bot => False
  | .neg p => ¬ p.eval v
  | .conj p q => p.eval v ∧ q.eval v

def map (f : A → B) : Matrix A → Matrix B
  | .atom a => .atom (f a)
  | .bot => .bot
  | .neg p => .neg (p.map f)
  | .conj p q => .conj (p.map f) (q.map f)

theorem eval_map (p : Matrix A) (f : A → B) (v : B → Prop) :
    (p.map f).eval v ↔ p.eval (v ∘ f) := by
  induction p <;> simp_all [map, eval, Function.comp_def]

def atoms : Matrix A → List A
  | .atom a => [a]
  | .bot => []
  | .neg p => p.atoms
  | .conj p q => p.atoms ++ q.atoms

theorem local_eval (p : Matrix A) (v w : A → Prop)
    (h : ∀ a ∈ p.atoms, v a ↔ w a) : p.eval v ↔ p.eval w := by
  induction p with
  | atom a => exact h a (by simp [atoms])
  | bot => rfl
  | neg p ih => exact not_congr (ih h)
  | conj p q ih jh =>
    exact and_congr (ih fun a ha => h a (List.mem_append_left _ ha))
      (jh fun a ha => h a (List.mem_append_right _ ha))

end Matrix

/-- A node fixes finitely many atom values and can extend to every finite stage. -/
private def Live (p : Nat → Matrix A) (s : List (A × Prop)) :=
  ∀ n, ∃ v : A → Prop, (∀ e ∈ s, v e.1 ↔ e.2) ∧ ∀ i < n, (p i).eval v

private theorem splitLive {p : Nat → Matrix A} {s} (hs : Live p s) (a : A) :
    ∃ b : Prop, Live p ((a,b)::s) := by
  classical
  by_cases ht : Live p ((a,True)::s)
  · exact ⟨_, ht⟩
  refine ⟨False, ?_⟩
  unfold Live at ht
  replace ht := Classical.not_forall.mp ht
  obtain ⟨k, hk⟩ := ht
  intro n
  obtain ⟨v, h, hv⟩ := hs (max k n)
  have hn : ¬ v a := by
    intro ha
    apply hk
    refine ⟨v, ?_, fun i hi => hv i (Nat.lt_of_lt_of_le hi (Nat.le_max_left ..))⟩
    simpa [ha] using h
  refine ⟨v, ?_, fun i hi => hv i (Nat.lt_of_lt_of_le hi (Nat.le_max_right ..))⟩
  simpa [hn] using h

private theorem extendLive {p : Nat → Matrix A} {s} (h : Live p s) (as : List A) :
    ∃ t, Live p t ∧ (∀ e ∈ s, e ∈ t) ∧ ∀ a ∈ as, ∃ b : Prop, (a,b) ∈ t := by
  induction as generalizing s with
  | nil => exact ⟨s,h,by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨b, hb⟩ := splitLive h a
    obtain ⟨t, ht, inc, cover⟩ := ih hb
    exact ⟨t,ht, fun e he => inc e (by simp [he]), by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, inc _ (by simp)⟩
      · exact cover x hx⟩

/-- Gödel's coherent selection from finite truth tables. Only atoms occurring in
the matrices are assigned along the branch, so the alphabet need not be countable. -/
theorem coherent {p : Nat → Matrix A}
    (h : ∀ n, ∃ v, ∀ i < n, (p i).eval v) : ∃ v, ∀ i, (p i).eval v := by
  classical
  let Node := {s : List (A × Prop) // Live p s}
  let child (n : Nat) (s : Node) := extendLive s.property (p n).atoms
  let step (n : Nat) (s : Node) : Node :=
    ⟨(child n s).choose, (child n s).choose_spec.1⟩
  let path : Nat → Node := Nat.rec ⟨[], by simpa [Live] using h⟩ step
  have inc (n) : ∀ e ∈ (path n).val, e ∈ (path (n+1)).val :=
    (child n (path n)).choose_spec.2.1
  have mono {i j : Nat} (le : i ≤ j) : ∀ e ∈ (path i).val, e ∈ (path j).val := by
    induction le with
    | refl => simp
    | step _ ih => exact fun e he => inc _ e (ih e he)
  let v (a : A) := ∃ n, (a,True) ∈ (path n).val
  refine ⟨v, fun i => ?_⟩
  obtain ⟨w, hw, hp⟩ := (path (i+1)).property (i+1)
  apply ((p i).local_eval w v ?_).mp (hp i (by omega))
  intro a ha
  obtain ⟨b,hb⟩ := (child i (path i)).choose_spec.2.2 a ha
  change (a,b) ∈ (path (i+1)).val at hb
  change w a ↔ ∃ n, (a,True) ∈ (path n).val
  constructor
  · intro wa
    have eq : b = True := propext ⟨fun _ => trivial, fun _ => (hw _ hb).mp wa⟩
    exact ⟨i+1, eq ▸ hb⟩
  · rintro ⟨n,hn⟩
    obtain ⟨u,hu,_⟩ := (path (max n (i+1))).property 0
    exact (hw _ hb).mpr ((hu _ (mono (Nat.le_max_right ..) _ hb)).mp
      ((hu _ (mono (Nat.le_max_left ..) _ hn)).mpr trivial))

end Goedel
