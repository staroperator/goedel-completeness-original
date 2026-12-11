import GoedelCompletenessOriginal.Propositional

namespace Goedel
variable {R D : Type} {arity : R → Nat}

/-- Relational atoms with an arity fixed by the predicate symbol. -/
structure Atom (arity : R → Nat) (V : Type) where
  rel : R
  arg : Fin (arity rel) → V

def Atom.rename (f : V → W) (a : Atom arity V) : Atom arity W :=
  ⟨a.rel, f ∘ a.arg⟩

abbrev Body (arity : R → Nat) (k m : Nat) :=
  Matrix (Atom arity (Fin k ⊕ Fin m))

def Holds (p : Body arity k m) (v : Atom arity D → Prop) :=
  ∀ x : Fin k → D, ∃ y : Fin m → D,
    p.eval (fun a => v (a.rename (Sum.elim x y)))

/-- Enumerate every k-tuple of available names, including repetitions. -/
private def tuples (xs : List Nat) : (k : Nat) → List (Fin k → Nat)
  | 0 => [Fin.elim0]
  | k+1 => xs.flatMap fun x => (tuples xs k).map (Fin.cases x)

private theorem tuples_cover (f : Fin k → Nat) (hf : ∀ i, f i ∈ xs) :
    f ∈ tuples xs k := by
  induction k with
  | zero => simp [tuples]; exact funext fun i => i.elim0
  | succ k ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hf 0, (fun i => f i.succ), ih _ (fun i => hf i.succ), ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- A round enumerates a finite box. Each round is followed by the next
larger box. Repeated instances have distinct witness names. -/
private def round (k n : Nat) := tuples (List.range (n+1)) k

private theorem bounded (f : Fin k → Nat) : ∃ n, ∀ i, f i ≤ n := by
  induction k with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih (fun i => f i.succ)
    exact ⟨max (f 0) n, fun i => Fin.cases (Nat.le_max_left ..)
      (fun j => Nat.le_trans (hn j) (Nat.le_max_right ..)) i⟩

private def start (k m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => start k m n + (round k n).length * (m+1) + 1

private theorem start_bound (k m n : Nat) : n < start k m n := by
  induction n with
  | zero => simp [start]
  | succ n ih => simp only [start]; omega

private def witness (k m n t : Nat) (i : Fin m) :=
  start k m n + t * (m+1) + i.val

private def instanceAt (p : Body arity k m) (n t : Nat) (x : Fin k → Nat) :=
  p.map (Atom.rename (Sum.elim x (witness k m n t)))

def batch (p : Body arity k m) (n : Nat) :=
  ((round k n).zipIdx.map fun (x,t) => instanceAt p n t x).foldr Matrix.conj
    (.neg .bot)

private theorem eval_batch (p : Body arity k m) (n : Nat) (v : Atom arity Nat → Prop) :
    (batch p n).eval v ↔
      ∀ xt ∈ (round k n).zipIdx, (instanceAt p n xt.2 xt.1).eval v := by
  unfold batch
  generalize (round k n).zipIdx = l
  induction l with
  | nil => simp [Matrix.eval]
  | cons a l ih => simp [Matrix.eval, ih]

theorem model_of_finite_stages (p : Body arity k m)
    (h : ∀ N, ∃ v, ∀ n < N, (batch p n).eval v) :
    ∃ v : Atom arity Nat → Prop, Holds p v := by
  obtain ⟨v,hv⟩ := coherent h
  refine ⟨v, fun x => ?_⟩
  obtain ⟨n, hn⟩ := bounded x
  have hx : x ∈ round k n := tuples_cover x (fun i => List.mem_range.mpr (by have := hn i; omega))
  obtain ⟨t, ht⟩ : ∃ t, (x,t) ∈ (round k n).zipIdx := by
    simpa using (List.mem_map.mp (show x ∈ (round k n).zipIdx.map Prod.fst by simpa))
  refine ⟨witness k m n t, ?_⟩
  exact (Matrix.eval_map ..).mp ((eval_batch ..).mp (hv n) _ ht)


private theorem tuples_mem {xs : List Nat} (x : Fin k → Nat) (hx : x ∈ tuples xs k) :
    ∀ i, x i ∈ xs := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a,ha,f,hf,rfl⟩ := hx
    exact fun i => Fin.cases ha (ih f hf) i

/-- With n allocated names, q records the accumulated ground assumptions.
Instantiation is universal elimination followed by existential elimination
with m consecutive eigenparameters. -/
inductive Refutes (p : Body arity k m) : Nat → Matrix (Atom arity Nat) → Prop where
  | close : Derives [] q.neg → Refutes p n q
  | inst (x : Fin k → Nat) (old : ∀ i, x i < n) (fresh : n ≤ base)
      (next : Refutes p (base+m) (q.conj
        (p.map (Atom.rename (Sum.elim x (fun j => base+j.val)))))) : Refutes p n q
  | reserve (larger : n ≤ b) (next : Refutes p b q) : Refutes p n q

abbrev Refutable (p : Body arity k m) := Refutes p 1 (.neg .bot)

private theorem runRound (p : Body arity k m) (n : Nat)
    (q : Matrix (Atom arity Nat)) (hq : ¬ Refutes p (start k m n) q) :
    ∃ r, (¬ Refutes p (start k m (n+1)) r) ∧
      ∀ v, r.eval v → q.eval v ∧ (batch p n).eval v := by
  let l := round k n
  have run (t : Nat) (ht : t ≤ l.length) :
      ∃ r, (¬ Refutes p (start k m n + t*(m+1)) r) ∧
        ∀ v, r.eval v → q.eval v ∧
          ∀ j (hj : j < t), (instanceAt p n j (l[j]'(by omega))).eval v := by
    induction t with
    | zero => exact ⟨q, by simpa using hq, by simp⟩
    | succ t ih =>
      have htl : t < l.length := by omega
      obtain ⟨r,hr,imp⟩ := ih (by omega)
      let b := start k m n + t*(m+1)
      have old (i) : l[t] i < b := by
        have h := tuples_mem l[t] (List.getElem_mem (l := l) htl) i
        have hn := List.mem_range.mp h
        have := start_bound k m n
        dsimp [b]; omega
      refine ⟨r.conj (instanceAt p n t l[t]), ?_, ?_⟩
      · intro h
        apply hr
        apply Refutes.inst l[t] old (Nat.le_refl b)
        apply Refutes.reserve _ h
        simp [b, Nat.succ_mul]; omega
      · intro v hv
        obtain ⟨hv1,hv2⟩ := hv
        obtain ⟨hprev, hall⟩ := imp v hv1
        refine ⟨hprev, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
        · exact hall _ hj
        · exact hv2
  obtain ⟨r,hr,imp⟩ := run l.length (Nat.le_refl _)
  refine ⟨r,fun h => hr (.reserve (Nat.le_succ _) h), fun v hv => ?_⟩
  obtain ⟨hqv, hall⟩ := imp v hv
  refine ⟨hqv, (eval_batch ..).mpr ?_⟩
  intro xt hxt
  obtain ⟨ht,he⟩ := List.mem_zipIdx' hxt
  simpa [he] using hall xt.2 ht

/-- Gödel's degree-one dichotomy with a finite syntactic refutation. -/
theorem degree_one (p : Body arity k m) :
    Refutable p ∨ ∃ v : Atom arity Nat → Prop, Holds p v := by
  classical
  by_cases h : Refutable p
  · exact Or.inl h
  right
  apply model_of_finite_stages
  intro N
  have stages (n : Nat) : ∃ q, (¬ Refutes p (start k m n) q) ∧
      ∀ v, q.eval v → ∀ i < n, (batch p i).eval v := by
    induction n with
    | zero => exact ⟨.neg .bot,h,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq,imp⟩ := ih
      obtain ⟨r,hr,ext⟩ := runRound p n q hq
      refine ⟨r,hr,fun v hv i hi => ?_⟩
      obtain ⟨hprev,hlast⟩ := ext v hv
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact imp v hprev i hi
      · exact hlast
  obtain ⟨q,hq,imp⟩ := stages N
  by_cases hv : ∃ v, q.eval v
  · obtain ⟨v,hv⟩ := hv
    exact ⟨v,imp v hv⟩
  · exact False.elim (hq (.close (propositional_complete q.neg (fun v h => hv ⟨v,h⟩))))


private def BoundedAt (q : Matrix (Atom arity Nat)) (n : Nat) :=
  ∀ a ∈ q.atoms, ∀ i, a.arg i < n

theorem map_atom_mem (p : Matrix A) (f : A → B) :
    ∀ b ∈ (p.map f).atoms, ∃ a ∈ p.atoms, f a = b := by
  induction p with
  | atom a => simp [Matrix.atoms, Matrix.map]
  | bot => simp [Matrix.atoms, Matrix.map]
  | neg p ih => exact ih
  | conj p q ih jh =>
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨a,ha,rfl⟩ := ih b hb
      exact ⟨a,List.mem_append_left _ ha,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := jh b hb
      exact ⟨a,List.mem_append_right _ ha,rfl⟩

private theorem refutes_sound {p : Body arity k m} (v : Atom arity D → Prop) (hp : Holds p v)
    {q n} (r : Refutes p n q) : BoundedAt q n → ∀ e : Nat → D,
      ¬ q.eval (fun a => v (a.rename e)) := by
  induction r with
  | close h =>
    intro _ e
    exact h.sound _ (by simp)
  | reserve le _ ih =>
    exact fun hb => ih (fun a ha i => Nat.lt_of_lt_of_le (hb a ha i) le)
  | @inst n base q x old fresh _ ih =>
    intro hb e hq
    obtain ⟨y,hy⟩ := hp (e ∘ x)
    let e' (i : Nat) := if h : base ≤ i ∧ i-base < m then y ⟨i-base,h.2⟩ else e i
    have agree {i} (hi : i < base) : e' i = e i := by simp [e', Nat.not_le.mpr hi]
    have wit (j : Fin m) : e' (base+j.val) = y j := by simp [e']
    apply ih _ e'
    · constructor
      · apply (q.local_eval _ _ ?_).mp hq
        intro a ha
        have he : a.rename e = a.rename e' := by
          cases a with
          | mk rel arg =>
            apply congrArg (Atom.mk rel)
            exact funext fun i => (agree (Nat.lt_of_lt_of_le (hb _ ha i) fresh)).symm
        rw [he]
      · apply (Matrix.eval_map ..).mpr
        have he : (fun a : Atom arity (Fin k ⊕ Fin m) =>
            v ((a.rename (Sum.elim x (fun j => base+j.val))).rename e')) =
            (fun a => v (a.rename (Sum.elim (e ∘ x) y))) := by
          funext a
          congr 1
          cases a with
          | mk rel arg =>
            apply congrArg (Atom.mk rel)
            funext i
            cases hh : arg i with
            | inl j => simpa [Atom.rename,Function.comp_def,hh] using agree (Nat.lt_of_lt_of_le (old j) fresh)
            | inr j => simpa [Atom.rename,Function.comp_def,hh] using wit j
        exact (congrArg (fun w => p.eval w) he).mpr hy
    · intro a ha i
      rcases List.mem_append.mp ha with ha | ha
      · have := hb a ha i; omega
      · obtain ⟨a,_,rfl⟩ := map_atom_mem _ _ _ ha
        change Sum.elim x (fun j : Fin m => base+j.val) (a.arg i) < _
        cases a.arg i with
        | inl j => exact Nat.lt_of_lt_of_le (old j) (by omega)
        | inr j => simp

theorem Refutable.sound {p : Body arity k m} (r : Refutable p) [Nonempty D]
    (v : Atom arity D → Prop) : ¬ Holds p v := by
  intro hp
  exact refutes_sound v hp r (by simp [BoundedAt,Matrix.atoms]) (fun _ => Classical.choice ‹Nonempty D›)
    (by simp [Matrix.eval])

end Goedel
