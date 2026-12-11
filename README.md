# Gödel’s completeness theorem in Lean

[Goedel.goedel_completeness](GoedelCompletenessOriginal/Theorem.lean) proves that a closed first-order formula is valid in every nonempty structure exactly when it has a finite classical natural-deduction proof. The language has predicate symbols of arbitrary finite arities, including propositional letters of arity zero. Its terms are variables and it has no built-in equality. The same file proves completeness for formulas with finitely many free variables and gives a countermodel on the natural numbers for every unprovable sentence.

The model is obtained by assigning truth values to Gödel’s finite matrix instances and selecting a coherent branch. The final proof is an inductive tree in the input signature. The [first-order specification](GoedelCompletenessOriginal/Specification.lean) defines the language, satisfaction, validity, and classical natural deduction in one file. Both the syntax and the deduction rules bind one variable at a time. The [block translation](GoedelCompletenessOriginal/UnaryDeduction.lean) expands the quantifier blocks used in the construction into these single-variable deductions. A transcription of the individual Hilbert–Ackermann axiom schemata used in the dissertation is outside its scope. [Gödel’s 1929 thesis, *On the completeness of the calculus of logic*](https://academic.oup.com/book/55022/chapter-abstract/422805244)

For example, the sentence `∀x (P(x) → P(x))` has the following spelling for a signature with one unary predicate. Inside the binder, `none` refers to `x`.

```lean
import GoedelCompletenessOriginal.Specification
open Goedel

example : Sentence (fun _ : Unit => 1) :=
  let px : Formula (fun _ : Unit => 1) (Option Empty) := .atom ⟨(), fun _ => none⟩
  .all (px.imp px)
```

## Check the theorem

Run `lake build` with the pinned Lean toolchain. The library uses Lean’s standard library. The following commands inspect the public statements and the axioms in the proof.

```lean
import GoedelCompletenessOriginal

#check Goedel.goedel_completeness
#check Goedel.open_completeness
#check Goedel.unprovable_has_countermodel
#print axioms Goedel.goedel_completeness
```

## How the proof works

1. Negate the proposed theorem and put the result in prenex form. Variables from independent subformulas occupy disjoint scopes. Lean proves both the semantic normalization theorem and the natural-deduction implication needed to refute the original sentence. [Normalization](GoedelCompletenessOriginal/NormalForm.lean) · [Deduction](GoedelCompletenessOriginal/NormalDeduction.lean)
2. For a prefix beginning `∀x ∃y ∀u ∃v`, introduce a fresh relation `Q(x,y)`. Require a marked witness for each `x`, and require each marked pair to satisfy the remaining prefix. Combining these requirements gives a sentence with one fewer universal/existential pair. The formalization iterates this transformation by induction on the number of pairs. [Degree reduction](GoedelCompletenessOriginal/Prefix.lean) · [Induction](GoedelCompletenessOriginal/Completeness.lean)
3. For the remaining `∀x ∃y M(x,y)`, instantiate the universal tuple with natural-number names and give each instance fresh witness names. If a finite conjunction fails every truth assignment, propositional completeness supplies a finite deduction. Universal elimination and existential elimination lift that deduction back to the quantified sentence. [Propositional deduction](GoedelCompletenessOriginal/Propositional.lean) · [Finite expansion](GoedelCompletenessOriginal/DegreeOne.lean) · [Lifting the refutation](GoedelCompletenessOriginal/Instantiation.lean)
4. If every finite prefix is satisfiable, choose compatible truth values along an infinite branch. Interpret a ground relation tuple by the value it receives on the branch. Every tuple of naturals occurs in a round, so its designated witnesses satisfy the matrix. [Branch construction](GoedelCompletenessOriginal/Basic.lean) · [Model construction](GoedelCompletenessOriginal/DegreeOne.lean)

## Which gaps need filling?

The points below are proof obligations in reconstructing the thesis argument. The historical outline explicitly credits Gödel with both the finite-refutation lifting lemma and the construction of a compatible branch. The available evidence supports treating these as details to formalize. A page-by-page comparison with the full 1929 text remains open. Killam’s detailed reconstruction discusses the **1930 publication**, which is useful for comparing the two accounts. [Thesis outline, §2.1.2](https://plato.stanford.edu/entries/goedel/#ProComThe) · [Lee Makua Killam, chapter 2](https://escholarship.org/uc/item/0f4133d5)

| Step in the argument | What must be justified | How Lean handles it |
|---|---|---|
| Select an infinite branch | Satisfying assignments chosen independently at successive levels can disagree on an old atom. For example, an early stage permitting either value of `P` can be followed by one requiring `¬P`. | In `coherent`, a partial assignment must extend to **every** finite depth. If setting an atom true fails at depth `k`, a witness for depth `max k n` supplies a false extension through depth `n`. Recursion selects nested assignments. [Proof](GoedelCompletenessOriginal/Basic.lean) |
| Interpret the union | Even when stages agree, evaluating a matrix with negations requires agreement on all atoms in that matrix. Adding true tuples alone does not prove that earlier false tuples stay false. | `Matrix.local_eval` reduces the claim to the finite list of occurring atoms. A common later stage rules out conflicting values. This also permits an infinite ambient signature. [Proof](GoedelCompletenessOriginal/Basic.lean) |
| Schedule tuples and witnesses | Every universal tuple, including one containing earlier witness names or repeated coordinates, needs a turn. The existential elimination at that turn requires fresh parameters. | Gödel orders tuples by index sum. Lean instead enumerates the finite boxes `{0,…,n}^k`. Every finite tuple is bounded. The next witness interval starts beyond all currently used names. Empty blocks and nullary predicates are included. [Construction and freshness proof](GoedelCompletenessOriginal/DegreeOne.lean) |
| Return from the larger signature | A semantic interpretation of `Q` explains satisfiability. A refutation must also yield a deduction using the original letters. | `replaceMarker` replaces `Q` with the entire remaining quantified formula. `PrefixRefutation.toND` carries that substitution through the proof. Separate variable scopes enforce capture avoidance. [Syntactic proof](GoedelCompletenessOriginal/ReductionDeduction.lean) |
| Move quantifiers and introduce parameters | Pulling a quantifier across an independent conjunct requires the usual side conditions. In particular, on an empty domain `(∀x P(x)) ∧ B` can differ from `∀x (P(x) ∧ B)`. | The semantic lemmas carry `Nonempty D`. The deductive side has an explicit fresh-parameter rule, whose soundness uses an inhabitant. [Prenex laws](GoedelCompletenessOriginal/NormalForm.lean) · [Deduction rules](GoedelCompletenessOriginal/Specification.lean) · [Soundness](GoedelCompletenessOriginal/UnaryDeduction.lean) |

For a concrete freshness check, consider `∀x ∃y (P(x) ↔ ¬P(y))`. A two-element model satisfies it when exactly one element has property `P`. Reusing the name of `x` as its own witness would produce the contradictory instance `P(x) ↔ ¬P(x)` and a spurious refutation. The bounds in `Refutes.inst` exclude precisely this move, while allowing distinct parameters to denote the same element when proving soundness in an arbitrary structure.

The proof uses classical choice for the branch. It establishes the existence of a deduction or a countermodel and makes no decidability assumption on validity.
