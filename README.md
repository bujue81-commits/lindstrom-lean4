# Lindström’s Theorems in Lean 4

[中文说明](README.zh-CN.md) · [Proof and dependency graph](PROOF.md) · [References](REFERENCES.md)

This repository formalizes Lindström’s first and second theorems in Lean 4 and Mathlib. It includes versions for native Mathlib first-order languages and independent proofs for purely relational vocabularies.

## What the theorem says

Let `A` be an abstract logic that extends first-order logic. Assume invariance under isomorphism, compatibility with vocabulary embeddings and reducts, closure under negation and conjunction, and unary relativization. If `A` is compact and every satisfiable `A`-sentence has a countable model, then for every language `L` and every `A`-sentence `φ` over `L`, there is a Mathlib first-order sentence `ψ : L.Sentence` such that

```text
M ⊨ₐ φ  ↔  M ⊨FO ψ
```

for every nonempty `L`-structure `M` in the specified carrier universe. The same `ψ` works for finite, countably infinite, and uncountable models in that universe. The hypothesis that `A` extends first-order logic gives the converse direction of expressiveness.

| Lean declaration | Statement |
| --- | --- |
| [`Lindstrom.Native.lindstrom_first_theorem`](Lindstrom/NativeMain.lean) | Compactness and the sentence-level countable model property imply `A.LE_FO` for arbitrary Mathlib languages. |
| [`Lindstrom.Native.lindstrom_sentence`](Lindstrom/NativeMain.lean) | The same result with explicit quantification over Mathlib structures. |
| [`Lindstrom.lindstrom_first_theorem`](Lindstrom/Main.lean) | An independent relational version, including nullary relation symbols. |
| [`Lindstrom.Native.lindstrom_of_countable_compactness`](Lindstrom/NativeMain.lean) | Countable compactness suffices when finite semantic occurrence is given directly. |
| [`Lindstrom.Native.lindstrom_iff_compactness`](Lindstrom/Characterization.lean) | A two-way characterization for regular extensions of first-order logic, in the carrier universe of the Mathlib first-order instance. |

## Scope and relation to the classical theorem

- The abstract syntax and satisfaction relation are independent fields. The assumptions are stated as separate propositions, and the project verifies a concrete Mathlib first-order logic instance.
- Full compactness yields finite **semantic support**. The proof keeps the original abstract sentence in its own language and uses the finite reduct only to compare models.
- The countable model property applies to one satisfiable sentence at a time. In the native formulation, relativization uses a fresh unary predicate whose domain is nonempty and closed under the original functions, including constants.
- The main theorem is universe-polymorphic in symbol, abstract sentence, and carrier universes. Each instance quantifies over all nonempty structures in its carrier universe. The Mathlib first-order instance uses a carrier universe at least as large as the symbol universes. See [the detailed scope](STATUS.md).

## Characterization by potential isomorphism

For a regular extension of full first-order logic, compactness and invariance under potential isomorphism characterize first-order expressiveness. The forward implication uses countable compactness if finite semantic support is supplied. It uses no Löwenheim–Skolem assumption. A potential isomorphism is witnessed by a nonempty family of partial isomorphisms with the back-and-forth extension property. The family can be taken to consist of finite partial isomorphisms.

The [relational theorem](Lindstrom/PotentialIsoCharacterization.lean) covers every finite arity, including zero. The [native theorem](Lindstrom/NativePotentialIso.lean) tests potential isomorphism on the relational encodings of function graphs, including the graphs of constants, and yields a first-order sentence in the original Mathlib language. Each semantic equivalence ranges over every nonempty model in the chosen carrier universe. The two-way results use the carrier universe of the corresponding Mathlib first-order instance.

### The three-variable fragment

For relational vocabularies of arity at most two, [`ThreeVariable.lindstrom_iff_compactness_and_potentialIso`](Lindstrom/ThreeVariableMain.lean) obtains the characterization for regular extensions of FO³. Compactness and potential-isomorphism invariance concern only vocabularies of arity at most two, including nullary relations. [`ThreeVariable.lindstrom_sentence`](Lindstrom/ThreeVariableMain.lean) gives a Mathlib first-order sentence equivalent on all nonempty structures in the chosen carrier universe. The coding uses unary level predicates and binary relations on pair codes and map codes, following the three-variable encoding of van Benthem, ten Cate, and Väänänen. [Theorem 2.4](https://arxiv.org/pdf/0905.3668#page=6)

[`ThreeVariable.lindstrom_iff_compactness_and_ls`](Lindstrom/ThreeVariableLowenheimSkolem.lean) gives the corresponding characterization by compactness and the **sentence-level** countable model property. The proof collects the levels into one active predicate, forms a single abstract sentence, and applies Löwenheim–Skolem to that sentence. [`ThreeVariable.lindstrom_sentence_of_ls`](Lindstrom/ThreeVariableLowenheimSkolem.lean) gives a first-order sentence in the original language and covers every nonempty model in the chosen carrier universe. [Theorem 2.3](https://arxiv.org/pdf/0905.3668#page=6)

### The finite-variable fragments

For k ≥ 3, [`lindstrom_variable_iff_compactness_and_pebbles`](Lindstrom/PebbleCharacterization.lean) characterizes the expressiveness of FOᵏ among its regular extensions by compactness and invariance under k-pebble potential isomorphisms. The result covers relational vocabularies of arity at most two, including nullary relations. The output is a closed formula using k variable names, with a truth-preserving translation to a Mathlib sentence on every nonempty structure in the chosen carrier universe. The proof includes the equivalence between named assignments and restriction-closed finite partial-map systems, and the sentence-level preservation theorem for arbitrary relational vocabularies. [Theorem 2.11](https://arxiv.org/pdf/0905.3668#page=10)

[`lindstrom_sentence_iff_pebbleInvariant`](Lindstrom/PebbleInvariantFragment.lean) applies to an individual sentence of any compact regular extension of FOᵏ in the same arity range. The sentence has an FOᵏ equivalent exactly when it is invariant under k-pebble potential isomorphisms. It suffices to test invariance of the sentence under consideration. The proof restricts the ambient logic to its invariant sentences and verifies closure, including unary relativization with a nonemptiness test. [Corollary 2.12](https://arxiv.org/pdf/0905.3668#page=10)

[`BoundedArity.lindstrom_variable_iff_compactness_and_pebbles`](Lindstrom/BoundedArity.lean) extends the characterization to relational vocabularies of arity at most `m` for every `2 ≤ m < k`, including FO⁴ on ternary vocabularies. Each `n`-ary preservation clause uses `n + 1` names by reusing the name of a pair code after binding its endpoint. [`BoundedArity.lindstrom_iff_compactness_and_potentialIso`](Lindstrom/BoundedArity.lean) gives the corresponding characterization of full FO among extensions of FOᵏ. The forward implications work in any fixed carrier universe, and the converses use Mathlib compactness at `max u w`. [Higher-arity extension in the paper](https://arxiv.org/pdf/0905.3668#page=6)

[`BoundedArity.lindstrom_iff_compactness_and_ls`](Lindstrom/BoundedArityLowenheimSkolem.lean) also characterizes containment in full FO by compactness and the **sentence-level** countable model property for `2 ≤ m < k`. With finite semantic support supplied, the proof uses countable compactness on the auxiliary vocabulary. It combines the levels into one active predicate and constructs a satisfiable abstract sentence whose models are all uncountable from a failure of first-order definability. [`BoundedArity.lindstrom_sentence_of_ls`](Lindstrom/BoundedArityLowenheimSkolem.lean) gives a Mathlib sentence equivalent on every nonempty structure in the chosen carrier universe. [Theorem 2.3 and the higher-arity extension](https://arxiv.org/pdf/0905.3668#page=6)

[`OneVariable.sentence_iff_onePebbleInvariant`](Lindstrom/OneVariable.lean) covers arbitrary relational vocabularies, including vocabularies with unbounded arities. It gives an FO¹ equivalent on all nonempty structures precisely when the abstract sentence is invariant under one-pebble equivalence. This uses expansion and reduct compatibility, Boolean closure, and compactness and FO¹ inclusion on the doubled vocabulary. The finite support records only diagonal tuples `R(x, …, x)` and nullary truth values. [`OneVariable.lindstrom_iff_compactness_and_pebbles`](Lindstrom/OneVariable.lean) gives the corresponding logic-wide characterization for vocabularies of any specified maximum arity.

### The monadic theorems

[`Monadic.lindstrom_iff_compactness_and_theory_ls`](Lindstrom/MonadicMain.lean) characterizes containment in full FO for regular extensions of FO² on countable relational vocabularies of arity at most one, including nullary relations. The model property is that every satisfiable **countable theory in that vocabulary class** has a countable model. The proof compares the realizations of each supported unary type through unary markers. [`Monadic.lindstrom_sentence`](Lindstrom/MonadicMain.lean) gives a Mathlib first-order sentence equivalent on all nonempty structures in the chosen carrier universe. [Theorem 2.6](https://arxiv.org/pdf/0905.3668#page=7)

[`Monadic.lindstrom_iff_compactness_and_potentialIso`](Lindstrom/MonadicCharacterization.lean) gives the characterization by compactness and potential-isomorphism invariance for regular extensions of FO² on all vocabularies of arity at most one. [`Monadic.lindstrom_variable_iff_compactness_and_pebbles_of_pos`](Lindstrom/MonadicCharacterization.lean) gives the corresponding characterization of FOᵏ by k-pebble invariance for every k ≥ 1. Both allow vocabularies of any cardinality in the symbol universe, including nullary relations, and yield an equivalent sentence on all nonempty structures in the carrier universe. The forward implications work at arbitrary fixed carrier universes, and the converses use Mathlib compactness at `max u w`. [Monadic variants of the Lindström characterizations](https://arxiv.org/pdf/0905.3668#page=6)

[`Monadic.potentiallyIsomorphic_iff_fibers`](Lindstrom/MonadicFiberCriterion.lean) classifies potential isomorphism directly. The structures must agree on nullary truth values, and the two realization sets of each unary type must have equal finite cardinality or both be infinite.

[`Monadic.pebbleEquivalent_iff_min_card`](Lindstrom/MonadicPebbles.lean) gives the exact finite-pebble criterion on monadic vocabularies. In addition to agreement on nullary relations, the two realization sets of every unary type must have the same cardinality truncated at `k`. The theorem allows infinite vocabularies and carriers, including carriers in different universes. Taking every finite `k` recovers potential isomorphism for models in the same carrier universe. [Unary type counts and pebble systems](https://arxiv.org/pdf/0905.3668#page=7)

## Second theorem

[`Lindstrom.Native.lindstrom_second_theorem`](Lindstrom/NativeSecondTheorem.lean) applies to native Mathlib languages with constants and functions of arbitrary finite arity and with the stated effective presentation. It assumes the regularity conditions, finite semantic support, the sentence-level countable model property, recursively enumerable validity, computable Boolean operations, and a uniform computable embedding of codes for first-order arithmetic with one unary marker into the auxiliary language. The code for restricting arithmetic quantifiers to the marker is generated inside the proof. [`Lindstrom.Native.lindstrom_second_sentence`](Lindstrom/NativeSecondTheorem.lean) quantifies directly over all nonempty Mathlib structures in the given carrier universe.

The fixed arithmetic vocabulary has one binary and three ternary relations. [Its codec](Lindstrom/ArithmeticCode.lean) covers every Mathlib first-order sentence in that vocabulary, and the halting reduction is primitive recursive on those codes. The [marked codec](Lindstrom/GuardedArithmeticCode.lean) provides the corresponding coverage with the marker and proves correctness of the computable guard. The [independent relational version](Lindstrom/CodedSecondTheorem.lean) factors the effective translation into a first-order input embedding and unary relativization on abstract sentence codes.

## Build and check

The toolchain is **Lean 4.36.0**. Mathlib is pinned to commit [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and `lake-manifest.json` records the dependency revisions.

```sh
lake exe cache get
lake build
lake env lean Lindstrom/Audit.lean
```

```lean
import Lindstrom

#check @Lindstrom.Native.lindstrom_sentence
#print axioms Lindstrom.Native.lindstrom_first_theorem
#print axioms Lindstrom.lindstrom_first_theorem
```

The checked snapshot built 2,454 jobs in a fresh project directory. Its 379 audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Build output](verification/build.txt) · [Axiom audit](verification/axioms.txt) · [Toolchain and dependency versions](verification/versions.txt)

## Sources and development disclosure

The theorem is due to Per Lindström, “On Extensions of Elementary Logic,” *Theoria* 35(1), 1–11 (1969). The formalization also draws on the Open Logic Project’s *Model Theory* and van Benthem, ten Cate, and Väänänen’s work on Lindström theorems for fragments. [Original paper](https://doi.org/10.1111/j.1755-2567.1969.tb00356.x) · [Proof sources](REFERENCES.md)

The project owner specified the mathematical goals and acceptance criteria. OpenAI Codex wrote most of the Lean implementation and documentation and ran the builds and audits. Earlier literature exploration and proof planning also used AI assistance. The checked results are supported by Lean’s kernel and the recorded axiom audit.

The repository is licensed under the [Apache License, Version 2.0](LICENSE).

The [Organon candidate record](github-search.lindstrom-lean4.jsonl) identifies the checked first-theorem snapshot and its Lean declarations.

## Sharp monadic finite models

For relational vocabularies of arity at most one with finitely many unary symbols, write r for their number. Nullary symbols need no finiteness assumption. [MonadicModels](Lindstrom/MonadicModels.lean) proves that every nonempty structure has a finite representative agreeing on **all** k-variable sentences. The exact worst-case size is 1 for k = 0 and k · 2^r otherwise. The witness sentence uses equality. Its Lean statement uses carriers in the vocabulary universe for sharpness, while the upper bound preserves any fixed carrier universe.

[ExpressiveGap](Lindstrom/ExpressiveGap.lean) combines the bounded-arity results. For 2 ≤ m < k, a compact regular extension of the k-variable fragment lies within FO but exceeds that fragment exactly when it has the sentence-level countable model property and separates a k-pebble equivalent pair. See `BoundedArity.strict_gap_iff` for the precise assumptions.
