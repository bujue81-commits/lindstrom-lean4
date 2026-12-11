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

The checked snapshot built 2,344 jobs in a fresh project directory. Its 227 audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Build output](verification/build.txt) · [Axiom audit](verification/axioms.txt) · [Toolchain and dependency versions](verification/versions.txt)

## Sources and development disclosure

The theorem is due to Per Lindström, “On Extensions of Elementary Logic,” *Theoria* 35(1), 1–11 (1969). The formalization also draws on the Open Logic Project’s *Model Theory* and van Benthem, ten Cate, and Väänänen’s work on Lindström theorems for fragments. [Original paper](https://doi.org/10.1111/j.1755-2567.1969.tb00356.x) · [Proof sources](REFERENCES.md)

The project owner specified the mathematical goals and acceptance criteria. OpenAI Codex wrote most of the Lean implementation and documentation and ran the builds and audits. Earlier literature exploration and proof planning also used AI assistance. The checked results are supported by Lean’s kernel and the recorded axiom audit.

The repository is licensed under the [Apache License, Version 2.0](LICENSE).

The [Organon candidate record](github-search.lindstrom-lean4.jsonl) identifies the checked first-theorem snapshot and its Lean declarations.
