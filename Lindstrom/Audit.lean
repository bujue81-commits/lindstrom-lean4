module
import Lindstrom
import Mathlib.ModelTheory.Skolem

open Lindstrom
#check FirstOrder.Language.exists_elementarySubstructure_card_eq
#check FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable
#print Lindstrom.AbstractLogic.LE_FO
#print axioms finiteOccurrence_of_compact
#print axioms profileFinite
#print axioms realize_characteristic
#print axioms sentence_of_profile_invariant
#print axioms rank_counterexamples
#print axioms holds_of_support_iso
#print axioms countable_back_and_forth
#print axioms equiv_of_active_graphs
#print axioms level_good
#print axioms level_forth
#print axioms level_back
#print axioms Encoding.constraint_describes
#print axioms Encoding.encoding_finitely_satisfiable
#print axioms Encoding.encoding_theory
#print axioms Encoding.eval_step
#print axioms Encoding.active_iso
#print axioms Encoding.active_model
#print axioms fo_iso
#print axioms fo_expansion
#print axioms fo_bool
#print axioms fo_contains
#print axioms fo_relativization
#print axioms fo_compact
#print axioms fo_finiteOccurrence
#print axioms fo_countableModelProperty
#print axioms lindstrom_of_countable_compactness
#print axioms lindstrom_first_theorem

#print axioms profile_eq_iff_agree
#print axioms rank_characteristic
#print axioms lindstrom_sentence
#print axioms GraphSymbol.sentence_decode
#print axioms GraphSymbol.sentence_encode
#print axioms GraphSymbol.contains_on_graphs
#print axioms GraphSymbol.lindstrom_on_graphs
#check @lindstrom_first_theorem
#check @lindstrom_sentence
universe u w
example : FirstOrderLogic.{u,max u w}.LE_FO :=
  lindstrom_first_theorem fo_iso fo_expansion fo_relativization fo_bool fo_contains
    fo_compact.{u,w} fo_countableModelProperty.{u,w}

#print axioms ParameterLogic.fo_expands
#print axioms ParameterLogic.fo_conjoins
#print axioms ParameterLogic.fo_contains
#print axioms ParameterLogic.fo_closes
#print axioms ParameterLogic.lindstrom_with_constants
#print axioms AbstractLogic.ExpansionInvariant.renaming

#check @Lindstrom.Native.lindstrom_sentence
#print Lindstrom.Native.Logic.LE_FO
#print axioms Lindstrom.Native.finiteOccurrence_of_compact
#print axioms Lindstrom.Native.rank_counterexamples
#print axioms Lindstrom.Native.holds_of_support_iso
#print axioms Lindstrom.Native.repair_agree
#print axioms Lindstrom.Native.repair_closed
#print axioms Lindstrom.Native.repaired_graph
#print axioms Lindstrom.Native.eval_closed
#print axioms Lindstrom.Native.read_activate
#print axioms Lindstrom.Native.NativeWitness.step
#print axioms Lindstrom.Native.graph_side_iso
#print axioms Lindstrom.Native.encoding_theory
#print axioms Lindstrom.Native.fo_contains
#print axioms Lindstrom.Native.fo_iso
#print axioms Lindstrom.Native.fo_expansion
#print axioms Lindstrom.Native.fo_bool
#print axioms Lindstrom.Native.fo_relative
#print axioms Lindstrom.Native.fo_compact
#print axioms Lindstrom.Native.fo_finite_occurrence
#print axioms Lindstrom.Native.fo_countable
#print axioms Lindstrom.Native.lindstrom_of_countable_compactness
#print axioms Lindstrom.Native.lindstrom_first_theorem
#print axioms Lindstrom.Native.lindstrom_sentence

universe v
example : Lindstrom.Native.firstOrder.{u,v,max u v w}.LE_FO :=
  Lindstrom.Native.lindstrom_first_theorem Lindstrom.Native.fo_iso Lindstrom.Native.fo_expansion
    Lindstrom.Native.fo_relative Lindstrom.Native.fo_bool Lindstrom.Native.fo_contains
    Lindstrom.Native.fo_compact.{u,v,w} Lindstrom.Native.fo_countable.{u,v,w}

#check @Lindstrom.Native.lindstrom_iff_compactness
#check @Lindstrom.Native.lindstrom_iff_countable_compactness
#print axioms Lindstrom.Native.Logic.AtMost.compactness
#print axioms Lindstrom.Native.Logic.AtMost.countableModelProperty
#print axioms Lindstrom.Native.Logic.AtMost.finiteOccurrence
#print axioms Lindstrom.Native.Logic.LE_FO.elementarilyInvariant
#print axioms Lindstrom.Native.properties_of_le_fo
#print axioms Lindstrom.Native.lindstrom_iff_compactness
#print axioms Lindstrom.Native.lindstrom_iff_countable_compactness
#print axioms Lindstrom.Native.not_compact_or_not_countableModelProperty
#print axioms Lindstrom.Native.finite_fo_consequence
#print axioms Lindstrom.Native.Logic.ElementarilyInvariant.le_fo
#print axioms Lindstrom.Native.Logic.le_fo_iff_elementarily_invariant

#check @Lindstrom.Native.fo_countable_agreement
#check @Lindstrom.Native.fo_theory_countable_model
#check @Lindstrom.Native.fo_unrestricted_countable_theory_fails
#print axioms Lindstrom.Native.small_elementary_equivalent
#print axioms Lindstrom.Native.fo_countable_agreement
#print axioms Lindstrom.Native.Logic.AtMost.countableTheoryModelProperty
#print axioms Lindstrom.Native.Logic.CountableTheoryModelProperty.sentence
#print axioms Lindstrom.Native.Logic.CountableTheoryModelProperty.of_finitely_satisfiable
#print axioms Lindstrom.Native.fo_countable_theory
#print axioms Lindstrom.Native.fo_theory_countable_model
#print axioms Lindstrom.Native.fo_finitely_satisfiable_countable_model
#print axioms Lindstrom.Native.countable_theory_of_le_fo
#print axioms Lindstrom.Native.lindstrom_countable_theory_iff_sentence
#print axioms Lindstrom.Native.lindstrom_countable_theory_of_compact
#print axioms Lindstrom.Native.distinct_names_satisfiable
#print axioms Lindstrom.Native.not_countable_of_distinct_names
#print axioms Lindstrom.Native.fo_unrestricted_countable_theory_fails

#check @Lindstrom.EF.finite_structure_sentence
#check @Lindstrom.EF.empty_structure_sentence_exact_rank
#print axioms Lindstrom.EF.partialIso_iff_atomic
#print axioms Lindstrom.EF.spoils_iff_not_wins
#print axioms Lindstrom.EF.wins_iff_profile
#print axioms Lindstrom.EF.nonempty_responsePlan_iff
#print axioms Lindstrom.EF.wins_weaken
#print axioms Lindstrom.EF.wins_iff_rank_agreement
#print axioms Lindstrom.EF.cover_left
#print axioms Lindstrom.EF.onto_of_wins_one
#print axioms Lindstrom.EF.equiv_of_wins_card_succ
#print axioms Lindstrom.EF.wins_iff_sentence_agreement
#print axioms Lindstrom.EF.finite_structure_sentence
#print axioms Lindstrom.EF.empty_wins_of_card_lower_bound
#print axioms Lindstrom.EF.fin_agree_at_card
#print axioms Lindstrom.EF.empty_structure_sentence_rank_lower_bound
#print axioms Lindstrom.EF.empty_structure_sentence_exact_rank

#check @Lindstrom.GraphSymbol.native_finite_structure_sentence
#check @Lindstrom.NativeRankZero.infinitely_many_rankZeroTypes
#print axioms Lindstrom.GraphSymbol.finite_graph_symbols
#print axioms Lindstrom.GraphSymbol.decode_rank
#print axioms Lindstrom.GraphSymbol.equivToGraph
#print axioms Lindstrom.GraphSymbol.equivFromGraph
#print axioms Lindstrom.GraphSymbol.nonempty_equiv_graph_iff
#print axioms Lindstrom.GraphSymbol.graph_wins_iff_decoded_rank_agreement
#print axioms Lindstrom.GraphSymbol.native_finite_structure_sentence
#print axioms Lindstrom.GraphSymbol.graph_wins_zero
#print axioms Lindstrom.NativeRankZero.finite_vocabulary
#print axioms Lindstrom.NativeRankZero.realize_iterateBase
#print axioms Lindstrom.NativeRankZero.realize_stabilization
#print axioms Lindstrom.NativeRankZero.rankZeroType_injective
#print axioms Lindstrom.NativeRankZero.infinitely_many_rankZeroTypes
#print axioms Lindstrom.NativeRankZero.same_graph_position_distinct_native_rank_zero

#check @Lindstrom.NativeProfile.characteristic_bounds
#check @Lindstrom.NativeProfile.profile_eq_iff_bounded_agreement
#check @Lindstrom.NativeProfile.finite_bounded_theories
#print axioms Lindstrom.AtomicBasis.profileFinite
#print axioms Lindstrom.AtomicBasis.match_extension
#print axioms Lindstrom.AtomicBasis.realize_characteristic
#print axioms Lindstrom.AtomicBasis.rank_characteristic
#print axioms Lindstrom.termDepth_func_le
#print axioms Lindstrom.finite_termsAtDepth
#print axioms Lindstrom.depth_diagram
#print axioms Lindstrom.NativeProfile.atomFinite
#print axioms Lindstrom.NativeProfile.profile_finite
#print axioms Lindstrom.NativeProfile.realize_characteristic
#print axioms Lindstrom.NativeProfile.characteristic_bounds
#print axioms Lindstrom.NativeProfile.profile_preserves
#print axioms Lindstrom.NativeProfile.profile_eq_iff_bounded_agreement
#print axioms Lindstrom.NativeProfile.elementarilyEquivalent_iff_all_profiles
#print axioms Lindstrom.NativeProfile.profile_eq_iff_boundedTheory_eq
#print axioms Lindstrom.NativeProfile.finite_bounded_theories

#check @Lindstrom.NativeProfile.generated_structure_sentence
#check @Lindstrom.NativeProfile.finite_generated_structure_sentence
#check @Lindstrom.NativeRankZero.chain_isomorphism_sentence_rank_one
#print axioms Lindstrom.termDepth_relabel
#print axioms Lindstrom.NativeProfile.match_tuple
#print axioms Lindstrom.NativeProfile.exists_namedBy_of_closure
#print axioms Lindstrom.NativeProfile.equiv_of_named_profile
#print axioms Lindstrom.NativeProfile.generated_structure_sentence
#print axioms Lindstrom.NativeProfile.finite_generated_structure_sentence
#print axioms Lindstrom.isQF_of_rank_zero
#print axioms Lindstrom.realize_rank_zero_embedding
#print axioms Lindstrom.optionEmbedding
#print axioms Lindstrom.positive_rank_of_isolating_sentence
#print axioms Lindstrom.NativeRankZero.termDepth_iterateBase
#print axioms Lindstrom.NativeRankZero.chain_namedBy_closed_terms
#print axioms Lindstrom.NativeRankZero.chain_isomorphism_sentence_rank_one

#check @Lindstrom.GeneratorRankSharpness.generator_count_lower_bound
#check @Lindstrom.GeneratorRankSharpness.cycles_isolating_sentence_exact_rank
#print axioms Lindstrom.GeneratorRankSharpness.finite_vocabulary
#print axioms Lindstrom.GeneratorRankSharpness.realize_index
#print axioms Lindstrom.GeneratorRankSharpness.realize_label
#print axioms Lindstrom.GeneratorRankSharpness.preserve_formula
#print axioms Lindstrom.GeneratorRankSharpness.cycles_agree_at_count
#print axioms Lindstrom.GeneratorRankSharpness.standard_generators_name_cycles
#print axioms Lindstrom.GeneratorRankSharpness.standard_generators_generate
#print axioms Lindstrom.GeneratorRankSharpness.generator_count_lower_bound
#print axioms Lindstrom.GeneratorRankSharpness.cycles_rank_lower_bound
#print axioms Lindstrom.GeneratorRankSharpness.cycles_isolating_sentence_exact_rank

#check @Lindstrom.FiniteCompare.compareSentence
#check @Lindstrom.FiniteCompare.compareSentence_none_iff
#check @Lindstrom.FiniteCompare.compareSentence_some_correct
#print axioms Lindstrom.FiniteCompare.Enumeration.finite
#print axioms Lindstrom.FiniteCompare.Signature.finite_symbols
#print axioms Lindstrom.FiniteCompare.mem_tuples
#print axioms Lindstrom.FiniteCompare.mem_terms
#print axioms Lindstrom.FiniteCompare.mem_atoms
#print axioms Lindstrom.FiniteCompare.compare
#print axioms Lindstrom.FiniteCompare.Result.none_iff
#print axioms Lindstrom.FiniteCompare.Result.some_correct
#print axioms Lindstrom.FiniteCompare.compareSentence_none_iff
#print axioms Lindstrom.FiniteCompare.compareSentence_some_correct

#check @Lindstrom.projective_finiteness_of_not_fo
#check @Lindstrom.le_fo_of_effective_validity_and_finite_obstruction
#print axioms Lindstrom.Encoding.rankedClause_correct
#print axioms Lindstrom.Encoding.Witness.indexEquiv
#print axioms Lindstrom.Encoding.Witness.ranked_system
#print axioms Lindstrom.Encoding.RankedSystem.active_of_infinite
#print axioms Lindstrom.Encoding.no_infinite_index
#print axioms Lindstrom.projective_finiteness_of_not_fo
#print axioms Lindstrom.realize_guardedInput
#print axioms Lindstrom.insertInputIso
#print axioms Lindstrom.finiteValid_iff_guarded_consequence
#print axioms Lindstrom.finiteValidity_re_of_projective
#print axioms Lindstrom.le_fo_of_effective_validity_and_finite_obstruction
#print axioms Lindstrom.primrec_boundedHaltCheck
#print axioms Lindstrom.halts_iff_boundedHaltCheck
#print axioms Lindstrom.finiteValidity_not_re_of_halting_encoding

#check @Lindstrom.FiniteComputation.finite_model_halts_iff
#check @Lindstrom.lindstrom_second_theorem
#print axioms Lindstrom.FiniteArithmetic.finite_symbols
#print axioms Lindstrom.FiniteArithmetic.realize_axioms
#print axioms Lindstrom.FiniteArithmetic.orderedCoordinates_less
#print axioms Lindstrom.FiniteArithmetic.add_iff
#print axioms Lindstrom.FiniteArithmetic.mul_iff
#print axioms Lindstrom.FiniteArithmetic.pair_iff
#print axioms Lindstrom.FiniteArithmetic.eval_numeral
#print axioms Lindstrom.FiniteArithmetic.standard_axioms
#print axioms Lindstrom.FiniteComputation.Program.of_primrec
#print axioms Lindstrom.FiniteComputation.Evaluation.exists_bound
#print axioms Lindstrom.FiniteComputation.Evaluation.sound
#print axioms Lindstrom.FiniteComputation.Evaluation.of_checks
#print axioms Lindstrom.FiniteComputation.graph_canonical
#print axioms Lindstrom.FiniteComputation.Syntax.eval_rule
#print axioms Lindstrom.FiniteComputation.Syntax.eval_checksClause
#print axioms Lindstrom.FiniteComputation.finite_model_computation_iff
#print axioms Lindstrom.FiniteComputation.finite_model_halts_iff
#print axioms Lindstrom.FiniteComputation.trakhtenbrot_finite_validity
#print axioms Lindstrom.lindstrom_second_theorem

#check @Lindstrom.FiniteArithmetic.Codec.readNat_surjective
#check @Lindstrom.FiniteComputation.halting_complement_reduces_to_finite_validity
#check @Lindstrom.lindstrom_second_theorem_of_effective_fo
#print axioms Lindstrom.FiniteArithmetic.Codec.read_write
#print axioms Lindstrom.FiniteArithmetic.Codec.readNat_surjective
#print axioms Lindstrom.FiniteArithmetic.Codec.primrec_numeral
#print axioms Lindstrom.FiniteArithmetic.Codec.realize_numeral
#print axioms Lindstrom.FiniteComputation.computationCode_realize_iff
#print axioms Lindstrom.FiniteComputation.primrec_reductionCode
#print axioms Lindstrom.FiniteComputation.read_reductionCode
#print axioms Lindstrom.FiniteComputation.halting_complement_reduces_to_finite_validity
#print axioms Lindstrom.FiniteComputation.trakhtenbrot_coded_validity
#print axioms Lindstrom.finiteValidity_re_of_projective_on_models
#print axioms Lindstrom.EffectiveFOOperations.translate_correct
#print axioms Lindstrom.lindstrom_second_theorem_of_effective_fo

#check @Lindstrom.Native.lindstrom_second_theorem
#check @Lindstrom.Native.lindstrom_second_sentence
#print axioms Lindstrom.Native.read_markActive
#print axioms Lindstrom.Native.side_markActive
#print axioms Lindstrom.Native.active_split_impossible
#print axioms Lindstrom.Native.NativeWitness.ranked_system
#print axioms Lindstrom.Native.projective_finiteness_of_not_fo
#print axioms Lindstrom.FiniteArithmetic.MarkedCodec.primrec_guardCode
#print axioms Lindstrom.FiniteArithmetic.MarkedCodec.read_write
#print axioms Lindstrom.FiniteArithmetic.MarkedCodec.readNat_surjective
#print axioms Lindstrom.FiniteArithmetic.MarkedCodec.primrec_guardNat
#print axioms Lindstrom.FiniteArithmetic.MarkedCodec.readNat_guardNat
#print axioms Lindstrom.Native.realize_guardedArithmeticSentence
#print axioms Lindstrom.Native.insertArithmetic_world
#print axioms Lindstrom.Native.finiteValid_iff_nativeGuarded
#print axioms Lindstrom.Native.EffectiveArithmeticEmbedding.translate_guard
#print axioms Lindstrom.Native.finiteValidity_re_of_projective
#print axioms Lindstrom.Native.lindstrom_second_theorem
#print axioms Lindstrom.Native.lindstrom_second_sentence

#check @Lindstrom.lindstrom_iff_compactness_and_potentialIso
#print axioms Lindstrom.PartialIsoSystem.finite_part_graph
#print axioms Lindstrom.PartialIsoSystem.realize_bounded
#print axioms Lindstrom.World.potentiallyIsomorphic_iff_iso_of_countable
#print axioms Lindstrom.World.potentiallyIsomorphic_iff_finite_system
#print axioms Lindstrom.Encoding.active_potentiallyIsomorphic
#print axioms Lindstrom.holds_of_support_potentiallyIsomorphic
#print axioms Lindstrom.fo_potentialIsoInvariant
#print axioms Lindstrom.AbstractLogic.LE_FO.compactness
#print axioms Lindstrom.lindstrom_of_countable_compactness_and_potentialIso
#print axioms Lindstrom.lindstrom_iff_compactness_and_potentialIso

#check @Lindstrom.Native.lindstrom_iff_compactness_and_potentialIso
#print axioms Lindstrom.Native.active_model
#print axioms Lindstrom.Native.Model.PotentiallyIsomorphic.realize_sentence
#print axioms Lindstrom.Native.Model.potentiallyIsomorphic_iff_iso_of_countable
#print axioms Lindstrom.Native.Model.potentiallyIsomorphic_eraseOutside
#print axioms Lindstrom.Native.holds_of_support_potentiallyIsomorphic
#print axioms Lindstrom.Native.Logic.LE_FO.potentialIsoInvariant
#print axioms Lindstrom.Native.lindstrom_of_countable_compactness_and_potentialIso
#print axioms Lindstrom.Native.lindstrom_iff_compactness_and_potentialIso

#check @Lindstrom.ThreeVariable.lindstrom_sentence
#check @Lindstrom.ThreeVariable.lindstrom_iff_compactness_and_potentialIso
#print axioms Lindstrom.VariableFormula.realize_compile
#print axioms Lindstrom.VariableFormula.realize_congr
#print axioms Lindstrom.VariableFormula.Sentence.realize_toFirstOrder
#print axioms Lindstrom.VariableFormula.realize_agreement
#print axioms Lindstrom.finiteSupport_of_compact_variableLE
#print axioms Lindstrom.fo_variableLE
#print axioms Lindstrom.RelationExpression.realize_formula
#print axioms Lindstrom.RelationExpression.realize_inclusion
#print axioms Lindstrom.PairEncoding.graph_step
#print axioms Lindstrom.PairEncoding.graph_preserves
#print axioms Lindstrom.PairEncoding.realize_preservation_of_graph
#print axioms Lindstrom.PairEncoding.graph_partialIso
#print axioms Lindstrom.PairEncoding.potentiallyIsomorphic_of_levels
#print axioms Lindstrom.ThreeVariable.Witness.symbol_clauses
#print axioms Lindstrom.ThreeVariable.Witness.coverage
#print axioms Lindstrom.ThreeVariable.encoding_finitely_satisfiable
#print axioms Lindstrom.ThreeVariable.models_potentiallyIsomorphic
#print axioms Lindstrom.ThreeVariable.sentence_of_countable_compactness
#print axioms Lindstrom.ThreeVariable.lindstrom_of_compactness_and_potentialIso
#print axioms Lindstrom.ThreeVariable.lindstrom_iff_compactness_and_potentialIso
#print axioms Lindstrom.ThreeVariable.lindstrom_sentence

example : FirstOrderLogic.{u,max u w}.LE_FO_arity 2 :=
  (Lindstrom.ThreeVariable.lindstrom_iff_compactness_and_potentialIso.{u,w,u}
    fo_expansion fo_relativization fo_bool (fo_variableLE 3 2)).1
    ⟨fun R _ => fo_compact.{u,w} R, fun R _ => fo_potentialIsoInvariant R⟩

#check @Lindstrom.ThreeVariable.lindstrom_sentence_of_ls
#check @Lindstrom.ThreeVariable.lindstrom_iff_compactness_and_ls
#print axioms Lindstrom.VariableFormula.realize_withRelations
#print axioms Lindstrom.ThreeVariable.fixedClauses_unchanged
#print axioms Lindstrom.ThreeVariable.activate_models_fixed
#print axioms Lindstrom.ThreeVariable.activate_coverage
#print axioms Lindstrom.ThreeVariable.activeSplit_describes
#print axioms Lindstrom.ThreeVariable.active_model
#print axioms Lindstrom.ThreeVariable.active_potentiallyIsomorphic
#print axioms Lindstrom.ThreeVariable.activeSplit_not_countable
#print axioms Lindstrom.ThreeVariable.sentence_of_countable_compactness_and_ls
#print axioms Lindstrom.ThreeVariable.lindstrom_of_compactness_and_ls
#print axioms Lindstrom.ThreeVariable.lindstrom_iff_compactness_and_ls
#print axioms Lindstrom.ThreeVariable.lindstrom_sentence_of_ls

example : FirstOrderLogic.{u,max u w}.LE_FO_arity 2 :=
  (Lindstrom.ThreeVariable.lindstrom_iff_compactness_and_ls.{u,w,u}
    fo_iso fo_expansion fo_relativization fo_bool (fo_variableLE 3 2)).1
    ⟨fun R _ => fo_compact.{u,w} R, fun R _ => fo_countableModelProperty.{u,w} R⟩

#check @Lindstrom.lindstrom_variable_iff_compactness_and_pebbles
#check @Lindstrom.lindstrom_variable_sentence
#print axioms Lindstrom.PebbleSystem.realize
#print axioms Lindstrom.World.pebbleEquivalent_iff_finite_system
#print axioms Lindstrom.PebbleProfile.realize_characteristic
#print axioms Lindstrom.PebbleProfile.pebbleAt_of_profile
#print axioms Lindstrom.PebbleProfile.finite_round_counterexamples
#print axioms Lindstrom.PebbleUltraproduct.choose_eventually
#print axioms Lindstrom.PebbleUltraproduct.realize_sentence
#print axioms Lindstrom.PebbleUltraproduct.pebbleEquivalent
#print axioms Lindstrom.RelationalSentenceSupport.sentence_on_reduct
#print axioms Lindstrom.fo_definable_by_pebbles
#print axioms Lindstrom.AbstractLogic.pebbleInvariantUpToArity_iff_finite_system
#print axioms Lindstrom.lindstrom_variable_of_compactness_and_pebbles
#print axioms Lindstrom.lindstrom_variable_iff_compactness_and_pebbles
#print axioms Lindstrom.lindstrom_variable_sentence
#print axioms Lindstrom.variableLogic_relativization
#print axioms Lindstrom.variableLogic_compactness
#print axioms Lindstrom.variableLogic_pebbleInvariant

example (k : ℕ) (enough : 3 ≤ k) : (VariableLogic.{u,max u w} k).LE_Variable k 2 :=
  (Lindstrom.lindstrom_variable_iff_compactness_and_pebbles.{u,w,u} enough
    (variableLogic_expansion k) (variableLogic_relativization k) (variableLogic_bool k)
    (variableLogic_contains k 2)).1
    ⟨fun R _ => variableLogic_compactness.{u,w} k R, variableLogic_pebbleInvariant k 2⟩

#check @Lindstrom.lindstrom_sentence_iff_pebbleInvariant
#check @Lindstrom.lindstrom_sentence_iff_finitePebbleInvariant
#print axioms Lindstrom.VariableFormula.realize_inhabitedRelation
#print axioms Lindstrom.World.PebbleEquivalent.reduct
#print axioms Lindstrom.World.PebbleEquivalent.nonempty_domain_iff
#print axioms Lindstrom.World.PebbleEquivalent.relativize
#print axioms Lindstrom.AbstractLogic.PebbleFragment.expansion
#print axioms Lindstrom.AbstractLogic.PebbleFragment.bool
#print axioms Lindstrom.AbstractLogic.PebbleFragment.relativization
#print axioms Lindstrom.AbstractLogic.PebbleFragment.contains
#print axioms Lindstrom.AbstractLogic.PebbleFragment.compactness
#print axioms Lindstrom.lindstrom_sentence_iff_pebbleInvariant
#print axioms Lindstrom.lindstrom_sentence_iff_finitePebbleInvariant

example {R : Vocabulary.{u}} {k : ℕ} (enough : 3 ≤ k) (arity : ArityBound R 2)
    (φ : FirstOrder.Language.Sentence (lang R)) :
    FirstOrderLogic.{u,max u w}.PebbleInvariantSentence k φ ↔
      ∃ p : VariableFormula.Sentence R k, ∀ W : World.{u,max u w} R,
        FirstOrder.Language.Sentence.Realize W.Carrier φ ↔
          FirstOrder.Language.Sentence.Realize W.Carrier p.toFirstOrder :=
  lindstrom_sentence_iff_pebbleInvariant enough fo_expansion fo_relativization fo_bool
    (fo_variableLE k 2) (fun R _ => fo_compact.{u,w} R) arity φ

#check @Lindstrom.Monadic.lindstrom_sentence
#check @Lindstrom.Monadic.lindstrom_iff_compactness_and_theory_ls
#print axioms Lindstrom.Monadic.match_tuple
#print axioms Lindstrom.Monadic.has_tuple_iff
#print axioms Lindstrom.Monadic.paired_enumerations
#print axioms Lindstrom.Monadic.Requirement.realize_sentence
#print axioms Lindstrom.Monadic.Enumerations.realizes
#print axioms Lindstrom.Monadic.equivOccupied
#print axioms Lindstrom.Monadic.equivalent_fibers
#print axioms Lindstrom.Monadic.sides_isomorphic
#print axioms Lindstrom.fo_countableTheoryModelPropertyOn
#print axioms Lindstrom.Monadic.encoding_finitely_satisfiable
#print axioms Lindstrom.Monadic.encoding_countable_model
#print axioms Lindstrom.Monadic.sentence_of_countable_compactness_and_theory_ls
#print axioms Lindstrom.Monadic.lindstrom_iff_compactness_and_theory_ls
#print axioms Lindstrom.Monadic.lindstrom_sentence

example : Monadic.FirstOrderUpperBound FirstOrderLogic.{u,max u w} :=
  (Lindstrom.Monadic.lindstrom_iff_compactness_and_theory_ls.{u,w,u}
    fo_iso fo_expansion fo_relativization fo_bool (fo_variableLE 2 1)).1
    ⟨fun R _ _ => fo_compact.{u,w} R,fun R _ _ => fo_countableTheoryModelPropertyOn.{u,w} R⟩

#check @Lindstrom.Monadic.lindstrom_iff_compactness_and_potentialIso
#check @Lindstrom.Monadic.lindstrom_variable_iff_compactness_and_pebbles
#print axioms Lindstrom.FiniteColorMatching.unused_target
#print axioms Lindstrom.FiniteColorMatching.forth
#print axioms Lindstrom.Monadic.fiber_cases
#print axioms Lindstrom.PartialIsoSystem.reverse
#print axioms Lindstrom.PartialIsoSystem.cover_finset
#print axioms Lindstrom.Monadic.equivalent_fiber_of_finite
#print axioms Lindstrom.Monadic.potentiallyIsomorphic_iff_fibers
#print axioms Lindstrom.Monadic.sides_potentiallyIsomorphic
#print axioms Lindstrom.Monadic.encoding_theory
#print axioms Lindstrom.Monadic.lindstrom_of_compactness_and_potentialIso
#print axioms Lindstrom.Monadic.lindstrom_iff_compactness_and_potentialIso
#print axioms Lindstrom.Monadic.lindstrom_variable_of_compactness_and_pebbles
#print axioms Lindstrom.Monadic.lindstrom_variable_iff_compactness_and_pebbles
#print axioms Lindstrom.Monadic.lindstrom_variable_iff_compactness_and_pebbles_of_pos

example (k : ℕ) (enough : 2 ≤ k) : (VariableLogic.{u,max u w} k).LE_Variable k 1 :=
  (Lindstrom.Monadic.lindstrom_variable_iff_compactness_and_pebbles.{u,w,u} enough
    (variableLogic_expansion k) (variableLogic_relativization k) (variableLogic_bool k)
    (variableLogic_contains k 1)).1
    ⟨fun R _ => variableLogic_compactness.{u,w} k R, variableLogic_pebbleInvariant k 1⟩

#check @Lindstrom.OneVariable.sentence_iff_onePebbleInvariant
#check @Lindstrom.OneVariable.lindstrom_iff_compactness_and_pebbles
#print axioms Lindstrom.finiteSupportOn_of_agreement
#print axioms Lindstrom.OneVariable.pebbleEquivalent_iff_diagrams
#print axioms Lindstrom.OneVariable.pebbleEquivalent_of_one_round
#print axioms Lindstrom.OneVariable.realize_diagonalAgreement
#print axioms Lindstrom.OneVariable.finiteSupportOn_of_onePebbleInvariant
#print axioms Lindstrom.OneVariable.sentence_iff_onePebbleInvariant
#print axioms Lindstrom.OneVariable.lindstrom_of_compactness_and_pebbles
#print axioms Lindstrom.OneVariable.lindstrom_iff_compactness_and_pebbles

example (m : ℕ) : (VariableLogic.{u,max u w} 1).LE_Variable 1 m :=
  (Lindstrom.OneVariable.lindstrom_iff_compactness_and_pebbles.{u,w,u}
    (variableLogic_expansion 1) (variableLogic_bool 1) (variableLogic_contains 1 m)).1
    ⟨fun R _ => variableLogic_compactness.{u,w} 1 R, variableLogic_pebbleInvariant 1 m⟩

#check @Lindstrom.BoundedArity.lindstrom_iff_compactness_and_potentialIso
#check @Lindstrom.BoundedArity.lindstrom_variable_iff_compactness_and_pebbles
#check @Lindstrom.BoundedArity.lindstrom_variable_sentence
#print axioms Lindstrom.PairEncoding.realize_tuplePullbackFormula
#print axioms Lindstrom.PairEncoding.realize_memberEndpointsClause
#print axioms Lindstrom.PairEncoding.realize_tuplePreservationClause
#print axioms Lindstrom.PairEncoding.potentiallyIsomorphic_of_graphs
#print axioms Lindstrom.BoundedArity.witness_preserves
#print axioms Lindstrom.BoundedArity.witness_fixed
#print axioms Lindstrom.BoundedArity.encoding_finitely_satisfiable
#print axioms Lindstrom.BoundedArity.encoding_model
#print axioms Lindstrom.BoundedArity.models_potentiallyIsomorphic
#print axioms Lindstrom.BoundedArity.lindstrom_iff_compactness_and_potentialIso
#print axioms Lindstrom.BoundedArity.lindstrom_variable_iff_compactness_and_pebbles
#print axioms Lindstrom.BoundedArity.lindstrom_variable_sentence

example : (VariableLogic.{u,max u w} 4).LE_Variable 4 3 :=
  (Lindstrom.BoundedArity.lindstrom_variable_iff_compactness_and_pebbles.{u,w,u}
    (m := 3) (k := 4) (by decide) (by decide)
    (variableLogic_expansion 4) (variableLogic_relativization 4) (variableLogic_bool 4)
    (variableLogic_contains 4 3)).1
    ⟨fun R _ => variableLogic_compactness.{u,w} 4 R, variableLogic_pebbleInvariant 4 3⟩

#check @Lindstrom.BoundedArity.uncountable_sentence_of_not_fo
#check @Lindstrom.BoundedArity.lindstrom_iff_compactness_and_ls
#check @Lindstrom.BoundedArity.countableModelProperty_iff_potentialIsoInvariant
#check @Lindstrom.BoundedArity.lindstrom_sentence_of_ls
#print axioms Lindstrom.ThreeVariable.opposite_sides_not_countable
#print axioms Lindstrom.BoundedArity.models_potentiallyIsomorphic_of_levels
#print axioms Lindstrom.BoundedArity.fixedClauses_unchanged
#print axioms Lindstrom.BoundedArity.activate_models_fixed
#print axioms Lindstrom.BoundedArity.activeSplit_describes
#print axioms Lindstrom.BoundedArity.active_model
#print axioms Lindstrom.BoundedArity.active_potentiallyIsomorphic
#print axioms Lindstrom.BoundedArity.activeSplit_not_countable
#print axioms Lindstrom.BoundedArity.uncountable_sentence_of_not_fo
#print axioms Lindstrom.BoundedArity.sentence_of_countable_compactness_and_ls
#print axioms Lindstrom.BoundedArity.lindstrom_iff_compactness_and_ls
#print axioms Lindstrom.BoundedArity.countableModelProperty_iff_potentialIsoInvariant
#print axioms Lindstrom.BoundedArity.lindstrom_sentence_of_ls

example : FirstOrderLogic.{u,max u w}.LE_FO_arity 3 :=
  (Lindstrom.BoundedArity.lindstrom_iff_compactness_and_ls.{u,w,u}
    (m := 3) (k := 4) (by decide) (by decide)
    fo_iso fo_expansion fo_relativization fo_bool (fo_variableLE 4 3)).1
    ⟨fun R _ => fo_compact.{u,w} R,fun R _ => fo_countableModelProperty.{u,w} R⟩

#check @Lindstrom.Monadic.pebbleEquivalent_iff_min_card
#check @Lindstrom.Monadic.potentiallyIsomorphic_iff_all_pebbles
#print axioms Lindstrom.FinitePebbleSystem.cover_finset
#print axioms Lindstrom.Monadic.partialIso_of_matching
#print axioms Lindstrom.Monadic.truncatedCountsAgree_of_pebbleEquivalent
#print axioms Lindstrom.Monadic.pebbleEquivalent_iff_truncatedCounts
#print axioms Lindstrom.Monadic.truncatedCountsAgree_iff_min_card
#print axioms Lindstrom.Monadic.pebbleEquivalent_iff_min_card
#print axioms Lindstrom.Monadic.potentiallyIsomorphic_iff_all_pebbles

private def emptyPebbleWorld (d : ℕ) : World (fun _ => Empty) :=
  ⟨Fin (d+1),inferInstance,fun {_} r => r.elim⟩

private def emptyPebbleFiber (d : ℕ) (t : Set Empty) :
    Monadic.ProfileFiber (emptyPebbleWorld d) t ≃ Fin (d+1) where
  toFun x := x.val
  invFun x := ⟨x,Set.ext fun r => r.elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

example : (emptyPebbleWorld 1).PebbleEquivalent 2 (emptyPebbleWorld 2) ∧
    ¬ (emptyPebbleWorld 1).PebbleEquivalent 3 (emptyPebbleWorld 2) := by
  have arity : ArityBound (fun _ => Empty) 1 := fun _ r => r.elim
  have fiberCard (d : ℕ) (t : Set Empty) :
      ENat.card (Monadic.ProfileFiber (emptyPebbleWorld d) t) = ((d+1 : ℕ) : ℕ∞) := by
    rw [ENat.card_congr (emptyPebbleFiber d t)]
    simp
  refine ⟨(Monadic.pebbleEquivalent_iff_min_card arity).2 ⟨fun r => r.elim,fun t => ?_⟩,?_⟩
  · rw [fiberCard, fiberCard]
    decide
  · intro win
    have count := ((Monadic.pebbleEquivalent_iff_min_card arity).1 win).2 ∅
    rw [fiberCard,fiberCard] at count
    exact (by decide : min (3 : ℕ∞) 2 ≠ min 3 3) count

#print axioms Monadic.small_representative
#print axioms Monadic.finite_model
#print axioms Monadic.richness_sentence
#print axioms Monadic.sharp
#print axioms BoundedArity.strict_gap_iff
