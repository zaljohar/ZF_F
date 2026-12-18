import ZCNF

open ZF ZF.Code ZF.Code.Finite
example : ∀ n : Nat, Proves PureZC (NoDepth n) := ZCNF.zc_each_bound
example : PureForm NFConsistency ∧ NFConsistency.Closed :=
  ⟨consistency_pure, consistency_closed⟩
example : ∀ n : Nat, PureForm (NoDepth n) ∧ (NoDepth n).Closed := depth_sentence
example : Proves PureZC (.imp LinkExistence NFConsistency) := zc_links_to_consistency
example : Proves PureZC (.imp Realization NFConsistency) := zc_relation_consistency
example : Proves PureZC (SetAx.bic NFConsistency HeightInduction) := ZCNF.zc_successor_iff
example : Proves PureZC NFConsistency ↔ NoNonstandardTrace := ZCNF.remaining
example : ¬ Direct.DB.Derives [] .bot := ZCNF.graphDB
example : ¬ ZFF.Small.NF.Derives [] ZFF.Small.NF.Controls.russell.comp :=
  ZFF.Small.NF.no_russell
example : ∀ {M : Type} {s : Str M}, Models s → StandardOmega s →
    ∀ v : Nat → M, NFConsistency.eval s v := ZCNF.zc_omega_models

#print ZF.Proves
#print ZF.PureZC
#print ZF.SetAx.Base
#print ZF.Code.NFConsistency
#print ZF.Code.Finite.NoDepth
#print ZF.Code.Finite.NoNonstandardTrace
#print ZF.Code.Finite.CheckHeights
#print ZF.Code.NeedRelation
#print ZF.Code.NeedLinks
#print Direct.DB.Derives
#check ZCNF.zc_each_bound
#print axioms ZCNF.zc_each_bound
#check ZCNF.zc_finite_support
#print axioms ZCNF.zc_finite_support
#check ZCNF.zc_omega_models
#print axioms ZCNF.zc_omega_models
#check ZCNF.zc_pure_omega_models
#print axioms ZCNF.zc_pure_omega_models
#check ZCNF.graphDB
#print axioms ZCNF.graphDB
#check ZCNF.remaining
#print axioms ZCNF.remaining
#check ZCNF.if_unprovable
#print axioms ZCNF.if_unprovable
#check ZCNF.zc_successor_iff
#print axioms ZCNF.zc_successor_iff
#check ZF.Code.Finite.zc_ranked
#print axioms ZF.Code.Finite.zc_ranked
#check ZF.Code.Finite.zc_trace_iff
#print axioms ZF.Code.Finite.zc_trace_iff
#check ZF.Code.Finite.obstruction
#print axioms ZF.Code.Finite.obstruction
#check ZF.Code.Finite.depth_sentence
#print axioms ZF.Code.Finite.depth_sentence
#check ZF.Code.Finite.induction_pure
#print axioms ZF.Code.Finite.induction_pure
#check ZF.Code.consistency_pure
#print axioms ZF.Code.consistency_pure
#check ZF.Code.consistency_closed
#print axioms ZF.Code.consistency_closed
#check ZF.Code.zc_coding
#print axioms ZF.Code.zc_coding
#check ZF.Code.zc_soundness
#print axioms ZF.Code.zc_soundness
#check ZF.Code.zc_uniform_soundness
#print axioms ZF.Code.zc_uniform_soundness
#check ZF.Code.zc_tables
#print axioms ZF.Code.zc_tables
#check ZF.Code.zc_uniform_tables
#print axioms ZF.Code.zc_uniform_tables
#check ZF.Code.zc_relation_consistency
#print axioms ZF.Code.zc_relation_consistency
#check ZF.Code.zc_typed_evaluation
#print axioms ZF.Code.zc_typed_evaluation
#check ZF.Code.zc_links_iff_witnesses
#print axioms ZF.Code.zc_links_iff_witnesses
#check ZF.Code.zc_links_to_relation
#print axioms ZF.Code.zc_links_to_relation
#check ZF.Code.zc_links_to_consistency
#print axioms ZF.Code.zc_links_to_consistency
#check ZF.Code.zc_witnesses_to_consistency
#print axioms ZF.Code.zc_witnesses_to_consistency
#check ZF.Stage.zc_finite_power
#print axioms ZF.Stage.zc_finite_power
#check ZF.Stage.zc_finite_palette
#print axioms ZF.Stage.zc_finite_palette
#check ZF.Ray.pure_window_graph
#print axioms ZF.Ray.pure_window_graph
#check ZF.Window.pure_game_window
#print axioms ZF.Window.pure_game_window
#check ZF.Arena.pure_arena_window
#print axioms ZF.Arena.pure_arena_window
#check ZF.Arena.pure_horizon
#print axioms ZF.Arena.pure_horizon
#check ZF.Codes.zc_selectors
#print axioms ZF.Codes.zc_selectors
#check ZF.Ultra.pure_free
#print axioms ZF.Ultra.pure_free
#check ZF.Run.zc_dc
#print axioms ZF.Run.zc_dc
#check ZF.Inc.zc_interpret
#print axioms ZF.Inc.zc_interpret
#check ZF.Play.zc_passage
#print axioms ZF.Play.zc_passage
#check ZF.Play.zc_strategyBasis
#print axioms ZF.Play.zc_strategyBasis
#check ZFF.Small.cappedBoundedFactor
#print axioms ZFF.Small.cappedBoundedFactor
#check ZFF.Small.bounded_family
#print axioms ZFF.Small.bounded_family
#check ZFF.Small.NF.boundedModel
#print axioms ZFF.Small.NF.boundedModel
#check ZFF.Small.NF.graph_consistency
#print axioms ZFF.Small.NF.graph_consistency
#check ZFF.Small.NF.no_russell
#print axioms ZFF.Small.NF.no_russell
#check ZFF.Small.NF.Controls.russell_contradiction
#print axioms ZFF.Small.NF.Controls.russell_contradiction
#check ZFF.Small.NF.Controls.russell_untyped
#print axioms ZFF.Small.NF.Controls.russell_untyped

example : ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧
      Proves (fun q => q ∈ A) CodingExists ∧ Proves (fun q => q ∈ A) AllElementary ∧
      ∀ n : Nat, Proves (fun q => q ∈ A) (NoDepth n) := ZCNF.zc_fixed_fragment
#check ZCNF.zc_fixed_fragment
#print axioms ZCNF.zc_fixed_fragment
#check ZF.Code.Finite.zc_all_elementary
#print axioms ZF.Code.Finite.zc_all_elementary

example : ZF.Proves ZF.PureZC ZF.Code.NFConsistency := ZCNF.zc_con_nf
example : Proves PureZC BoundedModel := ZCNF.zc_internal_model
example : Proves PureZC Bridge.AllCodings := ZCNF.zc_all_codings
example : NoNonstandardTrace := ZCNF.zc_nonstandard
example : Proves PureZC HeightInduction := ZCNF.zc_successor
example : Proves PureZC NoRefutation := ZCNF.zc_no_refutation
#print ZCNF.zc_con_nf
#print ZF.Bridge.AllCodings
#print ZF.Bridge.NoCertificate
#print ZF.Code.Finite.Refutes
#print ZF.Code.Norm.Algebra
#print ZF.Compare.AllGames
#print ZF.Inc.Basis
#check ZF.Hom.pure_levels
#print axioms ZF.Hom.pure_levels
#check ZF.Hom.pure_support_horizon
#print axioms ZF.Hom.pure_support_horizon
#check ZF.Hom.cantor
#print axioms ZF.Hom.cantor
#check ZF.Record.Probe.injection
#print axioms ZF.Record.Probe.injection
#check ZF.Record.upper_injection
#print axioms ZF.Record.upper_injection
#check ZF.Record.bothDirections
#print axioms ZF.Record.bothDirections
#check ZF.Alphabet.pack
#print axioms ZF.Alphabet.pack
#check ZF.Factor.zc_record_games
#print axioms ZF.Factor.zc_record_games
#check ZF.Factor.zc_actions
#print axioms ZF.Factor.zc_actions
#check ZF.Compare.zc_comparisons
#print axioms ZF.Compare.zc_comparisons
#check ZF.Skolem.zc_finite
#print axioms ZF.Skolem.zc_finite
#check ZF.Skolem.zc_basis
#print axioms ZF.Skolem.zc_basis
#check ZF.Relabel.zc_collection
#print axioms ZF.Relabel.zc_collection
#check ZF.Prod.zc_passage
#print axioms ZF.Prod.zc_passage
#check ZF.Bridge.zc_games_strategy
#print axioms ZF.Bridge.zc_games_strategy
#check ZF.Bridge.zc_games_basis
#print axioms ZF.Bridge.zc_games_basis
#check ZF.Code.Norm.nf_of_basis
#print axioms ZF.Code.Norm.nf_of_basis
#check ZF.Code.Norm.basisToAlgebra
#print axioms ZF.Code.Norm.basisToAlgebra
#check ZF.Bridge.zc_basis_consistency
#print axioms ZF.Bridge.zc_basis_consistency
#check ZF.Bridge.zc_basis_all
#print axioms ZF.Bridge.zc_basis_all
#check ZF.Bridge.all_pure
#print axioms ZF.Bridge.all_pure
#check ZCNF.zc_record_comparison
#print axioms ZCNF.zc_record_comparison
#check ZCNF.zc_internal_games
#print axioms ZCNF.zc_internal_games
#check ZCNF.zc_internal_basis
#print axioms ZCNF.zc_internal_basis
#check ZCNF.zc_internal_model
#print axioms ZCNF.zc_internal_model
#check ZCNF.zc_all_codings
#print axioms ZCNF.zc_all_codings
#check ZCNF.zc_every_certificate
#print axioms ZCNF.zc_every_certificate
#check ZCNF.zc_nonstandard
#print axioms ZCNF.zc_nonstandard
#check ZCNF.zc_single_fragment
#print axioms ZCNF.zc_single_fragment
#check ZCNF.zc_no_refutation
#print axioms ZCNF.zc_no_refutation
#check ZCNF.zc_successor
#print axioms ZCNF.zc_successor
#check ZCNF.zc_safe_all
#print axioms ZCNF.zc_safe_all
#check ZCNF.zc_con_nf
#print axioms ZCNF.zc_con_nf
