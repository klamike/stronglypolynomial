import SPLP

/-!
# Final check

Every headline theorem of the library must depend on exactly the three standard axioms.
Each `#guard_msgs` below fails the build if the list of axioms of that theorem changes, for
instance because an unfinished proof or an evaluation by compiled code entered it, directly
or through a lemma it uses.
-/

/-- info: 'SPLP.Consts.exists_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Consts.exists_run

/-- info: 'SPLP.price_search_k3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k3

/-- info: 'SPLP.price_search_k4_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_total

/-- info: 'SPLP.price_search_k5_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k5_total

/-- info: 'SPLP.price_search_k6_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k6_total

/-- info: 'SPLP.Consts.price_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Consts.price_search

/-- info: 'SPLP.K4_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.K4_good

/-- info: 'SPLP.K4_r₀_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.K4_r₀_le

/-- info: 'SPLP.probe_cost_k4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.probe_cost_k4

/-- info: 'SPLP.total_cells_k3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.total_cells_k3

/-- info: 'SPLP.total_cells_k4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.total_cells_k4

/-- info: 'SPLP.total_cells_k5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.total_cells_k5

/-- info: 'SPLP.total_cells_k6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.total_cells_k6

/-- info: 'SPLP.Consts.exists_vertex_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Consts.exists_vertex_run

/-- info: 'SPLP.Exec.wealth_float' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Exec.wealth_float

/-- info: 'SPLP.lockstep_2R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_2R

/-- info: 'SPLP.descent_meets_demands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.descent_meets_demands

/-- info: 'SPLP.consistentAt_of_margin_of_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.consistentAt_of_margin_of_round

/-- info: 'SPLP.RoundingExample.no_common_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingExample.no_common_label

/-- info: 'SPLP.RoundingExample.oracle_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingExample.oracle_consistent

/-- info: 'SPLP.falsePositive_bound_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.falsePositive_bound_max

/-- info: 'SPLP.exact_test_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exact_test_sound

/-- info: 'SPLP.minors_dissociated_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.minors_dissociated_card_lt

/-- info: 'SPLP.minors_proxy_dissociated_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.minors_proxy_dissociated_card_lt

/-- info: 'SPLP.Dnew_lt_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Dnew_lt_paper

/-- info: 'SPLP.cF_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cF_le

/-- info: 'SPLP.le_cF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.le_cF

/-- info: 'SPLP.price_search_k4_approx_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_approx_total

/-- info: 'SPLP.price_search_k4_approx_const_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_approx_const_total

/-- info: 'SPLP.price_search_k4_gain_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_gain_const

/-- info: 'SPLP.gainMarket_of_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gainMarket_of_selection

/-- info: 'SPLP.price_search_k3_gain_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k3_gain_const

/-- info: 'SPLP.price_search_k5_gain_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k5_gain_const

/-- info: 'SPLP.price_search_k6_gain_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k6_gain_const

/-- info: 'SPLP.argmax_factor_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.argmax_factor_const

/-- info: 'SPLP.scalar_return_cannot_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.scalar_return_cannot_pay

/-- info: 'SPLP.price_search_k4_thr_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_thr_const

/-- info: 'SPLP.opposing_slots_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.opposing_slots_quarter

/-- info: 'SPLP.diff_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.diff_feasible_iff

/-- info: 'SPLP.diff_feasible_of_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.diff_feasible_of_type

/-- info: 'SPLP.block_minors_one_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.block_minors_one_sided

/-- info: 'SPLP.coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.coeff_bound

/-- info: 'SPLP.label_test_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_test_sound

/-- info: 'SPLP.exists_strategy_k4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_strategy_k4

/-- info: 'SPLP.exists_tree_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_tree_explicit

/-! ### Scope of the theorems (`SPLP/Scope.lean`, `SPLP/DescentScope.lean`,
`SPLP/DescentScopeMargin.lean`, `SPLP/RoundingScope.lean`) -/

/-- info: 'SPLP.no_label_at_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.no_label_at_solution

/-- info: 'SPLP.Hyp.not_meets_of_sum_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.not_meets_of_sum_pos

/-- info: 'SPLP.no_consistent_run_k4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.no_consistent_run_k4

/-- info: 'SPLP.no_consistent_run_of_sum_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.no_consistent_run_of_sum_pos

/-- info: 'SPLP.truthful_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.truthful_consistent

/-- info: 'SPLP.Hyp.openBoxes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.openBoxes_iff

/-- info: 'SPLP.k4_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.k4_nonvacuous

/-- info: 'SPLP.k4_approx_const_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.k4_approx_const_nonvacuous

/-- info: 'SPLP.strategy_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strategy_nonvacuous

/-- info: 'SPLP.concrete_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.concrete_run

/-- info: 'SPLP.lockstep_2R_vacuous_of_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_2R_vacuous_of_pin

/-- info: 'SPLP.descent_vacuous_boxH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.descent_vacuous_boxH

/-- info: 'SPLP.lockstep_2R_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_2R_pos

/-- info: 'SPLP.lockstep_2R_pos_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_2R_pos_exists

/-- info: 'SPLP.lockstep_2R_pos_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_2R_pos_later

/-- info: 'SPLP.lockstep_pos_later_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_pos_later_fails

/-- info: 'SPLP.lockstep_pos_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lockstep_pos_nonvacuous

/-- info: 'SPLP.descent_meets_demands_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.descent_meets_demands_pos

/-- info: 'SPLP.descent_pos_later_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.descent_pos_later_le_one

/-- info: 'SPLP.descent_pos_no_fixed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.descent_pos_no_fixed_step

/-- info: 'SPLP.descent_pos_boxH_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.descent_pos_boxH_witness

/-- info: 'SPLP.RoundingExample.origin_meets_hypFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingExample.origin_meets_hypFloor

/-- info: 'SPLP.RoundingExample.oracle_consistentAtPos_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingExample.oracle_consistentAtPos_floor

/-! ### Pairwise factors of the values (`SPLP/ArgmaxGeneral.lean`) -/

/-- info: 'SPLP.argmax_pairwise_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.argmax_pairwise_general

/-- info: 'SPLP.argmax_pairwise_general_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.argmax_pairwise_general_pos

/-! ### Cells in terms of the probes made so far (`SPLP/CellsLocal.lean`) -/

/-- info: 'SPLP.cells_at_every_probe_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cells_at_every_probe_local

/-- info: 'SPLP.probe_cost_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.probe_cost_local

/-- info: 'SPLP.Consts.probe_cost_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Consts.probe_cost_local

/-- info: 'SPLP.probe_cost_k4_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.probe_cost_k4_local

/-- info: 'SPLP.Hyp.exists_label_floorTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.exists_label_floorTo

/-- info: 'SPLP.Hyp.floorTo_consistentAtPos_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.floorTo_consistentAtPos_of_unique

/-- info: 'SPLP.Hyp.floorTo_consistentAtPos_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.floorTo_consistentAtPos_of_near

/-- info: 'SPLP.Hyp.surplus_lt_of_floorTo_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.surplus_lt_of_floorTo_meets

/-- info: 'SPLP.Hyp.rankTo_consistentAtPos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.rankTo_consistentAtPos_iff

/-- info: 'SPLP.Hyp.rankTo_consistentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.rankTo_consistentAt_iff

/-- info: 'SPLP.Hyp.surplus_lt_of_rankTo_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.surplus_lt_of_rankTo_meets

/-- info: 'SPLP.rankFor_remRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.rankFor_remRank

/-- info: 'SPLP.remRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.remRank_le

/-- info: 'SPLP.floorTo_labels_of_lockstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.floorTo_labels_of_lockstep

/-- info: 'SPLP.RoundingStrict.oraA_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.oraA_consistent

/-- info: 'SPLP.RoundingStrict.oraB_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.oraB_consistent

/-- info: 'SPLP.RoundingStrict.single_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.single_fail

/-- info: 'SPLP.RoundingStrict.halfGrid_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.halfGrid_fail

/-- info: 'SPLP.RoundingStrict.rank_offGrid_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.rank_offGrid_fail

/-- info: 'SPLP.RoundingStrict.common_oracle_off_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.common_oracle_off_line

/-- info: 'SPLP.RoundingStrict.onGrid_off_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.onGrid_off_line

/-- info: 'SPLP.RoundingStrict.no_common_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.no_common_label

/-- info: 'SPLP.RoundingLower.phase_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingLower.phase_lower_bound

/-- info: 'SPLP.RoundingLower.round_phase_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingLower.round_phase_lower_bound

/-- info: 'SPLP.RoundingLower.label_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingLower.label_lower_bound

/-- info: 'SPLP.RoundingStrict.not_both_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.RoundingStrict.not_both_near

/-- info: 'SPLP.Hyp.ConsistentAtPos.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.ConsistentAtPos.shift

/-- info: 'SPLP.Consts.price_search_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Consts.price_search_pos

/-- info: 'SPLP.price_search_k4_total_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_total_pos

/-- info: 'SPLP.exists_strategy_k4_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_strategy_k4_pos

/-- info: 'SPLP.price_search_k4_pos_or_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_pos_or_query

/-- info: 'SPLP.feedback_correct_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feedback_correct_pos

/-- info: 'SPLP.feedback_correct_pos_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feedback_correct_pos_fails

/-- info: 'SPLP.KD1_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.KD1_good

/-- info: 'SPLP.strict_fails_d1_every_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strict_fails_d1_every_run

/-- info: 'SPLP.strict_verbatim_fails_d1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strict_verbatim_fails_d1

/-- info: 'SPLP.price_search_k4_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.price_search_k4_pinned

/-- info: 'SPLP.strict_fails_d1_queryMeets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strict_fails_d1_queryMeets

/-- info: 'SPLP.halfRun_even_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halfRun_even_int

/-- info: 'SPLP.halfRun_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halfRun_dist_le

/-- info: 'SPLP.walkFrom_surplus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_surplus_le

/-- info: 'SPLP.walkFrom_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_meets

/-- info: 'SPLP.walkFrom_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_later

/-- info: 'SPLP.walkFrom_later_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_later_fails

/-- info: 'SPLP.walkFrom_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_dist_le

/-- info: 'SPLP.walkFrom_not_met_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_not_met_before

/-- info: 'SPLP.walkFrom_surplus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_surplus_eq

/-- info: 'SPLP.walkFrom_2B_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkFrom_2B_sharp

/-- info: 'SPLP.walk_no_early_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_no_early_stop

/-- info: 'SPLP.any_rule_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.any_rule_lower_bound

/-- info: 'SPLP.track_meets_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_meets_at

/-- info: 'SPLP.track_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_meets

/-- info: 'SPLP.track_demand_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_demand_increase

/-- info: 'SPLP.track_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_dist_le

/-- info: 'SPLP.trackEnd_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.trackEnd_int

/-- info: 'SPLP.track_demand_increase_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_demand_increase_witness

/-- info: 'SPLP.track_new_slot_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_new_slot_witness

/-- info: 'SPLP.not_plusSide_and_minusSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.not_plusSide_and_minusSide

/-- info: 'SPLP.not_visPlus_and_visMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.not_visPlus_and_visMinus

/-- info: 'SPLP.exists_idealLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_idealLabel

/-- info: 'SPLP.Hyp.IsWitness.visPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.IsWitness.visPlus

/-- info: 'SPLP.Hyp.IsWitness.visMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.IsWitness.visMinus

/-- info: 'SPLP.IdealLabel.consistentAt_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IdealLabel.consistentAt_plus

/-- info: 'SPLP.IdealLabel.consistentAt_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IdealLabel.consistentAt_minus

/-- info: 'SPLP.witnessHyp_isWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.witnessHyp_isWitness

/-- info: 'SPLP.exists_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_shift

/-- info: 'SPLP.sides_of_ideal_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_walk

/-- info: 'SPLP.sign_eq_side_of_ideal_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk

/-- info: 'SPLP.exists_ideal_walk_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_ideal_walk_labels

/-- info: 'SPLP.figure1_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_walk

/-- info: 'SPLP.figure1_walk_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_walk_minus

/-- info: 'SPLP.testPlus_iff_visPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.testPlus_iff_visPlus

/-- info: 'SPLP.testMinus_iff_visMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.testMinus_iff_visMinus

/-- info: 'SPLP.tolPlus_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolPlus_margin

/-- info: 'SPLP.tolMinus_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolMinus_margin

/-- info: 'SPLP.testLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.testLabel_ideal

/-- info: 'SPLP.tolLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolLabel_ideal

/-- info: 'SPLP.sides_of_exact_test_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_exact_test_walk

/-- info: 'SPLP.sides_of_tolerant_test_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_tolerant_test_walk

/-- info: 'SPLP.tolLabel_consistentAtMargin_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolLabel_consistentAtMargin_plus

/-- info: 'SPLP.tolLabel_consistentAtMargin_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolLabel_consistentAtMargin_minus

/-- info: 'SPLP.plusSide_or_minusSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.plusSide_or_minusSide

/-- info: 'SPLP.orth_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.orth_orth

/-- info: 'SPLP.plusSide_iff_not_minusSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.plusSide_iff_not_minusSide

/-- info: 'SPLP.PlusSide.exists_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.PlusSide.exists_circuit

/-- info: 'SPLP.MinusSide.exists_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MinusSide.exists_circuit

/-- info: 'SPLP.exists_circuit_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_circuit_side

/-- info: 'SPLP.IsCircuit.eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCircuit.eq_smul

/-- info: 'SPLP.fig1_isCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fig1_isCircuit

/-- info: 'SPLP.imbalanceSet_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.imbalanceSet_finite

/-- info: 'SPLP.IsCircuit.abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCircuit.abs_le

/-- info: 'SPLP.exists_uniform_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_uniform_witness

/-- info: 'SPLP.sideRank_le_kappaRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sideRank_le_kappaRank

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_sideRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_sideRank

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_kappa

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_of_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_of_imbalance

/-- info: 'SPLP.kappaRank_fig1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.kappaRank_fig1

/-- info: 'SPLP.IsCircuit.exists_dual_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCircuit.exists_dual_pair

/-- info: 'SPLP.IsCircuit.abs_le_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCircuit.abs_le_orth

/-- info: 'SPLP.circuitImbalance_le_max_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.circuitImbalance_le_max_orth

/-- info: 'SPLP.circuitImbalance_orth_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.circuitImbalance_orth_le_max

/-- info: 'SPLP.kappaRank_le_of_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.kappaRank_le_of_imbalance

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_of_imbalance_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_of_imbalance_one

/-- info: 'SPLP.exists_rows_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_rows_det_ne_zero

/-- info: 'SPLP.orth_intRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.orth_intRows

/-- info: 'SPLP.intKer_circuit_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.intKer_circuit_abs_le

/-- info: 'SPLP.circuitImbalance_intKer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.circuitImbalance_intKer_le

/-- info: 'SPLP.circuitImbalance_intRows_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.circuitImbalance_intRows_le

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_intKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_intKer

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_intRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_intRows

/-- info: 'SPLP.subdetBound_figA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.subdetBound_figA

/-- info: 'SPLP.fig1_mem_intKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fig1_mem_intKer

/-- info: 'SPLP.kappaRank_le_ceil_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.kappaRank_le_ceil_logb

/-- info: 'SPLP.sign_eq_side_of_ideal_walk_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_walk_logb

/-- info: 'SPLP.sides_at_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_at_tolerance

/-- info: 'SPLP.sides_at_tolerance_tolR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_at_tolerance_tolR

/-- info: 'SPLP.tolR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolR_le

/-- info: 'SPLP.tolerance_sign_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolerance_sign_sound

/-- info: 'SPLP.tolerance_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolerance_undetermined

/-- info: 'SPLP.tolerance_undetermined_tolR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tolerance_undetermined_tolR

/-- info: 'SPLP.ideal_walk_from_meets_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ideal_walk_from_meets_plus

/-- info: 'SPLP.ideal_walk_from_meets_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ideal_walk_from_meets_minus

/-- info: 'SPLP.ideal_walk_near_demands_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ideal_walk_near_demands_plus

/-- info: 'SPLP.ideal_walk_near_demands_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ideal_walk_near_demands_minus

/-- info: 'SPLP.sides_of_ideal_walk_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_walk_from

/-- info: 'SPLP.sign_eq_side_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_from

/-- info: 'SPLP.plusWitnessAt_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.plusWitnessAt_of_balanced

/-- info: 'SPLP.minusWitnessAt_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.minusWitnessAt_of_balanced

/-- info: 'SPLP.plusWitnessAt_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.plusWitnessAt_of_near

/-- info: 'SPLP.minusWitnessAt_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.minusWitnessAt_of_near

/-- info: 'SPLP.balanced_of_floor_demands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.balanced_of_floor_demands

/-- info: 'SPLP.plusWitnessAt_span_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.plusWitnessAt_span_one

/-- info: 'SPLP.prediction_needs_two_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.prediction_needs_two_E

/-- info: 'SPLP.track_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.track_witness

/-- info: 'SPLP.sides_track_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_track_plus

/-- info: 'SPLP.sides_track_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_track_minus

/-- info: 'SPLP.sides_track_plus_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_track_plus_sign

/-- info: 'SPLP.sides_track_minus_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_track_minus_sign

/-- info: 'SPLP.sides_track_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_track_example

/-- info: 'SPLP.sides_of_margin_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_margin_walk

/-- info: 'SPLP.exists_margin_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_margin_walk

/-- info: 'SPLP.Reweight.reweight_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.reweight_rounds

/-- info: 'SPLP.Reweight.reweight_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.reweight_pow

/-- info: 'SPLP.Reweight.reweight_geom_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.reweight_geom_mean

/-- info: 'SPLP.Reweight.total_weights_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.total_weights_le

/-- info: 'SPLP.Reweight.prod_weights_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.prod_weights_ge

/-- info: 'SPLP.Reweight.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.witness

/-- info: 'SPLP.Reweight.gap_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.gap_third

/-- info: 'SPLP.Reweight.gap_clarkson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.gap_clarkson

/-- info: 'SPLP.Reweight.log_two_sub_third_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.log_two_sub_third_lt

/-- info: 'SPLP.Reweight.reweight_rounds_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.reweight_rounds_third

/-- info: 'SPLP.Reweight.reweight_rounds_clarkson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.reweight_rounds_clarkson

/-- info: 'SPLP.Reweight.uniform_rounds_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.uniform_rounds_third

/-- info: 'SPLP.Reweight.uniform_rounds_clarkson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.uniform_rounds_clarkson

/-- info: 'SPLP.Reweight.prediction_rounds_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.prediction_rounds_third

/-- info: 'SPLP.Reweight.prediction_rounds_clarkson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.prediction_rounds_clarkson

/-- info: 'SPLP.Reweight.sum_log_eq_kl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.sum_log_eq_kl

/-- info: 'SPLP.Reweight.potential_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.potential_switch

/-- info: 'SPLP.Reweight.track_rounds_no_mixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_rounds_no_mixing

/-- info: 'SPLP.Reweight.block_rounds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.block_rounds_le

/-- info: 'SPLP.Reweight.track_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_rounds

/-- info: 'SPLP.Reweight.track_fixed_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_fixed_share

/-- info: 'SPLP.Reweight.switches_le_entering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.switches_le_entering

/-- info: 'SPLP.Reweight.track_fixed_share_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_fixed_share_third

/-- info: 'SPLP.Reweight.track_fixed_share_clarkson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_fixed_share_clarkson

/-- info: 'SPLP.Reweight.track_uniform_fixed_share_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_uniform_fixed_share_third

/-- info: 'SPLP.Reweight.track_fixed_share_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.track_fixed_share_witness

/-- info: 'SPLP.Reweight.initial_weight_candidate_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.initial_weight_candidate_false

/-- info: 'SPLP.Reweight.LPType.exists_basis_violator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.LPType.exists_basis_violator

/-- info: 'SPLP.Reweight.lptype_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.lptype_rounds

/-- info: 'SPLP.Reweight.lptype_rounds_clarkson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.lptype_rounds_clarkson

/-- info: 'SPLP.Reweight.lptype_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Reweight.lptype_witness

/-- info: 'SPLP.hybrid_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_search

/-- info: 'SPLP.hybridSearch_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSearch_height

/-- info: 'SPLP.hybridSearch_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSearch_correct

/-- info: 'SPLP.Hyp.recentre_consistentAtPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.recentre_consistentAtPos

/-- info: 'SPLP.Hyp.recentre_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.recentre_meets

/-- info: 'SPLP.hybridR₀_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridR₀_le

/-- info: 'SPLP.hybridQ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridQ_le

/-- info: 'SPLP.hybridQ_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridQ_mono

/-- info: 'SPLP.hybridSearch_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSearch_witness

/-- info: 'SPLP.Strat.attempts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.attempts_spec

/-- info: 'SPLP.Strat.attempts_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.attempts_height

/-- info: 'SPLP.Strat.attempts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.attempts_sound

/-- info: 'SPLP.hybridDoubling_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridDoubling_correct

/-- info: 'SPLP.hybridDoubling_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridDoubling_height

/-- info: 'SPLP.hybridDoubling_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridDoubling_robust

/-- info: 'SPLP.hybridDoubling_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridDoubling_sound

/-- info: 'SPLP.hybridDoubling_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridDoubling_witness

/-- info: 'SPLP.walkStrat_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkStrat_meets

/-- info: 'SPLP.walkStrat_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkStrat_height

/-- info: 'SPLP.hybrid_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_height

/-- info: 'SPLP.hybrid_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_robust

/-- info: 'SPLP.hybrid_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_sound

/-- info: 'SPLP.hybrid_walk_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_walk_stops

/-- info: 'SPLP.hybrid_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_correct

/-- info: 'SPLP.hybrid_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybrid_witness

/-- info: 'SPLP.Proc.time_dovetail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Proc.time_dovetail_le

/-- info: 'SPLP.Proc.checks_dovetail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Proc.checks_dovetail

/-- info: 'SPLP.Proc.dovetail_checks_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Proc.dovetail_checks_le_two

/-- info: 'SPLP.Proc.dovetail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Proc.dovetail_spec

/-- info: 'SPLP.Proc.dovetail_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Proc.dovetail_witness

/-- info: 'SPLP.Proc.dovetail_right_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Proc.dovetail_right_sharp

/-- info: 'SPLP.SideCert.decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.SideCert.decides

/-- info: 'SPLP.search_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.search_sides

/-- info: 'SPLP.hybridSides_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSides_correct

/-- info: 'SPLP.hybridSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSides

/-- info: 'SPLP.hybridSides_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSides_sound

/-- info: 'SPLP.hybridSides_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSides_witness

-- Labels from cut certificates and from one analytic centre (SidesCut, SidesCentre)

/-- info: 'SPLP.cut_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cut_sound

/-- info: 'SPLP.CutMinus.not_visPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CutMinus.not_visPlus

/-- info: 'SPLP.CutPlus.not_visMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CutPlus.not_visMinus

/-- info: 'SPLP.VisPlus.cutPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.VisPlus.cutPlus

/-- info: 'SPLP.VisMinus.cutMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.VisMinus.cutMinus

/-- info: 'SPLP.TolPlus.cutPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TolPlus.cutPlus

/-- info: 'SPLP.TolMinus.cutMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TolMinus.cutMinus

/-- info: 'SPLP.idealLabel_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.idealLabel_of_cuts

/-- info: 'SPLP.pairLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pairLabel_ideal

/-- info: 'SPLP.sides_of_cut_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_cut_walk

/-- info: 'SPLP.IsCentre.slack_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCentre.slack_le

/-- info: 'SPLP.centreLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.centreLabel_ideal

/-- info: 'SPLP.sides_of_centre_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_centre_walk

/-- info: 'SPLP.isCentre_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isCentre_example

/-- info: 'SPLP.centreLabel_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.centreLabel_example

/-- info: 'SPLP.exists_isCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_isCentre

/-- info: 'SPLP.exists_centreLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_centreLabel_ideal

/-- info: 'SPLP.exists_centre_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_centre_walk

/-- info: 'SPLP.Hyp.join_consistentAtPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.join_consistentAtPos

/-- info: 'SPLP.exists_meets_of_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_meets_of_feasible

/-- info: 'SPLP.Strat.exists_of_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.exists_of_refuter

/-- info: 'SPLP.TwoDim.refuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.refuter_no_reach

/-- info: 'SPLP.TwoDim.refuter_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.refuter_height

/-- info: 'SPLP.two_dim_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_strategy

/-- info: 'SPLP.two_dim_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_strategy_intVal

/-- info: 'SPLP.two_dim_strategy_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_strategy_intVal_nonneg

/-- info: 'SPLP.TwoDimLower.adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDimLower.adversary

/-- info: 'SPLP.two_dim_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower

/-- info: 'SPLP.two_dim_lower_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_intVal

/-- info: 'SPLP.Strat.exists_reaches_of_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.exists_reaches_of_feasible

/-- info: 'SPLP.Strat.no_reaches_of_refuter_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.no_reaches_of_refuter_correct

/-- info: 'SPLP.halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving

/-- info: 'SPLP.exists_min_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_min_top

/-- info: 'SPLP.halving_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_strategy

/-- info: 'SPLP.halving_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_strategy_intVal

/-- info: 'SPLP.coarse_lockstep_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.coarse_lockstep_fails

/-- info: 'SPLP.approx_sum_negParts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approx_sum_negParts_le

/-- info: 'SPLP.approx_cut_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approx_cut_minus

/-- info: 'SPLP.isApproxCentrePair_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isApproxCentrePair_iff_residual

/-- info: 'SPLP.IsApproxCentrePair.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsApproxCentrePair.mono

/-- info: 'SPLP.isApproxCentrePair_of_localNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isApproxCentrePair_of_localNorm

/-- info: 'SPLP.isApproxCentrePair_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isApproxCentrePair_one_zero

/-- info: 'SPLP.IsCentre.isApproxCentrePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCentre.isApproxCentrePair

/-- info: 'SPLP.isCentre_iff_isApproxCentre_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isCentre_iff_isApproxCentre_zero

/-- info: 'SPLP.idealLabel_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.idealLabel_of_checks

/-- info: 'SPLP.pairLabel_ideal_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pairLabel_ideal_of_checks

/-- info: 'SPLP.IsApproxCentrePair.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsApproxCentrePair.checks

/-- info: 'SPLP.IsApproxCentrePair.check_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsApproxCentrePair.check_cover

/-- info: 'SPLP.not_isApproxCentrePair_of_check_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.not_isApproxCentrePair_of_check_fails

/-- info: 'SPLP.approxCentreLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approxCentreLabel_ideal

/-- info: 'SPLP.approxCentre_pairLabel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approxCentre_pairLabel_ideal

/-- info: 'SPLP.approxCentreLabel_ideal_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approxCentreLabel_ideal_third

/-- info: 'SPLP.centreLabel_ideal_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.centreLabel_ideal_four

/-- info: 'SPLP.exists_isApproxCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_isApproxCentre

/-- info: 'SPLP.isApproxCentrePair_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isApproxCentrePair_example

/-- info: 'SPLP.not_isCentre_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.not_isCentre_example

/-- info: 'SPLP.approxCentreLabel_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approxCentreLabel_example

/-- info: 'SPLP.sides_of_approxCentre_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_approxCentre_walk

/-- info: 'SPLP.sides_of_approxCentre_walk_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_approxCentre_walk_third

/-- info: 'SPLP.sides_of_checked_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_checked_walk

/-- info: 'SPLP.sides_at_tolerance_approxCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_at_tolerance_approxCentre

/-- info: 'SPLP.sides_at_tolerance_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_at_tolerance_checked

/-- info: 'SPLP.exists_approxCentre_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_approxCentre_walk

/-- info: 'SPLP.warmStart_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.warmStart_feasible

/-- info: 'SPLP.slackProd_le_warmStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.slackProd_le_warmStart

/-- info: 'SPLP.IsCentre.slackProd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsCentre.slackProd_le

/-- info: 'SPLP.warmStart_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.warmStart_gap

/-- info: 'SPLP.warmStart_isApproxCentre_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.warmStart_isApproxCentre_one

/-- info: 'SPLP.approxCentre_example_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.approxCentre_example_ideal

/-! ### Searches with ideal labels decide the sides of a subspace (SidesSearch*.lean) -/

/-- info: 'SPLP.strategy_meets_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strategy_meets_witness

/-- info: 'SPLP.sides_of_ideal_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_strategy

/-- info: 'SPLP.sides_of_ideal_strategy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_strategy_pos

/-- info: 'SPLP.sides_of_ideal_strategy_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_strategy_trace

/-- info: 'SPLP.sign_eq_side_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_witnesses

/-- info: 'SPLP.sign_eq_side_of_ideal_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_strategy

/-- info: 'SPLP.exists_ideal_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_ideal_branch

/-- info: 'SPLP.sideSearch_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sideSearch_height

/-- info: 'SPLP.sideSearch_allRational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sideSearch_allRational

/-- info: 'SPLP.hybridR₀_le_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridR₀_le_log

/-- info: 'SPLP.sideSearch_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sideSearch_height_le

/-- info: 'SPLP.sideSearch_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sideSearch_correct

/-- info: 'SPLP.sides_of_ideal_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_search

/-- info: 'SPLP.sides_of_ideal_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_halving

/-- info: 'SPLP.sides_of_ideal_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_two_dim

/-- info: 'SPLP.figure1_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_search

/-- info: 'SPLP.figure1_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_halving

/-- info: 'SPLP.figure1_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_two_dim

/-- info: 'SPLP.witness_of_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.witness_of_imbalance

/-- info: 'SPLP.sign_eq_side_of_ideal_strategy_of_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_strategy_of_imbalance

/-- info: 'SPLP.sign_eq_side_of_ideal_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_search

/-- info: 'SPLP.sign_eq_side_of_ideal_search_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_search_logb

/-- info: 'SPLP.sign_eq_side_of_ideal_search_intKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_search_intKer

/-- info: 'SPLP.sign_eq_side_of_ideal_search_intRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_search_intRows

/-- info: 'SPLP.sign_eq_side_of_ideal_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_halving

/-- info: 'SPLP.sign_eq_side_of_ideal_halving_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_halving_logb

/-- info: 'SPLP.clog_ceil_logb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.clog_ceil_logb_le

/-- info: 'SPLP.sign_eq_side_of_ideal_halving_loglog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_halving_loglog

/-- info: 'SPLP.sign_eq_side_of_ideal_halving_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_halving_minors

/-- info: 'SPLP.sign_eq_side_of_ideal_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_two_dim

/-- info: 'SPLP.sign_eq_side_of_ideal_two_dim_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_two_dim_logb

/-- info: 'SPLP.exists_sides_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_sides_strategy

/-- info: 'SPLP.figure1_search_intKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_search_intKer

/-- info: 'SPLP.reaches_ideal_of_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.reaches_ideal_of_test

/-- info: 'SPLP.reaches_ideal_of_tol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.reaches_ideal_of_tol

/-- info: 'SPLP.reaches_ideal_of_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.reaches_ideal_of_centre

/-- info: 'SPLP.exists_test_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_test_branch

/-- info: 'SPLP.exists_tol_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_tol_branch

/-- info: 'SPLP.exists_centre_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_centre_branch

/-- info: 'SPLP.sign_eq_side_of_test_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_test_search

/-- info: 'SPLP.sign_eq_side_of_tol_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_tol_search

/-- info: 'SPLP.sign_eq_side_of_centre_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_centre_search

/-- info: 'SPLP.sign_eq_side_of_labels_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_labels_halving

/-- info: 'SPLP.figure1_test_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_test_search

/-- info: 'SPLP.figure1_tol_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_tol_search

/-- info: 'SPLP.figure1_centre_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_centre_search

/-- info: 'SPLP.hybridSearch_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hybridSearch_height_le

/-- info: 'SPLP.sides_of_ideal_search_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sides_of_ideal_search_near

/-- info: 'SPLP.sign_eq_side_of_ideal_search_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sign_eq_side_of_ideal_search_near

/-- info: 'SPLP.exists_sides_strategy_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_sides_strategy_near

/-- info: 'SPLP.plusNear_span_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.plusNear_span_one

/-- info: 'SPLP.sidesNear_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sidesNear_witness

/-- info: 'SPLP.figure1_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.figure1_imbalance

-- Witness recovery from side decisions, feasibility, strictly complementary pairs
-- (SPLP/SidesRecover.lean, SPLP/SidesFeasibility.lean, SPLP/SidesComplementary.lean)

/-- info: 'SPLP.length_greedyQueries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SPLP.length_greedyQueries

/-- info: 'SPLP.greedy_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SPLP.greedy_congr

/-- info: 'SPLP.length_otherCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.length_otherCoords

/-- info: 'SPLP.recover_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.recover_circuit

/-- info: 'SPLP.recover_circuit_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.recover_circuit_queries

/-- info: 'SPLP.recover_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.recover_unique

/-- info: 'SPLP.restrictZero_greedy_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.restrictZero_greedy_eq_span

/-- info: 'SPLP.recover_circuit_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.recover_circuit_minus

/-- info: 'SPLP.restrictZero_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.restrictZero_orth

/-- info: 'SPLP.exRecover_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exRecover_greedy

/-- info: 'SPLP.exRecover_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exRecover_witness

/-- info: 'SPLP.feasible_iff_plusSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feasible_iff_plusSide

/-- info: 'SPLP.mem_orth_slackSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mem_orth_slackSpace

/-- info: 'SPLP.minusSide_iff_farkas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.minusSide_iff_farkas

/-- info: 'SPLP.infeasible_iff_minusSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.infeasible_iff_minusSide

/-- info: 'SPLP.farkas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.farkas

/-- info: 'SPLP.farkas_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.farkas_support_le

/-- info: 'SPLP.exists_farkas_small_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_farkas_small_support

/-- info: 'SPLP.feasible_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feasible_recover

/-- info: 'SPLP.farkas_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.farkas_recover

/-- info: 'SPLP.exInfeasible_minusSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exInfeasible_minusSide

/-- info: 'SPLP.exInfeasible_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exInfeasible_support

/-- info: 'SPLP.sum_side_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sum_side_witnesses

/-- info: 'SPLP.exists_strictly_complementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_strictly_complementary

/-- info: 'SPLP.swap_mem_pdSpace_of_mem_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.swap_mem_pdSpace_of_mem_orth

/-- info: 'SPLP.pdSpace_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pdSpace_pair

/-- info: 'SPLP.pair_of_side_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pair_of_side_witnesses

/-- info: 'SPLP.goldman_tucker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.goldman_tucker

/-- info: 'SPLP.lp_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lp_trichotomy

/-- info: 'SPLP.IsStrictCompPair.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.IsStrictCompPair.optimal

/-- info: 'SPLP.exPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exPair

/-- info: 'SPLP.halving_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_weighted

/-- info: 'SPLP.halving_of_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_selection

/-- info: 'SPLP.halving_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_balance

/-- info: 'SPLP.halving_of_balance_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_balance_card

/-- info: 'SPLP.sum_top_ge_of_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sum_top_ge_of_selection

/-- info: 'SPLP.min_of_balanced_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.min_of_balanced_selection

/-- info: 'SPLP.card_consistent_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_consistent_of_unique

/-- info: 'SPLP.exists_label_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_label_card_eq

/-- info: 'SPLP.halving_of_near_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_near_weights

/-- info: 'SPLP.halving_of_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_sample

/-- info: 'SPLP.value_approx_keeps_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.value_approx_keeps_all

/-- info: 'SPLP.halving_of_value_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_value_margin

/-- info: 'SPLP.halving_of_value_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halving_of_value_grid

/-- info: 'SPLP.exists_shrinks_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_shrinks_half

/-- info: 'SPLP.shrinks_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.shrinks_of_balance

/-- info: 'SPLP.halve_no_reach_of_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halve_no_reach_of_shrink

/-- info: 'SPLP.strategy_of_shrinks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strategy_of_shrinks

/-- info: 'SPLP.strategy_of_shrinks_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strategy_of_shrinks_intVal

/-- info: 'SPLP.exists_shrinks_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_shrinks_intVal

/-- info: 'SPLP.pinHyp_balanced_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinHyp_balanced_selection

/-- info: 'SPLP.pinHyp_agreesWithMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinHyp_agreesWithMargin

/-- info: 'SPLP.refutes_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.refutes_of_below

/-- info: 'SPLP.Hyp.below_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.below_of_shift

/-- info: 'SPLP.Hyp.shift_consistentAtPos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.shift_consistentAtPos_iff

/-- info: 'SPLP.exists_small_gap_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_small_gap_below

/-- info: 'SPLP.full_support_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.full_support_of_consistent

/-- info: 'SPLP.fullPin_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fullPin_infeasible

/-- info: 'SPLP.fullPin_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fullPin_consistent

/-- info: 'SPLP.DimLower.cons_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLower.cons_of_far

/-- info: 'SPLP.DimLower.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLower.step

/-- info: 'SPLP.DimLower.adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLower.adversary

/-- info: 'SPLP.dim_lower_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_lower_intVal

/-- info: 'SPLP.dim_lower_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_lower_intVal_misses

/-- info: 'SPLP.SignLabel.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.SignLabel.mono

/-- info: 'SPLP.signLabel_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.signLabel_of_approx

/-- info: 'SPLP.signLabel_of_rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.signLabel_of_rounded

/-- info: 'SPLP.intVal_fixHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.intVal_fixHyp

/-- info: 'SPLP.fixHyp_consistentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fixHyp_consistentAt

/-- info: 'SPLP.fixHyp_consistentAtPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fixHyp_consistentAtPos

/-- info: 'SPLP.dist_lt_of_meets_fixHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dist_lt_of_meets_fixHyp

/-- info: 'SPLP.contraction_of_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_strategy

/-- info: 'SPLP.contraction_of_strategy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_strategy_pos

/-- info: 'SPLP.contraction_of_strategy_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_strategy_trace

/-- info: 'SPLP.contraction_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_run

/-- info: 'SPLP.dist_clip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dist_clip_le

/-- info: 'SPLP.exists_unique_fixedPoint_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_unique_fixedPoint_cube

/-- info: 'SPLP.signLabel_clip_of_rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.signLabel_clip_of_rounded

/-- info: 'SPLP.contraction_cube_of_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_cube_of_strategy

/-- info: 'SPLP.residual_of_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_of_strategy

/-- info: 'SPLP.consts_preprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.consts_preprint

/-- info: 'SPLP.consts_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.consts_tight

/-- info: 'SPLP.contraction_consts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_consts

/-- info: 'SPLP.contraction_consts_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_consts_tight

/-- info: 'SPLP.contraction_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_halving

/-- info: 'SPLP.contraction_halving_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_halving_tight

/-- info: 'SPLP.contraction_of_shrinks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_shrinks

/-- info: 'SPLP.contraction_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_two_dim

/-- info: 'SPLP.contraction_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_search

/-- info: 'SPLP.contraction_search_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_search_height

/-- info: 'SPLP.contraction_search_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_search_height_le

/-- info: 'SPLP.theorem8_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.theorem8_halving

/-- info: 'SPLP.theorem8_halving_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.theorem8_halving_run

/-- info: 'SPLP.residual_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_halving

/-- info: 'SPLP.exMap_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exMap_lipschitz

/-- info: 'SPLP.exMap_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exMap_fixed

/-- info: 'SPLP.exMap_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exMap_approx

/-- info: 'SPLP.DGame.dist_op_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.dist_op_le

/-- info: 'SPLP.DGame.abs_op_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.abs_op_le

/-- info: 'SPLP.DGame.exists_unique_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.exists_unique_fixedPoint

/-- info: 'SPLP.game_value_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_halving

/-- info: 'SPLP.exGame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame_bound

/-- info: 'SPLP.DimLogLower.cons_of_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.cons_of_max

/-- info: 'SPLP.DimLogLower.exists_base_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.exists_base_answer

/-- info: 'SPLP.DimLogLower.caseA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.caseA

/-- info: 'SPLP.DimLogLower.caseB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.caseB

/-- info: 'SPLP.DimLogLower.adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.adversary

/-- info: 'SPLP.dim_log_lower_general_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_general_nonneg

/-- info: 'SPLP.dim_log_lower_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_general

/-- info: 'SPLP.dim_log_lower_sharp_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_sharp_intVal_misses

/-- info: 'SPLP.dim_log_lower_sharp_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_sharp_intVal_misses_nonneg

/-- info: 'SPLP.dim_log_lower_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_intVal_misses

/-- info: 'SPLP.dim_log_lower_half_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_half_intVal_misses

/-- info: 'SPLP.dim_log_lower_pow_two_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_pow_two_misses

/-- info: 'SPLP.dim_log_lower_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_fin_three

/-- info: 'SPLP.schemeTree_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.schemeTree_height

/-- info: 'SPLP.schemeTree_no_reach_of_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.schemeTree_no_reach_of_share

/-- info: 'SPLP.WeightScheme.share_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WeightScheme.share_le_one

/-- info: 'SPLP.WeightScheme.share_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WeightScheme.share_grow

/-- info: 'SPLP.WeightScheme.no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WeightScheme.no_reach

/-- info: 'SPLP.WeightScheme.strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WeightScheme.strategy

/-- info: 'SPLP.total_le_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.total_le_of_balance

/-- info: 'SPLP.bayesScheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.bayesScheme

/-- info: 'SPLP.weightScheme_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.weightScheme_strategy_intVal

/-- info: 'SPLP.sq_card_le_sum_mul_sum_of_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sq_card_le_sum_mul_sum_of_matching

/-- info: 'SPLP.pinZ_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinZ_infeasible

/-- info: 'SPLP.pinZ_demand_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinZ_demand_range

/-- info: 'SPLP.pinZ_consistent_pp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinZ_consistent_pp_iff

/-- info: 'SPLP.product_majorant_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.product_majorant_mass

/-- info: 'SPLP.product_update_rho_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.product_update_rho_theta

/-- info: 'SPLP.pinZ_agree_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinZ_agree_half

/-- info: 'SPLP.le_tsum_add_of_le_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.le_tsum_add_of_le_add_mul

/-- info: 'SPLP.tsum_le_add_of_add_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tsum_le_add_of_add_mul_le

/-- info: 'SPLP.DGame.summable_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.summable_payoff

/-- info: 'SPLP.DGame.op_pin_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.op_pin_payoff

/-- info: 'SPLP.DGame.eq_payoff_of_op_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.eq_payoff_of_op_pin

/-- info: 'SPLP.DGame.exists_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.exists_greedy

/-- info: 'SPLP.DGame.le_playPayoff_of_greedyMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.le_playPayoff_of_greedyMax

/-- info: 'SPLP.DGame.playPayoff_le_of_greedyMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.playPayoff_le_of_greedyMin

/-- info: 'SPLP.DGame.IsValue.saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.IsValue.saddle

/-- info: 'SPLP.DGame.IsValue.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.IsValue.unique

/-- info: 'SPLP.DGame.isValue_of_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.isValue_of_fixedPoint

/-- info: 'SPLP.DGame.isValue_iff_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.isValue_iff_fixedPoint

/-- info: 'SPLP.DGame.existsUnique_isValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.existsUnique_isValue

/-- info: 'SPLP.DGame.exists_optimal_positional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.exists_optimal_positional

/-- info: 'SPLP.DGame.IsValue.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.IsValue.history

/-- info: 'SPLP.DGame.exists_optimal_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DGame.exists_optimal_history

/-- info: 'SPLP.game_value_halving_isValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_halving_isValue

/-- info: 'SPLP.exGame_isValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame_isValue

/-- info: 'SPLP.exGame_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame_payoff

/-- info: 'SPLP.exGame₂_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame₂_bound

/-- info: 'SPLP.exGame₂_isValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame₂_isValue

/-- info: 'SPLP.exGame₂_payoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame₂_payoff

/-- info: 'SPLP.exGame₂_payoff_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame₂_payoff_dev

/-- info: 'SPLP.WalkLower.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WalkLower.step

/-- info: 'SPLP.WalkLower.adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WalkLower.adversary

/-- info: 'SPLP.walk_lower_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_lower_intVal_nonneg

/-- info: 'SPLP.walk_lower_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_lower_intVal

/-- info: 'SPLP.walk_lower_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_lower_intVal_misses

/-- info: 'SPLP.walk_lower_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_lower_intVal_misses_nonneg

/-- info: 'SPLP.walk_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_strategy_intVal

/-- info: 'SPLP.walk_optimal_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_optimal_intVal

/-- info: 'SPLP.walk_lower_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_lower_fin_three

/-- info: 'SPLP.walk_optimal_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_optimal_intVal_nonneg

/-- info: 'SPLP.Strat.reaches_bind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.reaches_bind_iff

/-- info: 'SPLP.Strat.height_bind_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.height_bind_le

/-- info: 'SPLP.Strat.iter_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.iter_height_le

/-- info: 'SPLP.Strat.iter_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.iter_mul

/-- info: 'SPLP.Strat.iter_no_reach_of_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.iter_no_reach_of_share

/-- info: 'SPLP.schemeTree_eq_iter_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.schemeTree_eq_iter_map

/-- info: 'SPLP.schemeTree_no_reach_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.schemeTree_no_reach_of_block

/-- info: 'SPLP.CompScheme.share_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CompScheme.share_grow

/-- info: 'SPLP.CompScheme.no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CompScheme.no_reach

/-- info: 'SPLP.CompScheme.strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CompScheme.strategy

/-- info: 'SPLP.WeightScheme.toComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.WeightScheme.toComp

/-- info: 'SPLP.bayesBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.bayesBlock

/-- info: 'SPLP.walk_block_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_block_grow

/-- info: 'SPLP.walk_refutes_by_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_refutes_by_blocks

/-- info: 'SPLP.walk_strategy_by_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_strategy_by_blocks

/-- info: 'SPLP.walk_reaches_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_reaches_exists

/-- info: 'SPLP.walkChild_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkChild_height

/-- info: 'SPLP.feedback_of_childBrings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feedback_of_childBrings

/-- info: 'SPLP.walkChild_brings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkChild_brings

/-- info: 'SPLP.walkChild_feedback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkChild_feedback

/-- info: 'SPLP.gain_trueExp_nonneg_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_trueExp_nonneg_of_right

/-- info: 'SPLP.gain_trueExp_eq_one_of_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_trueExp_eq_one_of_hit

/-- info: 'SPLP.gain_trueExp_eq_one_of_hit_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_trueExp_eq_one_of_hit_above

/-- info: 'SPLP.attached_mass_light' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.attached_mass_light

/-- info: 'SPLP.attached_mass_heavy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.attached_mass_heavy

/-- info: 'SPLP.attached_mass_of_child_light' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.attached_mass_of_child_light

/-- info: 'SPLP.attached_mass_of_child_heavy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.attached_mass_of_child_heavy

/-- info: 'SPLP.walk_child_mass_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walk_child_mass_root

/-- info: 'SPLP.walkShare_not_one_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkShare_not_one_answer

/-- info: 'SPLP.Hyp.consistentAtPos_of_shift_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.consistentAtPos_of_shift_val

/-- info: 'SPLP.strategy_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.strategy_of_cover

/-- info: 'SPLP.card_normCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_normCode

/-- info: 'SPLP.exists_normCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_normCode

/-- info: 'SPLP.normalized_halving_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.normalized_halving_strategy

/-- info: 'SPLP.normalized_halving_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.normalized_halving_strategy_intVal

/-- info: 'SPLP.Hyp.not_consistentAtPos_of_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.not_consistentAtPos_of_min

/-- info: 'SPLP.transport_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.transport_ge

/-- info: 'SPLP.Hyp.top_transport_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.top_transport_le

/-- info: 'SPLP.Hyp.transport_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.transport_min

/-- info: 'SPLP.mUpd_total_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mUpd_total_le

/-- info: 'SPLP.logMean_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.logMean_grow

/-- info: 'SPLP.marketChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.marketChild

/-- info: 'SPLP.marketChild_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.marketChild_strategy

/-- info: 'SPLP.intVal_top_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.intVal_top_gt_half

/-- info: 'SPLP.walkChild_origin_brings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.walkChild_origin_brings

/-- info: 'SPLP.market_walk_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.market_walk_strategy_intVal

/-- info: 'SPLP.feedbackRank_one_labelChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feedbackRank_one_labelChild

/-- info: 'SPLP.feedbackRank_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feedbackRank_walk

/-- info: 'SPLP.card_add_one_le_of_refutes_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_add_one_le_of_refutes_gap

/-- info: 'SPLP.feedbackRank_two_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.feedbackRank_two_height

/-- info: 'SPLP.line_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.line_joint

/-- info: 'SPLP.lines_not_rank_two_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lines_not_rank_two_val

/-- info: 'SPLP.lines_not_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lines_not_rank_two

/-- info: 'SPLP.labelChild_onLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.labelChild_onLines

/-- info: 'SPLP.child_refutes_of_brings_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.child_refutes_of_brings_top

/-- info: 'SPLP.mid_lower_log_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_log_intVal_misses

/-- info: 'SPLP.mid_lower_log_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_log_intVal_misses_nonneg

/-- info: 'SPLP.mid_lower_log_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_log_fin_three

/-- info: 'SPLP.MidLower.survives_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.survives_succ

/-- info: 'SPLP.MidLower.survives_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.survives_line

/-- info: 'SPLP.MidLower.BoxSurvives.freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.BoxSurvives.freeze

/-- info: 'SPLP.MidLower.boxSurvives_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.boxSurvives_log

/-- info: 'SPLP.MidLower.infeasible_of_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.infeasible_of_survives

/-- info: 'SPLP.MidLower.misses_of_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.misses_of_survives

/-- info: 'SPLP.MidLower.slab_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.slab_step

/-- info: 'SPLP.MidLower.boxSurvives_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.boxSurvives_slab

/-- info: 'SPLP.MidLower.boxSurvives_slab_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.boxSurvives_slab_iter

/-- info: 'SPLP.mid_lower_slab_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_slab_intVal_misses

/-- info: 'SPLP.mid_lower_slab_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_slab_intVal_misses_nonneg

/-- info: 'SPLP.mid_lower_slab_iter_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_slab_iter_intVal_misses

/-- info: 'SPLP.mid_lower_slab_log_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_slab_log_intVal_misses

/-- info: 'SPLP.mid_lower_slab_fin_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_slab_fin_ten

/-- info: 'SPLP.MidLower.points_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.points_sum

/-- info: 'SPLP.MidLower.survives_of_psurv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.survives_of_psurv

/-- info: 'SPLP.MidLower.boxSurvives_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.boxSurvives_two

/-- info: 'SPLP.MidLower.psurv_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.psurv_square

/-- info: 'SPLP.MidLower.psurv_sq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.psurv_sq_three

/-- info: 'SPLP.MidLower.psurv_sq_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.psurv_sq_four

/-- info: 'SPLP.mid_lower_corner_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_corner_intVal_misses

/-- info: 'SPLP.mid_lower_corner_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_corner_intVal_misses_nonneg

/-- info: 'SPLP.mid_exact_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_exact_intVal

/-- info: 'SPLP.mid_exact_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_exact_intVal_nonneg

/-- info: 'SPLP.mid_lower_corner_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_corner_fin_three

/-- info: 'SPLP.MidLower.psurv_cb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.psurv_cb

/-- info: 'SPLP.MidLower.psurv_sq_cb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.psurv_sq_cb

/-- info: 'SPLP.mid_lower_two_log_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_two_log_intVal_misses

/-- info: 'SPLP.mid_lower_two_log_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_two_log_intVal_misses_nonneg

/-- info: 'SPLP.mid_lower_two_log_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_two_log_fin_three

/-- info: 'SPLP.mid_lower_succ_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_succ_intVal_misses

/-- info: 'SPLP.two_dim_lower_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_pow_two

/-- info: 'SPLP.weighted_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.weighted_halving

/-- info: 'SPLP.exists_min_weighted_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_min_weighted_top

/-- info: 'SPLP.halveW_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halveW_succ

/-- info: 'SPLP.halveW_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halveW_height

/-- info: 'SPLP.halveW_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.halveW_no_reach

/-- info: 'SPLP.weighted_halving_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.weighted_halving_tree

/-- info: 'SPLP.weighted_cover_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.weighted_cover_no_reach

/-- info: 'SPLP.weighted_normalized_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.weighted_normalized_refuter

/-- info: 'SPLP.Hyp.consistentAtPos_iff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.consistentAtPos_iff_step

/-- info: 'SPLP.Hyp.consistentAtPos_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.consistentAtPos_congr

/-- info: 'SPLP.Hyp.top_le_of_behind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.top_le_of_behind

/-- info: 'SPLP.Hyp.not_min_of_behind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.not_min_of_behind

/-- info: 'SPLP.TwoDim.rot_step_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.rot_step_strong

/-- info: 'SPLP.TwoDim.gapS_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.gapS_first

/-- info: 'SPLP.TwoDim.gapS_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.gapS_second

/-- info: 'SPLP.TwoDim.gapD_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.gapD_first

/-- info: 'SPLP.TwoDim.gapD_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.gapD_second

/-- info: 'SPLP.TwoDim.fast_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fast_no_reach

/-- info: 'SPLP.TwoDim.fast_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fast_height

/-- info: 'SPLP.TwoDim.fast_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fast_init

/-- info: 'SPLP.TwoDim.fastRefuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fastRefuter_no_reach

/-- info: 'SPLP.TwoDim.fastRefuter_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fastRefuter_height

/-- info: 'SPLP.two_dim_fast_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_fast_strategy

/-- info: 'SPLP.two_dim_fast_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_fast_strategy_intVal

/-- info: 'SPLP.two_dim_fast_strategy_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_fast_strategy_intVal_nonneg

/-- info: 'SPLP.two_dim_window_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_window_pow_two

/-- info: 'SPLP.Strat.run_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.run_trace

/-- info: 'SPLP.Strat.run_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.run_length_le

/-- info: 'SPLP.Strat.run_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.run_answer

/-- info: 'SPLP.Strat.run_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.run_shift

/-- info: 'SPLP.Strat.reaches_of_not_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.reaches_of_not_refutes

/-- info: 'SPLP.Strat.misses_of_not_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.misses_of_not_refutes

/-- info: 'SPLP.Strat.refutes_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.refutes_single

/-- info: 'SPLP.DimLogLower.pinHyp_no_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.pinHyp_no_label

/-- info: 'SPLP.DimLogLower.pinHyp_consistent_of_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.pinHyp_consistent_of_points

/-- info: 'SPLP.hitBound_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SPLP.hitBound_closed

/-- info: 'SPLP.hitBound_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms SPLP.hitBound_two

/-- info: 'SPLP.Strat.card_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.card_hits_le

/-- info: 'SPLP.Strat.hits_of_run_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.hits_of_run_mem

/-- info: 'SPLP.DimLogLower.coinAns_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.coinAns_points

/-- info: 'SPLP.DimLogLower.ncard_coinAns_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.ncard_coinAns_le

/-- info: 'SPLP.Strat.tieAtMost_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.tieAtMost_card

/-- info: 'SPLP.Strat.TieAtMost.mult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.TieAtMost.mult

/-- info: 'SPLP.card_instances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_instances

/-- info: 'SPLP.coinRule_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.coinRule_consistent

/-- info: 'SPLP.card_refutes_le_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_le_ties

/-- info: 'SPLP.card_refutes_le_tieFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_le_tieFree

/-- info: 'SPLP.card_refutes_le_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_le_all

/-- info: 'SPLP.card_fails_ge_tieFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_fails_ge_tieFree

/-- info: 'SPLP.mixture_lower_tieFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mixture_lower_tieFree

/-- info: 'SPLP.tieAtMost_probe_then_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tieAtMost_probe_then_hit

/-- info: 'SPLP.card_refutes_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_single

/-- info: 'SPLP.cornerTree_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cornerTree_height

/-- info: 'SPLP.cornerTree_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cornerTree_refutes

/-- info: 'SPLP.DimLogLower.tieAns_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.tieAns_points

/-- info: 'SPLP.DimLogLower.tieAns_eq_freeAns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.tieAns_eq_freeAns

/-- info: 'SPLP.DimLogLower.freeAns_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.freeAns_generic

/-- info: 'SPLP.DimLogLower.finrank_inf_tie_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.finrank_inf_tie_lt

/-- info: 'SPLP.DimLogLower.sum_update_false_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.sum_update_false_le

/-- info: 'SPLP.DimLogLower.tieBound_step_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.tieBound_step_succ

/-- info: 'SPLP.DimLogLower.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.step_bound

/-- info: 'SPLP.DimLogLower.sum_hitCount_tieAns_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.sum_hitCount_tieAns_le

/-- info: 'SPLP.DimLogLower.tieAns_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.tieAns_same

/-- info: 'SPLP.DimLogLower.tieGeneric_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.DimLogLower.tieGeneric_example

/-- info: 'SPLP.tieRule_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tieRule_consistent

/-- info: 'SPLP.card_refutes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_le

/-- info: 'SPLP.card_refutes_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_le_pow

/-- info: 'SPLP.card_fails_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_fails_ge

/-- info: 'SPLP.exists_unrefuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_unrefuted

/-- info: 'SPLP.exists_not_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_not_refuted

/-- info: 'SPLP.dim_log_lower_avg_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_avg_misses_nonneg

/-- info: 'SPLP.dim_log_lower_avg_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_avg_misses

/-- info: 'SPLP.exists_light_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_light_instance

/-- info: 'SPLP.mixture_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mixture_lower

/-- info: 'SPLP.card_refutes_fin_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_fin_three

/-- info: 'SPLP.dim_log_lower_fin_three_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_fin_three_avg

/-- info: 'SPLP.TieTwo.spans_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieTwo.spans_drop

/-- info: 'SPLP.TieTwo.caseTame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieTwo.caseTame

/-- info: 'SPLP.TieTwo.caseWild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieTwo.caseWild

/-- info: 'SPLP.TieTwo.adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieTwo.adversary

/-- info: 'SPLP.TieTwo.survives_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieTwo.survives_finset

/-- info: 'SPLP.TieTwo.boxSurvives_tieTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieTwo.boxSurvives_tieTwo

/-- info: 'SPLP.tie_two_lower_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_general

/-- info: 'SPLP.tie_two_lower_general_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_general_nonneg

/-- info: 'SPLP.tie_two_lower_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_intVal_misses

/-- info: 'SPLP.tie_two_lower_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_intVal_misses_nonneg

/-- info: 'SPLP.tie_two_lower_q_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_q_intVal_misses

/-- info: 'SPLP.tie_two_lower_q_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_q_intVal_misses_nonneg

/-- info: 'SPLP.tie_two_lower_fin_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_fin_256

/-- info: 'SPLP.TieMany.cst_doubled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.cst_doubled

/-- info: 'SPLP.TieMany.spans_drop_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.spans_drop_tuple

/-- info: 'SPLP.TieMany.caseTame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.caseTame

/-- info: 'SPLP.TieMany.caseDbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.caseDbl

/-- info: 'SPLP.TieMany.caseWild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.caseWild

/-- info: 'SPLP.TieMany.adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.adversary

/-- info: 'SPLP.TieMany.survives_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.survives_finset

/-- info: 'SPLP.TieMany.boxSurvives_tieMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TieMany.boxSurvives_tieMany

/-- info: 'SPLP.tie_many_lower_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_general

/-- info: 'SPLP.tie_many_lower_general_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_general_nonneg

/-- info: 'SPLP.tie_many_lower_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_intVal_misses

/-- info: 'SPLP.tie_many_lower_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_intVal_misses_nonneg

/-- info: 'SPLP.tie_many_lower_q_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_q_intVal_misses

/-- info: 'SPLP.tie_many_lower_q_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_q_intVal_misses_nonneg

/-- info: 'SPLP.tie_many_lower_fin_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_fin_big

/-- info: 'SPLP.tie_two_lower_log_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_log_intVal_misses

/-- info: 'SPLP.tie_many_lower_log_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_log_intVal_misses

/-- info: 'SPLP.dim_log_lower_range_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_range_intVal_misses

/-- info: 'SPLP.dim_log_lower_range_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_log_lower_range_intVal_misses_nonneg

/-- info: 'SPLP.tie_two_lower_sharp_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_two_lower_sharp_intVal_misses

/-- info: 'SPLP.tie_many_lower_sharp_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tie_many_lower_sharp_intVal_misses

/-- info: 'SPLP.MidLower.points_gridRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.points_gridRound

/-- info: 'SPLP.MidLower.survives_succ_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.survives_succ_grid

/-- info: 'SPLP.Full.step_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.step_strong

/-- info: 'SPLP.Full.strategy_of_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.strategy_of_refuter

/-- info: 'SPLP.ThreeDim.fastRefuter_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.fastRefuter_half

/-- info: 'SPLP.ThreeDim.inner_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.inner_step

/-- info: 'SPLP.ThreeDim.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.endpoint

/-- info: 'SPLP.ThreeDim.outer_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.outer_step

/-- info: 'SPLP.ThreeDim.lift_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.lift_reaches

/-- info: 'SPLP.ThreeDim.lift_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.lift_height

/-- info: 'SPLP.ThreeDim.refuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.refuter_no_reach

/-- info: 'SPLP.ThreeDim.refuter_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.refuter_height

/-- info: 'SPLP.three_dim_nested_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.three_dim_nested_strategy

/-- info: 'SPLP.three_dim_nested_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.three_dim_nested_strategy_intVal

/-- info: 'SPLP.ThreeDim.two_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.two_of_three

/-- info: 'SPLP.ThreeDim.third_claim_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ThreeDim.third_claim_fails

/-- info: 'SPLP.Hyp.survives_iff_consistentAt_of_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.survives_iff_consistentAt_of_infeasible

/-- info: 'SPLP.Hyp.normal_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.normal_ext

/-- info: 'SPLP.Hyp.normalize_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.normalize_normal

/-- info: 'SPLP.Hyp.normalize_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.normalize_feasible_iff

/-- info: 'SPLP.Hyp.normalize_consistentAtPos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.normalize_consistentAtPos_iff

/-- info: 'SPLP.pinned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinned_iff

/-- info: 'SPLP.survives_countTranscript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.survives_countTranscript_iff

/-- info: 'SPLP.card_infeasible_survivors_eq_card_indepSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_infeasible_survivors_eq_card_indepSets

/-- info: 'SPLP.card_infeasible_survivors_graphTranscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_infeasible_survivors_graphTranscript

/-- info: 'SPLP.graphTranscript_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.graphTranscript_length

/-- info: 'SPLP.survives_weightedTranscript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.survives_weightedTranscript_iff

/-- info: 'SPLP.card_partial_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_partial_eq_sum

/-- info: 'SPLP.card_infeasible_survivors_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_infeasible_survivors_weighted

/-- info: 'SPLP.maxAtomSolvable_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maxAtomSolvable_example

/-- info: 'SPLP.not_maxAtomSolvable_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SPLP.not_maxAtomSolvable_example

/-- info: 'SPLP.consistent_atomI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.consistent_atomI_iff

/-- info: 'SPLP.maxAtomTranscript_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maxAtomTranscript_length

/-- info: 'SPLP.maxAtom_survivor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maxAtom_survivor_iff

/-- info: 'SPLP.maxAtom_survivor_iff_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maxAtom_survivor_iff_univ

/-- info: 'SPLP.maxAtom_solvable_iff_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maxAtom_solvable_iff_bounded

/-- info: 'SPLP.maxAtom_survivor_iff_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maxAtom_survivor_iff_solvable

/-- info: 'SPLP.range_new_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_new_le

/-- info: 'SPLP.range_new_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_new_ge

/-- info: 'SPLP.range_new_le_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_new_le_cubic

/-- info: 'SPLP.range_new_le_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_new_le_linear

-- The label test at an explicit precision; the system of Section 4.3 as difference
-- constraints; the exact rows of calibration (result 7).

/-- info: 'SPLP.echelon_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.echelon_coeff_le

/-- info: 'SPLP.label_test_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_test_composed

/-- info: 'SPLP.label_test_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_test_decides

/-- info: 'SPLP.labelBits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.labelBits_spec

/-- info: 'SPLP.label_test_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_test_bits

/-- info: 'SPLP.labelEta_log_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.labelEta_log_ceil

/-- info: 'SPLP.labelEta_log_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.labelEta_log_lower

/-- info: 'SPLP.labelEta_log_ceil_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.labelEta_log_ceil_of_le

/-- info: 'SPLP.Qf_comb_eq_zero_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Qf_comb_eq_zero_of_orth

/-- info: 'SPLP.label_test_needs_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_test_needs_Q

/-- info: 'SPLP.label_precision_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_precision_witness

/-- info: 'SPLP.diffFamily_feasible_of_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.diffFamily_feasible_of_type

/-- info: 'SPLP.cofactorVec_one_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cofactorVec_one_sided

/-- info: 'SPLP.commonLift_iff_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.commonLift_iff_diff

/-- info: 'SPLP.liftF_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.liftF_norm

/-- info: 'SPLP.commonLift_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.commonLift_self

/-- info: 'SPLP.commonLift_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.commonLift_transfer

/-- info: 'SPLP.commonLift_gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.commonLift_gap_le

/-- info: 'SPLP.commonLift_gap_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.commonLift_gap_close

/-- info: 'SPLP.exists_pivotRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_pivotRule

/-- info: 'SPLP.lift_norm_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.lift_norm_le_pow

/-- info: 'SPLP.preprint_K_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.preprint_K_ge

/-- info: 'SPLP.scaleOf_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.scaleOf_reciprocal

/-- info: 'SPLP.calibRows_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibRows_bound_iff

/-- info: 'SPLP.calibRows_echelon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibRows_echelon

/-- info: 'SPLP.near_max_of_commonLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.near_max_of_commonLift

/-- info: 'SPLP.calibRows_echelon_of_commonLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibRows_echelon_of_commonLift

/-- info: 'SPLP.exists_lift_echelon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_lift_echelon

/-- info: 'SPLP.exists_trueLog_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_trueLog_along

/-- info: 'SPLP.cofactorVec_expand_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cofactorVec_expand_explicit

/-- info: 'SPLP.cofactorVec_ne_zero_of_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cofactorVec_ne_zero_of_indep

/-- info: 'SPLP.pivots_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pivots_ne_zero

/-- info: 'SPLP.cofactorVec_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.cofactorVec_orth

/-- info: 'SPLP.calibRows_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibRows_Q

/-- info: 'SPLP.label_test_calibRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.label_test_calibRows

/-- info: 'SPLP.exists_lift_label_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_lift_label_test

/-- info: 'SPLP.CalibWitness.nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.nondegenerate

/-- info: 'SPLP.CalibWitness.applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.applies

/-- info: 'SPLP.CalibWitness.hypotheses_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.hypotheses_label

/-- info: 'SPLP.UpstreamPivot.rounded_echelon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.UpstreamPivot.rounded_echelon

/-- info: 'SPLP.UpstreamPivot.rounded_coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.UpstreamPivot.rounded_coeff_bound

/-- info: 'SPLP.UpstreamPivot.spec_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.UpstreamPivot.spec_witness

/-- info: 'SPLP.Strat.tableCount_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.tableCount_mul

/-- info: 'SPLP.Strat.tableCount_le_of_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.tableCount_le_of_queries

/-- info: 'SPLP.pointRule_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pointRule_consistent

/-- info: 'SPLP.card_refutes_point_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_point_le

/-- info: 'SPLP.card_refutes_point_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_point_mul

/-- info: 'SPLP.card_refutes_point_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_point_le_pow

/-- info: 'SPLP.card_fails_point_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_fails_point_ge

/-- info: 'SPLP.mixture_lower_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mixture_lower_point

/-- info: 'SPLP.Strat.queriesUntil_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.queriesUntil_eq_card

/-- info: 'SPLP.Strat.sum_queriesUntil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.sum_queriesUntil

/-- info: 'SPLP.sum_queriesUntil_point_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sum_queriesUntil_point_ge

/-- info: 'SPLP.sum_queriesUntil_point_ge_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sum_queriesUntil_point_ge_pow

/-- info: 'SPLP.avg_queries_point_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.avg_queries_point_ge

/-- info: 'SPLP.mixture_avg_queries_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mixture_avg_queries_point

/-- info: 'SPLP.card_refutes_le_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_refutes_le_height

/-- info: 'SPLP.sum_queriesUntil_tie_ge_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sum_queriesUntil_tie_ge_pow

/-- info: 'SPLP.avg_queries_tie_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.avg_queries_tie_ge

/-- info: 'SPLP.mixture_avg_queries_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mixture_avg_queries_tie

/-- info: 'SPLP.AvgSmall.sum_queriesUntil_toStrat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.AvgSmall.sum_queriesUntil_toStrat

/-- info: 'SPLP.AvgSmall.avg_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.AvgSmall.avg_small

/-- info: 'SPLP.avg_below_worst_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.avg_below_worst_fin_two

/-- info: 'SPLP.bothHyp_consistentAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.bothHyp_consistentAt_congr

/-- info: 'SPLP.max_surplus_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.max_surplus_hidden

/-- info: 'SPLP.max_surplus_hidden_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.max_surplus_hidden_pos

/-- info: 'SPLP.no_strategy_outputs_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.no_strategy_outputs_top

/-- info: 'SPLP.Phi_arity_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Phi_arity_one_zero

/-- info: 'SPLP.gain_arity_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_arity_one

/-- info: 'SPLP.value_approx_violates_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.value_approx_violates_gain

/-- info: 'SPLP.value_approx_not_gainMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.value_approx_not_gainMarket

/-- info: 'SPLP.exact_min_gainMarket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exact_min_gainMarket

/-- info: 'SPLP.Flat.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.run_inv

/-- info: 'SPLP.Flat.cyc_flatRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.cyc_flatRun

/-- info: 'SPLP.product_market_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.product_market_cycles

/-- info: 'SPLP.rel_l1_update_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.rel_l1_update_le

/-- info: 'SPLP.gain_update_rel_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_update_rel_l1

/-- info: 'SPLP.rel_l1_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.rel_l1_grows

/-- info: 'SPLP.range_exact_not_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_exact_not_stable

/-- info: 'SPLP.l1_ge_off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.l1_ge_off_support

/-- info: 'SPLP.card_support_of_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.card_support_of_l1

/-- info: 'SPLP.Flat.true_single_wealth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.true_single_wealth

/-- info: 'SPLP.Flat.true_single_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.true_single_log

/-- info: 'SPLP.Flat.true_pair_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.true_pair_gain

/-- info: 'SPLP.Flat.true_pair_gain_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.true_pair_gain_run

/-- info: 'SPLP.basket_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.basket_loses

/-- info: 'SPLP.boosted_hold_most' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.boosted_hold_most

/-- info: 'SPLP.gain_of_unique_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_of_unique_best

/-- info: 'SPLP.gain_factor_not_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_factor_not_pairwise

/-- info: 'SPLP.Flat.depth_one_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.depth_one_cycle

/-- info: 'SPLP.Flat.arity_one_depth_one_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.arity_one_depth_one_fails

/-- info: 'SPLP.Flat.arity_one_depth_one_run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.arity_one_depth_one_run_exists

/-- info: 'SPLP.Flat.arity_one_depth_one_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Flat.arity_one_depth_one_example

/-- info: 'SPLP.geoChild_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geoChild_height

/-- info: 'SPLP.Strat.exists_reaches_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Strat.exists_reaches_of_map_eq

/-- info: 'SPLP.FeedbackRank.not_reaches_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.FeedbackRank.not_reaches_of_pair

/-- info: 'SPLP.geoChild_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geoChild_reaches

/-- info: 'SPLP.geo_not_rank_two_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geo_not_rank_two_val

/-- info: 'SPLP.geo_not_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geo_not_rank_two

/-- info: 'SPLP.geoChild_not_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geoChild_not_rank_two

/-- info: 'SPLP.geoChild_map_not_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geoChild_map_not_rank_two

/-- info: 'SPLP.geo_proposals_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.geo_proposals_card

/-- info: 'SPLP.gain_trueExp_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_trueExp_none_iff

/-- info: 'SPLP.gain_trueExp_none_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_trueExp_none_eq_neg_one

/-- info: 'SPLP.charged_card_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.charged_card_ge

/-- info: 'SPLP.charged_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.charged_card_eq

/-- info: 'SPLP.tupleHyp_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tupleHyp_infeasible

/-- info: 'SPLP.tupleHyp_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tupleHyp_consistent

/-- info: 'SPLP.tupleHyp_surplus_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tupleHyp_surplus_pos

/-- info: 'SPLP.tupleHyp_surplus_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tupleHyp_surplus_injective

/-- info: 'SPLP.tuple_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tuple_count_exact

/-- info: 'SPLP.tuple_count_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tuple_count_total

/-- info: 'SPLP.tuple_count_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tuple_count_half_iff

/-- info: 'SPLP.chargedRight_iff_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.chargedRight_iff_of_sep

/-- info: 'SPLP.tupleHyp_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tupleHyp_gain

/-- info: 'SPLP.tuple_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tuple_mass

/-- info: 'SPLP.tuple_mass_pairs_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tuple_mass_pairs_two

/-- info: 'SPLP.tuple_mass_pairs_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.tuple_mass_pairs_three

/-- info: 'SPLP.pair_rank_two_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pair_rank_two_gain

/-- info: 'SPLP.gain_pair_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gain_pair_none

/-- info: 'SPLP.sum_stallW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.sum_stallW

/-- info: 'SPLP.stallW_trueExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stallW_trueExp

/-- info: 'SPLP.stall_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stall_min

/-- info: 'SPLP.stall_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stall_total

/-- info: 'SPLP.stall_attached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stall_attached

/-- info: 'SPLP.stall_attached_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stall_attached_card

/-- info: 'SPLP.stallHyp_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stallHyp_infeasible

/-- info: 'SPLP.stallHyp_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.stallHyp_consistent

/-- info: 'SPLP.pair_market_stall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pair_market_stall

/-- info: 'SPLP.diag_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.diag_joint

/-- info: 'SPLP.labelChild_onDiagLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.labelChild_onDiagLines

/-- info: 'SPLP.onDiagLines_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.onDiagLines_of_line

/-- info: 'SPLP.diagLines_not_rank_two_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.diagLines_not_rank_two_val

/-- info: 'SPLP.diagLines_not_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.diagLines_not_rank_two

/-- info: 'SPLP.pair_market_rho_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pair_market_rho_theta

/-- info: 'SPLP.pairHyp_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pairHyp_top

/-- info: 'SPLP.pairHyp_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pairHyp_feasible_iff

/-- info: 'SPLP.hullPot_fixA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hullPot_fixA

/-- info: 'SPLP.fixA_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.fixA_range

/-- info: 'SPLP.hull_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hull_fixed

/-- info: 'SPLP.hull_fixed_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.hull_fixed_state

/-- info: 'SPLP.adf_uniform_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf_uniform_min

/-- info: 'SPLP.adfH_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adfH_infeasible

/-- info: 'SPLP.adfH_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adfH_consistent

/-- info: 'SPLP.pairHyp_cons_iffZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pairHyp_cons_iffZ

/-- info: 'SPLP.pairHyp_infeasible_iffZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pairHyp_infeasible_iffZ

/-- info: 'SPLP.adf_share_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf_share_before

/-- info: 'SPLP.adf_share_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf_share_after

/-- info: 'SPLP.adf_rho_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf_rho_theta

/-- info: 'SPLP.adf1H_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf1H_infeasible

/-- info: 'SPLP.adf1H_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf1H_consistent

/-- info: 'SPLP.adf1_share_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf1_share_before

/-- info: 'SPLP.adf1_share_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.adf1_share_after

/-- info: 'SPLP.TwoDimSplit.GTree.ok_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDimSplit.GTree.ok_sound

/-- info: 'SPLP.TwoDimSplit.misses_of_dsurv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDimSplit.misses_of_dsurv

/-- info: 'SPLP.TwoDimSplit.misses_of_dsurv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDimSplit.misses_of_dsurv_nonneg

/-- info: 'SPLP.two_dim_lower_five_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_five_queries

/-- info: 'SPLP.two_dim_lower_six_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_six_queries

/-- info: 'SPLP.two_dim_lower_seven_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_seven_queries

/-- info: 'SPLP.two_dim_lower_seven_queries_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_seven_queries_nonneg

/-- info: 'SPLP.two_dim_exact_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_three

/-- info: 'SPLP.two_dim_exact_three_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_three_nonneg

/-- info: 'SPLP.two_dim_exact_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_four

/-- info: 'SPLP.two_dim_exact_four_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_four_nonneg

/-- info: 'SPLP.TwoDim.sixRefuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.sixRefuter_no_reach

/-- info: 'SPLP.two_dim_strategy_of_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_strategy_of_refuter

/-- info: 'SPLP.two_dim_six_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_six_strategy

/-- info: 'SPLP.two_dim_six_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_six_strategy_intVal

/-- info: 'SPLP.two_dim_six_strategy_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_six_strategy_intVal_nonneg

/-- info: 'SPLP.two_dim_exact_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_six

/-- info: 'SPLP.two_dim_exact_six_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_six_nonneg

/-- info: 'SPLP.TwoDim.fiveRefuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fiveRefuter_no_reach

/-- info: 'SPLP.two_dim_five_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_five_strategy

/-- info: 'SPLP.two_dim_five_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_five_strategy_intVal

/-- info: 'SPLP.two_dim_exact_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_five

/-- info: 'SPLP.two_dim_exact_five_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_five_nonneg

/-- info: 'SPLP.MidLower.Piv.of_virtual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.Piv.of_virtual

/-- info: 'SPLP.MidLower.ksurv_far_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.ksurv_far_corner

/-- info: 'SPLP.MidLower.survives_of_ksurv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.survives_of_ksurv

/-- info: 'SPLP.MidLower.boxSurvives_of_ksurv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.boxSurvives_of_ksurv

/-- info: 'SPLP.CubeCert.cover_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CubeCert.cover_spec

/-- info: 'SPLP.CubeCert.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CubeCert.check_sound

/-- info: 'SPLP.CubeCert.ksurv_cube_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CubeCert.ksurv_cube_of_corner

/-- info: 'SPLP.CubeCert.ksurv_cert7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CubeCert.ksurv_cert7

/-- info: 'SPLP.CubeCert.ksurv_cert8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CubeCert.ksurv_cert8

/-- info: 'SPLP.CubeCert.ksurv_cert9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CubeCert.ksurv_cert9

/-- info: 'SPLP.MidLower.boxSurvives_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.MidLower.boxSurvives_wide

/-- info: 'SPLP.mid_lower_wide_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_wide_intVal_misses

/-- info: 'SPLP.mid_lower_wide_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_wide_intVal_misses_nonneg

/-- info: 'SPLP.mid_exact_wide_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_exact_wide_intVal

/-- info: 'SPLP.mid_exact_wide_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_exact_wide_intVal_nonneg

/-- info: 'SPLP.pinned_exact_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinned_exact_wide

/-- info: 'SPLP.mid_lower_wide_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_wide_fin

/-- info: 'SPLP.two_dim_lower_eight_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_eight_queries

/-- info: 'SPLP.two_dim_exact_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_eight

/-- info: 'SPLP.two_dim_exact_eight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_eight_nonneg

/-- info: 'SPLP.two_dim_lower_ten_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_ten_queries

/-- info: 'SPLP.two_dim_exact_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_sixteen

/-- info: 'SPLP.two_dim_exact_sixteen_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_sixteen_nonneg

/-- info: 'SPLP.calib_entry_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calib_entry_gap

/-- info: 'SPLP.pivotMinor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pivotMinor_ne_zero

/-- info: 'SPLP.calibAnswer_truncated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibAnswer_truncated

/-- info: 'SPLP.calibAnswer_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibAnswer_close

/-- info: 'SPLP.exists_pivotRule_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_pivotRule_seq

/-- info: 'SPLP.four_mul_calibE_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.four_mul_calibE_le

/-- info: 'SPLP.calib_answer_label_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calib_answer_label_test

/-- info: 'SPLP.CalibWitness.answer_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.answer_hypotheses

/-- info: 'SPLP.CalibWitness.answer_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.answer_exists

/-- info: 'SPLP.CalibWitness.answer_label_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.answer_label_test

/-- info: 'SPLP.isMinorLog_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isMinorLog_unique

/-- info: 'SPLP.isMinorLog_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.isMinorLog_cofactor

/-- info: 'SPLP.promise_label_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.promise_label_test

/-- info: 'SPLP.CalibWitness.isMinor_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.isMinor_entry

/-- info: 'SPLP.CalibWitness.promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.promise

/-- info: 'SPLP.CalibWitness.promise_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.CalibWitness.promise_applies

/-- info: 'SPLP.blockRows_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.blockRows_span

/-- info: 'SPLP.finrank_add_finrank_dotPerp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.finrank_add_finrank_dotPerp

/-- info: 'SPLP.exists_blockBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_blockBasis

/-- info: 'SPLP.promise_label_test_of_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.promise_label_test_of_subspace

/-- info: 'SPLP.calibK_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibK_le

/-- info: 'SPLP.calibK_le_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibK_le_linear

/-- info: 'SPLP.range_calib_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_calib_le

/-- info: 'SPLP.range_calib_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.range_calib_ge

/-- info: 'SPLP.BlockWitness.minorLog_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.BlockWitness.minorLog_eq_zero

/-- info: 'SPLP.BlockWitness.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.BlockWitness.block

/-- info: 'SPLP.BlockWitness.rows_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.BlockWitness.rows_mem

/-- info: 'SPLP.BlockWitness.promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.BlockWitness.promise

/-- info: 'SPLP.BlockWitness.applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.BlockWitness.applies

/-- info: 'SPLP.calibRow_eq_sign_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.calibRow_eq_sign_rpow

/-- info: 'SPLP.Nested.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.endpoint

/-- info: 'SPLP.Nested.inner_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.inner_step

/-- info: 'SPLP.Nested.outer_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.outer_step

/-- info: 'SPLP.Nested.lift_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.lift_reaches

/-- info: 'SPLP.Nested.lift_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.lift_height

/-- info: 'SPLP.Nested.lift_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.lift_grid

/-- info: 'SPLP.Nested.liftList_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.liftList_reaches

/-- info: 'SPLP.Nested.liftList_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.liftList_height

/-- info: 'SPLP.Nested.strongTree_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.strongTree_no_reach

/-- info: 'SPLP.Nested.strongTree_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.strongTree_refutes

/-- info: 'SPLP.Nested.strongTree_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.strongTree_height

/-- info: 'SPLP.Nested.chain_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.chain_no_reach

/-- info: 'SPLP.Nested.chain_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.chain_height

/-- info: 'SPLP.Nested.refuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.refuter_no_reach

/-- info: 'SPLP.Nested.refuter_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.refuter_height

/-- info: 'SPLP.Nested.strongTree_feasible_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.strongTree_feasible_point

/-- info: 'SPLP.nested_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.nested_strategy

/-- info: 'SPLP.nested_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.nested_strategy_intVal

/-- info: 'SPLP.nested_single_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.nested_single_strategy

/-- info: 'SPLP.nested_single_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.nested_single_strategy_intVal

/-- info: 'SPLP.Nested.warm_start_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.warm_start_fails

/-- info: 'SPLP.Nested.liftBy_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.liftBy_reaches

/-- info: 'SPLP.Nested.liftBy_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.liftBy_height

/-- info: 'SPLP.Nested.liftBy_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.liftBy_grid

/-- info: 'SPLP.Nested.bisSearch_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.bisSearch_cert

/-- info: 'SPLP.Nested.bisSearch_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.bisSearch_height

/-- info: 'SPLP.TwoDim.cons_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.cons_shift

/-- info: 'SPLP.TwoDim.fast_pos_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.fast_pos_no_reach

/-- info: 'SPLP.TwoDim.init_or_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.init_or_corner

/-- info: 'SPLP.TwoDim.cornerFast_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.cornerFast_no_reach

/-- info: 'SPLP.TwoDim.cornerFast_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.cornerFast_height

/-- info: 'SPLP.Nested.singleChain_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.singleChain_no_reach

/-- info: 'SPLP.Nested.singleChain_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.singleChain_refutes

/-- info: 'SPLP.Nested.singleChain_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Nested.singleChain_height

/-- info: 'SPLP.nested_chain_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.nested_chain_strategy

/-- info: 'SPLP.nested_chain_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.nested_chain_strategy_intVal

/-- info: 'SPLP.three_dim_chain_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.three_dim_chain_strategy_intVal

/-- info: 'SPLP.TwoDimSplit.dsurv_tri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDimSplit.dsurv_tri

/-- info: 'SPLP.two_dim_lower_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_even

/-- info: 'SPLP.two_dim_lower_even_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_even_nonneg

/-- info: 'SPLP.two_dim_lower_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_odd

/-- info: 'SPLP.two_dim_lower_odd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_lower_odd_nonneg

/-- info: 'SPLP.two_dim_exact_below_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_below_pow_two

/-- info: 'SPLP.two_dim_exact_below_pow_two_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_below_pow_two_nonneg

/-- info: 'SPLP.two_dim_exact_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_pow_two

/-- info: 'SPLP.two_dim_exact_pow_two_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_pow_two_nonneg

/-- info: 'SPLP.TwoDim.sixScaled_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.sixScaled_no_reach

/-- info: 'SPLP.two_dim_six_scaled_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_six_scaled_strategy_intVal

/-- info: 'SPLP.two_dim_six_scaled_strategy_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_six_scaled_strategy_intVal_nonneg

/-- info: 'SPLP.two_dim_exact_six_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_six_scaled

/-- info: 'SPLP.two_dim_exact_six_scaled_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_six_scaled_nonneg

/-- info: 'SPLP.TwoDim.nineScaled_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.nineScaled_no_reach

/-- info: 'SPLP.two_dim_nine_scaled_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_nine_scaled_strategy_intVal

/-- info: 'SPLP.two_dim_nine_scaled_strategy_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_nine_scaled_strategy_intVal_nonneg

/-- info: 'SPLP.two_dim_exact_nine_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_nine_scaled

/-- info: 'SPLP.two_dim_exact_nine_scaled_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_nine_scaled_nonneg

/-- info: 'SPLP.TwoDim.sevenRefuter_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.sevenRefuter_no_reach

/-- info: 'SPLP.two_dim_seven_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_seven_strategy_intVal

/-- info: 'SPLP.two_dim_exact_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_seven

/-- info: 'SPLP.two_dim_exact_seven_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_seven_nonneg

/-- info: 'SPLP.two_dim_seven_not_scalable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_seven_not_scalable

/-- info: 'SPLP.TwoDim.thirteenScaled_no_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.thirteenScaled_no_reach

/-- info: 'SPLP.two_dim_thirteen_scaled_strategy_intVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_thirteen_scaled_strategy_intVal

/-- info: 'SPLP.two_dim_thirteen_scaled_strategy_intVal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_thirteen_scaled_strategy_intVal_nonneg

/-- info: 'SPLP.two_dim_exact_thirteen_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_thirteen_scaled

/-- info: 'SPLP.two_dim_exact_thirteen_scaled_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_thirteen_scaled_nonneg

/-- info: 'SPLP.contraction_of_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_correct

/-- info: 'SPLP.contraction_of_correct_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_correct_tight

/-- info: 'SPLP.contraction_two_dim_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_two_dim_fast

/-- info: 'SPLP.contraction_two_dim_fast_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_two_dim_fast_tight

/-- info: 'SPLP.contraction_nested_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_nested_chain

/-- info: 'SPLP.contraction_nested_chain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_nested_chain_tight

/-- info: 'SPLP.contraction_three_dim_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_three_dim_chain

/-- info: 'SPLP.contraction_three_dim_chain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_three_dim_chain_tight

/-- info: 'SPLP.contraction_normalized_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_normalized_halving

/-- info: 'SPLP.contraction_normalized_halving_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_normalized_halving_tight

/-- info: 'SPLP.residual_of_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_of_correct

/-- info: 'SPLP.residual_of_correct_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_of_correct_tight

/-- info: 'SPLP.residual_two_dim_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_two_dim_fast

/-- info: 'SPLP.residual_two_dim_fast_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_two_dim_fast_tight

/-- info: 'SPLP.residual_nested_chain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_nested_chain_tight

/-- info: 'SPLP.residual_normalized_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_normalized_halving

/-- info: 'SPLP.residual_normalized_halving_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.residual_normalized_halving_tight

/-- info: 'SPLP.exMap_approx_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exMap_approx_fast

/-- info: 'SPLP.game_value_isValue_of_solver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_isValue_of_solver

/-- info: 'SPLP.game_value_two_isValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_two_isValue

/-- info: 'SPLP.game_value_two_isValue_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_two_isValue_tight

/-- info: 'SPLP.game_value_nested_isValue_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_nested_isValue_tight

/-- info: 'SPLP.game_value_normalized_isValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_normalized_isValue

/-- info: 'SPLP.game_value_normalized_isValue_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.game_value_normalized_isValue_tight

/-- info: 'SPLP.exGame₂_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exGame₂_search

/-- info: 'SPLP.signData_iff_exists_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.signData_iff_exists_lipschitz

/-- info: 'SPLP.envMap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.envMap_spec

/-- info: 'SPLP.points_iff_rightFor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.points_iff_rightFor_zero

/-- info: 'SPLP.points_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.points_of_lipschitz

/-- info: 'SPLP.le_of_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.le_of_apart

/-- info: 'SPLP.ge_of_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.ge_of_apart

/-- info: 'SPLP.signData_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.signData_two

/-- info: 'SPLP.towards_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.towards_lipschitz

/-- info: 'SPLP.truthful_bisection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.truthful_bisection

/-- info: 'SPLP.not_lipschitz_of_fixes_nonfarthest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.not_lipschitz_of_fixes_nonfarthest

/-- info: 'SPLP.signData_cons_fixAns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.signData_cons_fixAns

/-- info: 'SPLP.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.transfer

/-- info: 'SPLP.contraction_of_rightFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_rightFor

/-- info: 'SPLP.exists_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_margin

/-- info: 'SPLP.contraction_of_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_of_points

/-- info: 'SPLP.contraction_fails_of_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_fails_of_survives

/-- info: 'SPLP.contraction_fails_of_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.contraction_fails_of_points

/-- info: 'SPLP.TwoDimSplit.gsurv_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDimSplit.gsurv_rect

/-- info: 'SPLP.two_dim_contraction_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_contraction_fails

/-- info: 'SPLP.two_dim_contraction_fails_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_contraction_fails_uniform

/-- info: 'SPLP.two_dim_contraction_fails_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_contraction_fails_pow

/-- info: 'SPLP.points_of_consistentAtPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.points_of_consistentAtPos

/-- info: 'SPLP.dim_contraction_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.dim_contraction_fails

/-- info: 'SPLP.maps_cube_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.maps_cube_of_lipschitz

/-- info: 'SPLP.two_dim_contraction_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_contraction_upper

/-- info: 'SPLP.two_dim_contraction_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_contraction_window

/-- info: 'SPLP.TwoDim.Frame.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.Frame.base

/-- info: 'SPLP.TwoDim.lev_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.lev_all

/-- info: 'SPLP.TwoDim.ref_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.ref_odd

/-- info: 'SPLP.TwoDim.ref_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.ref_even

/-- info: 'SPLP.two_dim_upper_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_upper_odd

/-- info: 'SPLP.two_dim_upper_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_upper_even

/-- info: 'SPLP.two_dim_upper_odd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_upper_odd_nonneg

/-- info: 'SPLP.two_dim_upper_even_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_upper_even_nonneg

/-- info: 'SPLP.two_dim_exact_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_odd

/-- info: 'SPLP.two_dim_exact_odd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_odd_nonneg

/-- info: 'SPLP.two_dim_exact_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_even

/-- info: 'SPLP.two_dim_exact_even_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_even_nonneg

/-- info: 'SPLP.two_dim_exact_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_nineteen

/-- info: 'SPLP.two_dim_exact_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_twenty_seven

/-- info: 'SPLP.two_dim_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_window

/-- info: 'SPLP.two_dim_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact

/-- info: 'SPLP.two_dim_exact_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_exact_nonneg

/-- info: 'SPLP.twoDimQueries_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SPLP.twoDimQueries_values

/-- info: 'SPLP.TwoDim.state_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.TwoDim.state_witness

/-- info: 'SPLP.Full.cons_flat_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.cons_flat_of_top

/-- info: 'SPLP.Full.cons_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.cons_flat

/-- info: 'SPLP.Full.flat_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.flat_infeasible

/-- info: 'SPLP.Full.flag_not_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.flag_not_cover

/-- info: 'SPLP.Full.cons_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.cons_raise

/-- info: 'SPLP.FlagEx.cons_raise_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.FlagEx.cons_raise_instance

/-- info: 'SPLP.Full.cons_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.cons_add_const

/-- info: 'SPLP.mid_lower_wide_min_intVal_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_wide_min_intVal_misses

/-- info: 'SPLP.mid_lower_wide_min_intVal_misses_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.mid_lower_wide_min_intVal_misses_nonneg

/-- info: 'SPLP.three_dim_lower_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.three_dim_lower_nine

/-- info: 'SPLP.pinned_halving_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinned_halving_refuter

/-- info: 'SPLP.points_halving_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.points_halving_refuter

/-- info: 'SPLP.pinAt_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinAt_infeasible

/-- info: 'SPLP.Hyp.pinAt_consistentAtPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Hyp.pinAt_consistentAtPos

/-- info: 'SPLP.Full.half_le_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.half_le_top

/-- info: 'SPLP.Full.top_near_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.top_near_le

/-- info: 'SPLP.Full.near_consistent_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.near_consistent_of_lt

/-- info: 'SPLP.Full.near_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.near_consistent

/-- info: 'SPLP.Full.near_consistent_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.near_consistent_or

/-- info: 'SPLP.Full.reaches_pinAt_of_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.reaches_pinAt_of_target

/-- info: 'SPLP.Full.near_halfInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.near_halfInt

/-- info: 'SPLP.Full.near_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.near_abs_le

/-- info: 'SPLP.Full.target_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.target_needed

/-- info: 'SPLP.pinAt_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinAt_forward

/-- info: 'SPLP.Full.exists_point_of_noSteep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.exists_point_of_noSteep

/-- info: 'SPLP.Full.noSteep_of_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.noSteep_of_alive

/-- info: 'SPLP.Full.exists_point_of_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.exists_point_of_alive

/-- info: 'SPLP.Full.two_dim_exists_point_of_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.two_dim_exists_point_of_alive

/-- info: 'SPLP.Full.alive_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.alive_instance

/-- info: 'SPLP.gridPin_consistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.gridPin_consistent_iff

/-- info: 'SPLP.target_halving_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.target_halving_refuter

/-- info: 'SPLP.Full.not_cons_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.not_cons_of_near

/-- info: 'SPLP.Full.refuted_of_small_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.refuted_of_small_region

/-- info: 'SPLP.Full.two_dim_refuted_of_small_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.two_dim_refuted_of_small_region

/-- info: 'SPLP.two_dim_pinAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.two_dim_pinAt_iff

/-- info: 'SPLP.Full.small_region_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.small_region_instance

/-- info: 'SPLP.Full.two_wide_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.two_wide_instance

/-- info: 'SPLP.Full.two_wide_not_noSteep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.two_wide_not_noSteep

/-- info: 'SPLP.Full.alive_instance_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.alive_instance_pinned

/-- info: 'SPLP.pinAt_consistentAtPos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.pinAt_consistentAtPos_iff

/-- info: 'SPLP.Full.slotCons_of_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.slotCons_of_cons

/-- info: 'SPLP.SlotCons.inter_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.SlotCons.inter_cube

/-- info: 'SPLP.SlotCons.exists_subbox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.SlotCons.exists_subbox

/-- info: 'SPLP.exists_point_of_slotCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_point_of_slotCons

/-- info: 'SPLP.Full.exists_point_of_alive_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.exists_point_of_alive_all

/-- info: 'SPLP.Full.three_dim_exists_point_of_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.three_dim_exists_point_of_alive

/-- info: 'SPLP.Full.refuted_of_small_region_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.refuted_of_small_region_all

/-- info: 'SPLP.Full.two_wide_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.two_wide_covered

/-- info: 'SPLP.exists_point_of_slotW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_point_of_slotW

/-- info: 'SPLP.exists_alive_dominating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_alive_dominating

/-- info: 'SPLP.exists_alive_halving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_alive_halving

/-- info: 'SPLP.exists_pickHalves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_pickHalves

/-- info: 'SPLP.alive_halving_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.alive_halving_tree

/-- info: 'SPLP.alive_points_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.alive_points_refuter

/-- info: 'SPLP.alive_grid_refuter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.alive_grid_refuter

/-- info: 'SPLP.linePt_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.linePt_agrees

/-- info: 'SPLP.exists_line_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_line_branch

/-- info: 'SPLP.exists_far_points_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.exists_far_points_branch

/-- info: 'SPLP.no_tree_confines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.no_tree_confines

/-- info: 'SPLP.no_branch_small_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.no_branch_small_region

/-- info: 'SPLP.three_dim_no_tree_confines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.three_dim_no_tree_confines

/-- info: 'SPLP.Full.segment_outlives_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.segment_outlives_points

/-- info: 'SPLP.Full.exists_cons_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.exists_cons_of_half_lt

/-- info: 'SPLP.Full.segment_survives_lattice_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SPLP.Full.segment_survives_lattice_query
