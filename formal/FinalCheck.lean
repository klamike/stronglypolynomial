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
