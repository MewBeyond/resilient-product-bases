import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Bases).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Bases").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Bases." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 118 do throw <| IO.userError "module count mismatch"
  for key in [`Bases.flag_yes, `Bases.flag_no, `Bases.flag_nn,
      `Bases.flag_le, `Bases.flag_mono, `Bases.flag_and,
      `Bases.flag_not, `Bases.Law.ext, `Bases.Law.mono,
      `Bases.Law.const, `Bases.Law.add, `Bases.Law.mul,
      `Bases.Law.sum, `Bases.Law.sub, `Bases.Law.mulR,
      `Bases.Law.congr, `Bases.Law.upper, `Bases.Law.lower,
      `Bases.Law.nn, `Bases.Law.le, `Bases.Law.abs,
      `Bases.Law.bound, `Bases.Law.swap, `Bases.Law.point_apply,
      `Bases.Law.map_apply, `Bases.Law.bind_apply, `Bases.Law.add_const,
      `Bases.Law.sub_const, `Bases.Law.swap', `Bases.Law.zero_avg,
      `Bases.Law.conv, `Bases.Law.push_add, `Bases.Law.push_sum,
      `Bases.Law.point_assoc, `Bases.Law.chain, `Bases.Law.Associated.anti,
      `Bases.Law.Associated.map, `Bases.Law.Associated.pair, `Bases.Law.assoc_sum,
      `Bases.to_sqrt, `Bases.eventually_pos, `Bases.squeeze_abs,
      `Bases.tendsto_shift, `Bases.log_sqrt, `Bases.scaled_small,
      `Bases.scale_ratio, `Bases.ratio_grows, `Bases.swap_scale,
      `Bases.limited_of_nonneg, `Bases.limited_const, `Bases.limited_lim,
      `Bases.Limited.weaken, `Bases.Limited.plus, `Bases.Limited.times,
      `Bases.Limited.down, `Bases.nadd, `Bases.nsub,
      `Bases.nconst, `Bases.Limited.mul_null, `Bases.Limited.null_mul,
      `Bases.nbound, `Bases.nsquare, `Bases.via_diff,
      `Bases.via_abs, `Bases.log_power_div, `Bases.log_root_null,
      `Bases.div_trial, `Bases.root_dominates, `Bases.divided_limit,
      `Bases.weights_one, `Bases.weights_nn, `Bases.bits_eq] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.bits_empty, `Bases.bits_step, `Bases.bits_force,
      `Bases.harris, `Bases.force, `Bases.draw_hit,
      `Bases.draw_tilt, `Bases.flag_union, `Bases.flag_sum,
      `Bases.hits_exist, `Bases.cover_spec, `Bases.cover_le,
      `Bases.cover_mono, `Bases.cover_insert, `Bases.packing_spec,
      `Bases.packing_le, `Bases.packing_mono, `Bases.packing_insert,
      `Bases.score_mono, `Bases.score_insert, `Bases.score_empty,
      `Bases.score_pos, `Bases.costs_mono, `Bases.costs_off,
      `Bases.costs_on, `Bases.Switch.short_le, `Bases.Switch.test_mono,
      `Bases.Switch.test_anti, `Bases.Switch.no_touch, `Bases.Switch.forced_free,
      `Bases.short_missing, `Bases.joint_map, `Bases.marg_bit,
      `Bases.joint_pair, `Bases.joint_chance, `Bases.marg_chance,
      `Bases.joint_mono, `Bases.bit_mono, `Bases.bit_chance,
      `Bases.cov_nn, `Bases.missing_anti, `Bases.mem_off,
      `Bases.row_nn, `Bases.total_nn, `Bases.span_nn,
      `Bases.pairs_nn, `Bases.sum_bits, `Bases.total_card,
      `Bases.pairs_le, `Bases.Chance.dist, `Bases.Chance.affine,
      `Bases.Test.eval, `Bases.Test.flag, `Bases.Test.comp,
      `Bases.variation_le, `Bases.le_variation, `Bases.TV_le,
      `Bases.Test.bound, `Bases.TV_nn, `Bases.TV_one,
      `Bases.TV_symm, `Bases.TV_triangle, `Bases.TV_map,
      `Bases.reps_iff, `Bases.pair_match, `Bases.reps_pair,
      `Bases.reps_sub, `Bases.pool_shape, `Bases.incident_mem,
      `Bases.pool_degree, `Bases.mem_central, `Bases.mem_roots] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.mem_orbit, `Bases.mem_conjugators, `Bases.self_orbit,
      `Bases.self_central, `Bases.central_pos, `Bases.orbit_pos,
      `Bases.roots_le, `Bases.sum_roots, `Bases.orbit_symm,
      `Bases.orbit_trans, `Bases.orbit_eq, `Bases.conjugators_card,
      `Bases.orbit_mul, `Bases.central_const, `Bases.roots_const,
      `Bases.mem_labels, `Bases.labels_pair, `Bases.links_pair,
      `Bases.links_labels, `Bases.links_size, `Bases.links_card_eq,
      `Bases.product_conjugate, `Bases.common_orbit, `Bases.mass_sum,
      `Bases.mass_nn, `Bases.mass_pos, `Bases.mass_zero,
      `Bases.mass_one, `Bases.mass_base, `Bases.mass_step,
      `Bases.mass_add, `Bases.psi_zero, `Bases.psi_one,
      `Bases.psi_step, `Bases.psi_nn, `Bases.psi_le,
      `Bases.psi_chance, `Bases.psi_ge, `Bases.psi_pos,
      `Bases.psi_mono, `Bases.capped_nn, `Bases.cap_sum,
      `Bases.capped_sum, `Bases.pois_eq, `Bases.pois_stop,
      `Bases.pois_atom, `Bases.flag_range, `Bases.pois_low,
      `Bases.test_cap, `Bases.same_cap, `Bases.pois_short,
      `Bases.pois_cap, `Bases.conv_mass, `Bases.splitting,
      `Bases.pois_0, `Bases.capped_hasSum, `Bases.psi_log_lower,
      `Bases.psi_add, `Bases.psi_anti, `Bases.linear_mass,
      `Bases.two_masses, `Bases.trial_error, `Bases.Rapid.null,
      `Bases.Rapid.small, `Bases.Rapid.congr, `Bases.Rapid.add,
      `Bases.Rapid.sub, `Bases.Rapid.left, `Bases.Rapid.right,
      `Bases.Rapid.scale, `Bases.Rapid.power, `Bases.Rapid.times] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Rapid.abs, `Bases.Rapid.below, `Bases.Rapid.down,
      `Bases.Rapid.from_square, `Bases.Rapid.resize, `Bases.rapid_exp,
      `Bases.rapid_log, `Bases.delta_method, `Bases.log_delta,
      `Bases.Rapid.exp_sub, `Bases.Rapid.near, `Bases.Rapid.log,
      `Bases.Rapid.sqrt_one, `Bases.Rapid.inv_one, `Bases.Rapid.product,
      `Bases.Rapid.factor, `Bases.Rapid.log_scale, `Bases.Rapid.mul_log,
      `Bases.Rapid.flip, `Bases.Rapid.upper_approx, `Bases.inv_grow,
      `Bases.near_ratio, `Bases.tally_sum, `Bases.tally_cov,
      `Bases.corr_sign, `Bases.tally_perturb, `Bases.incident_error,
      `Bases.blend_test, `Bases.insert_test, `Bases.peel,
      `Bases.peel_compare, `Bases.drift_nn, `Bases.drift_sub,
      `Bases.discrepancy_nn, `Bases.compare_light, `Bases.TV_split,
      `Bases.TV_direct, `Bases.prior_zero, `Bases.prior_step,
      `Bases.mass_diff, `Bases.psi_diff, `Bases.psi_continuous,
      `Bases.prior_tail, `Bases.cutoff_flow, `Bases.Flow.delta,
      `Bases.prior_sum, `Bases.energy_diff, `Bases.lower_shift,
      `Bases.lower_one, `Bases.lower_two, `Bases.lower_square,
      `Bases.last_shift, `Bases.psi_variance, `Bases.psi_square_bound,
      `Bases.threshold_square, `Bases.tail_count_bound, `Bases.conditional_cancel,
      `Bases.mass_tilt, `Bases.tail_tilt, `Bases.Factor.exp_mass,
      `Bases.Factor.sum_majorant, `Bases.Factor.product_series, `Bases.Factor.no_roots,
      `Bases.Factor.no_finite_factor, `Bases.solo_iff, `Bases.solo_pair,
      `Bases.center_pair, `Bases.center_fiber, `Bases.private_row,
      `Bases.private_sum, `Bases.mem_peers, `Bases.peers_card] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.reps_decompose, `Bases.sum_reps, `Bases.shared_sum,
      `Bases.multiple_labels, `Bases.order_pos, `Bases.order_one,
      `Bases.cl_one, `Bases.cl_pos, `Bases.cent_pos,
      `Bases.rt_nn, `Bases.rt_cent, `Bases.sum_rt,
      `Bases.cl_cent, `Bases.rate_order, `Bases.mu_sum,
      `Bases.mu_decomp, `Bases.mu_orbit, `Bases.rate_range,
      `Bases.common_nn, `Bases.scale_nn, `Bases.exclusive_lo,
      `Bases.mu_rt, `Bases.mu_nn, `Bases.mu_hi,
      `Bases.mu_lo, `Bases.mu_half, `Bases.common_row,
      `Bases.common_ratio, `Bases.valid_failure, `Bases.intensity_nn,
      `Bases.Switch.to_force, `Bases.Switch.shift_nn, `Bases.Switch.shift_error,
      `Bases.Switch.switch_exact, `Bases.Switch.chance_nn, `Bases.Switch.chance_mono,
      `Bases.Switch.edge_lower, `Bases.Switch.pois_lower, `Bases.Switch.edge_error,
      `Bases.Switch.tag_zero, `Bases.Switch.local_bound, `Bases.Close.zero,
      `Bases.Close.symm, `Bases.Close.trans, `Bases.Close.mono,
      `Bases.Close.avg, `Bases.Close.half, `Bases.Close.error,
      `Bases.square_injective, `Bases.unsquare_spec, `Bases.unsquare_sq,
      `Bases.unsquare_zero, `Bases.unsquare_power, `Bases.unsquare_add,
      `Bases.twist_assoc, `Bases.twist_sq, `Bases.twist_symm,
      `Bases.PairGroup.mul_law, `Bases.PairGroup.unit_law, `Bases.PairGroup.inv_law,
      `Bases.PairGroup.order, `Bases.PairGroup.sum_all, `Bases.PairGroup.square,
      `Bases.PairGroup.cent_iff, `Bases.PairGroup.second_free, `Bases.PairGroup.centrals,
      `Bases.PairGroup.root_count, `Bases.PairGroup.ratios, `Bases.PairGroup.same_multiset,
      `Bases.Slope.left, `Bases.Slope.right, `Bases.Slope.locate] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Slope.unique, `Bases.Slope.error, `Bases.make_crossing,
      `Bases.pick_nn, `Bases.pick_mono, `Bases.pick_ok,
      `Bases.pick_sq, `Bases.pick_exact, `Bases.reselect,
      `Bases.curve_formula, `Bases.theta_slope, `Bases.curve_slope,
      `Bases.curve_le, `Bases.theta_bounds, `Bases.logN_range,
      `Bases.theta_cross, `Bases.curve_cross, `Bases.yc,
      `Bases.bc, `Bases.center_order, `Bases.y_range,
      `Bases.yadin_equation, `Bases.yadin_identity, `Bases.threshold_nn,
      `Bases.Switch.bill_nn, `Bases.Switch.replace_one, `Bases.Switch.replacement,
      `Bases.Switch.touch_bound, `Bases.Switch.near_flip, `Bases.Switch.charge,
      `Bases.stirling_mass, `Bases.dev_log_bound, `Bases.dev_remainder,
      `Bases.tail_sandwich, `Bases.mass_psi, `Bases.point_ratio,
      `Bases.tail_power, `Bases.cost_pos, `Bases.tiltSlope_pos,
      `Bases.barrier_pos, `Bases.cost_split, `Bases.cost_scale,
      `Bases.cost_lower, `Bases.psi_mass_limit, `Bases.logError_formula,
      `Bases.precise_tail, `Bases.odd_binary, `Bases.no_three,
      `Bases.cube_injective, `Bases.cube_counts, `Bases.norm_unit,
      `Bases.norm_diagonal, `Bases.norm_vertical, `Bases.circle_nonzero,
      `Bases.circle_count, `Bases.collision, `Bases.zero_fibre,
      `Bases.cubic_triple, `Bases.value_sizes, `Bases.fibre_first,
      `Bases.fibre_second, `Bases.cubic_defect, `Bases.cap_add,
      `Bases.Stable.shift, `Bases.Stable.short, `Bases.Agree.symm,
      `Bases.Agree.trans, `Bases.Agree.weaken, `Bases.Agree.add,
      `Bases.Agree.sum, `Bases.mark_zero, `Bases.mark_add] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.mark_sum, `Bases.Law.fixed, `Bases.agree_cell,
      `Bases.agree_group, `Bases.agree_omit, `Bases.bulk_reserve,
      `Bases.reserve_one, `Bases.reserve_two, `Bases.b_range,
      `Bases.tangent_label, `Bases.pick_term, `Bases.tangent_sum,
      `Bases.saddle_mono, `Bases.saddle_cross, `Bases.saddle_grow,
      `Bases.limit_exp, `Bases.square_complete, `Bases.saddle_charge,
      `Bases.sqrt_charge, `Bases.gap_bound_core, `Bases.stability_envelope,
      `Bases.gap_upper, `Bases.coupled_blocks, `Bases.cellMass_single,
      `Bases.cellMass_pair, `Bases.cellMass_other, `Bases.pool_mono,
      `Bases.coupled_local, `Bases.coupled_single, `Bases.overlap_symm,
      `Bases.overlap_zero, `Bases.overlap_nn, `Bases.overlap_le,
      `Bases.agree_private, `Bases.model_partition, `Bases.coupled_pair,
      `Bases.defects_anti, `Bases.observed_assoc, `Bases.step_assoc,
      `Bases.coupled_assoc, `Bases.reference_assoc, `Bases.observed_joint,
      `Bases.reference_joint, `Bases.reference_marg, `Bases.uniformOn_avg,
      `Bases.uniformOn_congr, `Bases.fair_avg, `Bases.fair_perm,
      `Bases.permute_id, `Bases.permute_mul, `Bases.permute_card,
      `Bases.permute_le, `Bases.permute_into, `Bases.symAvg_perm,
      `Bases.symAvg_eq, `Bases.iid_zero, `Bases.iid_succ,
      `Bases.sym_sum, `Bases.fixed_avg, `Bases.fixed_sym,
      `Bases.coin_sym, `Bases.iid_sym, `Bases.cons_support,
      `Bases.iid_words, `Bases.sharedTail_zero, `Bases.pairLaw_eval,
      `Bases.reference_pair, `Bases.independent_pair, `Bases.coupled_peers,
      `Bases.energy_convex, `Bases.shared_convex, `Bases.convex_origin] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.covariance_chord, `Bases.shared_marginal, `Bases.marked_psi,
      `Bases.shared_variance, `Bases.shared_decay, `Bases.reference_total,
      `Bases.row_peer_sum, `Bases.row_central, `Bases.row_chord,
      `Bases.row_bound, `Bases.row_decay, `Bases.pool_cost,
      `Bases.costConst_nn, `Bases.budget, `Bases.compare_tuple,
      `Bases.compare_loops, `Bases.high_reference, `Bases.high_observed,
      `Bases.slack_nn, `Bases.tuple_envelope, `Bases.Law.cs,
      `Bases.Twice.origin, `Bases.Twice.add, `Bases.Twice.pair,
      `Bases.reference_twice, `Bases.factorial_bound, `Bases.active_iff,
      `Bases.removed_iff, `Bases.deletion_min, `Bases.packing_max,
      `Bases.deletion_exact, `Bases.one_exact, `Bases.Triangle.contains,
      `Bases.Triangle.exact_cost, `Bases.Triangle.cycle, `Bases.Triangle.transpositions,
      `Bases.restrict_step, `Bases.heavy_step, `Bases.heavy_compare,
      `Bases.marg_error, `Bases.total_error, `Bases.drift_env,
      `Bases.pair_error, `Bases.row_error, `Bases.loss_nn,
      `Bases.transfer_nn, `Bases.loss_bound, `Bases.transfer_bound,
      `Bases.discrepancy_bound, `Bases.labelled_bound, `Bases.bits_joint,
      `Bases.bits_marg, `Bases.bits_row, `Bases.separate_bound,
      `Bases.heavy_bound, `Bases.span_bound, `Bases.span_light,
      `Bases.span_reference, `Bases.price_nn, `Bases.price_ge,
      `Bases.loss_price, `Bases.total_price, `Bases.transfer_price,
      `Bases.penalty_price, `Bases.survive_chance, `Bases.survive_change,
      `Bases.cov_diag, `Bases.full_cov, `Bases.variance_identity,
      `Bases.variance_bound, `Bases.survive_var, `Bases.sample_var] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.large_void, `Bases.reference_void, `Bases.clear_empty,
      `Bases.clear_univ, `Bases.clear_ok, `Bases.clear_change,
      `Bases.clear_add, `Bases.clear_union, `Bases.safe_stable,
      `Bases.clear_map, `Bases.safe_union, `Bases.reference_clear,
      `Bases.pool_disjoint, `Bases.support_congr, `Bases.safe_translate,
      `Bases.block_independence, `Bases.classes_cover, `Bases.classes_unique,
      `Bases.class_product, `Bases.conjugacy_product, `Bases.symAvg_test,
      `Bases.order_symAvg, `Bases.expected_avg, `Bases.expected_anti,
      `Bases.test_change, `Bases.order_test, `Bases.order_sandwich,
      `Bases.ordered_survive, `Bases.draw_below, `Bases.Below.mono,
      `Bases.Below.diff, `Bases.Below.flip, `Bases.bracket_point,
      `Bases.bracket_bound, `Bases.size_compare, `Bases.large_sample,
      `Bases.bits_congr, `Bases.bits_count_step, `Bases.count_approx,
      `Bases.exp_sum, `Bases.expectation_chance, `Bases.countTV_nn,
      `Bases.poisson_comparison, `Bases.expectation_void, `Bases.void_poisson,
      `Bases.discrete_sum, `Bases.variation_event, `Bases.atom_total,
      `Bases.TV_formula, `Bases.countTV_formula, `Bases.stable_cut,
      `Bases.cut_translate, `Bases.law_cut, `Bases.block_law,
      `Bases.split_orbit, `Bases.double_sum, `Bases.uncapped_fin,
      `Bases.uncapped, `Bases.reference_hasSum, `Bases.bell_pos,
      `Bases.bell_neg, `Bases.bell_cont, `Bases.bell_int,
      `Bases.bell_one, `Bases.Phi_range, `Bases.bell_dom,
      `Bases.bell_test, `Bases.intervalP_iff, `Bases.spread_tsum,
      `Bases.slab_int, `Bases.slab_avg, `Bases.slab_nn] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.spread_integral, `Bases.unit_test, `Bases.spread_int,
      `Bases.densityP_int, `Bases.densityP_unit, `Bases.spread_bounds,
      `Bases.spread_eq, `Bases.bell_squeeze, `Bases.spread_trap,
      `Bases.spread_limit, `Bases.weighted_rec, `Bases.weight_base,
      `Bases.weight_nn, `Bases.restrict_range, `Bases.Truncated.stop,
      `Bases.budget_incr, `Bases.Truncated.empty, `Bases.Truncated.recursion,
      `Bases.geometric_cost, `Bases.exp_budget, `Bases.tuple_truncated,
      `Bases.Truncated.compare, `Bases.review_outside, `Bases.Truncated.full,
      `Bases.coin_error, `Bases.iid_le, `Bases.repeat_cost,
      `Bases.iid_step, `Bases.draws_total, `Bases.repeat_tail,
      `Bases.draw_total, `Bases.draw_deviate, `Bases.sample_sym,
      `Bases.sample_bound, `Bases.Bracket.valid, `Bases.Bracket.shift,
      `Bases.Bracket.pair, `Bases.Bracket.bill, `Bases.Bracket.bottom,
      `Bases.Bracket.top, `Bases.Bracket.middle, `Bases.coin_actual,
      `Bases.transfer_size, `Bases.transfer_survive, `Bases.mu_mono,
      `Bases.intensity_anti, `Bases.mono_bracket, `Bases.mu_increment,
      `Bases.shift_growth, `Bases.mean_bracket, `Bases.count_chance,
      `Bases.count_vanish, `Bases.count_all, `Bases.count_zero,
      `Bases.sum_indicators, `Bases.card_partition, `Bases.class_factor,
      `Bases.dev_limit, `Bases.local_normal, `Bases.index_scale,
      `Bases.density_normal, `Bases.normal_tests, `Bases.psi_average,
      `Bases.normal_lower, `Bases.Phi_flip, `Bases.Phi_zero,
      `Bases.Phi_deriv, `Bases.Phi_cont, `Bases.Phi_strict,
      `Bases.Phi_pos, `Bases.Phi_lt_one, `Bases.bivar_ok] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Play.n_pos, `Bases.Play.n_one, `Bases.Play.L_nn,
      `Bases.Play.L_exp, `Bases.Play.u_nn, `Bases.Play.x_nn,
      `Bases.Play.surv_Q, `Bases.Regime.weaken, `Bases.Regime.log_grow,
      `Bases.Regime.scale_grow, `Bases.Regime.prob, `Bases.Regime.allowance,
      `Bases.Regime.selection, `Bases.Regime.small_log, `Bases.Regime.prob_null,
      `Bases.Regime.budget_limit, `Bases.Regime.d_null, `Bases.Regime.has_bracket,
      `Bases.Regime.risk_limit, `Bases.Regime.radius_budget, `Bases.Regime.multiplier,
      `Bases.Regime.residue_limit, `Bases.Regime.residue_one, `Bases.Regime.residue_zero,
      `Bases.turn_congr, `Bases.turn_card, `Bases.turn_nn,
      `Bases.turn_anti, `Bases.oneMore_sym, `Bases.fixed_bound,
      `Bases.turn_diff, `Bases.oneMore_formula, `Bases.turn_difference,
      `Bases.turn_mixed, `Bases.bend_incr, `Bases.bend_mono,
      `Bases.change_deriv, `Bases.grid_rem, `Bases.size_rem,
      `Bases.force_one, `Bases.draw_gradient, `Bases.draw_center,
      `Bases.bend_gradient, `Bases.draw_taylor, `Bases.tilted_test,
      `Bases.tilt_step, `Bases.thinner_step, `Bases.thinner_base,
      `Bases.Truncated.first, `Bases.Truncated.second, `Bases.Truncated.detect,
      `Bases.ray_pos, `Bases.ray_ok, `Bases.ray_cost,
      `Bases.normalized_ratio, `Bases.normalized_dev, `Bases.center_shift,
      `Bases.offset_shift, `Bases.bulk_split, `Bases.bulk_critical,
      `Bases.bulk_super, `Bases.psi_strict, `Bases.bulk_root_exists,
      `Bases.bulk_strict, `Bases.bulk_unique, `Bases.bulk_precision,
      `Bases.bulk_window, `Bases.taper_mono, `Bases.taper_one,
      `Bases.draw_square, `Bases.draw_taper, `Bases.weighted_draw] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.turn_last, `Bases.turn_down, `Bases.unit_curvature,
      `Bases.turn_absolute, `Bases.Smooth.large_index, `Bases.Smooth.small_index,
      `Bases.Smooth.curvature, `Bases.Smooth.fixed_error, `Bases.Smooth.fixed_step,
      `Bases.GaussianFlow.stretchBy_pos, `Bases.GaussianFlow.stretchBy_sq, `Bases.GaussianFlow.offset_bound,
      `Bases.GaussianFlow.stretchBy_diff, `Bases.GaussianFlow.density_diff, `Bases.GaussianFlow.height_cont,
      `Bases.GaussianFlow.density_integrable, `Bases.GaussianFlow.velocity_bound, `Bases.GaussianFlow.velocity_diff,
      `Bases.GaussianFlow.bell_der, `Bases.GaussianFlow.height_der, `Bases.GaussianFlow.drift_der,
      `Bases.GaussianFlow.gauss_l1, `Bases.GaussianFlow.withBell, `Bases.GaussianFlow.withPhi,
      `Bases.GaussianFlow.drift_int, `Bases.GaussianFlow.velocity_eval, `Bases.zeroHit,
      `Bases.adjacent_gain, `Bases.absent_anti, `Bases.avoids_union,
      `Bases.avoids_one, `Bases.avoids_pair, `Bases.disjoint_size,
      `Bases.avoids_base, `Bases.avoids_adjacent, `Bases.avoids_excess,
      `Bases.avoids_lower, `Bases.dimers_reps, `Bases.loopfree_mean,
      `Bases.loopfree_size, `Bases.missing_one_label, `Bases.marginal_bonus,
      `Bases.coin_lower, `Bases.Profile.variation_increment, `Bases.Profile.empty_remainder,
      `Bases.Profile.thinning_empty, `Bases.Profile.sum_count, `Bases.Profile.spare_small,
      `Bases.Profile.spare_sq, `Bases.Profile.extra_moment, `Bases.Profile.remainder_bound,
      `Bases.saddle_log, `Bases.saddle_origin, `Bases.saddle_ratio,
      `Bases.saddle_div, `Bases.saddle_phi, `Bases.saddle_expansion,
      `Bases.saddle_leading, `Bases.secondary_negative, `Bases.lead_ratio,
      `Bases.rapid_center, `Bases.rapid_slack, `Bases.envelope_rapid,
      `Bases.secondary_upper, `Bases.centering_gap, `Bases.gap_small,
      `Bases.saddle_rigid, `Bases.prior_mark, `Bases.prior_increment,
      `Bases.prior_nn, `Bases.tangent_prior, `Bases.prior_right] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.heavy_prior, `Bases.heavy_quadratic, `Bases.origin_energy,
      `Bases.shared_lower, `Bases.bell_pair, `Bases.bell_linear,
      `Bases.wedge_diff, `Bases.wedge_int, `Bases.slope_dom,
      `Bases.wedge_deriv, `Bases.radial_diff, `Bases.radial_int,
      `Bases.radial_bell, `Bases.radial_value, `Bases.slope_integral,
      `Bases.param_deriv, `Bases.arc_diff, `Bases.wedge_zero,
      `Bases.arcsine_law, `Bases.critical_quadrant, `Bases.Play.order_run,
      `Bases.Play.prob_run, `Bases.Play.rounding, `Bases.floor_dist,
      `Bases.ceil_dist, `Bases.setup_ratio, `Bases.Setup.logs,
      `Bases.Setup.scale_null, `Bases.Setup.error, `Bases.Play.fits_run,
      `Bases.Setup.regime, `Bases.Setup.auto, `Bases.Regime.near_p,
      `Bases.Regime.near_lo, `Bases.Regime.near_hi, `Bases.Proximity.small,
      `Bases.Proximity.valid, `Bases.Proximity.null, `Bases.Proximity.relative_limit,
      `Bases.Proximity.envelope, `Bases.Proximity.budget_gap, `Bases.Proximity.price_limit,
      `Bases.Proximity.intensity_shift, `Bases.Proximity.stable_Q, `Bases.Proximity.limited_Q,
      `Bases.Proximity.stable_O, `Bases.Proximity.growing_Q, `Bases.Proximity.observed_vanish,
      `Bases.Proximity.vanishing_reference, `Bases.Proximity.penalty_limit, `Bases.GaussianFlow.translated,
      `Bases.GaussianFlow.plackett, `Bases.GaussianFlow.drop_le, `Bases.GaussianFlow.drop_mono,
      `Bases.GaussianFlow.base_value, `Bases.GaussianFlow.coefficient, `Bases.GaussianFlow.flow_compare,
      `Bases.GaussianFlow.gaussian_ceiling, `Bases.GaussianFlow.flow_order, `Bases.GaussianFlow.centered,
      `Bases.GaussianFlow.ceiling_nn, `Bases.safe_flag, `Bases.safe_adjoin,
      `Bases.clear_one, `Bases.double_test, `Bases.pass_formula,
      `Bases.clear_two, `Bases.normal_upper, `Bases.normal_offset,
      `Bases.normal_common, `Bases.bell_diff, `Bases.bell_first] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.bell_second, `Bases.bell_centered, `Bases.bell_variance,
      `Bases.gauss_const, `Bases.gauss_mul, `Bases.gauss_poly,
      `Bases.normal_pair_first, `Bases.normal_pair_second, `Bases.normal_standard,
      `Bases.normal_covariance, `Bases.mix_cdf, `Bases.normal_pair_cdf,
      `Bases.cutoff_floor, `Bases.below_floor, `Bases.light_given,
      `Bases.light_uniform, `Bases.critical_ratio, `Bases.critical_cost,
      `Bases.critical_trial, `Bases.to_setup, `Bases.phase_critical,
      `Bases.phase_super, `Bases.Phase.mass, `Bases.Phase.square_scale,
      `Bases.integer_critical, `Bases.integer_super, `Bases.fair_indicator,
      `Bases.repeat_exp, `Bases.cost_repeats, `Bases.Smooth.lose,
      `Bases.Smooth.repeats_price, `Bases.Smooth.uniform_iid, `Bases.Smooth.sample_error,
      `Bases.floor_compare, `Bases.sparse_iid, `Bases.Profile.Domination.drift,
      `Bases.Profile.Domination.far, `Bases.Profile.Domination.interior, `Bases.Profile.Domination.fixed_error,
      `Bases.mem_neighbors, `Bases.neighbor_count, `Bases.exposed_insert,
      `Bases.exposed_count, `Bases.unexposed, `Bases.missed_inactive,
      `Bases.missed_anti, `Bases.missed_nn, `Bases.first_cost,
      `Bases.mixed_zero, `Bases.mixed_charge, `Bases.mixed_as_avg,
      `Bases.one_flip, `Bases.two_flips, `Bases.Room.chance,
      `Bases.Room.size_pos, `Bases.Room.cap_lower, `Bases.Room.connection_bound,
      `Bases.Room.contacts, `Bases.smooth_miss, `Bases.Regime.growth_survival,
      `Bases.Regime.growth_reference, `Bases.Regime.decondition, `Bases.Regime.bounded_total,
      `Bases.Regime.reference_bound, `Bases.Regime.diffuse, `Bases.small_nn,
      `Bases.Regime.nonneg, `Bases.Regime.split, `Bases.Regime.bounded_coin,
      `Bases.Regime.labelled, `Bases.Regime.survival, `Bases.screen_assoc] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.screen_marg, `Bases.screen_cov, `Bases.screen_clear,
      `Bases.screen_total, `Bases.screen_span, `Bases.window_void,
      `Bases.LightAt.all, `Bases.Regime.screened, `Bases.Regime.noncentral,
      `Bases.Regime.selected_small, `Bases.Regime.incident_sum, `Bases.Regime.square_sum,
      `Bases.Regime.window_limit, `Bases.Regime.separate_TV, `Bases.Regime.bernoulli_TV,
      `Bases.Regime.poisson_TV, `Bases.Regime.poisson_void, `Bases.Regime.max_light,
      `Bases.universal_defect_law, `Bases.Regime.void_light, `Bases.Regime.unit_light,
      `Bases.unit_law, `Bases.void_at, `Bases.void_identity,
      `Bases.free_anti, `Bases.free_nonneg, `Bases.forbid_iff,
      `Bases.forbid_symm, `Bases.void_insert, `Bases.comm_rate,
      `Bases.matched_free, `Bases.oneMore_match, `Bases.matching_step,
      `Bases.bill_step, `Bases.match_factor, `Bases.match_upper,
      `Bases.bill_saving, `Bases.gain_small, `Bases.fixed_marginal_gap,
      `Bases.missed_test, `Bases.many_roots, `Bases.price_geo,
      `Bases.list_budget, `Bases.list_shift, `Bases.list_shift_size,
      `Bases.sample_tuple, `Bases.joint_screen, `Bases.joint_window,
      `Bases.reference_lower, `Bases.aggregate_lower, `Bases.bulk_log,
      `Bases.Regime.test_mass, `Bases.Regime.forced, `Bases.stretch_gt,
      `Bases.class_mu, `Bases.Regime.from_limsup, `Bases.Regime.phase_tail,
      `Bases.stretch_one, `Bases.stretch_two, `Bases.alpha_one,
      `Bases.alpha_two, `Bases.phase_light, `Bases.universal_phase,
      `Bases.alpha_two_decimal, `Bases.alpha_one_decimal, `Bases.sample_truncation,
      `Bases.all_error, `Bases.Regime.inverse_short, `Bases.Regime.coin_rate,
      `Bases.Regime.xp_null, `Bases.Regime.price_null, `Bases.Regime.labelled_rate] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.dimRay_pos, `Bases.dimRay_ok, `Bases.dimRay_cost,
      `Bases.sample_detector, `Bases.Regime.on_curve, `Bases.Regime.below_unit,
      `Bases.Regime.above_unit, `Bases.width_setup, `Bases.width_size,
      `Bases.below_fraction, `Bases.above_fraction, `Bases.allDraws_eq,
      `Bases.one_set_question, `Bases.cover_window, `Bases.Profile.packing_cover,
      `Bases.Profile.lower_rule, `Bases.Profile.full_read, `Bases.Profile.read_same,
      `Bases.Profile.idle, `Bases.Profile.alone, `Bases.Profile.cost_nn,
      `Bases.Profile.tariff_nn, `Bases.Profile.charge_pair, `Bases.Profile.change_point,
      `Bases.Draws.mark_comm, `Bases.Draws.iid_more, `Bases.Draws.hit_zero,
      `Bases.Draws.hit_add, `Bases.Draws.positive, `Bases.Draws.mark_nn,
      `Bases.Draws.more_nn, `Bases.Draws.hit_nn, `Bases.Draws.hit_upper,
      `Bases.Draws.hit_lower, `Bases.Draws.hit_third, `Bases.Draws.mean_mark,
      `Bases.Draws.times, `Bases.Draws.portion_nn, `Bases.Draws.portion_formula,
      `Bases.Draws.mark_le, `Bases.Draws.mark_one, `Bases.Draws.once,
      `Bases.Draws.twice, `Bases.Draws.mark_two, `Bases.Draws.mark_three,
      `Bases.Draws.tiny_pos, `Bases.Draws.local_nn, `Bases.Draws.void_nn,
      `Bases.Draws.visit_nn, `Bases.Draws.void_down, `Bases.Draws.SplitGraph.append,
      `Bases.Draws.SplitGraph.recursion, `Bases.at_flank, `Bases.divide_flank,
      `Bases.normal_pass, `Bases.small_noise, `Bases.normal_fail,
      `Bases.scaled_roots, `Bases.pair_limit, `Bases.critical_upper,
      `Bases.small_class_error, `Bases.Isolated.card_cl, `Bases.Isolated.missing,
      `Bases.Isolated.failure_bound, `Bases.Isolated.cost_id, `Bases.subset_lower,
      `Bases.Isolated.bulk_lower, `Bases.Isolated.bulk_upper, `Bases.Isolated.mean_upper,
      `Bases.clear_orbit, `Bases.Isolated.orbit_error, `Bases.Draws.visit_cap] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Draws.SplitGraph.mean_cap, `Bases.Draws.SplitGraph.crude, `Bases.Draws.SplitGraph.ratio,
      `Bases.Draws.single_cost, `Bases.Draws.visit_lower, `Bases.Draws.double_insert,
      `Bases.Draws.double_avg, `Bases.Draws.double_cost, `Bases.Draws.prior_ratio,
      `Bases.Draws.third_cost, `Bases.Draws.refined_cap, `Bases.Profile.cost_estimate,
      `Bases.Profile.insert_test, `Bases.Profile.coin_local, `Bases.Profile.forecast_nn,
      `Bases.Profile.forecast_step, `Bases.Profile.forecast_minor, `Bases.Profile.hybrid,
      `Bases.Profile.tariff_total, `Bases.sum_at_zero, `Bases.binary_profile,
      `Bases.binary_curve, `Bases.missed_zero, `Bases.omitted_error,
      `Bases.binary_log, `Bases.binary_rise, `Bases.binary_bound,
      `Bases.fq_card, `Bases.fq_order, `Bases.fq_grow,
      `Bases.binary_good, `Bases.binary_even, `Bases.binary_mean_limit,
      `Bases.binary_size, `Bases.binary_cover, `Bases.centralizer_separation,
      `Bases.Regime.joint_envelope, `Bases.covariance_transfer, `Bases.Regime.covariance_small,
      `Bases.outer_charge, `Bases.binary_lower, `Bases.peak_scale,
      `Bases.peak_regime, `Bases.peak_bulk, `Bases.peak_intensity,
      `Bases.coin_optimal, `Bases.Profile.penalty_step, `Bases.Profile.compare_step,
      `Bases.Profile.iterate, `Bases.Profile.read_pool, `Bases.Profile.diagonal_stable,
      `Bases.Profile.second_nn, `Bases.Profile.budget_sq, `Bases.Profile.coin_profiles,
      `Bases.odd_roots, `Bases.pair_order, `Bases.factor_rate,
      `Bases.factor_rt, `Bases.factor_sum, `Bases.product_profile,
      `Bases.Cycle.size, `Bases.cyclic_profile, `Bases.ProductProfile.log_size,
      `Bases.ProductProfile.uncorrected_value, `Bases.ProductProfile.pay, `Bases.ProductProfile.corrected_value,
      `Bases.ideal_log, `Bases.ideal_gap, `Bases.pay_shift,
      `Bases.gap_continuity, `Bases.Spot.field_log, `Bases.Spot.field_scale] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Spot.identity_cost, `Bases.Spot.ordinary_total, `Bases.Spot.bounded,
      `Bases.Spot.ordinary_light, `Bases.Spot.ordinary_void, `Bases.Spot.resolve,
      `Bases.Spot.mean_form, `Bases.Spot.mean_edge, `Bases.Spot.critical_fail,
      `Bases.Spot.class_one, `Bases.Spot.common_scale, `Bases.Spot.orbit_pair,
      `Bases.Spot.class_two, `Bases.Spot.at_one, `Bases.Spot.at_two,
      `Bases.excessPair_complement, `Bases.excessPair_mono, `Bases.excessPair_marginal,
      `Bases.prior_length, `Bases.scaled_width, `Bases.stretchBy_ratio,
      `Bases.pair_asymptotic, `Bases.uniform_shape, `Bases.CoreLabels.compare,
      `Bases.peak_optimal, `Bases.bench_regime, `Bases.bench_optimal,
      `Bases.share_domain, `Bases.common_product, `Bases.common_exact,
      `Bases.class_fraction, `Bases.class_guard, `Bases.Regime.peak_given,
      `Bases.Regime.arcsine_ceiling, `Bases.Regime.critical_ceiling, `Bases.Profile.weak_set,
      `Bases.Profile.weak_sum, `Bases.Profile.square_average, `Bases.Profile.count_sq,
      `Bases.Profile.square_anti, `Bases.Profile.masked, `Bases.Profile.no_exposure,
      `Bases.Profile.alone_value, `Bases.Profile.first_free, `Bases.Profile.bound_by_union,
      `Bases.Profile.first_mean, `Bases.Profile.second_mean, `Bases.Profile.switch_scale,
      `Bases.Profile.switch_room, `Bases.Profile.switch_hess, `Bases.Action.zero,
      `Bases.Motion.unit, `Bases.Motion.product, `Bases.Motion.flip,
      `Bases.Motion.card, `Bases.Motion.order, `Bases.Motion.commute,
      `Bases.prime_power_ok, `Bases.large_field, `Bases.char_odd,
      `Bases.not_square, `Bases.minus_one_ne, `Bases.multiplier_square,
      `Bases.signs_oppose, `Bases.squares_filter, `Bases.squares_size,
      `Bases.squares_odd, `Bases.signs_count, `Bases.central_inj,
      `Bases.affine_order, `Bases.affine_odd, `Bases.affine_eq] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.affine_bound, `Bases.orbit_unity, `Bases.affine_iso,
      `Bases.orbit_spend, `Bases.row_deterministic, `Bases.cl_nontrivial,
      `Bases.peer_witness, `Bases.Regime.polarized_rows, `Bases.Regime.polarized_TV,
      `Bases.covariance_lower_TV, `Bases.reference_bits, `Bases.fraction_lower,
      `Bases.heavy_barrier, `Bases.Regime.must_polarize, `Bases.Regime.independent_iff,
      `Bases.size_odd, `Bases.base_grow, `Bases.W_grow,
      `Bases.fine_grow, `Bases.model_inv, `Bases.model_grow,
      `Bases.tall_size, `Bases.Tall.dpos, `Bases.Tall.accurate,
      `Bases.Tall.d_grow, `Bases.Tall.inverse, `Bases.Tall.asymptotic_size,
      `Bases.Tall.small_log, `Bases.Tall.d_tiny, `Bases.Tall.q_tiny,
      `Bases.Tall.small, `Bases.Tall.size_ratio, `Bases.Tall.y_ratio,
      `Bases.Tall.b_ratio, `Bases.rootless, `Bases.cube_free,
      `Bases.cube_core, `Bases.uniform_deviation, `Bases.uniform_optimal,
      `Bases.mixed_bound, `Bases.pair_review, `Bases.cov_clear,
      `Bases.pair_split, `Bases.pair_lower, `Bases.pair_upper,
      `Bases.pair_separate, `Bases.central_complement, `Bases.pair_clear_term,
      `Bases.pair_distance, `Bases.count_probe, `Bases.count_probe_at,
      `Bases.lap_test, `Bases.lap_poisson, `Bases.lap_lower,
      `Bases.mean_bound, `Bases.Factor.extract, `Bases.Factor.extract_coefficients,
      `Bases.Factor.factor_pass, `Bases.Factor.obstruction, `Bases.Regime.heavy_count_impossible,
      `Bases.Regime.must_light, `Bases.Regime.poisson_iff, `Bases.normal_inverse,
      `Bases.normal_parameter, `Bases.critical_floor, `Bases.Regime.mu_grow,
      `Bases.share_stretch, `Bases.common_reserve, `Bases.share_limit,
      `Bases.orbit_locked, `Bases.critical_pairs, `Bases.Tall.root_payment] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Tall.pay_rapid, `Bases.Tall.bulk_rapid, `Bases.Tall.log_change,
      `Bases.Tall.L_eq, `Bases.Tall.full_ratio, `Bases.Tall.log_order,
      `Bases.Tall.full_grow, `Bases.Tall.domain, `Bases.Tall.y_value,
      `Bases.Tall.b_value, `Bases.Tall.y_center, `Bases.Tall.b_center,
      `Bases.Tall.matching_base, `Bases.Tall.matching, `Bases.Tall.matched_secondary,
      `Bases.Tall.matched_leading, `Bases.sharp_size, `Bases.sharp_formula,
      `Bases.exact_sharpness, `Bases.parity_sign, `Bases.parity_neg,
      `Bases.parity_one, `Bases.Signed.mul_first, `Bases.Signed.mul_vector,
      `Bases.Signed.mul_z, `Bases.Signed.ext, `Bases.Signed.at_zero,
      `Bases.Signed.at_inj, `Bases.Signed.vector_size, `Bases.Signed.base_size,
      `Bases.Signed.order, `Bases.Signed.move_iff, `Bases.Signed.exceptional_pair,
      `Bases.Signed.exceptional_length, `Bases.Signed.residual_not_pure, `Bases.Signed.double_nonzero,
      `Bases.Signed.classify, `Bases.Signed.nonzero_root, `Bases.Signed.minus_count,
      `Bases.Signed.unity_roots, `Bases.Signed.id_count, `Bases.Signed.mark_count,
      `Bases.Signed.commuting, `Bases.Signed.translation_bound, `Bases.Signed.scalar_bound,
      `Bases.Signed.signed_bound, `Bases.Signed.signed_iso, `Bases.Profile.profile_fixed,
      `Bases.Profile.draw_loss, `Bases.Profile.late, `Bases.Profile.shift_cost,
      `Bases.Profile.profile_words, `Bases.Spot.limiting_intensity, `Bases.Spot.independent_gap,
      `Bases.Spot.singleton_independence, `Bases.Spot.count_obstruction, `Bases.Spot.single_count_gap,
      `Bases.Spot.exact_distance, `Bases.Profile.Window.half, `Bases.Profile.Window.hp,
      `Bases.Profile.Window.positive, `Bases.Profile.Window.basic, `Bases.Profile.Window.second_bound,
      `Bases.Profile.Window.coin_bound, `Bases.Profile.Window.size_cost, `Bases.Profile.Window.simultaneous,
      `Bases.affine_witness, `Bases.signed_witness, `Bases.Spot.survival_window,
      `Bases.Witness.critical, `Bases.Witness.super, `Bases.Witness.transitions] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.explicit_transitions, `Bases.Draws.mean_first, `Bases.Draws.mean_penalty,
      `Bases.Draws.mean_refined, `Bases.Draws.mean_growth, `Bases.Draws.final_cap,
      `Bases.Draws.exp_neg_quadratic, `Bases.Draws.exponent_step, `Bases.Draws.avoid_lower,
      `Bases.Draws.word_marginal_gap, `Bases.Draws.forbid_pair, `Bases.Draws.local_value,
      `Bases.Draws.local_second, `Bases.Draws.central_coin, `Bases.Draws.half_graph,
      `Bases.Heis.mul_law, `Bases.Heis.unit_law, `Bases.Heis.inv_law,
      `Bases.Heis.twice, `Bases.Heis.order, `Bases.Heis.toggle,
      `Bases.Heis.comm, `Bases.Heis.bit, `Bases.Heis.coordinate,
      `Bases.Heis.partner, `Bases.Heis.half, `Bases.Heis.symmetry,
      `Bases.Heis.bipartite, `Bases.Heis.graph, `Bases.Profile.restrict_error,
      `Bases.Profile.trim_real, `Bases.Profile.trim_ideal, `Bases.Profile.nested_second,
      `Bases.Profile.Window.select, `Bases.Profile.Window.inspect, `Bases.Lamp.parity,
      `Bases.Lamp.impossible, `Bases.Lamp.commute, `Bases.Lamp.central_lamps,
      `Bases.Lamp.lamp_size, `Bases.slice_cent, `Bases.slice_cl,
      `Bases.slice_control, `Bases.fiber_budget, `Bases.lit_cl,
      `Bases.lit_zero, `Bases.necklace_size, `Bases.necklace_large,
      `Bases.necklace_log, `Bases.prior_normal, `Bases.common_influence,
      `Bases.Spot.two_gap, `Bases.normal_gap, `Bases.Heis.core,
      `Bases.Heis.word_optimal, `Bases.all_optimal, `Bases.Profile.on_sample,
      `Bases.Profile.on_model, `Bases.Profile.real_law, `Bases.Profile.ideal_sum,
      `Bases.Profile.ideal_law, `Bases.Profile.variation_projection, `Bases.Profile.simultaneous_agreement,
      `Bases.raised_edge, `Bases.necklace_mean, `Bases.failure_at_height,
      `Bases.covariance_at_height, `Bases.lit_peer, `Bases.lamp_profile,
      `Bases.null_pair, `Bases.critical_locus, `Bases.flood_result] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.pair_locus, `Bases.Regime.marginal_iff, `Bases.Regime.peer_table,
      `Bases.Profile.bulk, `Bases.Profile.slope_ok, `Bases.Profile.prepare,
      `Bases.Profile.Prepared.screen, `Bases.Profile.Prepared.xp, `Bases.Profile.Prepared.discarded,
      `Bases.Profile.Prepared.paired, `Bases.Profile.pair_bill, `Bases.Profile.sparse_bound,
      `Bases.Profile.sparse_small, `Bases.Profile.Scarce.chance, `Bases.Profile.Scarce.saved,
      `Bases.Profile.Scarce.excluded, `Bases.Profile.below_iff, `Bases.Profile.shrink,
      `Bases.Profile.inside_prod, `Bases.Profile.inside_size, `Bases.Profile.not_hit,
      `Bases.Profile.possible_mono, `Bases.Profile.force_more, `Bases.Profile.forced_low,
      `Bases.Profile.inert, `Bases.Profile.active_change, `Bases.Profile.direction_unit,
      `Bases.Profile.trim_empty, `Bases.Profile.Scarce.displacement, `Bases.Profile.Scarce.bias,
      `Bases.Profile.Stage.within, `Bases.Profile.Stage.rotate, `Bases.Profile.cloud_mono,
      `Bases.Profile.cloud_congr, `Bases.Profile.cloud_const, `Bases.Profile.cloud_mul,
      `Bases.Profile.cloud_add, `Bases.Profile.cloud_sum, `Bases.Profile.cloud_step,
      `Bases.Profile.cloud_force, `Bases.Profile.reverse_assoc, `Bases.Profile.cloud_opposed,
      `Bases.Profile.Stage.aggregate, `Bases.Profile.Stage.predict, `Bases.Profile.smallMean_pos,
      `Bases.Profile.shifted_regime, `Bases.Profile.bias_template, `Bases.Profile.heis_up,
      `Bases.Profile.bill_le, `Bases.Profile.gain_coin, `Bases.Profile.gain_fixed,
      `Bases.Profile.gain_word, `Bases.Profile.signed_examples, `Bases.Profile.Panel.mean,
      `Bases.Profile.Panel.thin, `Bases.Profile.Panel.compare, `Bases.Profile.Panel.pair,
      `Bases.Profile.few_test, `Bases.Profile.masked_events, `Bases.Profile.small_counts,
      `Bases.Profile.Panel.few, `Bases.Profile.cross_size, `Bases.Profile.no_cross,
      `Bases.Profile.cross_positive, `Bases.Profile.forced_candidate, `Bases.Profile.Panel.restraint_nn,
      `Bases.Profile.Panel.cross, `Bases.Profile.Panel.forced, `Bases.Profile.Panel.charged,
      `Bases.Profile.Panel.contact, `Bases.Profile.Panel.cost, `Bases.Profile.Panel.one_step] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Bases.Profile.Panel.walk, `Bases.Profile.Panel.sum_rates, `Bases.Profile.Panel.localized,
      `Bases.Profile.high.decay, `Bases.Profile.cut.tail, `Bases.Profile.modest_of_previous,
      `Bases.Profile.small_budget, `Bases.Profile.medium_budget, `Bases.Profile.weight_nn,
      `Bases.Profile.choose_panel, `Bases.Profile.Panel.inflated, `Bases.Profile.Panel.starts,
      `Bases.Profile.Panel.prefix_estimate, `Bases.Profile.ask_dist, `Bases.Profile.ask_few,
      `Bases.Profile.few_nested, `Bases.Profile.few_model, `Bases.Profile.Panel.cut_at,
      `Bases.Profile.Panel.coin_censored, `Bases.Profile.mask_read, `Bases.Profile.same_watched,
      `Bases.Profile.extract, `Bases.Profile.watch, `Bases.Profile.Watch.certify,
      `Bases.Profile.Watch.idle, `Bases.Profile.Watch.paired, `Bases.Profile.price_nn,
      `Bases.Profile.price_next, `Bases.Profile.Watch.expose, `Bases.Profile.first_abs,
      `Bases.Profile.Watch.one_direction, `Bases.Profile.Watch.direct, `Bases.Profile.Watch.two_orders,
      `Bases.Profile.second_abs, `Bases.Profile.censored_fixed, `Bases.Profile.censored_step,
      `Bases.Profile.repeat_mean, `Bases.Profile.delay, `Bases.Profile.censored_word,
      `Bases.Profile.Panel.transfer, `Bases.Profile.Window.censored, `Bases.Profile.Prepared.censored,
      `Bases.Profile.clear_event, `Bases.Profile.Prepared.survival_rate, `Bases.Article.deletion_labels,
      `Bases.Article.packing_labels, `Bases.Article.sampling_formula, `Bases.Article.cell_formula,
      `Bases.Article.reference_formula, `Bases.Article.uniformity, `Bases.Article.uniform_regime,
      `Bases.Article.uniform_rate, `Bases.Article.uniform_survival, `Bases.Article.uniform_tuples,
      `Bases.Article.word_identity, `Bases.Article.scale_identity, `Bases.Article.yadin,
      `Bases.Article.table_formula, `Bases.Article.inspection_theorem, `Bases.Article.sharp_survival] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
