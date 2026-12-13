import Erdos892

/- Run with lake env lean Check.lean. Any change in the expected
   foundational dependencies fails the guard for that theorem. -/

#check PrimitiveGrowth.erdos_892_linear
#check PrimitiveGrowth.erdos_892_series
#check PrimitiveGrowth.Flow.rational_walks
#check PrimitiveGrowth.Flow.assembly
#check PrimitiveGrowth.Flow.extension_iff
#check PrimitiveGrowth.Flow.Caps.threshold
#check PrimitiveGrowth.Flow.Caps.residue_threshold
#check PrimitiveGrowth.Flow.Caps.growing_residues
#check PrimitiveGrowth.Flow.Caps.linear_guarantee
#check PrimitiveGrowth.Flow.Caps.guarantee_le
#check PrimitiveGrowth.Flow.Caps.slack_not_attained
#check PrimitiveGrowth.linear_rows
#check PrimitiveGrowth.uniform_rounding
#check PrimitiveGrowth.simultaneous_contract
#check PrimitiveGrowth.simultaneous_expand
#check PrimitiveGrowth.GrowthLP.sharp_universal
#check PrimitiveGrowth.erdos_892
#check PrimitiveGrowth.finite_comparison

/-- info: 'PrimitiveGrowth.erdos_892' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.erdos_892

/-- info: 'PrimitiveGrowth.general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.general

/-- info: 'PrimitiveGrowth.gcd_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.gcd_case

/-- info: 'PrimitiveGrowth.gcd_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.gcd_distinct

/-- info: 'PrimitiveGrowth.peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.peaks

/-- info: 'PrimitiveGrowth.strict_peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.strict_peaks

/-- info: 'PrimitiveGrowth.growth_numbers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.growth_numbers_iff

/-- info: 'PrimitiveGrowth.growth_often_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.growth_often_iff

/-- info: 'PrimitiveGrowth.density_numbers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.density_numbers_iff

/-- info: 'PrimitiveGrowth.density_often_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.density_often_iff

/-- info: 'PrimitiveGrowth.growthNumber_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.growthNumber_congr

/-- info: 'PrimitiveGrowth.finite_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.finite_comparison

/-- info: 'PrimitiveGrowth.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.test_iff

/-- info: 'PrimitiveGrowth.cap_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.cap_horizon

/-- info: 'PrimitiveGrowth.amplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.amplify

/-- info: 'PrimitiveGrowth.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.pack

/-- info: 'PrimitiveGrowth.universal_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.universal_packing

/-- info: 'PrimitiveGrowth.squarefree_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.squarefree_encoding

/-- info: 'Quadratic.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Quadratic.round
#check PrimitiveGrowth.tight_placement
#check PrimitiveGrowth.asymptotic_placement
#check PrimitiveGrowth.short_intervals

/-- info: 'PrimitiveGrowth.dense_square_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.dense_square_labels

/-- info: 'PrimitiveGrowth.placement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.placement_map

/-- info: 'PrimitiveGrowth.place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.place

/-- info: 'PrimitiveGrowth.place_at_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.place_at_scale

/-- info: 'PrimitiveGrowth.tight_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.tight_placement

/-- info: 'PrimitiveGrowth.short_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.short_intervals

/-- info: 'PrimitiveGrowth.common_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.common_labels

/-- info: 'PrimitiveGrowth.asymptotic_of_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.asymptotic_of_majorant

/-- info: 'PrimitiveGrowth.faster_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.faster_obstruction

/-- info: 'PrimitiveGrowth.asymptotic_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.asymptotic_placement

#check PrimitiveGrowth.limit_placement

/-- info: 'PrimitiveGrowth.outgrows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.outgrows_iff

/-- info: 'PrimitiveGrowth.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.fits_iff

/-- info: 'PrimitiveGrowth.limit_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.limit_placement

#check PrimitiveGrowth.RankLabels.primitive_selected
#check PrimitiveGrowth.RankLabels.periodic_transfer
#check PrimitiveGrowth.RankLabels.periodic_weighted

/-- info: 'PrimitiveGrowth.RankLabels.primitive_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.primitive_selected

/-- info: 'PrimitiveGrowth.RankLabels.mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.mul_mem

/-- info: 'PrimitiveGrowth.RankLabels.product_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.product_unique

/-- info: 'PrimitiveGrowth.RankLabels.marked_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.marked_count

/-- info: 'PrimitiveGrowth.RankLabels.regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.regroup

/-- info: 'PrimitiveGrowth.RankLabels.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.transfer

/-- info: 'PrimitiveGrowth.RankLabels.periodic_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.periodic_counts

/-- info: 'PrimitiveGrowth.RankLabels.periodic_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.periodic_interval

/-- info: 'PrimitiveGrowth.RankLabels.weighted_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.weighted_prefix

/-- info: 'PrimitiveGrowth.RankLabels.periodic_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.periodic_weighted

/-- info: 'PrimitiveGrowth.RankLabels.slot_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.slot_count

/-- info: 'PrimitiveGrowth.RankLabels.segment_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.segment_lower

/-- info: 'PrimitiveGrowth.RankLabels.periodic_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.RankLabels.periodic_transfer

#check PrimitiveGrowth.PeakLP.round_peaks
#check PrimitiveGrowth.PeakLP.criterion
#check PrimitiveGrowth.PeakLP.dyadic_all

/-- info: 'PrimitiveGrowth.PeakLP.H_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.H_dyadic

/-- info: 'PrimitiveGrowth.PeakLP.rate_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.rate_H

/-- info: 'PrimitiveGrowth.PeakLP.misses_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.misses_bound

/-- info: 'PrimitiveGrowth.PeakLP.squares_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.squares_bound

/-- info: 'PrimitiveGrowth.PeakLP.kept_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.kept_factors

/-- info: 'PrimitiveGrowth.PeakLP.kept_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.kept_mass

/-- info: 'PrimitiveGrowth.PeakLP.Plan.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.Plan.recover

/-- info: 'PrimitiveGrowth.PeakLP.Plan.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.Plan.threshold

/-- info: 'PrimitiveGrowth.PeakLP.Plan.high_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.Plan.high_mass

/-- info: 'PrimitiveGrowth.PeakLP.Plan.primitive_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.Plan.primitive_family

/-- info: 'PrimitiveGrowth.PeakLP.Plan.family_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.Plan.family_count

/-- info: 'PrimitiveGrowth.PeakLP.settings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.settings

/-- info: 'PrimitiveGrowth.PeakLP.round_peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.round_peaks

/-- info: 'PrimitiveGrowth.PeakLP.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.criterion

/-- info: 'PrimitiveGrowth.PeakLP.dyadic_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.dyadic_criterion

/-- info: 'PrimitiveGrowth.PeakLP.score_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.score_criterion

/-- info: 'PrimitiveGrowth.PeakLP.often_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.often_criterion

/-- info: 'PrimitiveGrowth.PeakLP.strict_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.strict_criterion

/-- info: 'PrimitiveGrowth.PeakLP.dyadic_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.dyadic_all

/-- info: 'PrimitiveGrowth.PeakLP.score_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.score_antitone

/-- info: 'PrimitiveGrowth.PeakLP.strict_often' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.strict_often

/-- info: 'PrimitiveGrowth.PeakLP.dyadic_all_often' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.PeakLP.dyadic_all_often

/-- info: 'PrimitiveGrowth.erdos_892_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.erdos_892_linear

/-- info: 'PrimitiveGrowth.linear_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.linear_rows

/-- info: 'PrimitiveGrowth.round_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.round_contract

/-- info: 'PrimitiveGrowth.round_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.round_expand

/-- info: 'PrimitiveGrowth.simultaneous_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.simultaneous_contract

/-- info: 'PrimitiveGrowth.simultaneous_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.simultaneous_expand

/-- info: 'PrimitiveGrowth.quota_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.quota_criterion

/-- info: 'PrimitiveGrowth.chain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.chain_iff

/-- info: 'PrimitiveGrowth.GrowthLP.general_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.general_criterion

/-- info: 'PrimitiveGrowth.GrowthLP.clipped_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.clipped_criterion

/-- info: 'PrimitiveGrowth.GrowthLP.often_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.often_criterion

/-- info: 'PrimitiveGrowth.GrowthLP.strict_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.strict_criterion

/-- info: 'PrimitiveGrowth.GrowthLP.unbounded_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.unbounded_criterion

/-- info: 'PrimitiveGrowth.GrowthLP.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.comparison

/-- info: 'PrimitiveGrowth.GrowthLP.fixed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.fixed_rows

/-- info: 'PrimitiveGrowth.GrowthLP.finite_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.finite_score

/-- info: 'PrimitiveGrowth.GrowthLP.edges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.edges_iff

/-- info: 'PrimitiveGrowth.GrowthLP.rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.rows_iff

/-- info: 'PrimitiveGrowth.GrowthLP.clip_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.clip_exact

/-- info: 'PrimitiveGrowth.GrowthLP.clip_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.clip_factor

/-- info: 'PrimitiveGrowth.GrowthLP.clip_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.clip_third

/-- info: 'PrimitiveGrowth.GrowthLP.first_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.first_cost

/-- info: 'PrimitiveGrowth.GrowthLP.delayed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.delayed_exact

/-- info: 'PrimitiveGrowth.GrowthLP.sharp_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.sharp_horizon

/-- info: 'PrimitiveGrowth.GrowthLP.sharp_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.sharp_universal

/-- info: 'PrimitiveGrowth.Blocks.round_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.round_all

/-- info: 'PrimitiveGrowth.Blocks.assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.assembly

/-- info: 'PrimitiveGrowth.Blocks.library_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.library_covers

/-- info: 'PrimitiveGrowth.Blocks.library_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.library_sound

/-- info: 'PrimitiveGrowth.Blocks.phase_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.phase_grid

/-- info: 'PrimitiveGrowth.Blocks.hit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.hit_bound

/-- info: 'PrimitiveGrowth.Blocks.refine_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.refine_grid

/-- info: 'PrimitiveGrowth.Blocks.Window.stock_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.Window.stock_count

/-- info: 'PrimitiveGrowth.Blocks.Window.reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.Window.reflect

/-- info: 'PrimitiveGrowth.Blocks.global_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.global_price

/-- info: 'PrimitiveGrowth.Blocks.from_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.from_late

/-- info: 'PrimitiveGrowth.Blocks.from_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Blocks.from_clean

/-- info: 'PrimitiveGrowth.Sparse.Rounds.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.Rounds.factor

/-- info: 'PrimitiveGrowth.Sparse.Rounds.strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.Rounds.strip

/-- info: 'PrimitiveGrowth.Sparse.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.pack

/-- info: 'PrimitiveGrowth.Sparse.convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.convolution

/-- info: 'PrimitiveGrowth.Sparse.Rounds.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.Rounds.contract

/-- info: 'PrimitiveGrowth.Sparse.Rounds.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.Rounds.expand

/-- info: 'PrimitiveGrowth.Sparse.primes_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.primes_available

/-- info: 'PrimitiveGrowth.Sparse.odd_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.odd_code

/-- info: 'PrimitiveGrowth.Sparse.anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.anchor

/-- info: 'PrimitiveGrowth.Sparse.finite_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.finite_pack

/-- info: 'PrimitiveGrowth.Sparse.repeat_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Sparse.repeat_set

/-- info: 'PrimitiveGrowth.GrowthLP.from_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.GrowthLP.from_finite

/-- info: 'PrimitiveGrowth.finite_chain_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.finite_chain_extend

/-- info: 'PrimitiveGrowth.uniform_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.uniform_rounding

/-- info: 'PrimitiveGrowth.Flow.Prices.feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Prices.feasible

/-- info: 'PrimitiveGrowth.Flow.Law.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Law.mass

/-- info: 'PrimitiveGrowth.Flow.Law.weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Law.weak

/-- info: 'PrimitiveGrowth.Flow.Dual.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Dual.cover

/-- info: 'PrimitiveGrowth.Flow.Dual.from_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Dual.from_rows

/-- info: 'PrimitiveGrowth.Flow.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.finite_iff

/-- info: 'PrimitiveGrowth.Flow.blend_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.blend_law

/-- info: 'PrimitiveGrowth.Flow.EveryFlow.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.EveryFlow.uniform

/-- info: 'PrimitiveGrowth.Flow.series_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.series_iff

/-- info: 'PrimitiveGrowth.Flow.quota_flows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.quota_flows

/-- info: 'PrimitiveGrowth.Flow.growth_flows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.growth_flows

/-- info: 'PrimitiveGrowth.Flow.density_flows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.density_flows

/-- info: 'PrimitiveGrowth.Flow.successor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.successor_bound

/-- info: 'PrimitiveGrowth.Flow.Grid.entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Grid.entry_le

/-- info: 'PrimitiveGrowth.Flow.digitize_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.digitize_grid

/-- info: 'PrimitiveGrowth.Flow.digitize_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.digitize_dom

/-- info: 'PrimitiveGrowth.Flow.spend_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.spend_extra

/-- info: 'PrimitiveGrowth.Flow.Grid.saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Grid.saturate

/-- info: 'PrimitiveGrowth.Flow.saturate_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.saturate_dom

/-- info: 'PrimitiveGrowth.Flow.Kernel.law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Kernel.law

/-- info: 'PrimitiveGrowth.Flow.Saturated.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Saturated.kernel

/-- info: 'PrimitiveGrowth.Flow.Grid.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Grid.small

/-- info: 'PrimitiveGrowth.Flow.Grid.hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Grid.hits

/-- info: 'PrimitiveGrowth.Flow.hits_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.hits_primes

/-- info: 'PrimitiveGrowth.Flow.grid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.grid_iff

/-- info: 'PrimitiveGrowth.Flow.full_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.full_iff

/-- info: 'PrimitiveGrowth.Flow.walk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.walk_iff

/-- info: 'PrimitiveGrowth.Flow.quota_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.quota_grid

/-- info: 'PrimitiveGrowth.Flow.growth_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.growth_grid

/-- info: 'PrimitiveGrowth.Flow.density_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.density_grid

/-- info: 'PrimitiveGrowth.Flow.density_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.density_all

/-- info: 'PrimitiveGrowth.Flow.walk_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.walk_tests

/-- info: 'PrimitiveGrowth.Flow.real_walks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.real_walks

/-- info: 'PrimitiveGrowth.Flow.rational_walks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.rational_walks

/-- info: 'PrimitiveGrowth.Flow.small_walks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.small_walks

/-- info: 'PrimitiveGrowth.Flow.Legal.law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Legal.law

/-- info: 'PrimitiveGrowth.Flow.Grid.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Grid.legal

/-- info: 'PrimitiveGrowth.Flow.Bound.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Bound.realize

/-- info: 'PrimitiveGrowth.Flow.bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.bound_iff

/-- info: 'PrimitiveGrowth.Flow.certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.certificates

/-- info: 'PrimitiveGrowth.Flow.approx_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.approx_close

/-- info: 'PrimitiveGrowth.Flow.Witnesses.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Witnesses.grid

/-- info: 'PrimitiveGrowth.Flow.Witnesses.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Witnesses.rate

/-- info: 'PrimitiveGrowth.Flow.Witnesses.diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Witnesses.diverges

/-- info: 'PrimitiveGrowth.Flow.assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.assembly

/-- info: 'PrimitiveGrowth.Flow.growth_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.growth_finite

/-- info: 'PrimitiveGrowth.Flow.density_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.density_finite

/-- info: 'PrimitiveGrowth.Flow.refined_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.refined_grid

/-- info: 'PrimitiveGrowth.Flow.rational_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.rational_dom

/-- info: 'PrimitiveGrowth.Flow.first_step_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.first_step_loss

/-- info: 'PrimitiveGrowth.Flow.precision_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.precision_iff

/-- info: 'PrimitiveGrowth.Flow.rational_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.rational_iff

/-- info: 'PrimitiveGrowth.erdos_892_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.erdos_892_series

/-- info: 'PrimitiveGrowth.Flow.Grid.saturate_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Grid.saturate_after

/-- info: 'PrimitiveGrowth.Flow.sigma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.sigma_le

/-- info: 'PrimitiveGrowth.Flow.pad_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.pad_iff

/-- info: 'PrimitiveGrowth.Flow.charge_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.charge_sum

/-- info: 'PrimitiveGrowth.Flow.extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.extension_iff

/-- info: 'PrimitiveGrowth.Flow.Caps.prime_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.prime_double
/-- info: 'PrimitiveGrowth.Flow.Caps.prime_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.prime_pair
/-- info: 'PrimitiveGrowth.Flow.Caps.Budget.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.Budget.row
/-- info: 'PrimitiveGrowth.Flow.Caps.halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.halves
/-- info: 'PrimitiveGrowth.Flow.Caps.exact_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.exact_change
/-- info: 'PrimitiveGrowth.Flow.Caps.round_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.round_row
/-- info: 'PrimitiveGrowth.Flow.Caps.cap_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.cap_rows
/-- info: 'PrimitiveGrowth.Flow.Caps.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.step
/-- info: 'PrimitiveGrowth.Flow.Caps.compare_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.compare_hits
/-- info: 'PrimitiveGrowth.Flow.Caps.coded_dominate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.coded_dominate
/-- info: 'PrimitiveGrowth.Flow.Caps.dominate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.dominate
/-- info: 'PrimitiveGrowth.Flow.Caps.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.forced
/-- info: 'PrimitiveGrowth.Flow.Caps.small_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.small_prime
/-- info: 'PrimitiveGrowth.Flow.Caps.minimum_cheap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.minimum_cheap
/-- info: 'PrimitiveGrowth.Flow.Caps.root_cheap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.root_cheap
/-- info: 'PrimitiveGrowth.Flow.Caps.bands_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.bands_converge
/-- info: 'PrimitiveGrowth.Flow.Caps.Cheap.bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.Cheap.bands
/-- info: 'PrimitiveGrowth.Flow.Caps.numbers_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.numbers_samples
/-- info: 'PrimitiveGrowth.Flow.Caps.dyadic_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.dyadic_samples
/-- info: 'PrimitiveGrowth.Flow.Caps.rank_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.rank_interior
/-- info: 'PrimitiveGrowth.Flow.Caps.power_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.power_interior
/-- info: 'PrimitiveGrowth.Flow.Caps.no_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.no_growth
/-- info: 'PrimitiveGrowth.Flow.Caps.no_peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.no_peaks
/-- info: 'PrimitiveGrowth.Flow.Caps.Cheap.counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.Cheap.counterexamples
/-- info: 'PrimitiveGrowth.Flow.Caps.root_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.root_counterexamples
/-- info: 'PrimitiveGrowth.Flow.Caps.coded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.coded_iff
/-- info: 'PrimitiveGrowth.Flow.Caps.capped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.capped_iff
/-- info: 'PrimitiveGrowth.Flow.Caps.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.growth
/-- info: 'PrimitiveGrowth.Flow.Caps.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.density
/-- info: 'PrimitiveGrowth.Flow.Caps.quotas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.quotas
/-- info: 'PrimitiveGrowth.Flow.Caps.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.threshold
/-- info: 'PrimitiveGrowth.Flow.Caps.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.exact_iff
/-- info: 'PrimitiveGrowth.Flow.Caps.allowed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.allowed_iff
/-- info: 'PrimitiveGrowth.Flow.Caps.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.root_iff
/-- info: 'PrimitiveGrowth.Flow.Caps.residue_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.residue_threshold
/-- info: 'PrimitiveGrowth.Flow.Caps.width_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.width_sum
/-- info: 'PrimitiveGrowth.Flow.Caps.growing_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.growing_budget
/-- info: 'PrimitiveGrowth.Flow.Caps.growing_residues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.growing_residues
/-- info: 'PrimitiveGrowth.Windows.first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.first_moment
/-- info: 'PrimitiveGrowth.Windows.second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.second_moment
/-- info: 'PrimitiveGrowth.Windows.variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.variance
/-- info: 'PrimitiveGrowth.Windows.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.weighted
/-- info: 'PrimitiveGrowth.Windows.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.increment
/-- info: 'PrimitiveGrowth.Windows.iterate_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.iterate_step
/-- info: 'PrimitiveGrowth.Windows.large_prime_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.large_prime_sum
/-- info: 'PrimitiveGrowth.Windows.thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.thin
/-- info: 'PrimitiveGrowth.Windows.primitive_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Windows.primitive_thin

/-- info: 'PrimitiveGrowth.Flow.Caps.gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.gap_pos
/-- info: 'PrimitiveGrowth.Flow.Caps.binom_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.binom_factor
/-- info: 'PrimitiveGrowth.Flow.Caps.central_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.central_bound
/-- info: 'PrimitiveGrowth.Flow.Caps.gap_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.gap_log
/-- info: 'PrimitiveGrowth.Flow.Caps.log_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.log_error
/-- info: 'PrimitiveGrowth.Flow.Caps.eventually_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.eventually_gap
/-- info: 'PrimitiveGrowth.Flow.Caps.prime_proportion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.prime_proportion
/-- info: 'PrimitiveGrowth.Flow.Caps.group_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.group_indices
/-- info: 'PrimitiveGrowth.Flow.Caps.block_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.block_sum
/-- info: 'PrimitiveGrowth.Flow.Caps.block_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.block_partials
/-- info: 'PrimitiveGrowth.Flow.Caps.grouped_fee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.grouped_fee
/-- info: 'PrimitiveGrowth.Flow.Caps.compare_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.compare_potential
/-- info: 'PrimitiveGrowth.Flow.Caps.second_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.second_room
/-- info: 'PrimitiveGrowth.Flow.Caps.uniform_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.uniform_potential
/-- info: 'PrimitiveGrowth.Flow.Caps.first_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.first_factor
/-- info: 'PrimitiveGrowth.Flow.Caps.linear_guarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.linear_guarantee
/-- info: 'PrimitiveGrowth.Flow.Caps.concentrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.concentrate
/-- info: 'PrimitiveGrowth.Flow.Caps.room_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.room_upper
/-- info: 'PrimitiveGrowth.Flow.Caps.guarantee_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.guarantee_le

/-- info: 'PrimitiveGrowth.Flow.Caps.constant_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.constant_steps
/-- info: 'PrimitiveGrowth.Flow.Caps.flat_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.flat_schedule
/-- info: 'PrimitiveGrowth.Flow.Caps.flat_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.flat_budget
/-- info: 'PrimitiveGrowth.Flow.Caps.hits_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.hits_four
/-- info: 'PrimitiveGrowth.Flow.Caps.flat_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.flat_limit
/-- info: 'PrimitiveGrowth.Flow.Caps.slack_not_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimitiveGrowth.Flow.Caps.slack_not_attained
