import Erdos892

/- Run with lake env lean Check.lean. Any change in the expected
   foundational dependencies fails the guard for that theorem. -/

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
