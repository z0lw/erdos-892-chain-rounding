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
