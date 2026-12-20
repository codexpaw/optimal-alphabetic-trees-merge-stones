import KaryAlphabetic.V6.Steps

/-! Axiom audit for the solver and its work bounds. -/

-- Valley and general paths
#print axioms KaryAlphabetic.V6.Valley.greedy
#print axioms KaryAlphabetic.V6.Valley.huffman_ok
#print axioms KaryAlphabetic.V6.Valley.huffman_work
#print axioms KaryAlphabetic.V6.Valley.ordered_tree
#print axioms KaryAlphabetic.V6.Valley.quick_complete
#print axioms KaryAlphabetic.V6.Valley.quick_correct
#print axioms KaryAlphabetic.V6.solveV6_eq_general
#print axioms KaryAlphabetic.V6.solveGeneral_correct

-- End-to-end executable O_k(n log n) V6 solver correctness
#print axioms KaryAlphabetic.V6.solveV6_correct
#print axioms KaryAlphabetic.V6.solveV6_none
#print axioms KaryAlphabetic.V6.solveV6_length
#print axioms KaryAlphabetic.V6.evalV6Tree_exact
#print axioms KaryAlphabetic.V6.buildCTree_valid

-- Linear-time array tables, bucket-sort lower hull, two-pointer sweep, convex convolution, and forced fill
#print axioms KaryAlphabetic.V6.bucketLowerHull_chain
#print axioms KaryAlphabetic.V6.bucketLowerHull_subset
#print axioms KaryAlphabetic.V6.bucketLowerHull_dominates
#print axioms KaryAlphabetic.V6.sweepHull_get
#print axioms KaryAlphabetic.V6.convStepH_spec
#print axioms KaryAlphabetic.V6.fastFinish_clean
#print axioms KaryAlphabetic.V6.fastFillForced_clean

-- Hull, Minkowski sum, transfer summary, and batch interpolation exactness
#print axioms KaryAlphabetic.V6.lowerHull_dominates
#print axioms KaryAlphabetic.V6.minkGo_compose_dominates
#print axioms KaryAlphabetic.V6.interpHull_exact
#print axioms KaryAlphabetic.V6.leafSummary_valid
#print axioms KaryAlphabetic.V6.composeSummary_valid
#print axioms KaryAlphabetic.V6.pureSummary_valid
#print axioms KaryAlphabetic.V6.batchTable_exact
#print axioms KaryAlphabetic.V6.chunkExponent_fits

-- Global O_k(n log n) work, O(n) Cartesian build, Section 6.2 prefix budget, & O(n) live-space bounds
#print axioms KaryAlphabetic.V6.buildCTree_pops_eq
#print axioms KaryAlphabetic.V6.ratio_step_bound
#print axioms KaryAlphabetic.V6.validChain_to_potential_valid
#print axioms KaryAlphabetic.V6.chunks_potential_bound
#print axioms KaryAlphabetic.V6.chunks_potential_total
#print axioms KaryAlphabetic.V6.chunks_weight_linear
#print axioms KaryAlphabetic.V6.split3_work_bound
#print axioms KaryAlphabetic.V6.chainInnerWork_bound
#print axioms KaryAlphabetic.V6.chainOuterWork_bound
#print axioms KaryAlphabetic.V6.evalChunksBudget_bound
#print axioms KaryAlphabetic.V6.global_hld_work_bound
#print axioms KaryAlphabetic.V6.global_v6_split3_work_bound
#print axioms KaryAlphabetic.V6.live_space_linear
#print axioms KaryAlphabetic.V6.v6_tree_work_nlogn
#print axioms KaryAlphabetic.V6.v6_total_work_nlogn
#print axioms KaryAlphabetic.V6.v6_live_space_linear

-- Executable projections, iteration counts, fuel and bucket spans
#print axioms KaryAlphabetic.V6.Steps.mink_spec
#print axioms KaryAlphabetic.V6.Steps.bucket_spec
#print axioms KaryAlphabetic.V6.Steps.sweep_spec
#print axioms KaryAlphabetic.V6.Steps.finish_spec
#print axioms KaryAlphabetic.V6.Steps.route_bucket
#print axioms KaryAlphabetic.V6.Steps.summary_span
