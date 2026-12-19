import AdaptCert

/-!
Axiom audit: run `lake env lean AxiomAudit.lean`. Every theorem below must depend only on
Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).
-/

-- Graphical multiplicity core
#print axioms AdaptCert.certify_iff
#print axioms AdaptCert.valid_remove
#print axioms AdaptCert.remove_comm
#print axioms AdaptCert.certified_of_valid
#print axioms AdaptCert.certifyFast_sound
#print axioms AdaptCert.fwer_le
#print axioms AdaptCert.fwer_gaussianPValues

-- Two-stage adaptive designs (Conditional Error Principle & counterexample)
#print axioms AdaptCert.condError_le
#print axioms AdaptCert.combTest_le
#print axioms AdaptCert.naive_retest_prob
#print axioms AdaptCert.naive_retest_inflates

-- Concrete combination tests
#print axioms AdaptCert.jointLaw_eq_prod
#print axioms AdaptCert.invNormal_law
#print axioms AdaptCert.invNormal_exact
#print axioms AdaptCert.invNormal_le
#print axioms AdaptCert.bk_section_le
#print axioms AdaptCert.bauerKoehne_le
#print axioms AdaptCert.bauerKoehne_level

-- p-clud derived from information flow, and its violation
#print axioms AdaptCert.condSuperUniform_of_design
#print axioms AdaptCert.adaptive_design_combTest_le
#print axioms AdaptCert.pipeline_budget
#print axioms AdaptCert.pipeline_not_condSuperUniform
#print axioms AdaptCert.pipeline_inflates

-- Counterexamples in the two-stage kernel framework
#print axioms AdaptCert.unif01_compProd_const
#print axioms AdaptCert.dataDependentWeights_condSuperUniform
#print axioms AdaptCert.dataDependentWeights_budget_fails
#print axioms AdaptCert.dataDependentWeights_inflates
#print axioms AdaptCert.omitClosure_fwer_inflates
#print axioms AdaptCert.bonferroniClosure_fwer_le

-- Adaptive closed testing & adaptive graphical reallocation
#print axioms AdaptCert.closedRejectsSome_subset
#print axioms AdaptCert.adaptive_closed_fwer_le
#print axioms AdaptCert.graph_run_closed
#print axioms AdaptCert.graphW_budget
#print axioms AdaptCert.measurableSet_bonfLocal
#print axioms AdaptCert.rejectsSome_subset_closed
#print axioms AdaptCert.preCondError_lintegral_le
#print axioms AdaptCert.adaptive_graph_fwer_le
#print axioms AdaptCert.adaptive_graph_nonadaptive_fwer_le
#print axioms AdaptCert.graph_fwer_le_prod

-- Protocol DSL: checker specification
#print axioms AdaptCert.ClosureSpec.weights_spec
#print axioms AdaptCert.closureViolations_eq_nil_iff
#print axioms AdaptCert.combViolations_eq_nil_iff
#print axioms AdaptCert.cutoffViolations_eq_nil_iff
#print axioms AdaptCert.flowViolations_eq_nil_iff
#print axioms AdaptCert.checkProtocol_eq_nil_iff
#print axioms AdaptCert.Protocol.flowSeparated_of_flowOk
#print axioms AdaptCert.Protocol.localTest_subset_bonf

-- Protocol soundness over every admitted realization
#print axioms AdaptCert.tail_superUniform
#print axioms AdaptCert.superUniform_ite_one
#print axioms AdaptCert.flow_map_eq
#print axioms AdaptCert.flow_superUniform
#print axioms AdaptCert.InvNormalData.pvalueWith_superUniform
#print axioms AdaptCert.incr_joint_law
#print axioms AdaptCert.InvNormalData.pvalueWith_superUniform_incr
#print axioms AdaptCert.protocol_sound_invNormal
#print axioms AdaptCert.protocol_sound_invNormal_subset
#print axioms AdaptCert.protocol_sound_invNormal_graph
#print axioms AdaptCert.protocol_sound_fisher

-- The checks are necessary: protocols failing exactly one check admit inflating realizations
#print axioms AdaptCert.leakProtocol_check
#print axioms AdaptCert.flow_check_necessary
#print axioms AdaptCert.cutoffProtocol_check
#print axioms AdaptCert.cutoff_check_necessary

-- Rational upper bound on log (Fisher budget check)
#print axioms AdaptCert.log_one_add_le_topsoe
#print axioms AdaptCert.log_two_le_log2Upper
#print axioms AdaptCert.log_le_logUpperK
#print axioms AdaptCert.log_le_logUpper

-- Two-stage group-sequential efficacy stopping, Simes (PRDS), and Dunnett (equicorrelated)
#print axioms AdaptCert.GroupSeq.gs_prob_le_gsUpperBound
#print axioms AdaptCert.invNormal_gs_le
#print axioms AdaptCert.protocol_sound_invNormal_gs
#print axioms AdaptCert.protocol_sound_invNormal_gs_coPrimary
#print axioms AdaptCert.simes_le
#print axioms AdaptCert.adaptive_simes_closed_fwer_le
#print axioms AdaptCert.protocol_sound_invNormal_simes
#print axioms AdaptCert.Dunnett.dunnett_integral_le_upper
#print axioms AdaptCert.adaptive_dunnett_closed_fwer_le
#print axioms AdaptCert.protocol_sound_invNormal_dunnett
