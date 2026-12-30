# Which file belongs to which mission

Every theorem has a statement file `Theorems/Thm_<name>.lean` (ending in `sorry`, as the platform stores
statements) and a proof file `Solutions/Sol_<name>.lean` (self-contained; it imports only definition files
and the statement files of the theorems it cites, and names its theorem `solution`).

## Longest properly coloured path (19 theorems)

Definitions: `Def_RhoMin_Defs`, `Def_RhoMin_Dir`, `Def_RhoMin_Every`, `Def_RhoMin_Gadget`, `Def_RhoMin_Orient`, `Def_RhoMin_Piece`, `Def_RhoMin_Split`.

Theorems: `RhoMin_T_bounds`, `RhoMin_alt_to_arc`, `RhoMin_arc_cases`, `RhoMin_chain2_bounds`, `RhoMin_chainL`, `RhoMin_chainM`, `RhoMin_chainR`, `RhoMin_claimA`, `RhoMin_claimB`, `RhoMin_endp`, `RhoMin_every_n`, `RhoMin_inside`, `RhoMin_isChain_of_fits`, `RhoMin_lower_bound`, `RhoMin_pass`, `RhoMin_reach`, `RhoMin_rhoMin_log_bounds`, `RhoMin_rho_le_of_bound`, `RhoMin_upper_bound14`.

## Slow graph bootstrap percolation I: Cycles (172 theorems)

Definitions: `Def_Cycbp_Basic`, `Def_Cycbp_ChordA`, `Def_Cycbp_ChordBase`, `Def_Cycbp_ChordE`, `Def_Cycbp_ChordP`, `Def_Cycbp_CyclePend`, `Def_Cycbp_Extract`, `Def_Cycbp_Far`, `Def_Cycbp_LemmaC`, `Def_Cycbp_PathFn`, `Def_Cycbp_PathRound`, `Def_Cycbp_Sylvester`, `Def_FMS1_Even_Lower_Ell`, `Def_FMS1_Even_Lower_Inv`, `Def_FMS1_Even_Lower_PD`, `Def_FMS1_Even_Lower_Present`, `Def_FMS1_Even_Lower_StepOdd`, `Def_FMS1_Even_RE`, `Def_FMS1_Even_Upper_NonBip_Fold`, `Def_FMS1_Even_Upper_NonBip_MidPath`, `Def_FMS1_Even_Upper_NonBip_RepSum`, `Def_FMS1_HProcess`, `Def_FMS1_MaxRunningTime`, `Def_FMS1_RunningTime`, `Def_FMS1_StepBridge`.

These definition files are shared with the two $C_k$ missions below.

Theorems: `Cycbp_A_inner`, `Cycbp_Arc_finish`, `Cycbp_Arc_one_three`, `Cycbp_Bip_one`, `Cycbp_C0a`, `Cycbp_C0b`, `Cycbp_Cl_one_two`, `Cycbp_E1`, `Cycbp_EvPath_PP2_of_S2_e`, `Cycbp_EvPath_PP_of_inSig_e`, `Cycbp_EvPath_block_small_e`, `Cycbp_EvPath_block_sum_e`, `Cycbp_EvPath_path_S0_II_e`, `Cycbp_EvPath_path_S0_I_e`, `Cycbp_EvPath_path_up_e`, `Cycbp_FoldWalk_card_arms`, `Cycbp_FoldWalk_long_chain`, `Cycbp_FoldWalk_longwalk`, `Cycbp_FoldWalk_midedge`, `Cycbp_FoldWalk_midpath`, `Cycbp_FoldWalk_midwalk`, `Cycbp_IsPathFn_append_closedOdd`, `Cycbp_IsPathFn_hasKPath`, `Cycbp_IsPathFn_interior`, `Cycbp_JJ_blocks`, `Cycbp_Jg_sig_adj`, `Cycbp_K1lt`, `Cycbp_K3`, `Cycbp_K_arc`, `Cycbp_MidEdgeAux_step_path`, `Cycbp_MidPathAux_adj_arm`, `Cycbp_MidPathAux_path_of_arms`, `Cycbp_MinOddWalk_rep_odd`, `Cycbp_MinOddWalk_rep_sum`, `Cycbp_PP1_adj`, `Cycbp_PP2_of_S2`, `Cycbp_PP_adj_of_inSig_even`, `Cycbp_PP_of_inSig`, `Cycbp_PP_rev`, `Cycbp_PP_top_iff`, `Cycbp_P_inner`, `Cycbp_RepSumAux_rep_sum_lt`, `Cycbp_S2_of_group`, `Cycbp_ShortAux_path_from`, `Cycbp_ShortAux_walk_reach`, `Cycbp_adj_of_oddWalk_cycle`, `Cycbp_adj_of_short_oddWalk`, `Cycbp_adj_rE_bip`, `Cycbp_adj_rE_nonbip`, `Cycbp_adj_seg`, `Cycbp_adj_skip`, `Cycbp_block_small`, `Cycbp_block_sum`, `Cycbp_bridge_up4`, `Cycbp_bval_adj`, `Cycbp_bval_inj`, `Cycbp_bval_last`, `Cycbp_card_minus_two`, `Cycbp_caseA`, `Cycbp_caseB`, `Cycbp_caseC`, `Cycbp_caseC5`, `Cycbp_chord_step`, `Cycbp_clog_le_runTime_three_pathGraph`, `Cycbp_close_pairs`, `Cycbp_closed_path_adj_mod`, `Cycbp_closed_path_adj_mod_aux`, `Cycbp_closed_path_adj_odd`, `Cycbp_comp_lift`, `Cycbp_cross_path`, `Cycbp_cv_succ_cases`, `Cycbp_cyc_nbrs`, `Cycbp_cycle_path_ends`, `Cycbp_distribute`, `Cycbp_ellE_arith`, `Cycbp_emod_inj`, `Cycbp_exists_foldWalk`, `Cycbp_exists_odd_walkFn`, `Cycbp_exists_rE_le_runTime`, `Cycbp_exists_walk_fn`, `Cycbp_extract`, `Cycbp_extract_case1`, `Cycbp_extract_case2`, `Cycbp_farBip_T_le_rE`, `Cycbp_far_pairs`, `Cycbp_final_arith`, `Cycbp_finset_enum`, `Cycbp_half`, `Cycbp_hasKPath_map_iff`, `Cycbp_inSig_iff_closure`, `Cycbp_inSig_of_even_gt`, `Cycbp_inSig_of_gt_even`, `Cycbp_k3_adj_of_walk`, `Cycbp_k3_path_adj_le`, `Cycbp_k3_path_adj_of_le`, `Cycbp_landing_of_walk`, `Cycbp_linv_mono`, `Cycbp_linv_step_even`, `Cycbp_linv_step_odd`, `Cycbp_linv_step_odd_one`, `Cycbp_lol_forced`, `Cycbp_lol_mid`, `Cycbp_lol_path_end`, `Cycbp_lol_percolates`, `Cycbp_lol_slow_pair`, `Cycbp_mv_bridge_down`, `Cycbp_mv_bridge_up`, `Cycbp_mv_chord_down_prime`, `Cycbp_mv_chord_up_prime`, `Cycbp_mv_land_minus`, `Cycbp_mv_land_plus`, `Cycbp_mv_two_down`, `Cycbp_mv_two_up`, `Cycbp_nbr_push`, `Cycbp_nonBip_T_le_rE`, `Cycbp_not_inSig_Fp`, `Cycbp_orderk_le`, `Cycbp_orientQ`, `Cycbp_pathGraph_kpath_ends`, `Cycbp_pathGraph_map_rev`, `Cycbp_path_S0_I`, `Cycbp_path_S0_II`, `Cycbp_path_up`, `Cycbp_pd_absent`, `Cycbp_pd_final_adj`, `Cycbp_pd_kpath_ends`, `Cycbp_pd_linv`, `Cycbp_pd_round1`, `Cycbp_pd_runTime_ge`, `Cycbp_proc_coloring`, `Cycbp_rE_eq_ceil_logb`, `Cycbp_runTime_le_choose`, `Cycbp_runTime_le_rE`, `Cycbp_runTime_three_le`, `Cycbp_short_k`, `Cycbp_short_odd`, `Cycbp_signed_diff`, `Cycbp_stable_adj_of_oddWalk`, `Cycbp_stable_bip`, `Cycbp_stable_clique_half`, `Cycbp_stable_cyc_cross`, `Cycbp_stable_off_adj_cyc`, `Cycbp_stable_off_cross`, `Cycbp_stable_two`, `Cycbp_stepA`, `Cycbp_stepA_last`, `Cycbp_stepE`, `Cycbp_stepF`, `Cycbp_stepK_cl`, `Cycbp_stepK_top`, `Cycbp_stepL`, `Cycbp_stepP`, `Cycbp_stepP_hub`, `Cycbp_step_adj_blocks`, `Cycbp_step_map`, `Cycbp_step_top_of_square`, `Cycbp_tau_path`, `Cycbp_topath`, `Cycbp_upper`, `Cycbp_walk`, `Cycbp_walk_between`, `Cycbp_zig_closedOdd`, `FMS1_StepBridge_copyCount_lt_iff`, `FMS1_StepBridge_copy_of_hasKPath`, `FMS1_StepBridge_hasKPath_of_iso`, `FMS1_StepBridge_pathAround`, `FMS1_hStep_cycleGraph_eq_step`, `FMS1_maxRunningTime_cycleGraph`, `FMS1_maxRunningTime_cycleGraph_eq_maxRunTime`, `FMS1_maxRunningTime_cycleGraph_even`, `FMS1_maxRunningTime_cycleGraph_odd5`, `FMS1_maxRunningTime_cycleGraph_three`.

## $C_k$-process, odd $k$ (13 new theorems)

The mission also refers to 18 theorems of the previous list.

Theorems: `Cycbp_proc_le_proc`, `Cycbp_chord_theorem`, `Cycbp_twostep`, `Cycbp_not_inSig_F`, `Cycbp_inSig_of_gt`, `Cycbp_PP_adj_iff`, `Cycbp_short_even`, `Cycbp_reach_proc`, `Cycbp_lemmaC`, `Cycbp_maxRunTime_ge`, `Cycbp_main`, `Cycbp_main_logb`, `Cycbp_maxRunTime_of_lt`.

## $C_k$-process, even $k \ge 6$ (17 theorems)

Theorems: `Cycbp_chord_theorem_even`, `Cycbp_chord_bip`, `Cycbp_orderk_le_even`, `Cycbp_maxRunTime_ge_half`, `Cycbp_exists_rE_le_runTime_even`, `Cycbp_maxRunTime_ge_even`, `Cycbp_proc_succ_eq_top_of_sides`, `Cycbp_adj_of_odd_path`, `Cycbp_k6_dist3`, `Cycbp_close_pairs_even`, `Cycbp_bounded_host_even`, `Cycbp_bip_host_even`, `Cycbp_short_oddWalk_even`, `Cycbp_nonbip_host_even`, `Cycbp_upper_even_all`, `Cycbp_main_even`, `Cycbp_main_even_logb`.

## $C_4$-process (15 theorems)

Definitions used: `Def_Cycbp_Basic`, `Def_Cycbp_PathFn`, `Def_FMS1_Even_RE`, `Def_FMS1_Even_Upper_NonBip_Fold` (all from the list of *Slow graph bootstrap percolation I*).

Theorems: `Cycbp_adj_of_odd_path_four`, `Cycbp_exists_odd_walk_of_proc_adj`, `Cycbp_k41_four`, `Cycbp_exists_foldWalk_of_odd_walk`, `Cycbp_adj_of_oddWalk_four`, `Cycbp_bip_host_four`, `Cycbp_runTime_four_le_card`, `Cycbp_nonbip_four_top`, `Cycbp_runTime_le_one_of_card_four`, `Cycbp_upper_four`, `Cycbp_lower_four`, `Cycbp_maxRunTime_four_four`, `Cycbp_main_four`, `Cycbp_main_four_clog`, `Cycbp_main_four_logb`.

## Properly coloured paths, $k \ge 3$ Hamiltonian paths (13 theorems)

Definitions: `Def_RhoMinK_Basic`, `Def_RhoMinK_Block`, `Def_RhoMinK_Door`. The proof of the floor also uses `Def_RhoMin_Defs` and the theorem `RhoMin_lower_bound` from *Longest properly coloured path*.

Theorems: `RhoMinK_series_bounds`, `RhoMinK_subst_door_bounds`, `RhoMinK_subst_nest_bounds`, `RhoMinK_phi_inner_slot`, `RhoMinK_G3_phi`, `RhoMinK_phi_isDoor`, `RhoMinK_doorK_isDoor`, `RhoMinK_inT_bounds`, `RhoMinK_rhoMinK_le_of_rhoLe`, `RhoMinK_rhoMinK_mul_le_of_pow_lt`, `RhoMinK_add_one_le_two_pow_rhoMinK`, `RhoMinK_clog_le_rhoMinK`, `RhoMinK_rhoMinK_le_logb`.

## $k$-means on a line (9 theorems)

Definitions: `Def_KMeansLine_Barrier`, `Def_KMeansLine_Changes`, `Def_KMeansLine_Crossing`, `Def_KMeansLine_Mean`, `Def_KMeansLine_Run`, `Def_KMeansLine_State`, `Def_KMeansLine_Step`, `Def_KMeansLine_V`.

Theorems: `KMeansLine_lem_1`, `KMeansLine_lem_2`, `KMeansLine_lem_3`, `KMeansLine_lem_S`, `KMeansLine_lem_W`, `KMeansLine_lem_step`, `KMeansLine_thm_count`, `KMeansLine_thm_k2`, `KMeansLine_thm_main`.

## Dijkstra's three-state ring (8 theorems)

Definitions: `Def_DijkstraThree_Conj`, `Def_DijkstraThree_Exact`, `Def_DijkstraThree_Legit`, `Def_DijkstraThree_Ring`, `Def_DijkstraThree_Run`, `Def_DijkstraThree_Worst`.

Theorems: `DijkstraThree_Up_up_small_pot`, `DijkstraThree_Up_up_small_tab`, `DijkstraThree_thm_conj_false`, `DijkstraThree_thm_exact`, `DijkstraThree_thm_lower`, `DijkstraThree_thm_run25`, `DijkstraThree_thm_upper_large`, `DijkstraThree_thm_upper_small`.

## Tree bootstrap percolation: every caterpillar on t vertices stops within t − 1 rounds when n ≥ 2t (4 theorems)

Definitions: `Def_EveryCaterpillar_Caterpillar`, `Def_EveryCaterpillar_Conj1`, `Def_EveryCaterpillar_S12`. The proofs also use `Def_Cycbp_Basic`, `Def_Cycbp_PathFn`, `Def_FMS1_HProcess`, `Def_FMS1_MaxRunningTime`, `Def_FMS1_RunningTime`, `Thm_FMS1_StepBridge_copyCount_lt_iff` from earlier missions.

Theorems: `EveryCaterpillar_cor_caterpillar`, `EveryCaterpillar_lem_s12`, `EveryCaterpillar_lem_star`, `EveryCaterpillar_thm_main`.

## Lower bound for graphs without rainbow cycles: constant 1/log2(3) (4 theorems)

Definitions: `Def_PerryRainbow_Basic`, `Def_PerryRainbow_Tower`, `Def_RainbowExample_C0`, `Def_RainbowExample_TowerWalk`.

Theorems: `RainbowExample_lem_nowalk`, `RainbowExample_thm_eighteen`, `RainbowExample_thm_main`, `RainbowExample_thm_towers`.

## Directed Hamiltonian cycles in Cayley digraphs of nilpotent groups whose primes exceed their number (13 theorems)

Definitions: `Def_NilpotentDirectedCycles_Cayley`, `Def_NilpotentDirectedCycles_FrattiniQuot`, `Def_NilpotentDirectedCycles_Gamma`, `Def_NilpotentDirectedCycles_HamCycle`, `Def_NilpotentDirectedCycles_Layered`, `Def_NilpotentDirectedCycles_Lift`, `Def_NilpotentDirectedCycles_Reserved`, `Def_NilpotentDirectedCycles_Rich`.

Theorems: `NilpotentDirectedCycles_cor_7`, `NilpotentDirectedCycles_lem_1`, `NilpotentDirectedCycles_lem_2`, `NilpotentDirectedCycles_lem_P`, `NilpotentDirectedCycles_lem_conn`, `NilpotentDirectedCycles_lem_copies`, `NilpotentDirectedCycles_lem_coset`, `NilpotentDirectedCycles_lem_differences`, `NilpotentDirectedCycles_lem_pgroup`, `NilpotentDirectedCycles_lem_singleton`, `NilpotentDirectedCycles_prop_6`, `NilpotentDirectedCycles_thm_5`, `NilpotentDirectedCycles_thm_main`.
