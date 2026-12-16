import CbsLean
import Lean

/-!
# CBS-Lean v1.5.0-slope-mixed Axiom & Disambiguation Audit (xcheck.lean)

Verifies:
1. Non-destructive Macaulay.Phi / CbMax.Phi disambiguation (CbMax.Phi,
   Macaulay.Phi, NestedChains.Phi_le_sum_prefix).
2. #print axioms on all 591 public theorems (plus 
egModEquiv, 592 checks total)
   across the 10 v1.3.0-v1.5.0 modules:
   CbsLean.MacaulayDeficits (MacaulayDeficits, 46 theorems),
   CbsLean.TailDom (TailDominatedTrees, 161 theorems),
   CbsLean.VWEulerian (VWCarryEulerian, 19 theorems + 
egModEquiv),
   CbsLean.OpenProb1 (OpenProb1, 112 theorems),
   CbsLean.OpenProb1Bridge (OpenProb1Bridge, 55 theorems),
   CbsLean.OpenProb1Asymp (OpenProb1Asymp, 56 theorems),
   CbsLean.OpenProb1Sharp (OpenProb1Sharp, 15 theorems),
   CbsLean.OpenProb1BandConst (OpenProb1BandConst, 23 theorems),
   CbsLean.OpenProb1SlopeTheory (OpenProb1SlopeTheory, 58 theorems), and
   CbsLean.OpenProb1MixedWords (OpenProb1MixedWords, 46 theorems).
3. Full Lean.collectAxioms environment scan across every CbsLean.* declaration
   confirming sorryAx = 0, Lean.ofReduceBool = 0, Lean.trustCompiler = 0,
   and custom xiom = 0.
-/

open CbsLean.Macaulay hiding Phi

#check @CbsLean.CbMax.Phi
#check @CbsLean.Macaulay.Phi
#check @CbsLean.NestedChains.Phi_le_sum_prefix

-- CbsLean.MacaulayDeficits (46 public theorems)
#print axioms CbsLean.MacaulayDeficits.boxSize_one
#print axioms CbsLean.MacaulayDeficits.boxSize_zero_right
#print axioms CbsLean.MacaulayDeficits.boxSize_eq_symm
#print axioms CbsLean.MacaulayDeficits.boxSize_succ_eq_sum
#print axioms CbsLean.MacaulayDeficits.sum_Icc_choose_eq
#print axioms CbsLean.MacaulayDeficits.up_one_add
#print axioms CbsLean.MacaulayDeficits.up_add
#print axioms CbsLean.MacaulayDeficits.low_subadd
#print axioms CbsLean.MacaulayDeficits.S_superadd
#print axioms CbsLean.MacaulayDeficits.kk_superadd
#print axioms CbsLean.MacaulayDeficits.up_antitone_deg
#print axioms CbsLean.MacaulayDeficits.low_mono_deg
#print axioms CbsLean.MacaulayDeficits.S_antitone_deg
#print axioms CbsLean.MacaulayDeficits.kk_eq_zero_of_le
#print axioms CbsLean.MacaulayDeficits.up_choose_sub_one
#print axioms CbsLean.MacaulayDeficits.up_choose_sub_one_self
#print axioms CbsLean.MacaulayDeficits.lemmaM
#print axioms CbsLean.MacaulayDeficits.phi_le_largeBox_step
#print axioms CbsLean.MacaulayDeficits.phi_le_largeBox
#print axioms CbsLean.MacaulayDeficits.phi_le_largeBox_kk
#print axioms CbsLean.MacaulayDeficits.kappaSet_zero_left
#print axioms CbsLean.MacaulayDeficits.kappaSet_zero_right
#print axioms CbsLean.MacaulayDeficits.kappaSet_one
#print axioms CbsLean.MacaulayDeficits.kappaSet_split
#print axioms CbsLean.MacaulayDeficits.kappaSet_choose
#print axioms CbsLean.MacaulayDeficits.add_kappaSet_lt_choose
#print axioms CbsLean.MacaulayDeficits.S_add_kappaSet
#print axioms CbsLean.MacaulayDeficits.S_add_kappaSet_sub_one
#print axioms CbsLean.MacaulayDeficits.le_S_iff_add_kappaSet
#print axioms CbsLean.MacaulayDeficits.kappaSet_mono
#print axioms CbsLean.MacaulayDeficits.kappaSet_mono_deg
#print axioms CbsLean.MacaulayDeficits.kappaSet_subadd
#print axioms CbsLean.MacaulayDeficits.deficit_duality_aux
#print axioms CbsLean.MacaulayDeficits.deficit_duality
#print axioms CbsLean.MacaulayDeficits.le_choose_add_one
#print axioms CbsLean.MacaulayDeficits.kappaSet_peel
#print axioms CbsLean.MacaulayDeficits.box_min_le_d1
#print axioms CbsLean.MacaulayDeficits.box_min_le_d2
#print axioms CbsLean.MacaulayDeficits.box_min_le
#print axioms CbsLean.MacaulayDeficits.canonicalBoxSeq_zero_n
#print axioms CbsLean.MacaulayDeficits.canonicalBoxSeq_spec
#print axioms CbsLean.MacaulayDeficits.box_min_witness
#print axioms CbsLean.MacaulayDeficits.prefixPacked_comparable
#print axioms CbsLean.MacaulayDeficits.sum_max_eq_max_sum_of_comparable
#print axioms CbsLean.MacaulayDeficits.phi_peel_of_box
#print axioms CbsLean.MacaulayDeficits.phi_subadditive_peel

-- CbsLean.TailDominatedTrees (161 public theorems)
#print axioms CbsLean.TailDom.levelCount_zero
#print axioms CbsLean.TailDom.levelCount_node_succ
#print axioms CbsLean.TailDom.levelCount_tailTree_succ
#print axioms CbsLean.TailDom.levelCount_trunc
#print axioms CbsLean.TailDom.truncTree_tailTree
#print axioms CbsLean.TailDom.leftSubList_iff_bool
#print axioms CbsLean.TailDom.leftSub_iff_bool
#print axioms CbsLean.TailDom.leftSubList_refl
#print axioms CbsLean.TailDom.leftSub_refl
#print axioms CbsLean.TailDom.leftSubList_trans
#print axioms CbsLean.TailDom.leftSub_trans
#print axioms CbsLean.TailDom.leftSubList_tail
#print axioms CbsLean.TailDom.leftSub_tailTree_right
#print axioms CbsLean.TailDom.sum_map_one
#print axioms CbsLean.TailDom.leftSub_levelCount
#print axioms CbsLean.TailDom.leftSub_rootRoom
#print axioms CbsLean.TailDom.leftSub_trunc
#print axioms CbsLean.TailDom.allTree_iff_mem
#print axioms CbsLean.TailDom.allTree_iff_bool
#print axioms CbsLean.TailDom.adjLeftSub_iff_bool
#print axioms CbsLean.TailDom.isTD_iff_bool
#print axioms CbsLean.TailDom.isTD_tailTree
#print axioms CbsLean.TailDom.isTD_tailTree_leftSub
#print axioms CbsLean.TailDom.isTD_pos_levelCount
#print axioms CbsLean.TailDom.leftSub_mono_depth
#print axioms CbsLean.TailDom.adjLeftSub_mono_depth
#print axioms CbsLean.TailDom.leftSub_trunc_left
#print axioms CbsLean.TailDom.leftSub_trunc_right
#print axioms CbsLean.TailDom.adjLeftSub_map_trunc
#print axioms CbsLean.TailDom.isTD_trunc
#print axioms CbsLean.TailDom.hasRoomCond_one_of_td2
#print axioms CbsLean.TailDom.isTD_hasRoomCond
#print axioms CbsLean.TailDom.leftSubList_take
#print axioms CbsLean.TailDom.allTree_take
#print axioms CbsLean.TailDom.adjLeftSub_take
#print axioms CbsLean.TailDom.tailTree_pruneBottom_one
#print axioms CbsLean.TailDom.prune_all_none_of_td_head_none
#print axioms CbsLean.TailDom.td_prune_bundle
#print axioms CbsLean.TailDom.td_prune
#print axioms CbsLean.TailDom.leftSub_prune
#print axioms CbsLean.TailDom.pruneBottom_one_eq_some
#print axioms CbsLean.TailDom.pruneCount_one_eq
#print axioms CbsLean.TailDom.pruneCount_succ
#print axioms CbsLean.TailDom.pruneBottom_isSome_le_levelCount
#print axioms CbsLean.TailDom.list_sum_map_sub
#print axioms CbsLean.TailDom.pruneCount_diff
#print axioms CbsLean.TailDom.sum_range_sub
#print axioms CbsLean.TailDom.sum_list_map_finset
#print axioms CbsLean.TailDom.sum_pruneCount_le_levelCount
#print axioms CbsLean.TailDom.telescope_antitone_Icc
#print axioms CbsLean.TailDom.growth_of_td_and_R
#print axioms CbsLean.TailDom.td_growth
#print axioms CbsLean.TailDom.levelCount_pathTree
#print axioms CbsLean.TailDom.levelCount_augmentPlus
#print axioms CbsLean.TailDom.leftSub_pathTree_augmentPlus
#print axioms CbsLean.TailDom.tailTree_augmentPlus
#print axioms CbsLean.TailDom.leftSub_augmentPlus
#print axioms CbsLean.TailDom.adjLeftSub_zero
#print axioms CbsLean.TailDom.adjLeftSub_augmentPlus
#print axioms CbsLean.TailDom.augmentPlus_isTD
#print axioms CbsLean.TailDom.cumul_growth_of_td
#print axioms CbsLean.TailDom.cb_maximality_of_td
#print axioms CbsLean.TailDom.pairwise_le_map_add
#print axioms CbsLean.TailDom.pairwise_le_map_sub
#print axioms CbsLean.TailDom.pairwise_le_cons_add
#print axioms CbsLean.TailDom.getD_map_add
#print axioms CbsLean.TailDom.set_map_add
#print axioms CbsLean.TailDom.inWh_shift_drop
#print axioms CbsLean.TailDom.mem_downsetOfTree_iff_inWh
#print axioms CbsLean.TailDom.mem_downsetOfTree_tailTree_iff
#print axioms CbsLean.TailDom.leftSubList_getD
#print axioms CbsLean.TailDom.leftSub_subset_downsetOfTree
#print axioms CbsLean.TailDom.downsetOfTree_nonempty
#print axioms CbsLean.TailDom.adjLeftSub_getD
#print axioms CbsLean.TailDom.downsetOfTree_isWhDownset
#print axioms CbsLean.TailDom.sum_set_dec
#print axioms CbsLean.TailDom.exists_min_replicate_zero
#print axioms CbsLean.TailDom.head_drop_mem
#print axioms CbsLean.TailDom.mem_list_set
#print axioms CbsLean.TailDom.list_map_id_of_mem
#print axioms CbsLean.TailDom.map_sub_set
#print axioms CbsLean.TailDom.childSlice_isWhDownset
#print axioms CbsLean.TailDom.childSlice_nonempty
#print axioms CbsLean.TailDom.leftSubList_iff_getElem
#print axioms CbsLean.TailDom.adjLeftSub_iff_getElem
#print axioms CbsLean.TailDom.childSlice_mono
#print axioms CbsLean.TailDom.treeOfDownset_mono
#print axioms CbsLean.TailDom.shiftDown_isWhDownset
#print axioms CbsLean.TailDom.tailTree_treeOfDownset_eq_shiftDown
#print axioms CbsLean.TailDom.downsetOfTree_treeOfDownset
#print axioms CbsLean.TailDom.levelCount_eq_card_prefixSet
#print axioms CbsLean.TailDom.treeOfDownset_isTD
#print axioms CbsLean.TailDom.sum_range_add_choose
#print axioms CbsLean.TailDom.colexList_length
#print axioms CbsLean.TailDom.pairwise_append_singleton
#print axioms CbsLean.TailDom.mem_colexList_iff
#print axioms CbsLean.TailDom.colexList_nodup
#print axioms CbsLean.TailDom.le_choose_add
#print axioms CbsLean.TailDom.colexList_prefix_mono
#print axioms CbsLean.TailDom.colexList_take_eq
#print axioms CbsLean.TailDom.mem_boxW_iff
#print axioms CbsLean.TailDom.card_boxW
#print axioms CbsLean.TailDom.sum_boxW_one_add_head
#print axioms CbsLean.TailDom.colexInit_sum_one_add_head
#print axioms CbsLean.TailDom.colexLt_irrefl
#print axioms CbsLean.TailDom.colexLt_trans
#print axioms CbsLean.TailDom.colexLt_append_singleton
#print axioms CbsLean.TailDom.colexLt_set_drop
#print axioms CbsLean.TailDom.pairwise_map_append_singleton
#print axioms CbsLean.TailDom.colexList_pairwise_lt
#print axioms CbsLean.TailDom.colexInit_take_isWhDownset
#print axioms CbsLean.TailDom.colexInit_isWhDownset
#print axioms CbsLean.TailDom.list_flatMap_congr
#print axioms CbsLean.TailDom.list_flatMap_flatMap
#print axioms CbsLean.TailDom.colexList_succ_eq_flatMap_cons
#print axioms CbsLean.TailDom.length_flatMap_range_head
#print axioms CbsLean.TailDom.revComp_involutive
#print axioms CbsLean.TailDom.revComp_mem_boxW
#print axioms CbsLean.TailDom.revComp_set_drop
#print axioms CbsLean.TailDom.revComp_complement_isWhDownset
#print axioms CbsLean.TailDom.getLastD_append_singleton
#print axioms CbsLean.TailDom.td_witness_of_Phi_band
#print axioms CbsLean.TailDom.td_min_eq_Phi
#print axioms CbsLean.TailDom.threshold_exceeds
#print axioms CbsLean.TailDom.lt_thresholdCount_iff
#print axioms CbsLean.TailDom.wAdj_pos
#print axioms CbsLean.TailDom.wAdj_mono
#print axioms CbsLean.TailDom.wAdj_eq
#print axioms CbsLean.TailDom.thresholdSubtree_mono
#print axioms CbsLean.TailDom.thresholdSubtree_isTD
#print axioms CbsLean.TailDom.thresholdTree_isTD
#print axioms CbsLean.TailDom.threshold_growth
#print axioms CbsLean.TailDom.fw_growth
#print axioms CbsLean.TailDom.embedList_iff_bool
#print axioms CbsLean.TailDom.embedTree_iff_bool
#print axioms CbsLean.TailDom.adjEmbed_iff_bool
#print axioms CbsLean.TailDom.dropEmbed_iff_bool
#print axioms CbsLean.TailDom.isClassG_iff_bool
#print axioms CbsLean.TailDom.dropLevelLe_iff_bool
#print axioms CbsLean.TailDom.isClassN_iff_bool
#print axioms CbsLean.TailDom.leftSub_impl_embedTree
#print axioms CbsLean.TailDom.isTD_drop
#print axioms CbsLean.TailDom.td_trunc_leftSub_head
#print axioms CbsLean.TailDom.td_subset_classG
#print axioms CbsLean.TailDom.sum_map_eraseIdx
#print axioms CbsLean.TailDom.embedList_sum_le
#print axioms CbsLean.TailDom.embedTree_levelCount
#print axioms CbsLean.TailDom.classG_subset_classN
#print axioms CbsLean.TailDom.muAux_length
#print axioms CbsLean.TailDom.muAux_getD_le
#print axioms CbsLean.TailDom.foldl_min_le_init
#print axioms CbsLean.TailDom.foldl_min_le_mem
#print axioms CbsLean.TailDom.le_foldl_min
#print axioms CbsLean.TailDom.mu_succ_le
#print axioms CbsLean.TailDom.le_mu_succ
#print axioms CbsLean.TailDom.isClassN_pos_levelCount
#print axioms CbsLean.TailDom.isClassN_tail
#print axioms CbsLean.TailDom.reduction_F
#print axioms CbsLean.TailDom.mu_eq_Phi
#print axioms CbsLean.TailDom.classN_growth
#print axioms CbsLean.TailDom.strict_hierarchy_witnesses

-- CbsLean.VWCarryEulerian (19 public theorems + 1 equiv)
#print axioms CbsLean.VWEulerian.forall_pos_of_fin_pos
#print axioms CbsLean.VWEulerian.negMod_lt
#print axioms CbsLean.VWEulerian.negMod_add_mod
#print axioms CbsLean.VWEulerian.closedExponent_mul_add_negMod
#print axioms CbsLean.VWEulerian.negMod_eq_int_emod_toNat
#print axioms CbsLean.VWEulerian.negMod_eq_of_add_mod_zero
#print axioms CbsLean.VWEulerian.ceilScaled_add_div_negMod
#print axioms CbsLean.VWEulerian.negModMap_mem_digitBox
#print axioms CbsLean.VWEulerian.invNegModMap_mem_digitBox
#print axioms CbsLean.VWEulerian.invNegModMap_negModMap
#print axioms CbsLean.VWEulerian.negModMap_invNegModMap
#print axioms CbsLean.VWEulerian.closedExponent_step_eq_add_ascent
#print axioms CbsLean.VWEulerian.closedExponent_eq_ascK
#print axioms CbsLean.VWEulerian.closedExponent_eq_carryCount_add_mod_ne_zero
#print axioms CbsLean.VWEulerian.hStarCoeff_eq_card_ascK
#print axioms CbsLean.VWEulerian.cyclicChain_mem
#print axioms CbsLean.VWEulerian.cyclicDiff_cyclicChain
#print axioms CbsLean.VWEulerian.cyclicChain_cyclicDiff
#print axioms CbsLean.VWEulerian.constWidth_dec_eq_closedExponent
#print axioms CbsLean.VWEulerian.negModEquiv

-- CbsLean.OpenProb1 (112 public theorems)
#print axioms CbsLean.OpenProb1.N_binom_zero_right
#print axioms CbsLean.OpenProb1.N_binom_zero_left
#print axioms CbsLean.OpenProb1.N_binom_one_right
#print axioms CbsLean.OpenProb1.N_binom_one_left
#print axioms CbsLean.OpenProb1.N_binom_eq_choose
#print axioms CbsLean.OpenProb1.N_binom_two
#print axioms CbsLean.OpenProb1.N_binom_pascal
#print axioms CbsLean.OpenProb1.N_binom_succ_n
#print axioms CbsLean.OpenProb1.N_binom_succ_n_one
#print axioms CbsLean.OpenProb1.N_binom_pos
#print axioms CbsLean.OpenProb1.N_binom_strictMono
#print axioms CbsLean.OpenProb1.N_binom_mono
#print axioms CbsLean.OpenProb1.Phi_N_binom
#print axioms CbsLean.OpenProb1.band_pos
#print axioms CbsLean.OpenProb1.band_spec
#print axioms CbsLean.OpenProb1.band_eq_of
#print axioms CbsLean.OpenProb1.validWord_pos_D
#print axioms CbsLean.OpenProb1.validWord_ne_nil
#print axioms CbsLean.OpenProb1.validWord_take
#print axioms CbsLean.OpenProb1.validWord_dropLast
#print axioms CbsLean.OpenProb1.validWord_filter_le
#print axioms CbsLean.OpenProb1.evalFun_nil
#print axioms CbsLean.OpenProb1.evalFun_append_singleton
#print axioms CbsLean.OpenProb1.evalFun_zero
#print axioms CbsLean.OpenProb1.evalFun_succ
#print axioms CbsLean.OpenProb1.evalFun_singleton
#print axioms CbsLean.OpenProb1.evalFun_mono_append
#print axioms CbsLean.OpenProb1.evalFun_pos_of_head
#print axioms CbsLean.OpenProb1.extendState_length
#print axioms CbsLean.OpenProb1.evalWord_fst_length
#print axioms CbsLean.OpenProb1.evalWord_append_singleton
#print axioms CbsLean.OpenProb1.evalWord_fst_getElem!
#print axioms CbsLean.OpenProb1.hD_eq_evalFun
#print axioms CbsLean.OpenProb1.hD1_eq_evalFun
#print axioms CbsLean.OpenProb1.hD_pos_of_valid
#print axioms CbsLean.OpenProb1.wordSets_mono
#print axioms CbsLean.OpenProb1.h_wordSets_eq_evalFun
#print axioms CbsLean.OpenProb1.h_wordSets_eq
#print axioms CbsLean.OpenProb1.Phi_hD_le_hD1
#print axioms CbsLean.OpenProb1.Phi_evalFun_le_succ
#print axioms CbsLean.OpenProb1.P_peel_zero
#print axioms CbsLean.OpenProb1.P_peel_one
#print axioms CbsLean.OpenProb1.Lmax_succ_le
#print axioms CbsLean.OpenProb1.P_peel_mono
#print axioms CbsLean.OpenProb1.Phi_eq_add_Phi_P_peel
#print axioms CbsLean.OpenProb1.Phi_N_add_one
#print axioms CbsLean.OpenProb1.P_peel_N_add
#print axioms CbsLean.OpenProb1.scalar_peels_sanity
#print axioms CbsLean.OpenProb1.evalFun_le_N_binom
#print axioms CbsLean.OpenProb1.hD_le_N_binom
#print axioms CbsLean.OpenProb1.band_le_length
#print axioms CbsLean.OpenProb1.P_peel_take_le
#print axioms CbsLean.OpenProb1.iterate_P_peel_eq_zero
#print axioms CbsLean.OpenProb1.Phi_eq_sum_iterate_P_peel
#print axioms CbsLean.OpenProb1.hD1_eq_sum_take
#print axioms CbsLean.OpenProb1.evalWord_eq_Phi_iff_canonical
#print axioms CbsLean.OpenProb1.evalFun_append_strictAnti
#print axioms CbsLean.OpenProb1.canonical_word_unique
#print axioms CbsLean.OpenProb1.mem_e3Complements_lt
#print axioms CbsLean.OpenProb1.card_e3Complements
#print axioms CbsLean.OpenProb1.evalFun_replicate_one
#print axioms CbsLean.OpenProb1.evalFun_singleTwo
#print axioms CbsLean.OpenProb1.evalFun_twoTwosEnd
#print axioms CbsLean.OpenProb1.evalFun_initThree
#print axioms CbsLean.OpenProb1.Phi_2_T_sub
#print axioms CbsLean.OpenProb1.Phi_3_sub_Tk
#print axioms CbsLean.OpenProb1.Phi_3_sub_Tk_add_one
#print axioms CbsLean.OpenProb1.Phi_3_sub_Tn_sub_one
#print axioms CbsLean.OpenProb1.E3_iff
#print axioms CbsLean.OpenProb1.E3_band_card
#print axioms CbsLean.OpenProb1.E3_cum_card
#print axioms CbsLean.OpenProb1.suffix_rule_D3_to_D10_decide
#print axioms CbsLean.OpenProb1.evalFun_filter_le
#print axioms CbsLean.OpenProb1.evalFun_filter_succ_add
#print axioms CbsLean.OpenProb1.oversized_prefix
#print axioms CbsLean.OpenProb1.oversized_prefix_ambient
#print axioms CbsLean.OpenProb1.evalFun_le_of_forall₂
#print axioms CbsLean.OpenProb1.evalFun_lastThree
#print axioms CbsLean.OpenProb1.length_ge_succ_of_N_sub_two
#print axioms CbsLean.OpenProb1.Phi_N_sub_two
#print axioms CbsLean.OpenProb1.P_peel_N_sub_two
#print axioms CbsLean.OpenProb1.top_minus_two_lower
#print axioms CbsLean.OpenProb1.evalFun_shift_append
#print axioms CbsLean.OpenProb1.evalFun_init_D_rep
#print axioms CbsLean.OpenProb1.W_Dn_valid
#print axioms CbsLean.OpenProb1.W_Dn_eval
#print axioms CbsLean.OpenProb1.top_minus_two_D3_exact
#print axioms CbsLean.OpenProb1.thm3a_sanity
#print axioms CbsLean.OpenProb1.up_zero_self
#print axioms CbsLean.OpenProb1.binomial_lift_secant
#print axioms CbsLean.OpenProb1.Phi_secant_lower
#print axioms CbsLean.OpenProb1.U_Dn_valid
#print axioms CbsLean.OpenProb1.U_Dn_eval
#print axioms CbsLean.OpenProb1.U_Dn_beats_W_Dn
#print axioms CbsLean.OpenProb1.V_Da_valid
#print axioms CbsLean.OpenProb1.V_Da_eval
#print axioms CbsLean.OpenProb1.V_Da_beats_W_Dn
#print axioms CbsLean.OpenProb1.V8_0_beats_W8_10_decide
#print axioms CbsLean.OpenProb1.triangular_sum_iff_not_mem_holes
#print axioms CbsLean.OpenProb1.D3_non_hole_bounded_excess
#print axioms CbsLean.OpenProb1.D3_six_hole_obstruction
#print axioms CbsLean.OpenProb1.mem_e4Complements_lt
#print axioms CbsLean.OpenProb1.Phi_4_sub_T3k
#print axioms CbsLean.OpenProb1.Phi_4_sub_T3k_add_one
#print axioms CbsLean.OpenProb1.Phi_4_sub_T3k_add_four
#print axioms CbsLean.OpenProb1.Phi_4_sub_T3n_sub_n
#print axioms CbsLean.OpenProb1.Phi_4_sub_T3n_sub_n_add_one
#print axioms CbsLean.OpenProb1.Phi_4_sub_T3n_sub_one
#print axioms CbsLean.OpenProb1.E4_iff
#print axioms CbsLean.OpenProb1.E4_band_card
#print axioms CbsLean.OpenProb1.E4_cum_card
#print axioms CbsLean.OpenProb1.E4_sanity_decide

-- CbsLean.OpenProb1Bridge (55 public theorems)
#print axioms CbsLean.OpenProb1Bridge.K_binom_zero_left
#print axioms CbsLean.OpenProb1Bridge.K_binom_eq_N_binom
#print axioms CbsLean.OpenProb1Bridge.K_binom_zero_right
#print axioms CbsLean.OpenProb1Bridge.K_binom_one_right
#print axioms CbsLean.OpenProb1Bridge.K_binom_succ_right
#print axioms CbsLean.OpenProb1Bridge.K_binom_pascal
#print axioms CbsLean.OpenProb1Bridge.sum_range_K_binom
#print axioms CbsLean.OpenProb1Bridge.sum_Icc_K_binom
#print axioms CbsLean.OpenProb1Bridge.evalFun_append_one
#print axioms CbsLean.OpenProb1Bridge.evalFun_append_replicate_one
#print axioms CbsLean.OpenProb1Bridge.evalFun_replicate_one_eq_K_binom
#print axioms CbsLean.OpenProb1Bridge.evalFun_append_letter_diff_one
#print axioms CbsLean.OpenProb1Bridge.evalFun_append_letter_replicate_one
#print axioms CbsLean.OpenProb1Bridge.evalFun_add_wordDeficit
#print axioms CbsLean.OpenProb1Bridge.deficit_deg_D
#print axioms CbsLean.OpenProb1Bridge.deficit_deg_D_succ
#print axioms CbsLean.OpenProb1Bridge.N_binom_succ_deg
#print axioms CbsLean.OpenProb1Bridge.N_binom_rangeUp_telescope
#print axioms CbsLean.OpenProb1Bridge.N_binom_succ_rangeUp_telescope
#print axioms CbsLean.OpenProb1Bridge.matchDegrees_preserves_deficits
#print axioms CbsLean.OpenProb1Bridge.matchDegrees_first_failure_exhausts
#print axioms CbsLean.OpenProb1Bridge.fullRepLift_strict_step
#print axioms CbsLean.OpenProb1Bridge.fullRepLift_add_strict
#print axioms CbsLean.OpenProb1Bridge.matchingRuleEval_iff_exact
#print axioms CbsLean.OpenProb1Bridge.matchingRuleEval_iff_hD
#print axioms CbsLean.OpenProb1Bridge.exactBandSet_card_eq
#print axioms CbsLean.OpenProb1Bridge.exact_band_card_eq_suffixRuleParams
#print axioms CbsLean.OpenProb1Bridge.E5_band_card
#print axioms CbsLean.OpenProb1Bridge.E6_band_card
#print axioms CbsLean.OpenProb1Bridge.E7_band_card
#print axioms CbsLean.OpenProb1Bridge.E8_band_card
#print axioms CbsLean.OpenProb1Bridge.E9_band_card
#print axioms CbsLean.OpenProb1Bridge.E10_band_card
#print axioms CbsLean.OpenProb1Bridge.E3_band_card_consistent
#print axioms CbsLean.OpenProb1Bridge.E4_band_card_consistent
#print axioms CbsLean.OpenProb1Bridge.suffixRuleParams_eq_off
#print axioms CbsLean.OpenProb1Bridge.suffixRuleParams_eq_V
#print axioms CbsLean.OpenProb1Bridge.E11_band_card
#print axioms CbsLean.OpenProb1Bridge.E12_band_card
#print axioms CbsLean.OpenProb1Bridge.E13_band_card
#print axioms CbsLean.OpenProb1Bridge.E14_band_card
#print axioms CbsLean.OpenProb1Bridge.E15_band_card
#print axioms CbsLean.OpenProb1Bridge.E16_band_card
#print axioms CbsLean.OpenProb1Bridge.E17_band_card
#print axioms CbsLean.OpenProb1Bridge.E18_band_card
#print axioms CbsLean.OpenProb1Bridge.E19_band_card
#print axioms CbsLean.OpenProb1Bridge.E20_band_card
#print axioms CbsLean.OpenProb1Bridge.E21_band_card
#print axioms CbsLean.OpenProb1Bridge.E22_band_card
#print axioms CbsLean.OpenProb1Bridge.E23_band_card
#print axioms CbsLean.OpenProb1Bridge.E24_band_card
#print axioms CbsLean.OpenProb1Bridge.E25_band_card
#print axioms CbsLean.OpenProb1Bridge.exact_band_card_D_minus_one
#print axioms CbsLean.OpenProb1Bridge.suffix_slope_step
#print axioms CbsLean.OpenProb1Bridge.suffix_slope_plateau_19_35

-- CbsLean.OpenProb1Asymp (56 public theorems)
#print axioms CbsLean.OpenProb1Asymp.single_three_complement_ge
#print axioms CbsLean.OpenProb1Asymp.binary_complement_subset_eq
#print axioms CbsLean.OpenProb1Asymp.length_n_small_complement_cases
#print axioms CbsLean.OpenProb1Asymp.weighted_deletion_identity
#print axioms CbsLean.OpenProb1Asymp.endgame_offset_ge
#print axioms CbsLean.OpenProb1Asymp.top_minus_two_optimal_linear
#print axioms CbsLean.OpenProb1Asymp.top_minus_two_exact_linear
#print axioms CbsLean.OpenProb1Asymp.F_nest_le_of_word
#print axioms CbsLean.OpenProb1Asymp.le_F_nest_of_forall
#print axioms CbsLean.OpenProb1Asymp.Phi_le_F_nest
#print axioms CbsLean.OpenProb1Asymp.le_delta_nest_of_forall
#print axioms CbsLean.OpenProb1Asymp.delta_nest_le_of_word
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_zero_left
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_succ_zero
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_one_left
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_succ
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_nonneg
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_pascal
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_sum_Icc
#print axioms CbsLean.OpenProb1Asymp.K_binom_int_sum_range
#print axioms CbsLean.OpenProb1Asymp.asymp_evalFun_append_ones_int
#print axioms CbsLean.OpenProb1Asymp.X_buf_nat_cast_eq
#print axioms CbsLean.OpenProb1Asymp.X_buf_int_expand
#print axioms CbsLean.OpenProb1Asymp.Q_poly_eq
#print axioms CbsLean.OpenProb1Asymp.neg_Q_poly_eq
#print axioms CbsLean.OpenProb1Asymp.neg_Q_sum_Icc
#print axioms CbsLean.OpenProb1Asymp.twoTermTarget_band
#print axioms CbsLean.OpenProb1Asymp.twoTermCan_Phi
#print axioms CbsLean.OpenProb1Asymp.twoTermCan_peel
#print axioms CbsLean.OpenProb1Asymp.twoTermTarget_peel_iter
#print axioms CbsLean.OpenProb1Asymp.twoTermTarget_sum
#print axioms CbsLean.OpenProb1Asymp.aligned_twoTerm_excess_le
#print axioms CbsLean.OpenProb1Asymp.downward_stability_int
#print axioms CbsLean.OpenProb1Asymp.neg_Q_tail_upper
#print axioms CbsLean.OpenProb1Asymp.evalFun_append_le_of_le
#print axioms CbsLean.OpenProb1Asymp.evalFun_append_one_ge_of_ge_one
#print axioms CbsLean.OpenProb1Asymp.evalFun_append_two_drop_one
#print axioms CbsLean.OpenProb1Asymp.evalFun_append_ones_le_of_all_ge_one
#print axioms CbsLean.OpenProb1Asymp.evalFun_append_ones_diff_ge
#print axioms CbsLean.OpenProb1Asymp.evalFun_one_two_linear
#print axioms CbsLean.OpenProb1Asymp.suffix_non_one_lower
#print axioms CbsLean.OpenProb1Asymp.greedyUp_spec
#print axioms CbsLean.OpenProb1Asymp.W_upper_word_eval
#print axioms CbsLean.OpenProb1Asymp.W_twoTerm_upper
#print axioms CbsLean.OpenProb1Asymp.W_band_upper
#print axioms CbsLean.OpenProb1Asymp.theorem_A_upper
#print axioms CbsLean.OpenProb1Asymp.theorem_A_lower_word
#print axioms CbsLean.OpenProb1Asymp.theorem_A_lower
#print axioms CbsLean.OpenProb1Asymp.theorem_A_band_asymptotic
#print axioms CbsLean.OpenProb1Asymp.symm_quad_D3_sum_le_zero
#print axioms CbsLean.OpenProb1Asymp.symm_cubic_D4_sum_le_zero
#print axioms CbsLean.OpenProb1Asymp.twoTerm_symm_lower
#print axioms CbsLean.OpenProb1Asymp.twoTerm_symm_delta_bounds
#print axioms CbsLean.OpenProb1Asymp.delta3_z_limit_1_32
#print axioms CbsLean.OpenProb1Asymp.delta4_z_limit_1_384
#print axioms CbsLean.OpenProb1Asymp.delta4_tilde_z_limit_1_48

-- CbsLean.OpenProb1Sharp (15 public theorems)
#print axioms CbsLean.OpenProb1Sharp.F_nest_eq_of_min
#print axioms CbsLean.OpenProb1Sharp.rigidity_margin
#print axioms CbsLean.OpenProb1Sharp.alt_gap_factor
#print axioms CbsLean.OpenProb1Sharp.Phi_initial_segment
#print axioms CbsLean.OpenProb1Sharp.Phi_initial_triangular
#print axioms CbsLean.OpenProb1Sharp.Phi_initial_secant
#print axioms CbsLean.OpenProb1Sharp.cheap_prefix_D2_exact
#print axioms CbsLean.OpenProb1Sharp.cheap_prefix_shape
#print axioms CbsLean.OpenProb1Sharp.sharp_classification
#print axioms CbsLean.OpenProb1Sharp.top_minus_two_optimal_sharp
#print axioms CbsLean.OpenProb1Sharp.top_minus_two_exact_sharp
#print axioms CbsLean.OpenProb1Sharp.top_minus_two_F_nest_exact
#print axioms CbsLean.OpenProb1Sharp.top_minus_two_sharp_counterexample
#print axioms CbsLean.OpenProb1Sharp.top_minus_two_sharp_threshold
#print axioms CbsLean.OpenProb1Sharp.top_minus_two_unique_normalized

-- CbsLean.OpenProb1BandConst (23 public theorems)
#print axioms CbsLean.OpenProb1BandConst.K_binom_zero_left
#print axioms CbsLean.OpenProb1BandConst.K_binom_succ_zero
#print axioms CbsLean.OpenProb1BandConst.K_binom_one_left
#print axioms CbsLean.OpenProb1BandConst.K_binom_succ
#print axioms CbsLean.OpenProb1BandConst.K_binom_cast_eq
#print axioms CbsLean.OpenProb1BandConst.K_binom_one_right
#print axioms CbsLean.OpenProb1BandConst.K_binom_mono
#print axioms CbsLean.OpenProb1BandConst.K_binom_pascal
#print axioms CbsLean.OpenProb1BandConst.K_binom_le_pow_add
#print axioms CbsLean.OpenProb1BandConst.factorial_mul_N_binom_ge
#print axioms CbsLean.OpenProb1BandConst.factorial_mul_N_binom_le
#print axioms CbsLean.OpenProb1BandConst.factorial_mul_K_binom_le
#print axioms CbsLean.OpenProb1BandConst.N_binom_choose_absorption
#print axioms CbsLean.OpenProb1BandConst.factorial_mul_K_binom_eq_prod
#print axioms CbsLean.OpenProb1BandConst.K_binom_ratio_shift
#print axioms CbsLean.OpenProb1BandConst.insert_three_pascal_exact
#print axioms CbsLean.OpenProb1BandConst.band_max_const_upper
#print axioms CbsLean.OpenProb1BandConst.scaledExcess_eq_sharpScale_mul
#print axioms CbsLean.OpenProb1BandConst.sharpBandLaw_all_D
#print axioms CbsLean.OpenProb1BandConst.band_max_const_lower
#print axioms CbsLean.OpenProb1BandConst.rationalPeak4_lower_limit
#print axioms CbsLean.OpenProb1BandConst.delta4_rational_peak_32_1029
#print axioms CbsLean.OpenProb1BandConst.delta_z_limit_all_D

-- CbsLean.OpenProb1SlopeTheory (58 public theorems)
#print axioms CbsLean.OpenProb1SlopeTheory.sortAsc_perm_eq
#print axioms CbsLean.OpenProb1SlopeTheory.rawMatch_fst
#print axioms CbsLean.OpenProb1SlopeTheory.rawMatch_lt_bounds
#print axioms CbsLean.OpenProb1SlopeTheory.intv_split
#print axioms CbsLean.OpenProb1SlopeTheory.rawMatch_perm_decomp
#print axioms CbsLean.OpenProb1SlopeTheory.rawMatch_perm_invariant
#print axioms CbsLean.OpenProb1SlopeTheory.offMatch_eq_if_rawMatch
#print axioms CbsLean.OpenProb1SlopeTheory.offMatch_perm_invariant
#print axioms CbsLean.OpenProb1SlopeTheory.binomMoment_nil
#print axioms CbsLean.OpenProb1SlopeTheory.binomMoment_cons
#print axioms CbsLean.OpenProb1SlopeTheory.binomMoment_append
#print axioms CbsLean.OpenProb1SlopeTheory.binomMoment_zero
#print axioms CbsLean.OpenProb1SlopeTheory.binomMoment_perm
#print axioms CbsLean.OpenProb1SlopeTheory.binomMoment_append_zero
#print axioms CbsLean.OpenProb1SlopeTheory.rawMatch_binomMoment_rec
#print axioms CbsLean.OpenProb1SlopeTheory.offMatch_binomMoment_rec
#print axioms CbsLean.OpenProb1SlopeTheory.rawEval_append
#print axioms CbsLean.OpenProb1SlopeTheory.evalState_append_singleton
#print axioms CbsLean.OpenProb1SlopeTheory.evalState_bounds
#print axioms CbsLean.OpenProb1SlopeTheory.evalC_nil
#print axioms CbsLean.OpenProb1SlopeTheory.evalD_nil
#print axioms CbsLean.OpenProb1SlopeTheory.evalD_altBinom_rec
#print axioms CbsLean.OpenProb1SlopeTheory.evalD_altBinom_rec_one
#print axioms CbsLean.OpenProb1SlopeTheory.evalD_append_true_eq_false_add_one
#print axioms CbsLean.OpenProb1SlopeTheory.evalC_false
#print axioms CbsLean.OpenProb1SlopeTheory.evalC_true
#print axioms CbsLean.OpenProb1SlopeTheory.wrapAround_exact
#print axioms CbsLean.OpenProb1SlopeTheory.twin_a2_eq_a1
#print axioms CbsLean.OpenProb1SlopeTheory.twin_a2_eq_a1_components
#print axioms CbsLean.OpenProb1SlopeTheory.wordOfNat_one
#print axioms CbsLean.OpenProb1SlopeTheory.wordOfNat_two_mul
#print axioms CbsLean.OpenProb1SlopeTheory.wordOfNat_two_mul_add_one
#print axioms CbsLean.OpenProb1SlopeTheory.wordOfNat_pow_two
#print axioms CbsLean.OpenProb1SlopeTheory.wordOfNat_pow_two_sub_one
#print axioms CbsLean.OpenProb1SlopeTheory.natOfWord_nil
#print axioms CbsLean.OpenProb1SlopeTheory.natOfWord_append_singleton
#print axioms CbsLean.OpenProb1SlopeTheory.natOfWord_pos
#print axioms CbsLean.OpenProb1SlopeTheory.natOfWord_bounds
#print axioms CbsLean.OpenProb1SlopeTheory.natOfWord_wordOfNat
#print axioms CbsLean.OpenProb1SlopeTheory.wordOfNat_natOfWord
#print axioms CbsLean.OpenProb1SlopeTheory.jumpDim_strictMono
#print axioms CbsLean.OpenProb1SlopeTheory.jumpDim_ge_add_two
#print axioms CbsLean.OpenProb1SlopeTheory.mem_boolWordsList
#print axioms CbsLean.OpenProb1SlopeTheory.boolWordsList_nodup
#print axioms CbsLean.OpenProb1SlopeTheory.rawEval_length_lb
#print axioms CbsLean.OpenProb1SlopeTheory.evalC_len_lb
#print axioms CbsLean.OpenProb1SlopeTheory.offV_eq_boolSums
#print axioms CbsLean.OpenProb1SlopeTheory.slope_le_iff
#print axioms CbsLean.OpenProb1SlopeTheory.slope_eq_iff
#print axioms CbsLean.OpenProb1SlopeTheory.plateauLen_eq_sub
#print axioms CbsLean.OpenProb1SlopeTheory.plateau_len_odd_eq_one
#print axioms CbsLean.OpenProb1SlopeTheory.plateau_len_pow2_eq_one
#print axioms CbsLean.OpenProb1SlopeTheory.plateau_len_mod4_eq
#print axioms CbsLean.OpenProb1SlopeTheory.plateau_len_mod8_eq
#print axioms CbsLean.OpenProb1SlopeTheory.plateau_len_examples
#print axioms CbsLean.OpenProb1SlopeTheory.intercept_exact_formula
#print axioms CbsLean.OpenProb1SlopeTheory.intercept_step_law
#print axioms CbsLean.OpenProb1SlopeTheory.intercept_step_plateau_ge_three

-- CbsLean.OpenProb1MixedWords (46 public theorems)
#print axioms CbsLean.OpenProb1MixedWords.transv_comm
#print axioms CbsLean.OpenProb1MixedWords.transv_initState
#print axioms CbsLean.OpenProb1MixedWords.evalMixedFrom_nil
#print axioms CbsLean.OpenProb1MixedWords.evalMixedFrom_cons
#print axioms CbsLean.OpenProb1MixedWords.evalMixedFrom_append
#print axioms CbsLean.OpenProb1MixedWords.evalMixed_append_singleton
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_zero
#print axioms CbsLean.OpenProb1MixedWords.evalMixed_zero
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_eq_of_lt
#print axioms CbsLean.OpenProb1MixedWords.stepLow_eq_of_gt
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_congr
#print axioms CbsLean.OpenProb1MixedWords.evalMixedFrom_congr
#print axioms CbsLean.OpenProb1MixedWords.evalMixed_congr
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_initState_of_ge_two
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_allFalse_eq_extendCoord
#print axioms CbsLean.OpenProb1MixedWords.evalMixed_allFalse_eq_evalFun
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_U_eq
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_high_eq
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_le_eq_U_comp_L
#print axioms CbsLean.OpenProb1MixedWords.stepMixed_lt_eq_L_comp_U
#print axioms CbsLean.OpenProb1MixedWords.stepLow_comm_stepMixed_high
#print axioms CbsLean.OpenProb1MixedWords.stepLow_comm_evalMixedFrom_high
#print axioms CbsLean.OpenProb1MixedWords.evalMixedFrom_high_eq
#print axioms CbsLean.OpenProb1MixedWords.translateLeToLt_mem
#print axioms CbsLean.OpenProb1MixedWords.translateLeToLt_preserves_all
#print axioms CbsLean.OpenProb1MixedWords.stripLeadingGe2_eval
#print axioms CbsLean.OpenProb1MixedWords.stripLeadingGe2_mem
#print axioms CbsLean.OpenProb1MixedWords.stripLeadingGe2_valid
#print axioms CbsLean.OpenProb1MixedWords.translateLtToLe_mem
#print axioms CbsLean.OpenProb1MixedWords.translateLtToLe_preserves_tail
#print axioms CbsLean.OpenProb1MixedWords.hW_wordSets_eq_evalMixed
#print axioms CbsLean.OpenProb1MixedWords.exists_word_of_nested_sets
#print axioms CbsLean.OpenProb1MixedWords.mem_realizablePairs_iff_word
#print axioms CbsLean.OpenProb1MixedWords.realizablePairs_flip
#print axioms CbsLean.OpenProb1MixedWords.realizablePairs_eq_allLe
#print axioms CbsLean.OpenProb1MixedWords.exists_validWord_realizing
#print axioms CbsLean.OpenProb1MixedWords.F_nest_le_hW_le
#print axioms CbsLean.OpenProb1MixedWords.F_nest_sub_le_hW_lt
#print axioms CbsLean.OpenProb1MixedWords.F_mixed_le_eq_F_nest
#print axioms CbsLean.OpenProb1MixedWords.F_mixed_lt_eq_F_nest_sub
#print axioms CbsLean.OpenProb1MixedWords.delta_mixed_le_eq_delta_nest
#print axioms CbsLean.OpenProb1MixedWords.delta_mixed_lt_eq_delta_nest
#print axioms CbsLean.OpenProb1MixedWords.F_mixed_lt_drop_iff
#print axioms CbsLean.OpenProb1MixedWords.generalD_hole_obstruction
#print axioms CbsLean.OpenProb1MixedWords.generalD_boundary_hole_dip
#print axioms CbsLean.OpenProb1MixedWords.generalD_twoParam_dip

open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut sorryCount : Nat := 0
  let mut reduceBoolCount : Nat := 0
  let mut trustCount : Nat := 0
  let mut propextOnlyCount : Nat := 0
  let mut classicalCount : Nat := 0
  let mut customAxiomObjects : Array Name := #[]
  let mut nonStdDecls : Array (Name × List Name) := #[]
  for (name, cinfo) in env.constants.toList do
    if name.getRoot == `CbsLean then
      checked := checked + 1
      match cinfo with
      | .axiomInfo _ => customAxiomObjects := customAxiomObjects.push name
      | _ => pure ()
      let axs ← Lean.collectAxioms name
      let mut bad : List Name := []
      let mut hasClassical := false
      for ax in axs do
        if ax == `sorryAx then
          sorryCount := sorryCount + 1
          bad := ax :: bad
        else if ax == `Lean.ofReduceBool then
          reduceBoolCount := reduceBoolCount + 1
          bad := ax :: bad
        else if ax == `Lean.trustCompiler then
          trustCount := trustCount + 1
          bad := ax :: bad
        else if !allowed.contains ax then
          bad := ax :: bad
        if ax == `Classical.choice then
          hasClassical := true
      if hasClassical then
        classicalCount := classicalCount + 1
      else
        propextOnlyCount := propextOnlyCount + 1
      if !bad.isEmpty then
        nonStdDecls := nonStdDecls.push (name, bad)
  IO.println s!"ENV_SCAN checked={checked} sorryAx={sorryCount} Lean.ofReduceBool={reduceBoolCount} Lean.trustCompiler={trustCount} customAxiomObjects={customAxiomObjects.size} nonStdDecls={nonStdDecls.size} classical={classicalCount} noChoice={propextOnlyCount}"
  if sorryCount != 0 || reduceBoolCount != 0 || trustCount != 0 ||
      !customAxiomObjects.isEmpty || !nonStdDecls.isEmpty then
    throwError s!"Axiom check failed: objects={customAxiomObjects} decls={nonStdDecls}"
