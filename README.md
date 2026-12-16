# cbs_lean — Lean 4 formalization for the Coffee Bean Problem (CBS)

Companion Lean 4 development for the CBS paper series:

- *The Coffee Bean Problem* (baseline paper, preprint:
  [doi:10.5281/zenodo.22071069](https://doi.org/10.5281/zenodo.22071069))
- *CBS Monotonicity and Magic Numbers* (memory paper:
  [doi:10.5281/zenodo.22071007](https://doi.org/10.5281/zenodo.22071007))
- *VW-CBS* (preprint:
  [doi:10.5281/zenodo.22074703](https://doi.org/10.5281/zenodo.22074703))
- *Coffee-Bean Maximality for Width-Normalized Label Systems* (preprint:
  [doi:10.5281/zenodo.22740806](https://doi.org/10.5281/zenodo.22740806))
- *A Macaulay-Type Lower Bound for Nested Multichains and Lecture Hall Polytopes*
  (preprint: [doi:10.5281/zenodo.23373846](https://doi.org/10.5281/zenodo.23373846);
  corrigendum: [doi:10.5281/zenodo.25046132](https://doi.org/10.5281/zenodo.25046132))
- *Tail-Dominated Trees, Threshold Growth, and Extremal Shadow Bounds* (`CBS-4`, preprint:
  [doi:10.5281/zenodo.25182279](https://doi.org/10.5281/zenodo.25182279))
- *Artinian Hyperplane Restriction, Box Minimization, and Characteristic Thresholds* (`CBS-5`,
  preprint: [doi:10.5281/zenodo.25182657](https://doi.org/10.5281/zenodo.25182657))
- *Sharp Excess Constants, Exact Linear Cutoffs, and Boundary Laws for Nested Multichain Systems*
  (`CBS-7`, preprint: [doi:10.5281/zenodo.25220714](https://doi.org/10.5281/zenodo.25220714))
- *Slope Spectra, Higher-Dimensional Second-Order Excess, and Mixed-Word Laws for Nested Multichain Systems*
  (`CBS-8`, companion manuscript)

**Author:** Won Chul Yang (`wcy0969@gmail.com`, ORCID: `0009-0004-6447-2688`)

The software version series is archived at
[doi:10.5281/zenodo.22070763](https://doi.org/10.5281/zenodo.22070763).
Archived releases: [v1.0.0](https://doi.org/10.5281/zenodo.22070764) (baseline
and VW numerator modules), [v1.1.0](https://doi.org/10.5281/zenodo.22741194)
(2026-09-14, adds the six `Cb*` maximality modules), [v1.2.0](https://doi.org/10.5281/zenodo.23374238) (2026-10-14, adds the Macaulay
modules `MacaulayOps`, `PathCount`, `NestedChains`, `NestedChainsStrict`,
`NestedChainsComplement`, `NestedChainsWords`, `LectureHallMacaulay`, `CbMacaulay`), [v1.3.0](https://doi.org/10.5281/zenodo.25173822) (commit `ac84e5d`, adds `MacaulayDeficits`, `TailDominatedTrees`, `VWCarryEulerian`), [v1.4.0](https://doi.org/10.5281/zenodo.25220112) (commit `510a70f`, 2026-12-15, adds `OpenProb1`, `OpenProb1Bridge`, `OpenProb1Asymp`, `OpenProb1Sharp`, `OpenProb1BandConst`), and **v1.5.0** (`v1.5.0-slope-mixed`, extends `v1.4.0` with `OpenProb1SlopeTheory` and `OpenProb1MixedWords`).
Cite the concept DOI above, or the version DOI of the release you used.
The memory and VW links above are concept DOIs for their version series;
the inspected paper versions are respectively
[22075228](https://doi.org/10.5281/zenodo.22075228) and
[23374665](https://doi.org/10.5281/zenodo.23374665) (version 2, corrected).

## Contents

| File | Scope |
|---|---|
| `CbsLean/Basic.lean` | Template stub only (`def hello := "world"`); no CBS content |
| `CbsLean/Rigidity.lean` | Baseline counting and asymptotic results: shell counts and cumulative counts (`coffeeBeanShell`, `coffeeBeanCumulative`, `coffeeBeanCumulative_closedForm`), level-window inversion bounds (`coffeeBeanLevelWindow_realRootBounds`), equal-cost / weighted-gap rigidity in the monotone class, main-term–remainder sandwich (`coffeeBeanMinCost_normalized_squeeze`), and the final asymptotic equivalent (`coffeeBeanMinCost_isEquivalent`) |
| `CbsLean/VWNumerator.lean` | VW-CBS numerator theory: mixed-radix digit box (`digitBox`), the division-free ceiling recurrence (`ceilScaled`, `mixedRadixStep`, `mixedRadixAux`), and weighted digit sums — supports the VW-CBS paper, not the baseline paper |
| `CbsLean/CbMaximality.lean` | cb maximality theorem (W1): room multisets of a width vector as a branching process (`rooms`, `Phi`, `chainMap`), effective width `kappa`, the predicates `Wpred`/`Lam`/`Ppred`, Lemmas A–D, **Theorem 5** `ppred_rooms` and **Theorem 6** `cb_maximality` (cumulative dominance: for nondecreasing widths with `k₁ = 1`, `N_K(L) ≤ N_cb(k)(L)` implies `N_K(l) ≤ N_cb(k)(l)` for all `l ≤ L`) |
| `CbsLean/CbLabels.lean` | Identification of the room multisets with the actual VW label set: `vwRev K` = `digitBox K` filtered by width-normalized monotonicity, `card_heads` (`⌊(k-c)k'/k⌋` rooms), `roomMS_cons` (branching recursion on labels), `shell_eq_card` (`shell w l` is the number of VW labels of length `l + 2`) |
| `CbsLean/CbCost.lean` | Breadth-first cost: layer-cake `bfCost`, its monotonicity under cumulative dominance, the level/remainder formula of the baseline paper's Theorem 2, `coffeeBeanMinCost_eq_bfCost` (agrees with `Rigidity.lean`), `bfCost_eq_sum_lengths`, and the cost form of Theorem 6 `minCost_cb_le` |
| `CbsLean/CbStrict.lean` | Strictness of cb maximality: strict forms of Claim K and Claim S (`claimK_strict`, `claimS_strict`) and `cb_maximality_strict` — under the hypothesis of `cb_maximality`, if the second width is smaller than `k` the cumulative inequality is strict at every intermediate level |
| `CbsLean/CbTailInduction.lean` | Lemma C by tail induction: `ppred_succ_of_ppred` (`Ppred l Y → Ppred (l+1) (Phi c Y)`) proved directly by induction on the target shift with two cases (within/over the cb budget), using only `N_Phi`, Pascal, the hockey stick and the reduction `E (Phi id Y) (J c v) ≤ E (Phi c Y) v`; `ppred_rooms_all` re-derives Theorem 5 at every level without Lemmas A, C, D |
| `CbsLean/CbRigidity.lean` | Rigidity of cb maximality: `k ≤ k₂` gives `cumShellCb k L ≤ cumShell w L` for all `L` (`rigidity_le`), with equality iff `K = cb(k)` below `L` (`rigidity_eq_iff`); the constant system has the cb shells (`shell_const`); hence `cb_maximality_strict_of_ne` — strictness at intermediate levels for every `K ≠ cb(k)` |
| `CbsLean/MacaulayOps.lean` | Macaulay representations by greedy top coefficient (`top`) and the operators `up D x = x^⟨D⟩`, `low D x = x_⟨D⟩`, `S D x = x - x_⟨D⟩`, `kk D x = x^{(D)}`; Lemma 2.1 of the Macaulay paper: splitting identities (`up_split`, `low_split`, `S_split`, `S_iterate_split`), monotonicity (`low_mono`, `S_mono`, `up_strictMono`), `low_up` (`(y^⟨D⟩)_⟨D+1⟩ = y`), `up_eq_add_up_S` and `up_eq_sum_iterate` (`x^⟨D⟩ = ∑_r S_D^r(x)`), `up_choose`, `kk_add_self` |
| `CbsLean/PathCount.lean` | Paths through a sequence of finite sets with step relations, counted by their endpoint (`pathEnds`); `card_paths`: the recursion counts the tuple set `paths` |
| `CbsLean/NestedChains.lean` | **Theorem 3.1** of the Macaulay paper: for nested finite sets `A 0 ⊆ A 1 ⊆ ⋯` in a linear order, the multichain counts satisfy `up D (h A D) ≤ h A (D + 1)` (`nested_reverse_macaulay`), with equality for constant sequences (`h_const`, `nested_reverse_macaulay_const`); the room bound `room_bound`, `room_bound_tail` (Corollary 3.3); `h_eq_card` (`h` counts monotone tuples) |
| `CbsLean/NestedChainsStrict.lean` | **Theorem 3.4**: the Kruskal–Katona analogue for strict chains, `kk D (hS A D) ≤ hS A (D + 1)` (`nested_reverse_kk`), equality `hS = C(n, D)` for constant sequences (`hS_const`, `nested_reverse_kk_const`), `hS_eq_card` |
| `CbsLean/NestedChainsComplement.lean` | **Theorem 4.3** (complement form) for multichains and strict chains: the bound `Phi D x = Φ_D(x)` (`ctop`, `Phi`, `Phi_band`), the Galois correspondence `galois` (Lemma 2.2), Lemma 4.2 (`Phi_strictMono`, `Lmax_eq`, `Phi_fixed`, `up_le_Phi`), and `nested_complement` (`Φ_D(h A D) ≤ h A (D + 1)`), `nested_complement_strict` (`Φ_D(x) - x ≤ hS A (D + 1)`) |
| `CbsLean/NestedChainsWords.lean` | **Theorem 4.3 for every word** of strict and weak relations: `ε`-chain counts `hW` (`hW_eq_card`, `hW_false`, `hW_true`), identity (2) `hW_weak_eq`, and `complement_word_le`, `complement_word_lt`, with the corresponding extensions of Theorems 3.1 and 3.4 (`macaulay_word_le`, `kk_word_lt`) |
| `CbsLean/LectureHallMacaulay.lean` | **Corollary 6.1** (Macaulay inequalities): lattice-point counts of `s`-lecture hall polytopes (`lhClosed`, `lhHalfOpen`, identified with the lattice-point sets by `lhClosed_eq_card`, `lhHalfOpen_eq_card`) satisfy `up D (h_s(D)) ≤ h_s(D + 1)` for positive nondecreasing `s`, closed and half-open (`lh_reverse_macaulay`, `lh_reverse_macaulay_halfOpen`, and the finite-prefix forms `…_of_prefix`); ceiling maps `ceilStep`, lifts `lift`, nested sets `lhSets`, count identity `ends_lhSets` |
| `CbsLean/CbMacaulay.lean` | **Corollary 7.2**: the room multisets are the rooms of half-open lecture hall points (`rooms_succ_eq_map`, `count_lastMS`), so `shell w l = h°_w(l + 1)` (`shell_eq_lhHalfOpen`) and `1 + cumShell w d = h_w(d)` (`one_add_cumShell`); reverse Macaulay growth of shells and cumulative counts (`shell_reverse_macaulay`, `cumulative_reverse_macaulay`), single crossing against maximal Macaulay growth (`single_crossing`), and a second proof of cb maximality, `cb_maximality_macaulay`, with the same statement as `cb_maximality` and no effective width |
| `CbsLean/MacaulayDeficits.lean` | Arithmetic identities and box-minimization theory for `Macaulay.Phi` and `Macaulay.up` (`CbsLean.MacaulayDeficits`): superadditivity/subadditivity (`up_add`, `kk_superadd`, `low_subadd`, `S_superadd`, `up_antitone_deg`), Kruskal–Katona shadow `kappaSet` and Galois bridge (`le_S_iff_add_kappaSet`, `kappaSet_peel`), Lemma M (`lemmaM`), large-box monotonicity (`phi_le_largeBox`, `phi_le_largeBox_kk`), exact box-complement deficit duality (`deficit_duality`), box-minimization lower/exact bounds (`box_min_le`, `box_min_witness`), and the non-recursive peeling bound (`phi_peel_of_box`, `phi_subadditive_peel`) |
| `CbsLean/TailDominatedTrees.lean` | Tail-dominated ordered trees `OrdTree` and hierarchy `TD_L ⊆ G_L ⊆ N_L` (`CbsLean.TailDom`, strict `TD_3 ⊊ G_3 ⊊ N_3` at `L = 3`): pruning closure `td_prune`/`leftSub_prune`, `(R_D)` room growth and `Macaulay.Phi`/`Macaulay.up` bounds (`growth_of_td_and_R`, `td_growth`), path-augmentation `augmentPlus_isTD` (`cumul_growth_of_td`, `cb_maximality_of_td`), `W_h` downset correspondence (`downsetOfTree_isWhDownset`, `treeOfDownset_isTD`), Clements–Lindström extremal minimum `td_min_eq_Phi`, threshold/width-threshold growth (`thresholdTree_isTD`, `threshold_growth`, `fw_growth`), and the `TD_L ⊆ G_L ⊆ N_L` hierarchy (strict at `L = 3`: `td_subset_classG`, `classG_subset_classN`, `reduction_F`, `mu_eq_Phi`, `classN_growth`, `strict_hierarchy_witnesses`) |
| `CbsLean/VWCarryEulerian.lean` | Eulerian / carry bijection on mixed-radix VW digit boxes (`CbsLean.VWEulerian`): triangular negative-remainder bijection `negModMap`/`invNegModMap` (`negModEquiv`), Savage-Schuster ascent equality `closedExponent_eq_ascK`, carry-count separation `closedExponent_eq_carryCount_add_mod_ne_zero`, `h^*`-polynomial coefficient identity `hStarCoeff_eq_card_ascK`, and constant-width `k >= 2` cyclic-chain bijection (`cyclicDiff_cyclicChain`, `cyclicChain_cyclicDiff`, `constWidth_dec_eq_closedExponent`) |
| `CbsLean/OpenProb1.lean` | **v1.4.0 Open Problem 1 core** (`CbsLean.OpenProb1`, 112 public theorems): Macaulay representation words `EntryWord`, greedy suffix matching (`matchDegrees`, `matchingRuleLoop`, `matchingRuleEval`), exact set `exactBandSet`, `E_3` / `E_4` band counts (`E3_band_card`, `E4_band_card`, `E4_iff`), and universal top-minus-two dip bounds (`oversized_prefix`, `top_minus_two_lower`, `top_minus_two_D3_exact`, `U_Dn_beats_W_Dn`, `V_Da_beats_W_Dn`) |
| `CbsLean/OpenProb1Bridge.lean` | **v1.4.0 exactness bridge, offset recurrences, boundary jump, & slope laws** (`CbsLean.OpenProb1Bridge`, 55 public theorems): `wordComplement` alias (`wordDeficit`), `matchingRuleEval_iff_exact`, `exact_band_card_eq_suffixRuleParams` (`D >= 3, n >= D`), offset-recurrence equivalences (`suffixRuleParams_eq_off`, `suffixRuleParams_eq_V`), explicit `E_5`--`E_25` band laws (`E5_band_card`--`E25_band_card`), exact boundary correction `exact_band_card_D_minus_one` (`D >= 4`, `+ D - 2 + 1_{D=5}`), and slope laws `suffix_slope_step` (`s_{D+1} - s_D in {0, 1}`) & `suffix_slope_plateau_19_35` (`s_D = 12` for `19 <= D <= 35`) |
| `CbsLean/OpenProb1Asymp.lean` | **v1.4.0 asymptotic band laws & linear cutoff** (`CbsLean.OpenProb1Asymp`, 56 public theorems): `wordExcess` alias (`wordDeficit`), linear top-minus-two optimality `top_minus_two_optimal_linear`, `theorem_A_upper`/`theorem_A_lower`/`theorem_A_band_asymptotic`, symmetric lower bounds `twoTerm_symm_lower`, and limits `delta3_z_limit_1_32`, `delta4_z_limit_1_384`, `delta4_tilde_z_limit_1_48` |
| `CbsLean/OpenProb1Sharp.lean` | **v1.4.0 sharp cutoff `n_0(D)` at `N_D(n) - 2`** (`CbsLean.OpenProb1Sharp`, 15 public theorems): two-degree prefix rigidity (`alt_gap_factor`, `cheap_prefix_D2_exact`, `cheap_prefix_shape`), `sharp_classification`, sharp threshold `n0_exact D` (`D` for `D <= 7`, `(4*D+1)/3` for `D >= 8`), `top_minus_two_optimal_sharp` / `top_minus_two_exact_sharp` / `top_minus_two_F_nest_exact` (`D >= 4, n >= n0_exact D`), `top_minus_two_sharp_counterexample`, `top_minus_two_sharp_threshold`, and uniqueness `top_minus_two_unique_normalized` |
| `CbsLean/OpenProb1BandConst.lean` | **v1.4.0 exact sharp band-max constant for all `D >= 3`** (`CbsLean.OpenProb1BandConst`, 23 public theorems): `insert_three_pascal_exact`, `band_max_const_upper`, `band_max_const_lower`, `sharpBandLaw_all_D` (`(D-1)^{D-1} ((D-1)! C_D)^{D-2} = 1`), `D = 4` rational peak exceedance `rationalPeak4_lower_limit` / `delta4_rational_peak_32_1029` (`32/1029 > 1/48`), and all-`D` diagonal limit `delta_z_limit_all_D` (`1 / (4^{D-1} (D-1)!)`) |
| `CbsLean/OpenProb1SlopeTheory.lean` | **v1.5.0 exact slope & intercept structure theory** (`CbsLean.OpenProb1SlopeTheory`, 58 public theorems): order invariance and binomial-moment calculus for `rawMatch`/`offMatch` (`rawMatch_perm_invariant`, `offMatch_perm_invariant`, `offMatch_binomMoment_rec`), queue-free alternating binomial recurrence (`evalD_altBinom_rec`, `evalD_altBinom_rec_one`), wrap-around and twin identities (`wrapAround_exact`, `twin_a2_eq_a1`), shortlex slope bijection and plateau length laws (`jumpDim_strictMono`, `slope_eq_iff`, `plateauLen_eq_sub`, `plateau_len_odd_eq_one`, `plateau_len_pow2_eq_one`, `plateau_len_mod4_eq`, `plateau_len_mod8_eq`, `plateau_len_examples`), and exact intercept formula & step law (`intercept_exact_formula`, `intercept_step_law`, `intercept_step_plateau_ge_three`) |
| `CbsLean/OpenProb1MixedWords.lean` | **v1.5.0 mixed-word equivalence and general-`D` hole/dip laws** (`CbsLean.OpenProb1MixedWords`, 46 public theorems): elementary transvections and cut factorization (`transv_comm`, `stepMixed_le_eq_U_comp_L`, `stepMixed_lt_eq_L_comp_U`), constructive word translations (`translateLeToLt_preserves_all`, `translateLtToLe_preserves_tail`), exact weak-final realizable-pair invariance (`realizablePairs_eq_allLe`), exact mixed minima (`F_nest` for weak final relation, exact shift `F_nest - x` for strict final relation) and identical excess `delta` across all `2^D` relation words (`F_mixed_le_eq_F_nest`, `F_mixed_lt_eq_F_nest_sub`, `delta_mixed_le_eq_delta_nest`, `delta_mixed_lt_eq_delta_nest`, `F_mixed_lt_drop_iff`), and linear-threshold general-`D` simplex-hole obstruction, boundary-hole dip, and two-parameter dip laws (`generalD_hole_obstruction`, `generalD_boundary_hole_dip`, `generalD_twoParam_dip`) |

All results compile with **zero `sorry`** and no additional axioms.

## Build

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain` (Lean 4 v4.28.0, mathlib via `lake-manifest.json`). Note that `lakefile.toml` keeps upstream `510a70f` / `ac84e5d` package metadata (`version = "0.1.0"`) byte-identical; the Lean formalization release is `v1.5.0` (`v1.5.0-slope-mixed`, part of the CBS-8 release bundle `1.0.0`) under `CC-BY-4.0` matching upstream `510a70f`.

```
lake build
lake env lean axcheck.lean
```

Last verified full build (`v1.5.0-slope-mixed`, extending `510a70f`): 2026-12-16 (`8054` jobs, exit `0`, `0` errors, **`0` warnings on both new `v1.5.0` modules `OpenProb1SlopeTheory.lean` and `OpenProb1MixedWords.lean`**; only the `17` pre-existing upstream `510a70f` linter warnings replayed from byte-identical `Rigidity.lean` (2), `OpenProb1Bridge.lean` (1), `OpenProb1Sharp.lean` (13), and `OpenProb1BandConst.lean` (1)) and full `axcheck.lean` / `axcheck.log` audit (`592` `#print axioms` checks covering `591` public theorems across `v1.3.0`--`v1.5.0` plus `negModEquiv`; `ENV_SCAN checked=6378 sorryAx=0 Lean.ofReduceBool=0 Lean.trustCompiler=0 customAxiomObjects=0 nonStdDecls=0 classical=1986 noChoice=4392`).

## Relation to the papers

The baseline paper's **Theorem 4** proof chain (exact cumulative shell count →
level-window inversion bounds → main-term/remainder sandwich → final
asymptotic equivalent) is formalized here, as the four theorems

| Paper step | Lean theorem |
|---|---|
| exact cumulative shell count | `coffeeBeanCumulative_closedForm` |
| level-window inversion bounds | `coffeeBeanLevelWindow_realRootBounds` |
| main-term/remainder sandwich | `coffeeBeanMinCost_normalized_squeeze` |
| final asymptotic equivalent (Theorem 4) | `coffeeBeanMinCost_isEquivalent` |

all in `CbsLean/Rigidity.lean`. The papers cite this repository as the
"companion Lean 4 development".

Scope note: `Rigidity.lean` contains the Theorem 4 chain described above.
The later `CbCost.lean` additionally proves the finite-n breadth-first
level/remainder formula (`bfCost_eq_level_formula`), its equality with the
sum of the n shortest lengths (`bfCost_eq_sum_lengths`), and the connection
to `coffeeBeanMinCost`. This does not assert a formalization of every
statement of Theorem 2: the classification and counting of all optimal
label subsets are not supplied by those cost identities.

## Continuous integration

`Lean Action CI / build` checks the pinned Lean project on pushes, pull
requests, and manual runs. A separate `documentation` job generates API
docs on pushes to `master` and retains them as a downloadable Actions
artifact. Neither job deploys a website; GitHub Pages is not required.
Documentation generation uses a fixed docgen-action revision supporting
`deploy: false`. A future Pages deployment should be configured separately
and restricted to the default branch.

## cb maximality (W1 note, 2026-09-04)

`CbMaximality.lean`, `CbLabels.lean`, `CbCost.lean`, `CbStrict.lean`, `CbRigidity.lean` and
`CbTailInduction.lean` formalize the
theorem of the W1 proof note
(`W1_Proof_Note_v0_1.md`, companion to the VW-CBS paper): among width-normalized label systems with
nondecreasing widths and a single root (`k₁ = 1`), the coffee-bean system `cb(k) = VW(1, k, …, k)`
has the largest cumulative shell counts, hence the smallest breadth-first cost, at every level up to
any level where its cumulative count dominates.

| Note statement | Lean theorem |
|---|---|
| Lemma A (`𝒫_l ⇒ Λ_l`) | `lam_of_ppred` |
| Lemma B (branching bookkeeping) | `N_Phi`, `roomMS_cons` |
| Lemma C (`Λ_l ⇒ 𝒫_{l+1}`) | `ppred_succ_of_lam` |
| Lemma D (distinct base, paper level 3) | `ppred_one_of_distinct` |
| Theorem 5 (Claim W at every level) | `ppred_rooms` |
| Proposition 4 (summation form), Claim K, Claim S | `shellCb_succ_kappa_le_phi_id`, `claimK`, `claimS` |
| Theorem 6 (cumulative dominance) | `cb_maximality` |
| `shell w l` = number of VW labels of length `l + 2` | `shell_eq_card` |
| Theorem 6, cost form | `minCost_cb_le` |
| Strict Claim K / Claim S, strictness at intermediate levels | `claimK_strict`, `claimS_strict`, `cb_maximality_strict` |
| Rigidity (`k ≤ k₂ ⇒ N_cb(L) ≤ N_K(L)`, equality iff `K = cb(k)`) | `rigidity_le`, `rigidity_lt`, `rigidity_eq_iff` |
| Strictness for every `K ≠ cb(k)` | `cb_maximality_strict_of_ne` |
| Theorem 5 by tail induction (second proof, no Lemmas A/C/D) | `ppred_succ_of_ppred`, `ppred_rooms_all` |

All six files build with zero `sorry`; `#print axioms` on `cb_maximality`, `shell_eq_card`,
`minCost_cb_le`, `cb_maximality_strict`, `rigidity_eq_iff`, `cb_maximality_strict_of_ne` and
`ppred_rooms_all` reports only `propext`, `Classical.choice`, `Quot.sound`.

## Macaulay-type lower bound (2026-10)

`MacaulayOps.lean`, `PathCount.lean`, `NestedChains.lean`, `NestedChainsStrict.lean`,
`NestedChainsComplement.lean`, `NestedChainsWords.lean`, `LectureHallMacaulay.lean` and
`CbMacaulay.lean` formalize the companion paper *A Macaulay-Type
Lower Bound for Nested Multichains and Lecture Hall Polytopes*: for nested finite sets
`A_1 ⊆ A_2 ⊆ ⋯` of a totally ordered set, the number `h(D)` of multichains `q_1 ≤ ⋯ ≤ q_D` with
`q_i ∈ A_i` satisfies `h(D+1) ≥ h(D)^⟨D⟩`, the reverse of Macaulay's bound for Hilbert functions.
Levels are indexed from `0` in Lean (`A 0` is the paper's `A_1`, `s 0` is `s_1`).

| Paper statement | Lean theorem |
|---|---|
| Lemma 2.1 (a), one term at a time | `S_split`, `S_iterate_split` |
| Lemma 2.1 (b) | `low_succ_le`, `low_le_succ`, `low_mono`, `S_mono` |
| Lemma 2.1 (c) | `low_up` |
| Lemma 2.1 (d) | `up_eq_add_up_S`, `up_eq_sum_iterate` |
| Lemma 2.1 (e) | `up_strictMono` |
| Lemma 2.2 (Galois correspondence) | `galois`, `le_up_low` |
| Lemma 2.3 (band lemma) | `S_lt_band` |
| `h_A(D)` counts multichains | `h_eq_card` |
| Theorem 3.1 (inequality) | `nested_reverse_macaulay` |
| Theorem 3.1 (equality for constant sequences) | `h_const`, `nested_reverse_macaulay_const` |
| Corollary 3.3 (room bound) | `room_bound` (`r < m`), `room_bound_tail` (`r ≥ m`) |
| Theorem 3.4 (strict chains, Kruskal–Katona operator) | `nested_reverse_kk`, `hS_const`, `nested_reverse_kk_const` |
| Definition 4.1 (`Φ_D`) | `ctop`, `Phi`, `Phi_band`, `Phi_choose` |
| Lemma 4.2 (a), (b), (c) inequality | `Phi_strictMono`, `Lmax_eq`, `Phi_fixed`, `up_le_Phi` |
| Theorem 4.3, words `(≤, …, ≤)` and `(<, …, <)` (Corollary 4.4) | `nested_complement`, `nested_complement_strict` |
| `h^ε_A(D)` counts `ε`-chains; identity (2) | `hW_eq_card`, `hW_weak_eq` |
| Theorem 4.3, every word | `complement_word_le`, `complement_word_lt` |
| Theorems 3.1 and 3.4 for every word | `macaulay_word_le`, `kk_word_lt` |
| Corollary 6.1, the Macaulay inequalities for `h_s` and `h°_s` | `lh_reverse_macaulay`, `lh_reverse_macaulay_halfOpen`, `lh_reverse_macaulay_of_prefix`, `lh_reverse_macaulay_halfOpen_of_prefix` |
| `h_s(D)`, `h°_s(D)` count lattice points | `lhClosed_eq_card`, `lhHalfOpen_eq_card` |
| Lemma 7.1 (`k₁ = 1`) | `one_add_cumShell`, `shell_eq_lhHalfOpen` |
| Corollary 7.2 (1) | `cumulative_reverse_macaulay` |
| Corollary 7.2 (2) (single crossing) | `single_crossing` |
| Corollary 7.2 (3) (cb maximality, second proof) | `cb_maximality_macaulay` |

Not formalized: the equality cases of Lemma 4.2(c) and
Corollary 4.7, Lemma 2.4 and the results that use it (Corollaries 4.6 and 7.4), Proposition 4.8,
and the word and complement forms of Corollary 6.1. Lemma 2.1(a) is formalized one Macaulay
term at a time.

`cb_maximality_macaulay` has the same statement as `cb_maximality`; its proof uses neither the
effective width `kappa` nor the predicates `Wpred`/`Lam`/`Ppred`. All eight files build with zero
`sorry`; `#print axioms` on the theorems above reports only `propext`, `Classical.choice`,
`Quot.sound`. Paper numbers refer to version 1.0 of 2026-10-14 ([doi:10.5281/zenodo.23373846](https://doi.org/10.5281/zenodo.23373846), 19 pages).

## `v1.3.0`: Macaulay deficits, tail-dominated trees, and VW Eulerian carry bijection

Three core modules extend the formalization above `v1.2.0`/`v1.2.1` (`Macaulay.Phi` and `Macaulay.Lmax` remain defined in `NestedChainsComplement.lean`):

| Module | Key theorems |
|---|---|
| `CbsLean/MacaulayDeficits.lean` (`CbsLean.MacaulayDeficits`) | `up_add`, `kk_superadd`, `low_subadd`, `S_superadd`, `up_antitone_deg`, `le_S_iff_add_kappaSet`, `lemmaM`, `phi_le_largeBox`, `phi_le_largeBox_kk`, `deficit_duality`, `kappaSet_peel`, `box_min_le`, `box_min_witness`, `phi_peel_of_box`, `phi_subadditive_peel` |
| `CbsLean/TailDominatedTrees.lean` (`CbsLean.TailDom`) | `td_prune`, `leftSub_prune`, `growth_of_td_and_R`, `td_growth`, `augmentPlus_isTD`, `cumul_growth_of_td`, `cb_maximality_of_td`, `downsetOfTree_isWhDownset`, `treeOfDownset_isTD`, `colexInit_sum_one_add_head`, `td_min_eq_Phi`, `thresholdTree_isTD`, `threshold_growth`, `fw_growth`, `td_subset_classG`, `classG_subset_classN`, `reduction_F`, `mu_eq_Phi`, `classN_growth`, `strict_hierarchy_witnesses` |
| `CbsLean/VWCarryEulerian.lean` (`CbsLean.VWEulerian`) | `negModMap_mem_digitBox`, `invNegModMap_mem_digitBox`, `invNegModMap_negModMap`, `negModMap_invNegModMap`, `negModEquiv`, `closedExponent_eq_ascK`, `closedExponent_eq_carryCount_add_mod_ne_zero`, `hStarCoeff_eq_card_ascK`, `cyclicChain_mem`, `cyclicDiff_cyclicChain`, `cyclicChain_cyclicDiff`, `constWidth_dec_eq_closedExponent` |

All three modules build with zero `sorry` and zero warnings under Lean 4 `v4.28.0`; `#print axioms` on the theorems listed above reports only `[propext, Classical.choice, Quot.sound]`. Note that `TailDominatedTrees.lean` proves the tree-class inclusions `TD_L ⊆ G_L ⊆ N_L` for all `L` (`td_subset_classG`, `classG_subset_classN`; coinciding at `L = 0, 1` and strictly separated `TD_3 ⊊ G_3 ⊊ N_3` at height `L = 3` by `strict_hierarchy_witnesses`) and shows that every tree in `N_L` satisfies `Macaulay.Phi d` and `Macaulay.up d` growth (`classN_growth`); whether arbitrary VW trees belong to `N_L` remains open.

## `v1.4.0`: Open Problem 1, Sharp Cutoffs, Band Constants, and Higher-`D` Exactness

Release `v1.4.0` (`v1.4.0-openprob1`, licensed under `CC-BY-4.0` matching upstream `ac84e5d`; `lakefile.toml` keeps upstream package version `0.1.0` byte-identical, within CBS-7 bundle `1.0.0`) rebases five new Open Problem 1 (`CBS-O04`) modules onto official upstream `v1.3.0` (`ac84e5d`), preserving all 20 upstream `CbsLean/*.lean` files, scratch files, `lean-toolchain`, `lake-manifest.json`, and `lakefile.toml` byte-identically:

| Module | Public Theorems | Key Theorems |
|---|---:|---|
| `CbsLean/OpenProb1.lean` (`CbsLean.OpenProb1`) | **112** | `Phi_hD_le_hD1`, `evalWord_eq_Phi_iff_canonical`, `canonical_word_unique`, `E3_band_card`, `E3_cum_card`, `E4_band_card`, `E4_cum_card`, `oversized_prefix_ambient`, `top_minus_two_lower`, `U_Dn_beats_W_Dn`, `V_Da_beats_W_Dn`, `D3_six_hole_obstruction` |
| `CbsLean/OpenProb1Bridge.lean` (`CbsLean.OpenProb1Bridge`) | **55** | `wordComplement` (`wordDeficit`), `matchingRuleEval_iff_exact`, `exact_band_card_eq_suffixRuleParams`, `suffixRuleParams_eq_off`, `suffixRuleParams_eq_V`, `E5_band_card`--`E25_band_card`, `exact_band_card_D_minus_one`, `suffix_slope_step`, `suffix_slope_plateau_19_35` |
| `CbsLean/OpenProb1Asymp.lean` (`CbsLean.OpenProb1Asymp`) | **56** | `wordExcess` (`wordDeficit`), `top_minus_two_optimal_linear`, `theorem_A_upper`, `theorem_A_lower`, `theorem_A_band_asymptotic`, `twoTerm_symm_lower`, `delta3_z_limit_1_32`, `delta4_z_limit_1_384`, `delta4_tilde_z_limit_1_48` |
| `CbsLean/OpenProb1Sharp.lean` (`CbsLean.OpenProb1Sharp`) | **15** | `n0_exact`, `rigidity_margin`, `alt_gap_factor`, `sharp_classification`, `top_minus_two_optimal_sharp`, `top_minus_two_exact_sharp`, `top_minus_two_F_nest_exact`, `top_minus_two_sharp_counterexample`, `top_minus_two_sharp_threshold`, `top_minus_two_unique_normalized` |
| `CbsLean/OpenProb1BandConst.lean` (`CbsLean.OpenProb1BandConst`) | **23** | `insert_three_pascal_exact`, `band_max_const_upper`, `band_max_const_lower`, `sharpBandLaw_all_D`, `rationalPeak4_lower_limit`, `delta4_rational_peak_32_1029`, `delta_z_limit_all_D` |

## `v1.5.0`: Exact Slope/Intercept Structure Theory and Mixed-Word Equivalence

Release `v1.5.0` (`v1.5.0-slope-mixed`, licensed under `CC-BY-4.0` matching upstream `510a70f`; `lakefile.toml` keeps upstream package version `0.1.0` byte-identical, within CBS-8 bundle `1.0.0`) extends official upstream `v1.4.0` (`510a70f`, [doi:10.5281/zenodo.25220112](https://doi.org/10.5281/zenodo.25220112)) with two new Open Problem 1 extension modules (`104` new public theorems, `0` warnings, `0` `sorry`), preserving all `25` upstream `v1.4.0` `CbsLean/*.lean` files, `Scratch*.lean`, `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, and `.github/` workflows 100% byte-identical to `510a70f`:

| Module | Public Theorems | Key Theorems |
|---|---:|---|
| `CbsLean/OpenProb1SlopeTheory.lean` (`CbsLean.OpenProb1SlopeTheory`) | **58** | `rawMatch_perm_invariant`, `offMatch_perm_invariant`, `rawMatch_binomMoment_rec`, `offMatch_binomMoment_rec`, `evalD_altBinom_rec`, `evalD_altBinom_rec_one`, `wrapAround_exact`, `twin_a2_eq_a1`, `jumpDim_strictMono`, `slope_eq_iff`, `plateauLen_eq_sub`, `plateau_len_odd_eq_one`, `plateau_len_pow2_eq_one`, `plateau_len_mod4_eq`, `plateau_len_mod8_eq`, `plateau_len_examples`, `intercept_exact_formula`, `intercept_step_law`, `intercept_step_plateau_ge_three` |
| `CbsLean/OpenProb1MixedWords.lean` (`CbsLean.OpenProb1MixedWords`) | **46** | `transv_comm`, `stepMixed_le_eq_U_comp_L`, `stepMixed_lt_eq_L_comp_U`, `translateLeToLt_preserves_all`, `translateLtToLe_preserves_tail`, `hW_wordSets_eq_evalMixed`, `realizablePairs_eq_allLe`, `F_mixed_le_eq_F_nest`, `F_mixed_lt_eq_F_nest_sub`, `delta_mixed_le_eq_delta_nest`, `delta_mixed_lt_eq_delta_nest`, `F_mixed_lt_drop_iff`, `generalD_hole_obstruction`, `generalD_boundary_hole_dip`, `generalD_twoParam_dip` |

Scope note on thresholds: `OpenProb1MixedWords.lean` proves `generalD_hole_obstruction` and `generalD_boundary_hole_dip` for `2 * c + 1 ≤ n` and `generalD_twoParam_dip` for `2 * (N_binom (D - 1) k + 2) + 1 ≤ n`; the sharpened thresholds `n ≥ N_{D-1}(k) + 2` (`k ≥ 3`) / `n ≥ D + 3` (`k = 2`) and the eventual exact affine fixed-complement law are proved in the companion CBS-8 manuscript and checked in its standalone Python verification suite.

### Disambiguation & Axiom Audit (`axcheck.lean` / `axcheck.log`)
- Existing declarations `CbsLean.CbMax.Phi` (`CbMaximality.lean`) and `CbsLean.Macaulay.Phi` (`NestedChainsComplement.lean`) remain completely untouched; all `OpenProb1*` modules and `axcheck.lean` use `open ... hiding Phi` and qualify `Macaulay.Phi` / `CbMax.Phi` explicitly.
- `axcheck.lean` verifies disambiguation and runs `#print axioms` on all `591` public theorems across `v1.3.0` (`46 + 161 + 19 = 226`), `v1.4.0` (`112 + 55 + 56 + 15 + 23 = 261`), and `v1.5.0` (`58 + 46 = 104`) plus `CbsLean.VWEulerian.negModEquiv` (`592` declarations total; only `propext`, `Classical.choice`, `Quot.sound`), followed by a full environment `Lean.collectAxioms` scan (`ENV_SCAN checked=6378 sorryAx=0 Lean.ofReduceBool=0 Lean.trustCompiler=0 customAxiomObjects=0 nonStdDecls=0 classical=1986 noChoice=4392`).
