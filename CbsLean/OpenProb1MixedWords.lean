import CbsLean.NestedChainsWords
import CbsLean.OpenProb1
import CbsLean.OpenProb1Bridge
import CbsLean.OpenProb1Asymp

/-!
# Mixed-Word Equivalence Theorem (Open Problem 6.3, Theorem 6.3A)

This module proves the Complete Mixed-Word Equivalence Theorem in full generality for every
dimension `D ≥ 1`, every target count `x ≥ 1`, and every relation word `ε : ℕ → Bool`
(`ε i = false` for `≤`, `ε i = true` for `<`), matching the conventions of
`CbsLean.NestedChainsWords` and `CbsLean.OpenProb1Asymp`.

## Main results

* `transv` and `transv_comm`: elementary transvections `E_i` and non-adjacent commutation.
* `stepMixed`, `stepLow`, `evalMixed`: coordinate transition semantics for mixed relation words
  and exact bridge `hW_wordSets_eq_evalMixed` to `NestedChains.hW`.
* Cut factorization at any cut `L ≥ 1`:
  `stepMixed_le_eq_U_comp_L` (`M_g^≤ = U ∘ L_g`), `stepMixed_lt_eq_L_comp_U` (`M_g^< = L_g ∘ U`),
  `stepMixed_U_eq`, `stepMixed_high_eq`, and `stepLow_comm_stepMixed_high`.
* Constructive word translations `translateLeToLt` (preserving the full state vector `H`) and
  `translateLtToLe` (preserving the tail `k ≥ L + 1`, hence `H_D` and `H_{D+1}`).
* `realizablePairs_eq_allLe`: exact realizable-set invariance `R_D(ε) = R_D(≤^{D-1})`.
* `F_mixed_le_eq_F_nest`, `F_mixed_lt_eq_F_nest_sub`, `delta_mixed_le_eq_delta_nest`,
  `delta_mixed_lt_eq_delta_nest`, `F_nest_le_hW_le`, `F_nest_sub_le_hW_lt`, and
  `F_mixed_lt_drop_iff`: full resolution of the mixed-word variant of Open Problem 1.
* **Theorems 6.3B–6.3C** (`generalD_hole_obstruction`, `generalD_boundary_hole_dip`,
  `generalD_twoParam_dip`): general-`D` simplex-hole obstruction, boundary-hole unbounded dip law,
  and the general-`D` two-parameter dip family `N_D(n) - N_{D-1}(k) - 2` (`D ≥ 4, k ≥ 2`).
-/

open Finset
open scoped BigOperators

namespace CbsLean.OpenProb1MixedWords

open CbsLean.NestedChains
open CbsLean.OpenProb1
open CbsLean.OpenProb1Asymp
open CbsLean.Macaulay hiding Phi Lmax

/-! ### Section 1: Elementary Transvections and Mixed-Word State Semantics -/

/-- Initial state vector `H^{(0)} = (1, 0, 0, ...)`. -/
def initState (k : ℕ) : ℕ :=
  if k = 0 then 1 else 0

/-- Elementary transvection `E_i`: adds coordinate `i - 1` into coordinate `i`,
leaving all other coordinates unchanged. -/
def transv (i : ℕ) (H : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = i then H i + H (i - 1) else H k

/-- Non-adjacent elementary transvections commute (`|i - j| ≥ 2`). -/
theorem transv_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) (H : ℕ → ℕ) :
    transv i (transv j H) = transv j (transv i H) := by
  funext k
  unfold transv
  split_ifs <;> omega

/-- Elementary transvections `E_i` with `i ≥ 2` fix the initial state `H^{(0)}`. -/
theorem transv_initState {i : ℕ} (hi : 2 ≤ i) :
    transv i initState = initState := by
  funext k
  unfold transv initState
  split_ifs <;> omega

/-- Single-step coordinate update `M_g^{(ε)}` for entry level `g` and relation word `ε : ℕ → Bool`
(`ε i = false` means `≤` between coordinates `i + 1` and `i + 2`; `ε i = true` means `<`). -/
def stepMixed (ε : ℕ → Bool) (g : ℕ) (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => H 0
  | 1 => if 1 < g then H 1 else H 1 + H 0
  | i + 2 =>
      if i + 2 < g then H (i + 2)
      else if ε i = true then H (i + 2) + H (i + 1)
      else H (i + 2) + stepMixed ε g H (i + 1)

/-- Lower-cut operator `L_g` (for cut `L`): applies the `ε`-update only on coordinates `g .. L`,
fixing coordinate `0` and all coordinates `k ≥ L + 1`. -/
def stepLow (ε : ℕ → Bool) (L g : ℕ) (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => H 0
  | 1 => if 1 < g ∨ L < 1 then H 1 else H 1 + H 0
  | i + 2 =>
      if i + 2 < g ∨ L < i + 2 then H (i + 2)
      else if ε i = true then H (i + 2) + H (i + 1)
      else H (i + 2) + stepLow ε L g H (i + 1)

/-- Evaluate a word `w` left-to-right from an arbitrary state `H`. -/
def evalMixedFrom (ε : ℕ → Bool) (w : EntryWord) (H : ℕ → ℕ) : ℕ → ℕ :=
  w.foldl (fun st g => stepMixed ε g st) H

/-- Evaluate a word `w` from the initial state `initState`. -/
def evalMixed (ε : ℕ → Bool) (w : EntryWord) : ℕ → ℕ :=
  evalMixedFrom ε w initState

@[simp] theorem evalMixedFrom_nil (ε : ℕ → Bool) (H : ℕ → ℕ) :
    evalMixedFrom ε [] H = H := rfl

@[simp] theorem evalMixedFrom_cons (ε : ℕ → Bool) (g : ℕ) (w : EntryWord) (H : ℕ → ℕ) :
    evalMixedFrom ε (g :: w) H = evalMixedFrom ε w (stepMixed ε g H) := rfl

theorem evalMixedFrom_append (ε : ℕ → Bool) (u v : EntryWord) (H : ℕ → ℕ) :
    evalMixedFrom ε (u ++ v) H = evalMixedFrom ε v (evalMixedFrom ε u H) := by
  simp [evalMixedFrom, List.foldl_append]

theorem evalMixed_append_singleton (ε : ℕ → Bool) (w : EntryWord) (g : ℕ) :
    evalMixed ε (w ++ [g]) = stepMixed ε g (evalMixed ε w) := by
  simp [evalMixed, evalMixedFrom_append]

@[simp] theorem stepMixed_zero (ε : ℕ → Bool) (g : ℕ) (H : ℕ → ℕ) :
    stepMixed ε g H 0 = H 0 := rfl

@[simp] theorem evalMixed_zero (ε : ℕ → Bool) (w : EntryWord) :
    evalMixed ε w 0 = 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w g ih =>
    rw [evalMixed_append_singleton, stepMixed_zero, ih]

theorem stepMixed_eq_of_lt (ε : ℕ → Bool) (g : ℕ) (H : ℕ → ℕ) {k : ℕ} (hk : k < g) :
    stepMixed ε g H k = H k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp [stepMixed, hk]
    | succ i => simp [stepMixed, hk]

theorem stepLow_eq_of_gt (ε : ℕ → Bool) (L g : ℕ) (H : ℕ → ℕ) {k : ℕ} (hk : L < k) :
    stepLow ε L g H k = H k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [stepLow, hk]
    | succ i => simp [stepLow, hk]

theorem stepMixed_congr {ε₁ ε₂ : ℕ → Bool} {g : ℕ} {H : ℕ → ℕ} {k : ℕ}
    (hε : ∀ i, i + 2 ≤ k → ε₁ i = ε₂ i) :
    stepMixed ε₁ g H k = stepMixed ε₂ g H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ i =>
      rw [stepMixed, stepMixed, hε i le_rfl]
      split_ifs
      · rfl
      · rfl
      · rw [ih (fun j hj => hε j (by omega))]

theorem evalMixedFrom_congr {ε₁ ε₂ : ℕ → Bool} (w : EntryWord) {H₁ H₂ : ℕ → ℕ} {k : ℕ}
    (hε : ∀ i, i + 2 ≤ k → ε₁ i = ε₂ i) (hH : ∀ j ≤ k, H₁ j = H₂ j) :
    evalMixedFrom ε₁ w H₁ k = evalMixedFrom ε₂ w H₂ k := by
  induction w generalizing H₁ H₂ with
  | nil => exact hH k le_rfl
  | cons g rest ih =>
    simp only [evalMixedFrom_cons]
    refine ih (fun j hj => ?_)
    have hstep : ∀ t ≤ k, stepMixed ε₁ g H₁ t = stepMixed ε₂ g H₂ t := by
      intro t ht
      induction t with
      | zero => exact hH 0 (Nat.zero_le k)
      | succ t iht =>
        cases t with
        | zero =>
          simp only [stepMixed]
          split_ifs
          · exact hH 1 ht
          · rw [hH 1 ht, hH 0 (Nat.zero_le k)]
        | succ i =>
          simp only [stepMixed]
          rw [hε i ht]
          split_ifs
          · exact hH (i + 2) ht
          · rw [hH (i + 2) ht, hH (i + 1) (by omega)]
          · rw [hH (i + 2) ht, iht (by omega)]
    exact hstep j hj

theorem evalMixed_congr {ε₁ ε₂ : ℕ → Bool} (w : EntryWord) {k : ℕ}
    (hε : ∀ i, i + 2 ≤ k → ε₁ i = ε₂ i) :
    evalMixed ε₁ w k = evalMixed ε₂ w k :=
  evalMixedFrom_congr w hε (fun _ _ => rfl)

theorem stepMixed_initState_of_ge_two (ε : ℕ → Bool) {g : ℕ} (hg : 2 ≤ g) :
    stepMixed ε g initState = initState := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      simp only [stepMixed, initState]
      rw [if_pos (by omega)]
    | succ i =>
      simp only [stepMixed]
      split_ifs
      · rfl
      · simp [initState]
      · rw [ih]; simp [initState]

theorem stepMixed_allFalse_eq_extendCoord (g : ℕ) {H : ℕ → ℕ} (h0 : H 0 = 1) :
    stepMixed (fun _ => false) g H = extendCoord H g := by
  funext k
  induction k with
  | zero => simpa [stepMixed, extendCoord] using h0
  | succ k ih =>
    cases k with
    | zero =>
      simp [stepMixed, extendCoord, h0]
    | succ i =>
      simp only [stepMixed, extendCoord, Bool.false_eq_true, ↓reduceIte, ih]

theorem evalMixed_allFalse_eq_evalFun (w : EntryWord) :
    evalMixed (fun _ => false) w = evalFun w := by
  induction w using List.reverseRecOn with
  | nil =>
    funext k
    rfl
  | append_singleton w g ih =>
    rw [evalMixed_append_singleton, evalFun_append_singleton, ih]
    exact stepMixed_allFalse_eq_extendCoord g (evalFun_zero w)

/-! ### Section 2: Transvection Cut Factorization (`M_g^≤ = U ∘ L_g`, `M_g^< = L_g ∘ U`) -/

private theorem stepLow_eq_stepMixed_le_cut (ε : ℕ → Bool) {L g : ℕ} (k : ℕ) (hk : k ≤ L) :
    stepLow ε L g H k = stepMixed ε g H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      have hnot : ¬ L < 1 := by omega
      simp [stepLow, stepMixed, hnot]
    | succ i =>
      have hnot : ¬ L < i + 2 := by omega
      simp only [stepLow, stepMixed, hnot, or_false]
      split_ifs
      · rfl
      · rfl
      · rw [ih (by omega)]

private theorem stepLow_congr_state (ε : ℕ → Bool) (L g : ℕ) {H₁ H₂ : ℕ → ℕ}
    (hH : ∀ j ≤ L, H₁ j = H₂ j) {k : ℕ} (hk : k ≤ L) :
    stepLow ε L g H₁ k = stepLow ε L g H₂ k := by
  induction k with
  | zero => exact hH 0 (Nat.zero_le L)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [stepLow]
      split_ifs
      · exact hH 1 hk
      · rw [hH 1 hk, hH 0 (Nat.zero_le L)]
    | succ i =>
      simp only [stepLow]
      split_ifs
      · exact hH (i + 2) hk
      · rw [hH (i + 2) hk, hH (i + 1) (by omega)]
      · rw [hH (i + 2) hk, ih (by omega)]

/-- The cut operator `U = M_{L+1}` is identical for `ε_{L-1} = ≤` and `ε_{L-1} = <`. -/
theorem stepMixed_U_eq (ε : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) (H : ℕ → ℕ) :
    stepMixed (Function.update ε (L - 1) false) (L + 1) H =
      stepMixed (Function.update ε (L - 1) true) (L + 1) H := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      simp [stepMixed, show 1 < L + 1 by omega]
    | succ i =>
      by_cases hlt : i + 2 < L + 1
      · simp [stepMixed, hlt]
      · by_cases heq : i = L - 1
        · subst heq
          have h1 : ¬ (L - 1 + 2 < L + 1) := by omega
          have h2 : L - 1 + 1 < L + 1 := by omega
          simp only [stepMixed, h1, ↓reduceIte, Function.update_self, Bool.false_eq_true]
          rw [stepMixed_eq_of_lt _ (L + 1) H h2]
        · simp only [stepMixed, hlt, ↓reduceIte, Function.update_of_ne heq]
          split_ifs
          · rfl
          · rw [ih]

/-- Operators `M_h` with `h ≥ L + 2` are identical for `ε_{L-1} = ≤` and `ε_{L-1} = <`. -/
theorem stepMixed_high_eq (ε : ℕ → Bool) {L h : ℕ} (hL : 1 ≤ L) (hh : L + 2 ≤ h) (H : ℕ → ℕ) :
    stepMixed (Function.update ε (L - 1) false) h H =
      stepMixed (Function.update ε (L - 1) true) h H := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [stepMixed, show 1 < h by omega]
    | succ i =>
      by_cases hlt : i + 2 < h
      · simp [stepMixed, hlt]
      · have hne : i ≠ L - 1 := by omega
        simp only [stepMixed, hlt, ↓reduceIte, Function.update_of_ne hne]
        split_ifs
        · rfl
        · rw [ih]

/-- **Weak Cut Factorization (`M_g^≤ = U ∘ L_g`):**
For `1 ≤ L` and `g ≤ L`, applying `M_g` under `ε_{L-1} = false` factors as `L_g` then `U`. -/
theorem stepMixed_le_eq_U_comp_L (ε : ℕ → Bool) {L g : ℕ} (hL : 1 ≤ L) (hg : g ≤ L) (H : ℕ → ℕ) :
    stepMixed (Function.update ε (L - 1) false) g H =
      stepMixed (Function.update ε (L - 1) false) (L + 1) (stepLow ε L g H) := by
  set εle := Function.update ε (L - 1) false
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hkL : k + 1 ≤ L
    · rw [stepMixed_eq_of_lt εle (L + 1) _ (by omega : k + 1 < L + 1)]
      rw [stepLow_eq_stepMixed_le_cut ε (k + 1) hkL]
      exact stepMixed_congr (fun i hi => Function.update_of_ne (by omega) false ε)
    · cases k with
      | zero => omega
      | succ i =>
        by_cases heq : i = L - 1
        · subst heq
          have h1 : ¬ (L - 1 + 2 < g) := by omega
          have h2 : ¬ (L - 1 + 2 < L + 1) := by omega
          have h3 : L < L - 1 + 2 := by omega
          have h4 : L - 1 + 1 = L := by omega
          simp only [stepMixed, h1, h2, ↓reduceIte, εle, Function.update_self, Bool.false_eq_true]
          rw [stepLow_eq_of_gt ε L g H h3, ih]
        · have h1 : ¬ (i + 2 < g) := by omega
          have h2 : ¬ (i + 2 < L + 1) := by omega
          have h3 : L < i + 2 := by omega
          have h4 : L < i + 1 := by omega
          simp only [stepMixed, h1, h2, ↓reduceIte]
          split_ifs
          · rw [stepLow_eq_of_gt ε L g H h3, stepLow_eq_of_gt ε L g H h4]
          · rw [stepLow_eq_of_gt ε L g H h3, ih]

/-- **Strict Cut Factorization (`M_g^< = L_g ∘ U`):**
For `1 ≤ L` and `g ≤ L`, applying `M_g` under `ε_{L-1} = true` factors as `U` then `L_g`. -/
theorem stepMixed_lt_eq_L_comp_U (ε : ℕ → Bool) {L g : ℕ} (hL : 1 ≤ L) (hg : g ≤ L) (H : ℕ → ℕ) :
    stepMixed (Function.update ε (L - 1) true) g H =
      stepLow ε L g (stepMixed (Function.update ε (L - 1) true) (L + 1) H) := by
  set εlt := Function.update ε (L - 1) true
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hkL : k + 1 ≤ L
    · rw [stepLow_congr_state ε L g
        (fun j hj => stepMixed_eq_of_lt εlt (L + 1) H (by omega : j < L + 1)) hkL]
      rw [stepLow_eq_stepMixed_le_cut ε (k + 1) hkL]
      exact stepMixed_congr (fun i hi => Function.update_of_ne (by omega) true ε)
    · rw [stepLow_eq_of_gt ε L g _ (by omega : L < k + 1)]
      cases k with
      | zero => omega
      | succ i =>
        by_cases heq : i = L - 1
        · subst heq
          have h1 : ¬ (L - 1 + 2 < g) := by omega
          have h2 : ¬ (L - 1 + 2 < L + 1) := by omega
          simp only [stepMixed, h1, h2, ↓reduceIte, εlt, Function.update_self]
        · have h1 : ¬ (i + 2 < g) := by omega
          have h2 : ¬ (i + 2 < L + 1) := by omega
          simp only [stepMixed, h1, h2, ↓reduceIte]
          split_ifs
          · rfl
          · have ih' : stepMixed εlt g H (i + 1) = stepMixed εlt (L + 1) H (i + 1) := by
              rw [ih, stepLow_eq_of_gt ε L g _ (by omega : L < i + 1)]
            rw [ih']

/-- **Non-Adjacent Commutation (`L_g ∘ M_h = M_h ∘ L_g`):**
For every `h ≥ L + 2`, the upper operator `M_h` commutes with the lower-cut operator `L_g`. -/
theorem stepLow_comm_stepMixed_high (ε₁ ε₂ : ℕ → Bool) {L g h : ℕ} (hh : L + 2 ≤ h) (H : ℕ → ℕ) :
    stepLow ε₁ L g (stepMixed ε₂ h H) = stepMixed ε₂ h (stepLow ε₁ L g H) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hkL : k + 1 ≤ L
    · rw [stepMixed_eq_of_lt ε₂ h _ (by omega : k + 1 < h)]
      exact stepLow_congr_state ε₁ L g
        (fun j hj => stepMixed_eq_of_lt ε₂ h H (by omega : j < h)) hkL
    · rw [stepLow_eq_of_gt ε₁ L g _ (by omega : L < k + 1)]
      cases k with
      | zero =>
        rw [stepMixed_eq_of_lt ε₂ h H (by omega : 1 < h),
          stepMixed_eq_of_lt ε₂ h _ (by omega : 1 < h),
          stepLow_eq_of_gt ε₁ L g H (by omega : L < 1)]
      | succ i =>
        by_cases hlt : i + 2 < h
        · rw [stepMixed_eq_of_lt ε₂ h H hlt, stepMixed_eq_of_lt ε₂ h _ hlt,
            stepLow_eq_of_gt ε₁ L g H (by omega : L < i + 2)]
        · have hi1 : L < i + 1 := by omega
          have hi2 : L < i + 2 := by omega
          simp only [stepMixed, hlt, ↓reduceIte]
          split_ifs
          · rw [stepLow_eq_of_gt ε₁ L g H hi2, stepLow_eq_of_gt ε₁ L g H hi1]
          · have ih' : stepMixed ε₂ h H (i + 1) = stepMixed ε₂ h (stepLow ε₁ L g H) (i + 1) := by
              rw [← ih, stepLow_eq_of_gt ε₁ L g _ hi1]
            rw [stepLow_eq_of_gt ε₁ L g H hi2, ih']

/-- Multi-step commutation of `L_g` with any list `hs` of high letters (`h ≥ L + 2`). -/
theorem stepLow_comm_evalMixedFrom_high (ε₁ ε₂ : ℕ → Bool) {L g : ℕ}
    {hs : EntryWord} (hhs : ∀ h ∈ hs, L + 2 ≤ h) (H : ℕ → ℕ) :
    evalMixedFrom ε₂ hs (stepLow ε₁ L g H) = stepLow ε₁ L g (evalMixedFrom ε₂ hs H) := by
  induction hs generalizing H with
  | nil => rfl
  | cons h rest ih =>
    have hh : L + 2 ≤ h := hhs h List.mem_cons_self
    have hrest : ∀ x ∈ rest, L + 2 ≤ x := fun x hx => hhs x (List.mem_cons_of_mem h hx)
    simp only [evalMixedFrom_cons]
    rw [← stepLow_comm_stepMixed_high ε₁ ε₂ hh H, ih hrest]

theorem evalMixedFrom_high_eq (ε : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) {hs : EntryWord}
    (hhs : ∀ h ∈ hs, L + 2 ≤ h) (H : ℕ → ℕ) :
    evalMixedFrom (Function.update ε (L - 1) false) hs H =
      evalMixedFrom (Function.update ε (L - 1) true) hs H := by
  induction hs generalizing H with
  | nil => rfl
  | cons h rest ih =>
    have hh : L + 2 ≤ h := hhs h List.mem_cons_self
    have hrest : ∀ x ∈ rest, L + 2 ≤ x := fun x hx => hhs x (List.mem_cons_of_mem h hx)
    simp only [evalMixedFrom_cons]
    rw [stepMixed_high_eq ε hL hh H, ih hrest]

/-! ### Section 3: Constructive Word Translations Across a Cut `L` -/

/-- Auxiliary word translator from `ε_{L-1} = ≤` to `ε_{L-1} = <`,
maintaining a pending cut `U` followed by intervening high letters `hs` (`h ≥ L + 2`). -/
def translateLeToLtAux (L : ℕ) : EntryWord → EntryWord → EntryWord
  | hs, [] => (L + 1) :: hs
  | hs, g :: rest =>
      if g ≤ L then g :: (hs ++ translateLeToLtAux L [] rest)
      else if g = L + 1 then (L + 1) :: (hs ++ translateLeToLtAux L [] rest)
      else translateLeToLtAux L (hs ++ [g]) rest

/-- Constructive translation from `ε_{L-1} = ≤` to `ε_{L-1} = <` preserving the **entire**
state vector `H_k` (`∀ k : ℕ`). -/
def translateLeToLt (L : ℕ) (w : EntryWord) : EntryWord :=
  translateLeToLtAux L [] w

private theorem translateLeToLtAux_mem {L D : ℕ} (hLD : L + 1 ≤ D) :
    ∀ (hs rest : EntryWord),
      (∀ x ∈ hs, 1 ≤ x ∧ x ≤ D) → (∀ x ∈ rest, 1 ≤ x ∧ x ≤ D) →
      ∀ x ∈ translateLeToLtAux L hs rest, 1 ≤ x ∧ x ≤ D
  | hs, [], hhs, _, x, hx => by
    simp only [translateLeToLtAux, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact hhs x hx'
  | hs, g :: rest, hhs, hrest, x, hx => by
    have hg : 1 ≤ g ∧ g ≤ D := hrest g List.mem_cons_self
    have hr : ∀ y ∈ rest, 1 ≤ y ∧ y ≤ D := fun y hy => hrest y (List.mem_cons_of_mem g hy)
    rw [translateLeToLtAux] at hx
    split_ifs at hx with h1 h2
    · simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx1 | hx2
      · exact hg
      · exact hhs x hx1
      · exact translateLeToLtAux_mem hLD [] rest (fun _ h => by simp at h) hr x hx2
    · simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx1 | hx2
      · omega
      · exact hhs x hx1
      · exact translateLeToLtAux_mem hLD [] rest (fun _ h => by simp at h) hr x hx2
    · refine translateLeToLtAux_mem hLD (hs ++ [g]) rest ?_ hr x hx
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact hhs y hy1
      · rw [List.mem_singleton.mp hy2]; exact hg

/-- Range preservation for `translateLeToLt`. -/
theorem translateLeToLt_mem {L D : ℕ} (hLD : L + 1 ≤ D) {w : EntryWord}
    (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ D) :
    ∀ x ∈ translateLeToLt L w, 1 ≤ x ∧ x ≤ D :=
  translateLeToLtAux_mem hLD [] w (fun _ h => by simp at h) hw

private theorem translateLeToLtAux_eval (ε : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) :
    ∀ (rest hs : EntryWord) (H : ℕ → ℕ), (∀ h ∈ hs, L + 2 ≤ h) →
      evalMixedFrom (Function.update ε (L - 1) true) (translateLeToLtAux L hs rest) H =
        evalMixedFrom (Function.update ε (L - 1) false) rest
          (evalMixedFrom (Function.update ε (L - 1) true) hs
            (stepMixed (Function.update ε (L - 1) false) (L + 1) H))
  | [], hs, H, _ => by
    simp only [translateLeToLtAux, evalMixedFrom_cons, evalMixedFrom_nil]
    rw [stepMixed_U_eq ε hL H]
  | g :: rest, hs, H, hhs => by
    set εle := Function.update ε (L - 1) false
    set εlt := Function.update ε (L - 1) true
    rw [translateLeToLtAux]
    split_ifs with h1 h2
    · simp only [evalMixedFrom_cons, evalMixedFrom_append]
      rw [translateLeToLtAux_eval ε hL rest [] _ (fun _ h => by simp at h)]
      simp only [evalMixedFrom_nil]
      rw [stepMixed_lt_eq_L_comp_U ε hL h1 H, ← stepMixed_U_eq ε hL H,
        stepLow_comm_evalMixedFrom_high ε εlt hhs _,
        ← stepMixed_le_eq_U_comp_L ε hL h1 _]
    · subst h2
      simp only [evalMixedFrom_cons, evalMixedFrom_append]
      rw [translateLeToLtAux_eval ε hL rest [] _ (fun _ h => by simp at h)]
      simp only [evalMixedFrom_nil]
      rw [← stepMixed_U_eq ε hL H]
    · have hge : L + 2 ≤ g := by omega
      have hhs' : ∀ h ∈ hs ++ [g], L + 2 ≤ h := by
        intro h hh
        rcases List.mem_append.mp hh with hh1 | hh2
        · exact hhs h hh1
        · rw [List.mem_singleton.mp hh2]; exact hge
      rw [translateLeToLtAux_eval ε hL rest (hs ++ [g]) H hhs']
      simp only [evalMixedFrom_append, evalMixedFrom_cons, evalMixedFrom_nil]
      rw [stepMixed_high_eq ε hL hge]

/-- **Exact Full-State Preservation (`≤ → <`):**
`translateLeToLt L w` under `ε_{L-1} = true` reproduces the **entire** state vector
`evalMixed (Function.update ε (L - 1) false) w` identically at every coordinate `k`. -/
theorem translateLeToLt_preserves_all (ε : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) (w : EntryWord) :
    evalMixed (Function.update ε (L - 1) true) (translateLeToLt L w) =
      evalMixed (Function.update ε (L - 1) false) w := by
  unfold evalMixed translateLeToLt
  rw [translateLeToLtAux_eval ε hL w [] initState (fun _ h => by simp at h)]
  rw [stepMixed_initState_of_ge_two _ (by omega : 2 ≤ L + 1)]
  rfl

/-- Agreement of two state vectors on the upper tail `k ≥ L + 1`. -/
def EqTail (L : ℕ) (H₁ H₂ : ℕ → ℕ) : Prop :=
  ∀ k, L + 1 ≤ k → H₁ k = H₂ k

/-- Auxiliary mutual translator from `ε_{L-1} = <` to `ε_{L-1} = ≤`.
`pending = some (g, hs)` represents a pending `L_g` (`g ≤ L`) followed by high letters `hs`;
`pending = none` represents free mode (no pending `L_g`). -/
def translateLtToLeGo (L : ℕ) : Option (ℕ × EntryWord) → EntryWord → EntryWord
  | none, [] => []
  | none, x :: rest =>
      if x ≤ L then (L + 1) :: translateLtToLeGo L (some (x, [])) rest
      else x :: translateLtToLeGo L none rest
  | some (_, hs), [] => hs
  | some (g, hs), x :: rest =>
      if x ≤ L then hs ++ g :: translateLtToLeGo L (some (x, [])) rest
      else if x = L + 1 then hs ++ g :: translateLtToLeGo L none rest
      else translateLtToLeGo L (some (g, hs ++ [x])) rest

/-- Strip leading letters `≥ 2` (which fix `initState`). -/
def stripLeadingGe2 (w : EntryWord) : EntryWord :=
  w.dropWhile (fun g => decide (2 ≤ g))

/-- Constructive translation from `ε_{L-1} = <` to `ε_{L-1} = ≤` preserving all tail
coordinates `k ≥ L + 1` (in particular `H_D` and `H_{D+1}` when `L + 1 ≤ D`). -/
def translateLtToLe (L : ℕ) (w : EntryWord) : EntryWord :=
  stripLeadingGe2 (translateLtToLeGo L none w)

private theorem translateLtToLeGo_mem {L D : ℕ} (hLD : L + 1 ≤ D) :
    ∀ (st : Option (ℕ × EntryWord)) (rest : EntryWord),
      (∀ g hs, st = some (g, hs) → (1 ≤ g ∧ g ≤ D) ∧ ∀ x ∈ hs, 1 ≤ x ∧ x ≤ D) →
      (∀ x ∈ rest, 1 ≤ x ∧ x ≤ D) →
      ∀ x ∈ translateLtToLeGo L st rest, 1 ≤ x ∧ x ≤ D
  | none, [], _, _, x, hx => by simp [translateLtToLeGo] at hx
  | none, y :: rest, _, hrest, x, hx => by
    have hy : 1 ≤ y ∧ y ≤ D := hrest y List.mem_cons_self
    have hr : ∀ z ∈ rest, 1 ≤ z ∧ z ≤ D := fun z hz => hrest z (List.mem_cons_of_mem y hz)
    rw [translateLtToLeGo] at hx
    split_ifs at hx with h1
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · refine translateLtToLeGo_mem hLD (some (y, [])) rest ?_ hr x hx'
        intro g hs heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨hy, fun _ h => by simp at h⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hy
      · exact translateLtToLeGo_mem hLD none rest (fun _ _ h => by simp at h) hr x hx'
  | some (g, hs), [], hst, _, x, hx => by
    simp only [translateLtToLeGo] at hx
    exact (hst g hs rfl).2 x hx
  | some (g, hs), y :: rest, hst, hrest, x, hx => by
    obtain ⟨hg, hhs⟩ := hst g hs rfl
    have hy : 1 ≤ y ∧ y ≤ D := hrest y List.mem_cons_self
    have hr : ∀ z ∈ rest, 1 ≤ z ∧ z ≤ D := fun z hz => hrest z (List.mem_cons_of_mem y hz)
    rw [translateLtToLeGo] at hx
    split_ifs at hx with h1 h2
    · simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx1 | rfl | hx2
      · exact hhs x hx1
      · exact hg
      · refine translateLtToLeGo_mem hLD (some (y, [])) rest ?_ hr x hx2
        intro g' hs' heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨hy, fun _ h => by simp at h⟩
    · simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx1 | rfl | hx2
      · exact hhs x hx1
      · exact hg
      · exact translateLtToLeGo_mem hLD none rest (fun _ _ h => by simp at h) hr x hx2
    · refine translateLtToLeGo_mem hLD (some (g, hs ++ [y])) rest ?_ hr x hx
      intro g' hs' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨hg, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact hhs z hz1
      · rw [List.mem_singleton.mp hz2]; exact hy

theorem stripLeadingGe2_eval (ε : ℕ → Bool) (w : EntryWord) :
    evalMixed ε (stripLeadingGe2 w) = evalMixed ε w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    unfold stripLeadingGe2 at ih ⊢
    rw [List.dropWhile_cons]
    by_cases hg : 2 ≤ g
    · simp only [decide_eq_true hg, ↓reduceIte]
      rw [ih]
      simp only [evalMixed, evalMixedFrom_cons]
      rw [stepMixed_initState_of_ge_two ε hg]
    · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]

theorem stripLeadingGe2_mem {D : ℕ} :
    ∀ {w : EntryWord}, (∀ x ∈ w, 1 ≤ x ∧ x ≤ D) →
      ∀ x ∈ stripLeadingGe2 w, 1 ≤ x ∧ x ≤ D
  | [], _, _, hx => by simp [stripLeadingGe2] at hx
  | g :: rest, hw, x, hx => by
    unfold stripLeadingGe2 at hx
    rw [List.dropWhile_cons] at hx
    by_cases hg : 2 ≤ g
    · simp only [decide_eq_true hg, ↓reduceIte] at hx
      exact stripLeadingGe2_mem (fun y hy => hw y (List.mem_cons_of_mem g hy)) x hx
    · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte] at hx
      exact hw x hx

theorem stripLeadingGe2_valid {D : ℕ} :
    ∀ {w : EntryWord}, (∀ x ∈ w, 1 ≤ x ∧ x ≤ D) →
      stripLeadingGe2 w ≠ [] → ValidWord D (stripLeadingGe2 w)
  | [], _, hne => absurd rfl hne
  | g :: rest, hw, hne => by
    have hmem := stripLeadingGe2_mem hw
    unfold stripLeadingGe2 at hne ⊢
    rw [List.dropWhile_cons] at hne ⊢
    by_cases hg : 2 ≤ g
    · simp only [decide_eq_true hg, ↓reduceIte] at hne ⊢
      exact stripLeadingGe2_valid (fun y hy => hw y (List.mem_cons_of_mem g hy)) hne
    · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hg_mem : 1 ≤ g ∧ g ≤ D := hw g List.mem_cons_self
      have hg1 : g = 1 := by omega
      exact ⟨by simp [hg1], hw⟩

/-- Range preservation for `translateLtToLe`. -/
theorem translateLtToLe_mem {L D : ℕ} (hLD : L + 1 ≤ D) {w : EntryWord}
    (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ D) :
    ∀ x ∈ translateLtToLe L w, 1 ≤ x ∧ x ≤ D :=
  stripLeadingGe2_mem
    (translateLtToLeGo_mem hLD none w (fun _ _ h => by simp at h) hw)

private theorem translateLtToLeGo_eval (ε : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) :
    ∀ (rest : EntryWord) (st : Option (ℕ × EntryWord)) (H : ℕ → ℕ),
      (∀ g hs, st = some (g, hs) → g ≤ L ∧ ∀ h ∈ hs, L + 2 ≤ h) →
      EqTail L
        (evalMixedFrom (Function.update ε (L - 1) false) (translateLtToLeGo L st rest) H)
        (match st with
         | none => evalMixedFrom (Function.update ε (L - 1) true) rest H
         | some (g, hs) =>
             evalMixedFrom (Function.update ε (L - 1) true) rest
               (evalMixedFrom (Function.update ε (L - 1) true) hs (stepLow ε L g H)))
  | [], none, H, _ => fun _ _ => rfl
  | [], some (g, hs), H, hst => by
    obtain ⟨_, hhs⟩ := hst g hs rfl
    simp only [translateLtToLeGo]
    rw [evalMixedFrom_high_eq ε hL hhs H, stepLow_comm_evalMixedFrom_high ε _ hhs H]
    intro k hk
    exact (stepLow_eq_of_gt ε L g _ (by omega : L < k)).symm
  | x :: rest, none, H, _ => by
    set εle := Function.update ε (L - 1) false
    set εlt := Function.update ε (L - 1) true
    rw [translateLtToLeGo]
    split_ifs with h1
    · simp only [evalMixedFrom_cons]
      have ih := translateLtToLeGo_eval ε hL rest (some (x, [])) (stepMixed εle (L + 1) H)
        (fun g hs heq => by
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨h1, fun _ h => by simp at h⟩)
      have hst_eq : stepLow ε L x (stepMixed εle (L + 1) H) = stepMixed εlt x H := by
        rw [stepMixed_U_eq ε hL H, ← stepMixed_lt_eq_L_comp_U ε hL h1 H]
      simpa only [evalMixedFrom_nil, hst_eq] using ih
    · simp only [evalMixedFrom_cons]
      have hstep : stepMixed εle x H = stepMixed εlt x H := by
        by_cases hx : x = L + 1
        · subst hx; exact stepMixed_U_eq ε hL H
        · exact stepMixed_high_eq ε hL (by omega : L + 2 ≤ x) H
      rw [hstep]
      exact translateLtToLeGo_eval ε hL rest none (stepMixed εlt x H)
        (fun _ _ h => by simp at h)
  | x :: rest, some (g, hs), H, hst => by
    set εle := Function.update ε (L - 1) false
    set εlt := Function.update ε (L - 1) true
    obtain ⟨hg, hhs⟩ := hst g hs rfl
    rw [translateLtToLeGo]
    split_ifs with h1 h2
    · simp only [evalMixedFrom_append, evalMixedFrom_cons]
      have ih := translateLtToLeGo_eval ε hL rest (some (x, []))
        (stepMixed εle g (evalMixedFrom εle hs H))
        (fun g' hs' heq => by
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨h1, fun _ h => by simp at h⟩)
      have hst_eq : stepLow ε L x (stepMixed εle g (evalMixedFrom εle hs H)) =
          stepMixed εlt x (evalMixedFrom εlt hs (stepLow ε L g H)) := by
        rw [stepMixed_le_eq_U_comp_L ε hL hg _, evalMixedFrom_high_eq ε hL hhs H,
          ← stepLow_comm_evalMixedFrom_high ε εlt hhs H,
          stepMixed_U_eq ε hL _, ← stepMixed_lt_eq_L_comp_U ε hL h1 _]
      simpa only [evalMixedFrom_nil, hst_eq] using ih
    · subst h2
      simp only [evalMixedFrom_append, evalMixedFrom_cons]
      have ih := translateLtToLeGo_eval ε hL rest none
        (stepMixed εle g (evalMixedFrom εle hs H))
        (fun _ _ h => by simp at h)
      have hst_eq : stepMixed εle g (evalMixedFrom εle hs H) =
          stepMixed εlt (L + 1) (evalMixedFrom εlt hs (stepLow ε L g H)) := by
        rw [stepMixed_le_eq_U_comp_L ε hL hg _, evalMixedFrom_high_eq ε hL hhs H,
          ← stepLow_comm_evalMixedFrom_high ε εlt hhs H, stepMixed_U_eq ε hL _]
      simpa only [hst_eq] using ih
    · have hxge : L + 2 ≤ x := by omega
      have hhs' : ∀ h ∈ hs ++ [x], L + 2 ≤ h := by
        intro h hh
        rcases List.mem_append.mp hh with hh1 | hh2
        · exact hhs h hh1
        · rw [List.mem_singleton.mp hh2]; exact hxge
      have ih := translateLtToLeGo_eval ε hL rest (some (g, hs ++ [x])) H
        (fun g' hs' heq => by
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨hg, hhs'⟩)
      simpa only [evalMixedFrom_append, evalMixedFrom_cons, evalMixedFrom_nil] using ih

/-- **Exact Tail Preservation (`< → ≤`):**
`translateLtToLe L w` under `ε_{L-1} = false` preserves every coordinate `k ≥ L + 1`
(in particular `H_D` and `H_{D+1}` whenever `L + 1 ≤ D`). -/
theorem translateLtToLe_preserves_tail (ε : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) (w : EntryWord) :
    EqTail L
      (evalMixed (Function.update ε (L - 1) false) (translateLtToLe L w))
      (evalMixed (Function.update ε (L - 1) true) w) := by
  unfold translateLtToLe
  rw [stripLeadingGe2_eval]
  exact translateLtToLeGo_eval ε hL w none initState (fun _ _ h => by simp at h)

/-! ### Section 4: Bridge Between `NestedChains.hW` and `evalMixed` -/

private theorem wordSets_append_singleton_local (D : ℕ) (w : EntryWord) (g k : ℕ) :
    wordSets D (w ++ [g]) k =
      if g ≤ min (k + 1) D then insert w.length (wordSets D w k) else wordSets D w k := by
  ext idx
  simp only [wordSets, List.length_append, List.length_cons, List.length_nil]
  by_cases hg : g ≤ min (k + 1) D
  · rw [if_pos hg]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hidx, hle⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
      · right
        rw [List.getD_append _ _ _ _ hlt] at hle
        exact ⟨hlt, hle⟩
      · left; rfl
    · rintro (rfl | ⟨hlt, hle⟩)
      · exact ⟨Nat.lt_succ_self _, by simp [hg]⟩
      · exact ⟨by omega, by rw [List.getD_append _ _ _ _ hlt]; exact hle⟩
  · rw [if_neg hg]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hidx, hle⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
      · rw [List.getD_append _ _ _ _ hlt] at hle
        exact ⟨hlt, hle⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hle
        exact absurd hle hg
    · rintro ⟨hlt, hle⟩
      exact ⟨by omega, by rw [List.getD_append _ _ _ _ hlt]; exact hle⟩

private theorem mem_wordSets_append_lt_local {D : ℕ} {w : EntryWord} {g k v : ℕ}
    (hv : v < w.length) :
    v ∈ wordSets D (w ++ [g]) k ↔ v ∈ wordSets D w k := by
  rw [wordSets_append_singleton_local]
  split_ifs <;> simp [Finset.mem_insert, Nat.ne_of_lt hv]

private theorem wordRel_le {α : Type*} [LinearOrder α] (ε : ℕ → Bool) (i : ℕ) {u v : α}
    (h : wordRel ε i u v) : u ≤ v := by
  unfold wordRel at h
  split_ifs at h
  · exact h.le
  · exact h

private theorem endsW_wordSets_append_lt (D : ℕ) (w : EntryWord) (g : ℕ) (ε : ℕ → Bool)
    (k v : ℕ) (hv : v < w.length) :
    endsW (wordSets D (w ++ [g])) ε k v = endsW (wordSets D w) ε k v := by
  induction k generalizing v with
  | zero =>
    simp only [endsW_zero, mem_wordSets_append_lt_local hv]
  | succ k ih =>
    rw [endsW_succ, endsW_succ]
    by_cases hv_mem : v ∈ wordSets D w (k + 1)
    · rw [if_pos ((mem_wordSets_append_lt_local hv).mpr hv_mem), if_pos hv_mem]
      have hfil : (wordSets D (w ++ [g]) k).filter (fun u => wordRel ε k u v) =
          (wordSets D w k).filter (fun u => wordRel ε k u v) := by
        rw [wordSets_append_singleton_local]
        split_ifs
        · rw [Finset.filter_insert, if_neg]
          intro hrel
          have := wordRel_le ε k hrel
          omega
        · rfl
      rw [hfil]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_lt : u < w.length := by
        have := (Finset.mem_filter.mp hu).1
        simp only [wordSets, Finset.mem_filter, Finset.mem_range] at this
        exact this.1
      exact ih u hu_lt
    · rw [if_neg (fun h => hv_mem ((mem_wordSets_append_lt_local hv).mp h)), if_neg hv_mem]

private theorem hW_wordSets_append_eq (D : ℕ) (w : EntryWord) (g : ℕ)
    (hg : 1 ≤ g ∧ g ≤ D) (ε : ℕ → Bool) (k : ℕ) :
    hW (wordSets D (w ++ [g])) ε k =
      stepMixed ε g (fun j => hW (wordSets D w) ε j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot : w.length ∉ wordSets D w k := by
      simp only [wordSets, Finset.mem_filter, Finset.mem_range]; omega
    have hsum_eq : hW (wordSets D (w ++ [g])) ε (k + 1) =
        hW (wordSets D w) ε (k + 1) +
          if g ≤ min (k + 1) D then endsW (wordSets D (w ++ [g])) ε k w.length else 0 := by
      change ∑ v ∈ wordSets D (w ++ [g]) k, endsW (wordSets D (w ++ [g])) ε k v =
        (∑ v ∈ wordSets D w k, endsW (wordSets D w) ε k v) + _
      rw [wordSets_append_singleton_local]
      split_ifs with hcond
      · rw [Finset.sum_insert hnot, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lt : u < w.length := by
          simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hu
          exact hu.1
        exact endsW_wordSets_append_lt D w g ε k u hu_lt
      · rw [Nat.add_zero]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lt : u < w.length := by
          simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hu
          exact hu.1
        exact endsW_wordSets_append_lt D w g ε k u hu_lt
    have hmem_last : w.length ∈ wordSets D (w ++ [g]) k ↔ g ≤ min (k + 1) D := by
      rw [wordSets_append_singleton_local]
      split_ifs with h
      · simp [h]
      · simp [hnot, h]
    cases k with
    | zero =>
      rw [hsum_eq, stepMixed]
      have hmin : min (0 + 1) D = 1 := by omega
      rw [hmin]
      by_cases hlt : 1 < g
      · rw [if_neg (by omega), if_pos hlt, Nat.add_zero]
      · rw [if_pos (by omega), if_neg hlt, endsW_zero, if_pos (hmem_last.mpr (by omega))]
        rfl
    | succ i =>
      rw [hsum_eq, stepMixed]
      have hg_iff : g ≤ min (i + 2) D ↔ ¬ (i + 2 < g) := by omega
      by_cases hlt : i + 2 < g
      · rw [if_neg (by omega), if_pos hlt, Nat.add_zero]
      · rw [if_pos (by omega), if_neg hlt, endsW_succ, if_pos (hmem_last.mpr (by omega))]
        cases hε : ε i with
        | true =>
          simp only [↓reduceIte]
          congr 1
          have hfil : (wordSets D (w ++ [g]) i).filter (fun u => wordRel ε i u w.length) =
              wordSets D w i := by
            ext u
            simp only [Finset.mem_filter, wordRel, hε, ↓reduceIte]
            constructor
            · rintro ⟨hu, hlt_u⟩
              exact (mem_wordSets_append_lt_local hlt_u).mp hu
            · intro hu
              have hu_lt : u < w.length := by
                simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hu
                exact hu.1
              exact ⟨(mem_wordSets_append_lt_local hu_lt).mpr hu, hu_lt⟩
          rw [hfil]
          change ∑ u ∈ wordSets D w i, endsW (wordSets D (w ++ [g])) ε i u =
            ∑ u ∈ wordSets D w i, endsW (wordSets D w) ε i u
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_lt : u < w.length := by
            simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hu
            exact hu.1
          exact endsW_wordSets_append_lt D w g ε i u hu_lt
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← ih]
          congr 1
          have hfil : (wordSets D (w ++ [g]) i).filter (fun u => wordRel ε i u w.length) =
              wordSets D (w ++ [g]) i := by
            refine Finset.filter_true_of_mem fun u hu => ?_
            simp only [wordRel, hε, Bool.false_eq_true, ↓reduceIte]
            simp only [wordSets, Finset.mem_filter, Finset.mem_range, List.length_append,
              List.length_cons, List.length_nil] at hu
            omega
          rw [hfil]
          rfl

/-- **Word-to-Nested-Set Bridge (`hW_wordSets_eq_evalMixed`):**
For any word `w` with entries in `1..D` and any relation word `ε : ℕ → Bool`,
`NestedChains.hW (wordSets D w) ε k = evalMixed ε w k` for every `k : ℕ`. -/
theorem hW_wordSets_eq_evalMixed {D : ℕ} {w : EntryWord} (hw : ∀ g ∈ w, 1 ≤ g ∧ g ≤ D)
    (ε : ℕ → Bool) (k : ℕ) :
    hW (wordSets D w) ε k = evalMixed ε w k := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp [hW, wordSets, evalMixed, initState]
  | append_singleton w g ih =>
    have hw' : ∀ x ∈ w, 1 ≤ x ∧ x ≤ D := fun x hx => hw x (List.mem_append_left [g] hx)
    have hg : 1 ≤ g ∧ g ≤ D := hw g (List.mem_append_right w List.mem_cons_self)
    rw [hW_wordSets_append_eq D w g hg ε k, evalMixed_append_singleton]
    have hfun : (fun j => hW (wordSets D w) ε j) = evalMixed ε w := funext fun j => ih hw' j
    rw [hfun]

/-! ### Section 5: General Nested Family Reduction (`Finset α → EntryWord`) -/

private theorem endsW_congr_sets {α : Type*} [LinearOrder α]
    {A B : ℕ → Finset α} {ε : ℕ → Bool} {n : ℕ}
    (hAB : ∀ i ≤ n, A i = B i) (v : α) :
    endsW A ε n v = endsW B ε n v := by
  induction n generalizing v with
  | zero =>
    rw [endsW_zero, endsW_zero, hAB 0 le_rfl]
  | succ n ih =>
    rw [endsW_succ, endsW_succ, hAB (n + 1) le_rfl, hAB n (by omega)]
    exact if_congr Iff.rfl
      (Finset.sum_congr rfl fun u _ => ih (fun i hi => hAB i (by omega)) u) rfl

private theorem hW_congr_sets {α : Type*} [LinearOrder α]
    {A B : ℕ → Finset α} {ε : ℕ → Bool} {D : ℕ}
    (hAB : ∀ i < D, A i = B i) :
    hW A ε D = hW B ε D := by
  cases D with
  | zero => rfl
  | succ n =>
    simp only [hW, hAB n (Nat.lt_succ_self n)]
    exact Finset.sum_congr rfl fun v _ =>
      endsW_congr_sets (fun i hi => hAB i (by omega)) v

private theorem hW_shrink_le {α : Type*} [LinearOrder α]
    (A : ℕ → Finset α) (hA : Monotone A) (ε : ℕ → Bool) {D : ℕ} (hD : 1 ≤ D) :
    let A' := fun i => A (min i (D - 1))
    Monotone A' ∧ A' D = A' (D - 1) ∧ hW A' ε D = hW A ε D ∧
      hW A' ε (D + 1) ≤ hW A ε (D + 1) ∧
      (A D = A (D - 1) → hW A' ε (D + 1) = hW A ε (D + 1)) := by
  intro A'
  have hmono : Monotone A' := fun i j hij => hA (min_le_min hij le_rfl)
  have hAD : A' D = A' (D - 1) := by
    simp [A']
  have hD_eq : hW A' ε D = hW A ε D := by
    apply hW_congr_sets
    intro i hi
    simp [A', Nat.min_eq_left (by omega : i ≤ D - 1)]
  have h1_le : hW A' ε (D + 1) ≤ hW A ε (D + 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
    change ∑ v ∈ A' (n + 1), endsW A' ε (n + 1) v ≤ ∑ v ∈ A (n + 1), endsW A ε (n + 1) v
    have hsub : A' (n + 1) ⊆ A (n + 1) := by
      simp only [A', Nat.add_sub_cancel, Nat.min_eq_right (Nat.le_succ n)]
      exact hA (Nat.le_succ n)
    have hpt : ∀ v ∈ A' (n + 1), endsW A' ε (n + 1) v = endsW A ε (n + 1) v := by
      intro v hv
      rw [endsW_succ, endsW_succ, if_pos hv, if_pos (hsub hv)]
      have hAn : A' n = A n := by simp [A']
      rw [hAn]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact endsW_congr_sets (fun i hi => by simp [A', Nat.min_eq_left hi]) u
    calc ∑ v ∈ A' (n + 1), endsW A' ε (n + 1) v
        = ∑ v ∈ A' (n + 1), endsW A ε (n + 1) v := Finset.sum_congr rfl hpt
      _ ≤ ∑ v ∈ A (n + 1), endsW A ε (n + 1) v := Finset.sum_le_sum_of_subset hsub
  have h1_eq : A D = A (D - 1) → hW A' ε (D + 1) = hW A ε (D + 1) := by
    intro heq
    apply hW_congr_sets
    intro i hi
    by_cases hiD : i < D
    · simp [A', Nat.min_eq_left (by omega : i ≤ D - 1)]
    · have hi_eq : i = D := by omega
      rw [hi_eq]
      simp [A', heq]
  exact ⟨hmono, hAD, hD_eq, h1_le, h1_eq⟩

/-- Every finite nested family `A : ℕ → Finset α` (`A D = A (D - 1)`) in an arbitrary
linear order `α` has an entry word `w` (`∀ g ∈ w, 1 ≤ g ∧ g ≤ D`) realizing the exact same
`hW`-counts for every `ε : ℕ → Bool` and every length `k ≤ D + 1`. -/
theorem exists_word_of_nested_sets {α : Type*} [LinearOrder α]
    (A : ℕ → Finset α) (hA : Monotone A) {D : ℕ} (hD : 1 ≤ D) (hAD : A D = A (D - 1)) :
    ∃ w : EntryWord, (∀ g ∈ w, 1 ≤ g ∧ g ≤ D) ∧
      ∀ (ε : ℕ → Bool) (k : ℕ), k ≤ D + 1 → hW A ε k = evalMixed ε w k := by
  classical
  set S : Finset α := A (D - 1)
  set m : ℕ := S.card
  set e : Fin m ↪o α := S.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin m, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have he_surj : ∀ v ∈ S, ∃ i : Fin m, e i = v := by
    intro v hv
    have hr : v ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact hv
    exact hr
  let lvl : Fin m → ℕ := fun i =>
    Nat.find (⟨D, hD, he_mem i⟩ : ∃ g, 1 ≤ g ∧ e i ∈ A (g - 1))
  have hlvl_spec : ∀ i : Fin m, 1 ≤ lvl i ∧ lvl i ≤ D ∧ e i ∈ A (lvl i - 1) := by
    intro i
    have hfind := Nat.find_spec (⟨D, hD, he_mem i⟩ : ∃ g, 1 ≤ g ∧ e i ∈ A (g - 1))
    have hle : lvl i ≤ D := Nat.find_min' _ ⟨hD, he_mem i⟩
    exact ⟨hfind.1, hle, hfind.2⟩
  have hlvl_iff : ∀ (i : Fin m) (k : ℕ), k ≤ D → (lvl i ≤ min (k + 1) D ↔ e i ∈ A k) := by
    intro i k hk
    have hmin_eq : min (k + 1) D - 1 = min k (D - 1) := by omega
    have hAk : A k = A (min k (D - 1)) := by
      by_cases h : k ≤ D - 1
      · simp [Nat.min_eq_left h]
      · have hkD : k = D := by omega
        rw [hkD, Nat.min_eq_right (by omega : D - 1 ≤ D), hAD]
    rw [hAk]
    constructor
    · intro hle
      have h1 : lvl i - 1 ≤ min k (D - 1) := by omega
      exact hA h1 (hlvl_spec i).2.2
    · intro hmem
      have hfind : lvl i ≤ min k (D - 1) + 1 :=
        Nat.find_min' (⟨D, hD, he_mem i⟩ : ∃ g, 1 ≤ g ∧ e i ∈ A (g - 1))
          ⟨(by omega : 1 ≤ min k (D - 1) + 1), by simpa using hmem⟩
      omega
  let w : EntryWord := List.ofFn lvl
  have hw_len : w.length = m := List.length_ofFn
  have hw_mem : ∀ g ∈ w, 1 ≤ g ∧ g ≤ D := by
    intro g hg
    rw [List.mem_ofFn] at hg
    rcases hg with ⟨i, rfl⟩
    exact ⟨(hlvl_spec i).1, (hlvl_spec i).2.1⟩
  have hmem_ws : ∀ (k : ℕ), k ≤ D → ∀ (i : Fin m),
      (i : ℕ) ∈ wordSets D w k ↔ e i ∈ A k := by
    intro k hk i
    simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len, i.isLt, true_and]
    have hget : w.getD (i : ℕ) 0 = lvl i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hw_len]; exact i.isLt)]
      simp [w]
    rw [hget]
    exact hlvl_iff i k hk
  refine ⟨w, hw_mem, fun ε k hk => ?_⟩
  rw [← hW_wordSets_eq_evalMixed hw_mem ε k]
  have hends : ∀ (n : ℕ), n ≤ D → ∀ (i : Fin m),
      endsW A ε n (e i) = endsW (wordSets D w) ε n (i : ℕ) := by
    intro n hn
    induction n with
    | zero =>
      intro i
      rw [endsW_zero, endsW_zero]
      simp [hmem_ws 0 (Nat.zero_le D) i]
    | succ n ih =>
      intro i
      rw [endsW_succ, endsW_succ]
      by_cases hmem : e i ∈ A (n + 1)
      · rw [if_pos hmem, if_pos ((hmem_ws (n + 1) hn i).mpr hmem)]
        refine (Finset.sum_nbij (fun j : ℕ => if hj : j < m then e ⟨j, hj⟩ else e i)
          ?_ ?_ ?_ ?_).symm
        · intro j hj
          simp only [Finset.mem_filter] at hj ⊢
          have hj_lt : j < m := by
            simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj
            exact hj.1.1
          rw [dif_pos hj_lt]
          refine ⟨(hmem_ws n (by omega) ⟨j, hj_lt⟩).mp hj.1, ?_⟩
          have hrel := hj.2
          unfold wordRel at hrel ⊢
          split_ifs at hrel ⊢
          · exact e.lt_iff_lt.mpr (show (⟨j, hj_lt⟩ : Fin m) < i from hrel)
          · exact e.le_iff_le.mpr (show (⟨j, hj_lt⟩ : Fin m) ≤ i from hrel)
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
          have h1 : j₁ < m := by
            simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj₁
            exact hj₁.1.1
          have h2 : j₂ < m := by
            simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj₂
            exact hj₂.1.1
          dsimp only at heq
          rw [dif_pos h1, dif_pos h2] at heq
          exact congrArg Fin.val (e.injective heq)
        · intro u hu
          simp only [Finset.mem_coe, Finset.mem_filter] at hu
          have huS : u ∈ S := hA (by omega : n ≤ D - 1) hu.1
          obtain ⟨j, rfl⟩ := he_surj u huS
          refine ⟨(j : ℕ), ?_, by dsimp only; rw [dif_pos j.isLt]⟩
          simp only [Finset.mem_coe, Finset.mem_filter]
          refine ⟨(hmem_ws n (by omega) j).mpr hu.1, ?_⟩
          have hrel := hu.2
          unfold wordRel at hrel ⊢
          split_ifs at hrel ⊢
          · exact e.lt_iff_lt.mp hrel
          · exact e.le_iff_le.mp hrel
        · intro j hj
          simp only [Finset.mem_filter] at hj
          have hj_lt : j < m := by
            simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj
            exact hj.1.1
          dsimp only
          rw [dif_pos hj_lt]
          exact (ih (by omega) ⟨j, hj_lt⟩).symm
      · rw [if_neg hmem, if_neg (fun h => hmem ((hmem_ws (n + 1) hn i).mp h))]
  cases k with
  | zero => rfl
  | succ n =>
    change ∑ v ∈ A n, endsW A ε n v = ∑ j ∈ wordSets D w n, endsW (wordSets D w) ε n j
    have hnD : n ≤ D := by omega
    have hAn_sub : A n ⊆ S := by
      by_cases h : n ≤ D - 1
      · exact hA h
      · have hn_eq : n = D := by omega
        subst hn_eq
        rw [hAD]
    refine (Finset.sum_bij
      (fun j hj =>
        e ⟨j, by
          simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj
          exact hj.1⟩)
      ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hj_lt : j < m := by
        simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj
        exact hj.1
      exact (hmem_ws n hnD ⟨j, hj_lt⟩).mp hj
    · intro j₁ hj₁ j₂ hj₂ heq
      exact congrArg Fin.val (e.injective heq)
    · intro v hv
      obtain ⟨j, rfl⟩ := he_surj v (hAn_sub hv)
      exact ⟨(j : ℕ), (hmem_ws n hnD j).mpr hv, rfl⟩
    · intro j hj
      have hj_lt : j < m := by
        simp only [wordSets, Finset.mem_filter, Finset.mem_range, hw_len] at hj
        exact hj.1
      exact (hends n hnD ⟨j, hj_lt⟩).symm

/-! ### Section 6: Theorem 6.3A — Complete Mixed-Word Equivalence Theorem -/

/-- Exact set of realizable count pairs `(h_A^ε(D), h_A^{ε≤}(D + 1))` over all finite nested
families `A : ℕ → Finset ℕ` with `A D = A (D - 1)`. -/
def realizablePairs (D : ℕ) (ε : ℕ → Bool) : Set (ℕ × ℕ) :=
  {p | ∃ A : ℕ → Finset ℕ, Monotone A ∧ A D = A (D - 1) ∧
    hW A ε D = p.1 ∧ hW A (Function.update ε (D - 1) false) (D + 1) = p.2}

/-- Word characterization of `realizablePairs D ε`. -/
theorem mem_realizablePairs_iff_word {D : ℕ} (hD : 1 ≤ D) (ε : ℕ → Bool) (p : ℕ × ℕ) :
    p ∈ realizablePairs D ε ↔
      ∃ w : EntryWord, (∀ g ∈ w, 1 ≤ g ∧ g ≤ D) ∧
        evalMixed (Function.update ε (D - 1) false) w D = p.1 ∧
        evalMixed (Function.update ε (D - 1) false) w (D + 1) = p.2 := by
  set εle := Function.update ε (D - 1) false
  constructor
  · rintro ⟨A, hA, hAD, h1, h2⟩
    obtain ⟨w, hw, heval⟩ := exists_word_of_nested_sets A hA hD hAD
    refine ⟨w, hw, ?_, ?_⟩
    · rw [← heval εle D (by omega), ← h1]
      exact hW_congr A (fun i hi => Function.update_of_ne (by omega) false ε)
    · rw [← heval εle (D + 1) le_rfl, h2]
  · rintro ⟨w, hw, h1, h2⟩
    refine ⟨wordSets D w, wordSets_mono D w, ?_, ?_, ?_⟩
    · ext idx
      simp [wordSets, show D - 1 + 1 = D by omega]
    · rw [hW_wordSets_eq_evalMixed hw ε D, ← h1]
      exact evalMixed_congr w (fun i hi => (Function.update_of_ne (by omega) false ε).symm)
    · rw [hW_wordSets_eq_evalMixed hw εle (D + 1), h2]

/-- Single-cut invariance of `realizablePairs D`: flipping `ε (L - 1)` (`1 ≤ L ≤ D - 1`)
leaves `realizablePairs D ε` completely unchanged. -/
theorem realizablePairs_flip {D L : ℕ} (hL1 : 1 ≤ L) (hLD : L + 1 ≤ D) (ε : ℕ → Bool) :
    realizablePairs D (Function.update ε (L - 1) false) =
      realizablePairs D (Function.update ε (L - 1) true) := by
  have hD : 1 ≤ D := by omega
  have hne : L - 1 ≠ D - 1 := by omega
  set εbase := Function.update ε (D - 1) false
  have hupd_le : Function.update (Function.update ε (L - 1) false) (D - 1) false =
      Function.update εbase (L - 1) false :=
    Function.update_comm hne false false ε
  have hupd_lt : Function.update (Function.update ε (L - 1) true) (D - 1) false =
      Function.update εbase (L - 1) true :=
    Function.update_comm hne true false ε
  ext p
  rw [mem_realizablePairs_iff_word hD, mem_realizablePairs_iff_word hD, hupd_le, hupd_lt]
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    refine ⟨translateLeToLt L w, translateLeToLt_mem hLD hw, ?_, ?_⟩
    · rw [translateLeToLt_preserves_all εbase hL1 w, h1]
    · rw [translateLeToLt_preserves_all εbase hL1 w, h2]
  · rintro ⟨w, hw, h1, h2⟩
    refine ⟨translateLtToLe L w, translateLtToLe_mem hLD hw, ?_, ?_⟩
    · rw [translateLtToLe_preserves_tail εbase hL1 w D hLD, h1]
    · rw [translateLtToLe_preserves_tail εbase hL1 w (D + 1) (by omega), h2]

/-- Prefix-zeroing induction: clearing the first `m ≤ D - 1` entries of `ε` preserves
`realizablePairs D ε`. -/
private theorem realizablePairs_clear_prefix {D : ℕ} (hD : 1 ≤ D) (ε : ℕ → Bool) :
    ∀ m : ℕ, m ≤ D - 1 →
      realizablePairs D ε =
        realizablePairs D (fun i => if i < m then false else ε i)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [realizablePairs_clear_prefix hD ε m (by omega)]
    set εm : ℕ → Bool := fun i => if i < m then false else ε i
    have hL1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hLD : (m + 1) + 1 ≤ D := by omega
    have hnext : (fun i => if i < m + 1 then false else ε i) = Function.update εm m false := by
      funext i
      by_cases hi : i = m
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        have hiff : i < m + 1 ↔ i < m := by omega
        simp [εm, hiff]
    rw [hnext]
    cases hεm : εm m with
    | false =>
      have heq : Function.update εm m false = εm := Function.update_eq_self_iff.mpr hεm.symm
      rw [heq]
    | true =>
      have heq : Function.update εm m true = εm := Function.update_eq_self_iff.mpr hεm.symm
      have hflip := realizablePairs_flip (D := D) (L := m + 1) hL1 hLD εm
      simp only [Nat.add_sub_cancel, heq] at hflip
      exact hflip.symm

/-- **Theorem 6.3A(1) — Exact Realizable-Set Invariance (`R_D(ε) = R_D(≤^{D-1})`):**
For every `D ≥ 1` and every mixed relation word `ε : ℕ → Bool`, the set of achievable count pairs
`(h_A^ε(D), h_A^{ε≤}(D + 1))` over nested families with `A_D = A_{D-1}` is completely independent
of `ε`. -/
theorem realizablePairs_eq_allLe {D : ℕ} (hD : 1 ≤ D) (ε : ℕ → Bool) :
    realizablePairs D ε = realizablePairs D (fun _ => false) := by
  rw [realizablePairs_clear_prefix hD ε (D - 1) le_rfl]
  ext p
  rw [mem_realizablePairs_iff_word hD, mem_realizablePairs_iff_word hD]
  have hcongr : ∀ w : EntryWord, ∀ k ≤ D + 1,
      evalMixed (Function.update (fun i => if i < D - 1 then false else ε i) (D - 1) false) w k =
        evalMixed (Function.update (fun _ => false) (D - 1) false) w k := by
    intro w k hk
    refine evalMixed_congr w fun i hi => ?_
    by_cases hEq : i = D - 1
    · subst hEq; simp
    · rw [Function.update_of_ne hEq, Function.update_of_ne hEq]
      rw [if_pos (by omega)]
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    exact ⟨w, hw, by rw [← hcongr w D (by omega), h1], by rw [← hcongr w (D + 1) le_rfl, h2]⟩
  · rintro ⟨w, hw, h1, h2⟩
    exact ⟨w, hw, by rw [hcongr w D (by omega), h1], by rw [hcongr w (D + 1) le_rfl, h2]⟩

/-- Minimum `h_A^{ε≤}(D + 1)` over all finite nested families `A : ℕ → Finset ℕ`
with `h_A^ε(D) = x`. -/
noncomputable def F_mixed_le (D : ℕ) (ε : ℕ → Bool) (x : ℕ) : ℕ :=
  sInf {y : ℕ | ∃ A : ℕ → Finset ℕ, Monotone A ∧
    hW A ε D = x ∧ hW A (Function.update ε (D - 1) false) (D + 1) = y}

/-- Minimum `h_A^{ε<}(D + 1)` over all finite nested families `A : ℕ → Finset ℕ`
with `h_A^ε(D) = x`. -/
noncomputable def F_mixed_lt (D : ℕ) (ε : ℕ → Bool) (x : ℕ) : ℕ :=
  sInf {y : ℕ | ∃ A : ℕ → Finset ℕ, Monotone A ∧
    hW A ε D = x ∧ hW A (Function.update ε (D - 1) true) (D + 1) = y}

/-- Mixed-word weak-end Theorem 4.3 excess `F_D^{ε≤}(x) - Φ_D(x)`. -/
noncomputable def delta_mixed_le (D : ℕ) (ε : ℕ → Bool) (x : ℕ) : ℕ :=
  F_mixed_le D ε x - Macaulay.Phi D x

/-- Mixed-word strict-end Theorem 4.3 excess `F_D^{ε<}(x) - (Φ_D(x) - x)`. -/
noncomputable def delta_mixed_lt (D : ℕ) (ε : ℕ → Bool) (x : ℕ) : ℕ :=
  F_mixed_lt D ε x - (Macaulay.Phi D x - x)

/-- Every target `x ≥ 1` in dimension `D ≥ 1` is realized by a valid normalized word
`1 :: List.replicate (x - 1) D`. -/
theorem exists_validWord_realizing {D x : ℕ} (hD_pos : 1 ≤ D) (hx : 1 ≤ x) :
    ∃ w : EntryWord, ValidWord D w ∧ hD D w = x := by
  let w : EntryWord := 1 :: List.replicate (x - 1) D
  have hw : ValidWord D w := by
    refine ⟨rfl, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨le_rfl, hD_pos⟩
    · rw [List.mem_replicate] at hg'
      omega
  have heval : ∀ k : ℕ, (∀ j, 1 ≤ j → j < D → evalFun (1 :: List.replicate k D) j = 1) ∧
      evalFun (1 :: List.replicate k D) D = k + 1 := by
    intro k
    induction k with
    | zero =>
      simp only [List.replicate_zero, evalFun_singleton, Nat.zero_add, and_self, implies_true]
    | succ k ih =>
      have happ : 1 :: List.replicate (k + 1) D = (1 :: List.replicate k D) ++ [D] := by
        rw [List.replicate_succ', List.cons_append]
      rw [happ]
      constructor
      · intro j hj1 hjD
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [evalFun_succ, if_pos hjD, ih.1 (j' + 1) hj1 hjD]
      · obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
        rw [hd, evalFun_succ, if_neg (by omega), ← hd, ih.2]
        by_cases hd0 : d = 0
        · subst hd0; simp [evalFun_zero]
        · have h1 : evalFun ((1 :: List.replicate k D) ++ [D]) d = 1 := by
            obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
            rw [evalFun_succ, if_pos (by omega), ih.1 (d' + 1) (by omega) (by omega)]
          rw [h1]
  refine ⟨w, hw, ?_⟩
  rw [hD_eq_evalFun hD_pos]
  change evalFun (1 :: List.replicate (x - 1) D) D = x
  have h := (heval (x - 1)).2
  omega

/-- Every `ValidWord D w` realizing `(x, y)` in the all-weak model gives a pair in
`realizablePairs D (fun _ => false)`. -/
private theorem validWord_mem_realizablePairs_allLe {D : ℕ} (hD_pos : 1 ≤ D) {w : EntryWord}
    (hw : ValidWord D w) :
    (hD D w, hD1 D w) ∈ realizablePairs D (fun _ => false) := by
  rw [mem_realizablePairs_iff_word hD_pos]
  have hupd : Function.update (fun _ : ℕ => false) (D - 1) false = (fun _ => false) := by
    funext i; by_cases h : i = D - 1 <;> simp [h]
  rw [hupd]
  refine ⟨w, hw.2, ?_, ?_⟩
  · rw [evalMixed_allFalse_eq_evalFun, ← hD_eq_evalFun hD_pos]
  · rw [evalMixed_allFalse_eq_evalFun, ← hD1_eq_evalFun hD_pos (fun g hg => (hw.2 g hg).2)]

/-- Conversely, every pair `(x, y) ∈ realizablePairs D (fun _ => false)` with `x ≥ 1`
is realized by a normalized `ValidWord D w`. -/
private theorem exists_validWord_of_mem_realizablePairs_allLe {D x y : ℕ}
    (hD_pos : 1 ≤ D) (hx : 1 ≤ x) (hp : (x, y) ∈ realizablePairs D (fun _ => false)) :
    ∃ w : EntryWord, ValidWord D w ∧ hD D w = x ∧ hD1 D w = y := by
  rw [mem_realizablePairs_iff_word hD_pos] at hp
  have hupd : Function.update (fun _ : ℕ => false) (D - 1) false = (fun _ => false) := by
    funext i; by_cases h : i = D - 1 <;> simp [h]
  rw [hupd] at hp
  obtain ⟨w, hw, h1, h2⟩ := hp
  let w' := stripLeadingGe2 w
  have hw'_eval : evalMixed (fun _ => false) w' = evalMixed (fun _ => false) w :=
    stripLeadingGe2_eval (fun _ => false) w
  have hw'_ne : w' ≠ [] := by
    intro hnil
    have h0 : evalMixed (fun _ => false) w' D = 0 := by
      rw [hnil]; simp [evalMixed, initState, Nat.ne_of_gt hD_pos]
    rw [hw'_eval, h1] at h0
    omega
  have hw'_valid : ValidWord D w' := stripLeadingGe2_valid hw hw'_ne
  refine ⟨w', hw'_valid, ?_, ?_⟩
  · rw [hD_eq_evalFun hD_pos, ← evalMixed_allFalse_eq_evalFun, hw'_eval, h1]
  · rw [hD1_eq_evalFun hD_pos (fun g hg => (hw'_valid.2 g hg).2),
      ← evalMixed_allFalse_eq_evalFun, hw'_eval, h2]

/-- **Universal Lower Bound for Any Linear Order (`F_D^{nest}(x) ≤ h_A^{ε≤}(D + 1)`):**
For every linear order `α`, every nested family `A : ℕ → Finset α`, every `D ≥ 1`, and every
relation word `ε : ℕ → Bool` with `1 ≤ hW A ε D`, `F_nest D (hW A ε D) ≤ hW A (ε≤) (D + 1)`. -/
theorem F_nest_le_hW_le {α : Type*} [LinearOrder α]
    (A : ℕ → Finset α) (hA : Monotone A) (ε : ℕ → Bool) {D : ℕ} (hD_pos : 1 ≤ D)
    (hx : 1 ≤ hW A ε D) :
    F_nest D (hW A ε D) ≤ hW A (Function.update ε (D - 1) false) (D + 1) := by
  set εle := Function.update ε (D - 1) false
  have hsh := hW_shrink_le A hA εle hD_pos
  set A' := fun i => A (min i (D - 1))
  obtain ⟨hA'_mono, hA'_D, hA'_hD, hA'_le, _⟩ := hsh
  have hA'_hD_ε : hW A' ε D = hW A ε D := by
    have h1 : hW A' ε D = hW A' εle D :=
      hW_congr A' (fun i hi => (Function.update_of_ne (by omega) false ε).symm)
    have h2 : hW A εle D = hW A ε D :=
      hW_congr A (fun i hi => Function.update_of_ne (by omega) false ε)
    rw [h1, hA'_hD, h2]
  obtain ⟨w, hw, heval⟩ := exists_word_of_nested_sets A' hA'_mono hD_pos hA'_D
  have hmem_ε : (hW A ε D, hW A' εle (D + 1)) ∈ realizablePairs D ε := by
    rw [mem_realizablePairs_iff_word hD_pos]
    refine ⟨w, hw, ?_, ?_⟩
    · rw [← heval εle D (by omega), ← hA'_hD_ε]
      exact hW_congr A' (fun i hi => Function.update_of_ne (by omega) false ε)
    · rw [← heval εle (D + 1) le_rfl]
  rw [realizablePairs_eq_allLe hD_pos ε] at hmem_ε
  obtain ⟨w0, hw0, h0D, h0D1⟩ :=
    exists_validWord_of_mem_realizablePairs_allLe hD_pos hx hmem_ε
  exact (F_nest_le_of_word hw0 h0D).trans (by rw [h0D1]; exact hA'_le)

/-- **Universal Lower Bound for Strict-End Words (`F_D^{nest}(x) - x ≤ h_A^{ε<}(D + 1)`):** -/
theorem F_nest_sub_le_hW_lt {α : Type*} [LinearOrder α]
    (A : ℕ → Finset α) (hA : Monotone A) (ε : ℕ → Bool) {D : ℕ} (hD_pos : 1 ≤ D)
    (hx : 1 ≤ hW A ε D) :
    F_nest D (hW A ε D) - hW A ε D ≤ hW A (Function.update ε (D - 1) true) (D + 1) := by
  have hle := F_nest_le_hW_le A hA ε hD_pos hx
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have hwk := hW_weak_eq hA (Function.update ε n false) n (Function.update_self n false ε)
  have hupd_eq : Function.update (Function.update ε n false) n true =
      Function.update ε n true := by
    funext i
    by_cases hi : i = n
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have hcongr : hW A (Function.update ε n false) (n + 1) = hW A ε (n + 1) :=
    hW_congr A (fun i hi => Function.update_of_ne (by omega) false ε)
  rw [hupd_eq, hcongr] at hwk
  simp only [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by rfl] at hle ⊢
  omega

/-- **Theorem 6.3A(2a) — Exact Weak-End Identity (`F_D^{ε≤}(x) = F_D^{nest}(x)`):**
For every `D ≥ 1`, every `x ≥ 1`, and every relation word `ε : ℕ → Bool`,
`F_mixed_le D ε x = F_nest D x`. -/
theorem F_mixed_le_eq_F_nest {D x : ℕ} (hD_pos : 1 ≤ D) (hx : 1 ≤ x) (ε : ℕ → Bool) :
    F_mixed_le D ε x = F_nest D x := by
  have hne_w : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x := exists_validWord_realizing hD_pos hx
  obtain ⟨w0, hw0, hx0⟩ := hne_w
  have hmem0 : (x, hD1 D w0) ∈ realizablePairs D ε := by
    rw [realizablePairs_eq_allLe hD_pos ε, ← hx0]
    exact validWord_mem_realizablePairs_allLe hD_pos hw0
  obtain ⟨A0, hA0, _, hA0_D, hA0_D1⟩ := hmem0
  have hne_set : {y : ℕ | ∃ A : ℕ → Finset ℕ, Monotone A ∧
      hW A ε D = x ∧ hW A (Function.update ε (D - 1) false) (D + 1) = y}.Nonempty :=
    ⟨hD1 D w0, A0, hA0, hA0_D, hA0_D1⟩
  apply le_antisymm
  · refine le_F_nest_of_forall ⟨w0, hw0, hx0⟩ fun w hw hwx => ?_
    have hmem : (x, hD1 D w) ∈ realizablePairs D ε := by
      rw [realizablePairs_eq_allLe hD_pos ε, ← hwx]
      exact validWord_mem_realizablePairs_allLe hD_pos hw
    obtain ⟨A, hA, _, hAD_eq, hAD1_eq⟩ := hmem
    exact Nat.sInf_le ⟨A, hA, hAD_eq, hAD1_eq⟩
  · refine le_csInf hne_set ?_
    rintro y ⟨A, hA, hAD_eq, rfl⟩
    rw [← hAD_eq]
    exact F_nest_le_hW_le A hA ε hD_pos (by omega)

/-- **Theorem 6.3A(2b) — Exact Strict-End Identity (`F_D^{ε<}(x) = F_D^{nest}(x) - x`):**
For every `D ≥ 1`, every `x ≥ 1`, and every relation word `ε : ℕ → Bool`,
`F_mixed_lt D ε x = F_nest D x - x`. -/
theorem F_mixed_lt_eq_F_nest_sub {D x : ℕ} (hD_pos : 1 ≤ D) (hx : 1 ≤ x) (ε : ℕ → Bool) :
    F_mixed_lt D ε x = F_nest D x - x := by
  have hle_eq : F_mixed_le D ε x = F_nest D x := F_mixed_le_eq_F_nest hD_pos hx ε
  have hne_w : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x := exists_validWord_realizing hD_pos hx
  have hPhi_le : Macaulay.Phi D x ≤ F_nest D x := Phi_le_F_nest hD_pos hne_w
  have hx_le_Phi : x ≤ Macaulay.Phi D x := Macaulay.le_Phi hD_pos x
  have hwk_gen : ∀ A : ℕ → Finset ℕ, Monotone A → hW A ε D = x →
      hW A (Function.update ε (D - 1) false) (D + 1) =
        hW A (Function.update ε (D - 1) true) (D + 1) + x := by
    intro A hA hAD
    obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
    have hwk := hW_weak_eq hA (Function.update ε n false) n (Function.update_self n false ε)
    have hupd_eq : Function.update (Function.update ε n false) n true =
        Function.update ε n true := by
      funext i; by_cases hi : i = n <;> simp [hi]
    have hcongr : hW A (Function.update ε n false) (n + 1) = hW A ε (n + 1) :=
      hW_congr A (fun i hi => Function.update_of_ne (by omega) false ε)
    rw [hupd_eq, hcongr, hAD] at hwk
    simpa [Nat.add_sub_cancel] using hwk
  obtain ⟨w0, hw0, hx0⟩ := hne_w
  have hmem0 : (x, hD1 D w0) ∈ realizablePairs D ε := by
    rw [realizablePairs_eq_allLe hD_pos ε, ← hx0]
    exact validWord_mem_realizablePairs_allLe hD_pos hw0
  obtain ⟨A0, hA0, _, hA0_D, _⟩ := hmem0
  have hne_lt : {y : ℕ | ∃ A : ℕ → Finset ℕ, Monotone A ∧
      hW A ε D = x ∧ hW A (Function.update ε (D - 1) true) (D + 1) = y}.Nonempty :=
    ⟨hW A0 (Function.update ε (D - 1) true) (D + 1), A0, hA0, hA0_D, rfl⟩
  have hne_le : {y : ℕ | ∃ A : ℕ → Finset ℕ, Monotone A ∧
      hW A ε D = x ∧ hW A (Function.update ε (D - 1) false) (D + 1) = y}.Nonempty :=
    ⟨hW A0 (Function.update ε (D - 1) false) (D + 1), A0, hA0, hA0_D, rfl⟩
  apply le_antisymm
  · have h_add : F_mixed_lt D ε x + x ≤ F_nest D x := by
      rw [← hle_eq]
      refine le_csInf hne_le ?_
      rintro y ⟨A, hA, hAD, rfl⟩
      rw [hwk_gen A hA hAD]
      have hlt_le : F_mixed_lt D ε x ≤ hW A (Function.update ε (D - 1) true) (D + 1) :=
        Nat.sInf_le ⟨A, hA, hAD, rfl⟩
      exact Nat.add_le_add_right hlt_le x
    omega
  · refine le_csInf hne_lt ?_
    rintro y ⟨A, hA, hAD, rfl⟩
    rw [← hAD]
    exact F_nest_sub_le_hW_lt A hA ε hD_pos (by omega)

/-- **Theorem 6.3A(2c) — Identical Excesses (`δ_D^{ε≤}(x) = δ_D^{ε<}(x) = δ_D(x)`):** -/
theorem delta_mixed_le_eq_delta_nest {D x : ℕ} (hD_pos : 1 ≤ D) (hx : 1 ≤ x) (ε : ℕ → Bool) :
    delta_mixed_le D ε x = delta_nest D x := by
  unfold delta_mixed_le delta_nest
  rw [F_mixed_le_eq_F_nest hD_pos hx ε]

theorem delta_mixed_lt_eq_delta_nest {D x : ℕ} (hD_pos : 1 ≤ D) (hx : 1 ≤ x) (ε : ℕ → Bool) :
    delta_mixed_lt D ε x = delta_nest D x := by
  have hne_w : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x := exists_validWord_realizing hD_pos hx
  have hPhi_le : Macaulay.Phi D x ≤ F_nest D x := Phi_le_F_nest hD_pos hne_w
  have hx_le_Phi : x ≤ Macaulay.Phi D x := Macaulay.le_Phi hD_pos x
  unfold delta_mixed_lt delta_nest
  rw [F_mixed_lt_eq_F_nest_sub hD_pos hx ε]
  omega

/-- **Theorem 6.3A(3) — Strict-End Non-Monotonicity Law:**
For every `D ≥ 1`, `x ≥ 1`, and relation word `ε`, `F_D^{ε<}(x + 1) < F_D^{ε<}(x)` holds
if and only if `F_D^{nest}(x + 1) ≤ F_D^{nest}(x)` (every strict drop and every flat tie of
`F_D^{nest}` becomes a strict drop of `F_D^{ε<}`). -/
theorem F_mixed_lt_drop_iff {D x : ℕ} (hD_pos : 1 ≤ D) (hx : 1 ≤ x) (ε : ℕ → Bool) :
    F_mixed_lt D ε (x + 1) < F_mixed_lt D ε x ↔ F_nest D (x + 1) ≤ F_nest D x := by
  have h1 : x ≤ F_nest D x :=
    (Macaulay.le_Phi hD_pos x).trans (Phi_le_F_nest hD_pos (exists_validWord_realizing hD_pos hx))
  have h2 : x + 1 ≤ F_nest D (x + 1) :=
    (Macaulay.le_Phi hD_pos (x + 1)).trans
      (Phi_le_F_nest hD_pos (exists_validWord_realizing hD_pos (by omega)))
  rw [F_mixed_lt_eq_F_nest_sub hD_pos (by omega) ε, F_mixed_lt_eq_F_nest_sub hD_pos hx ε]
  omega

/-! ### Section 7: Theorems 6.3B & 6.3C — General-`D` Simplex-Hole & Two-Parameter Dip Laws -/

/-- `isSimplexSum D c` means `c` is a sum of distinct `(D - 1)`-simplex numbers
`N_{D-1}(ℓ)` (`ℓ ≥ 1`). -/
def isSimplexSum (D c : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ ℓ ∈ S, 1 ≤ ℓ) ∧ ∑ ℓ ∈ S, N_binom (D - 1) ℓ = c

/-- `isSimplexHole D c` means `c` is not representable as a sum of distinct
`(D - 1)`-simplex numbers. -/
def isSimplexHole (D c : ℕ) : Prop :=
  ¬ isSimplexSum D c

private theorem le_N_binom {j n : ℕ} (hj : 1 ≤ j) : n ≤ N_binom j n :=
  (N_binom_strictMono hj).id_le n

private theorem evalFun_one_add_ge2_card (w : EntryWord) (hw : ∀ g ∈ w, 1 ≤ g) :
    ∀ t ≤ w.length,
      evalFun (w.take t) 1 + ((Finset.range t).filter (fun i => 2 ≤ w[i]!)).card = t := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t < w.length := by omega
    have htake : w.take (t + 1) = w.take t ++ [w[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    have hwt : 1 ≤ w[t] := hw w[t] (List.getElem_mem hlt)
    have hget : w[t]! = w[t] := by simp [hlt]
    rw [htake, evalFun_succ, evalFun_zero, Nat.zero_add, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : t ∉ (Finset.range t).filter (fun i => 2 ≤ w[i]!) := by simp
    have ih' := ih (by omega)
    by_cases h2 : 2 ≤ w[t]
    · have h1 : 1 < w[t] := by omega
      rw [if_pos h1, if_pos (by rw [hget]; exact h2), Finset.card_insert_of_notMem hnot]
      omega
    · have h1 : ¬ 1 < w[t] := by omega
      rw [if_neg h1, if_neg (by rw [hget]; exact h2)]
      omega

private theorem length_n_excludes_ge3 {D n c : ℕ} (hD3 : 3 ≤ D) (hc : c < n)
    {w : EntryWord} (hw : ValidWord D w) (hlen : w.length = n)
    (hdef : OpenProb1Bridge.wordDeficit w D = c) :
    ∀ i < n, w[i]! ≤ 2 := by
  intro t ht
  by_contra hgt
  have h3 : 3 ≤ w[t]! := by omega
  have hge1 : ∀ g ∈ w, 1 ≤ g := fun g hg => (hw.2 g hg).1
  set A := (Finset.range t).filter (fun i => 2 ≤ w[i]!)
  have hA_sub : insert t A ⊆ Finset.range w.length := by
    intro i hi
    simp only [Finset.mem_insert, A, Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases hi with rfl | ⟨hi1, _⟩ <;> omega
  have ht_not : t ∉ A := by simp [A]
  have hsum_ge :
      (∑ i ∈ insert t A,
        ∑ a ∈ Finset.Icc 1 (w[i]! - 1),
          evalFun (w.take i) (a - 1) * N_binom (D - a) (w.length - i)) ≤
      OpenProb1Bridge.wordDeficit w D := by
    unfold OpenProb1Bridge.wordDeficit
    exact Finset.sum_le_sum_of_subset hA_sub
  rw [Finset.sum_insert ht_not] at hsum_ge
  have hA_lb : A.card ≤ ∑ i ∈ A,
      ∑ a ∈ Finset.Icc 1 (w[i]! - 1),
        evalFun (w.take i) (a - 1) * N_binom (D - a) (w.length - i) := by
    calc A.card = ∑ _i ∈ A, 1 := by simp
      _ ≤ ∑ i ∈ A, ∑ a ∈ Finset.Icc 1 (w[i]! - 1),
            evalFun (w.take i) (a - 1) * N_binom (D - a) (w.length - i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_filter.mp hi
        have hi_lt : i < n := by have := Finset.mem_range.mp hi'.1; omega
        have h1_mem : 1 ∈ Finset.Icc 1 (w[i]! - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hterm : 1 ≤ evalFun (w.take i) (1 - 1) * N_binom (D - 1) (w.length - i) := by
          rw [Nat.sub_self, evalFun_zero, Nat.one_mul]
          exact N_binom_pos (by omega)
        exact hterm.trans (Finset.single_le_sum
          (f := fun a => evalFun (w.take i) (a - 1) * N_binom (D - a) (w.length - i))
          (fun _ _ => Nat.zero_le _) h1_mem)
  have ht_lb : (n - t) + evalFun (w.take t) 1 ≤
      ∑ a ∈ Finset.Icc 1 (w[t]! - 1),
        evalFun (w.take t) (a - 1) * N_binom (D - a) (w.length - t) := by
    have hsub12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (w[t]! - 1) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
      rcases ha with rfl | rfl <;> omega
    have hpair := Finset.sum_le_sum_of_subset (f := fun a =>
      evalFun (w.take t) (a - 1) * N_binom (D - a) (w.length - t)) hsub12
    rw [Finset.sum_pair (by omega : 1 ≠ 2)] at hpair
    dsimp only at hpair
    have h1 : n - t ≤ evalFun (w.take t) (1 - 1) * N_binom (D - 1) (w.length - t) := by
      rw [Nat.sub_self, evalFun_zero, Nat.one_mul, hlen]
      exact le_N_binom (by omega : 1 ≤ D - 1)
    have h2 :
        evalFun (w.take t) 1 ≤ evalFun (w.take t) (2 - 1) * N_binom (D - 2) (w.length - t) := by
      have hpos : 1 ≤ N_binom (D - 2) (w.length - t) := N_binom_pos (by omega)
      have hmul :
          evalFun (w.take t) 1 * 1 ≤ evalFun (w.take t) 1 * N_binom (D - 2) (w.length - t) :=
        Nat.mul_le_mul_left _ hpos
      simpa using hmul
    omega
  have hpart := evalFun_one_add_ge2_card w hge1 t (by omega)
  change evalFun (w.take t) 1 + A.card = t at hpart
  omega

private theorem binary_wordDeficit_eq_sum {D n : ℕ} {w : EntryWord}
    (hw : ValidWord D w) (hlen : w.length = n) (hbin : ∀ i < n, w[i]! ≤ 2) (d : ℕ) :
    let S := ((Finset.range n).filter (fun i => w[i]! = 2)).image (fun i => n - i)
    (∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ n - 1) ∧
    OpenProb1Bridge.wordDeficit w d = ∑ ℓ ∈ S, N_binom (d - 1) ℓ := by
  intro S
  have h0_val : w[0]! = 1 := by
    cases w with
    | nil => simp [ValidWord] at hw
    | cons a rest =>
      have ha : a = 1 := by simpa [ValidWord] using hw.1
      simp [ha]
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hℓ
    rcases hℓ with ⟨i, ⟨hi_lt, hi2⟩, rfl⟩
    have hi_ne0 : i ≠ 0 := by intro h0; subst h0; omega
    omega
  · unfold OpenProb1Bridge.wordDeficit
    rw [hlen]
    have hpt : ∀ i ∈ Finset.range n,
        (∑ a ∈ Finset.Icc 1 (w[i]! - 1),
          evalFun (w.take i) (a - 1) * N_binom (d - a) (n - i)) =
        if w[i]! = 2 then N_binom (d - 1) (n - i) else 0 := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hle2 := hbin i hi_lt
      have hge1 : 1 ≤ w[i]! := by
        have hget : w[i]! = w[i]'(by omega) := by simp [show i < w.length by omega]
        rw [hget]
        exact (hw.2 _ (List.getElem_mem (by omega))).1
      by_cases h2 : w[i]! = 2
      · rw [if_pos h2, h2]
        simp [evalFun_zero]
      · have h1 : w[i]! = 1 := by omega
        rw [if_neg h2, h1]
        simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero]
    symm
    refine Finset.sum_image fun i₁ hi₁ i₂ hi₂ heq => ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    omega

private theorem P_peel_N_sub_ge {D k r : ℕ} (hD3 : 3 ≤ D) (hk : 2 ≤ k) (hr1 : 1 ≤ r)
    (hrN : r < N_binom (D - 1) k) :
    N_binom D (k - 1) - (r - 1) ≤ P_peel D (N_binom D k - r) := by
  have hpas := N_binom_pascal (j := D - 1) (n := k) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas
  have hPhi_L := Macaulay.Phi_Lmax_le (by omega : 2 ≤ D) (N_binom D k - r)
  have hPhi_N : Macaulay.Phi (D - 1) (N_binom (D - 1) k) = N_binom D k := by
    have h := Phi_N_binom (j := D - 1) (by omega) k
    rwa [show D - 1 + 1 = D by omega] at h
  have hlt_L : Lmax D (N_binom D k - r) < N_binom (D - 1) k := by
    by_contra hge
    push_neg at hge
    unfold Lmax at hge
    have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ D - 1)).monotone hge
    omega
  unfold P_peel
  omega

private theorem iterate_P_peel_N_sub {D n c : ℕ} (hD3 : 3 ≤ D) (hn : 2 * c + 1 ≤ n) :
    ∀ s ≤ c,
      (P_peel D)^[s] (N_binom D n - c) ≤ N_binom D (n - s) ∧
      N_binom D (n - s) - (c - s) ≤ (P_peel D)^[s] (N_binom D n - c) := by
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨hhi, hlo⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set y := (P_peel D)^[s] (N_binom D n - c)
    have hup : P_peel D y ≤ N_binom D (n - (s + 1)) := by
      have h1 := P_peel_mono (by omega : 2 ≤ D) hhi
      have h2 := P_peel_N_add (D := D) (k := n - s) (s := 0) (by omega) (by omega) (Nat.zero_le _)
      simp only [Nat.add_zero] at h2
      rw [show n - (s + 1) = n - s - 1 by omega]
      omega
    refine ⟨hup, ?_⟩
    set r := N_binom D (n - s) - y
    by_cases hr0 : r = 0
    · have hy_eq : y = N_binom D (n - s) := by omega
      rw [hy_eq]
      have h2 := P_peel_N_add (D := D) (k := n - s) (s := 0) (by omega) (by omega) (Nat.zero_le _)
      simp only [Nat.add_zero] at h2
      rw [h2, show n - (s + 1) = n - s - 1 by omega]
      omega
    · have hr1 : 1 ≤ r := by omega
      have hrc : r ≤ c - s := by omega
      have hy_eq : y = N_binom D (n - s) - r := by omega
      have hNm : n - s ≤ N_binom (D - 1) (n - s) :=
        (N_binom_strictMono (by omega : 1 ≤ D - 1)).id_le (n - s)
      have hlb := P_peel_N_sub_ge (D := D) (k := n - s) (r := r) hD3 (by omega) hr1 (by omega)
      rw [hy_eq, show n - (s + 1) = n - s - 1 by omega]
      omega

private theorem peel_excess_descent {D : ℕ} (hD2 : 2 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    ∀ s < w.length,
      (P_peel D)^[s] (hD D w) ≤ hD D (w.take (w.length - s)) ∧
      Macaulay.Phi D (hD D w) + hD1 D (w.take (w.length - s)) ≤
        hD1 D w + Macaulay.Phi D ((P_peel D)^[s] (hD D w)) := by
  intro s hs
  induction s with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.sub_zero, List.take_length, le_rfl, true_and]
    omega
  | succ s ih =>
    obtain ⟨hdom, hex⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hstep_peel := P_peel_take_le hD2 hw (t := w.length - s) (by omega) (by omega)
    rw [show w.length - s - 1 = w.length - (s + 1) by omega] at hstep_peel
    have hdom' : P_peel D ((P_peel D)^[s] (hD D w)) ≤ hD D (w.take (w.length - (s + 1))) :=
      (P_peel_mono hD2 hdom).trans hstep_peel
    have hlt : w.length - (s + 1) < w.length := by omega
    have htake :
        w.take (w.length - s) = w.take (w.length - (s + 1)) ++ [w[w.length - (s + 1)]] := by
      have ht : w.take (w.length - (s + 1) + 1) =
          w.take (w.length - (s + 1)) ++ [w[w.length - (s + 1)]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      rwa [show w.length - (s + 1) + 1 = w.length - s by omega] at ht
    have hev := (evalWord_append_singleton D (w.take (w.length - (s + 1))) w[w.length - (s + 1)]).2
    rw [← htake] at hev
    have hphi := Phi_eq_add_Phi_P_peel hD2 ((P_peel D)^[s] (hD D w))
    exact ⟨hdom', by omega⟩

private theorem oversized_peel_lower {D n c : ℕ} (hD3 : 3 ≤ D) (hn : 2 * c + 1 ≤ n)
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = N_binom D n - c)
    (hlen : n + 1 ≤ w.length) :
    Macaulay.Phi D (N_binom D n - c) + (n - c) ≤ hD1 D w := by
  have hit := iterate_P_peel_N_sub hD3 hn c le_rfl
  simp only [Nat.sub_self, Nat.sub_zero] at hit
  have hyc : (P_peel D)^[c] (hD D w) = N_binom D (n - c) := by rw [hx]; omega
  obtain ⟨hdom, hex⟩ := peel_excess_descent (by omega : 2 ≤ D) hw c (by omega)
  rw [hyc] at hdom hex
  set u := w.take (w.length - c)
  have hu : ValidWord D u := validWord_take hw (by omega)
  have hu_len : n - c < u.length := by
    simp only [u, List.length_take]
    omega
  have hov := oversized_prefix (by omega : 2 ≤ D) (by omega : 1 ≤ n - c) hu hu_len hdom
  rw [← Phi_N_binom (by omega : 1 ≤ D) (n - c)] at hov
  rw [hx] at hex
  omega

/-- **Theorem 6.3B(2) — General-`D` Simplex-Hole Obstruction (`D ≥ 3`):**
For any `(D - 1)`-simplex hole `c ∈ H_D` and any `n ≥ 2 c + 1`:
1. Every valid word realizing `N_D(n) - c` has oversized length `|w| ≥ n + 1`.
2. The excess obeys the linear lower bound `δ_D(N_D(n) - c) ≥ n - c`. -/
theorem generalD_hole_obstruction {D n c : ℕ} (hD3 : 3 ≤ D) (hhole : isSimplexHole D c)
    (hn : 2 * c + 1 ≤ n) :
    (∀ w : EntryWord, ValidWord D w → hD D w = N_binom D n - c → n + 1 ≤ w.length) ∧
    n - c ≤ delta_nest D (N_binom D n - c) := by
  have hNm : n ≤ N_binom (D - 1) n := (N_binom_strictMono (by omega : 1 ≤ D - 1)).id_le n
  have hpas := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas
  have hx_pos : 1 ≤ N_binom D n - c := by omega
  have hlen_all : ∀ w : EntryWord, ValidWord D w → hD D w = N_binom D n - c → n + 1 ≤ w.length := by
    intro w hw hwx
    have hge_n : n ≤ w.length := band_le_length (by omega : 1 ≤ D) (by omega)
    by_contra hlt
    have hlen : w.length = n := by omega
    have hdef : OpenProb1Bridge.wordDeficit w D = c := by
      have hd := OpenProb1Bridge.deficit_deg_D (by omega : 1 ≤ D) hw
      rw [← hD_eq_evalFun (by omega : 1 ≤ D), hwx, hlen] at hd
      omega
    have hbin := length_n_excludes_ge3 hD3 (by omega : c < n) hw hlen hdef
    obtain ⟨hS1, hS2⟩ := binary_wordDeficit_eq_sum hw hlen hbin D
    exact hhole ⟨_, fun ℓ hℓ => (hS1 ℓ hℓ).1, by rw [← hS2, hdef]⟩
  refine ⟨hlen_all, ?_⟩
  refine le_delta_nest_of_forall (exists_validWord_realizing (by omega) hx_pos) ?_
  intro w hw hwx
  exact oversized_peel_lower hD3 hn hw hwx (hlen_all w hw hwx)

private theorem exists_binary_word_of_simplexSum {D n c : ℕ} (hD3 : 3 ≤ D) (hc : c < n)
    (hsum : isSimplexSum D c) :
    ∃ w : EntryWord, ValidWord D w ∧ w.length = n ∧ hD D w = N_binom D n - c ∧
      hD1 D w ≤ N_binom (D + 1) n := by
  classical
  rcases hsum with ⟨S, hS1, hSsum⟩
  have hS_lt : ∀ ℓ ∈ S, ℓ < n := by
    intro ℓ hℓ
    have h1 : ℓ ≤ N_binom (D - 1) ℓ := (N_binom_strictMono (by omega : 1 ≤ D - 1)).id_le ℓ
    have h2 : N_binom (D - 1) ℓ ≤ ∑ x ∈ S, N_binom (D - 1) x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hℓ
    omega
  let w : EntryWord := List.ofFn (fun i : Fin n => if n - (i : ℕ) ∈ S then 2 else 1)
  have hw_len : w.length = n := List.length_ofFn
  have hw_get : ∀ i : ℕ, (hi : i < n) → w[i]! = if n - i ∈ S then 2 else 1 := by
    intro i hi
    have h1 : w[i]! = w[i]'(by rw [hw_len]; exact hi) := by simp [hw_len, hi]
    rw [h1]
    simp [w]
  have hw0_not : n ∉ S := fun hnS => absurd (hS_lt n hnS) (lt_irrefl n)
  have hw_valid : ValidWord D w := by
    refine ⟨?_, ?_⟩
    · have h0 : w[0]! = 1 := by
        have := hw_get 0 (by omega)
        simpa [Nat.sub_zero, hw0_not] using this
      cases hweq : w with
      | nil => rw [hweq] at hw_len; simp only [List.length_nil] at hw_len; omega
      | cons a rest =>
        rw [hweq] at h0
        simp only [List.getElem!_cons_zero] at h0
        simp [h0]
    · intro g hg
      rw [List.mem_ofFn] at hg
      rcases hg with ⟨i, rfl⟩
      split_ifs <;> omega
  have hbin : ∀ i < n, w[i]! ≤ 2 := by
    intro i hi; rw [hw_get i hi]; split_ifs <;> omega
  obtain ⟨_, hdefD⟩ := binary_wordDeficit_eq_sum hw_valid hw_len hbin D
  have himg : ((Finset.range n).filter (fun i => w[i]! = 2)).image (fun i => n - i) = S := by
    ext ℓ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, h2⟩, rfl⟩
      rw [hw_get i hi] at h2
      split_ifs at h2 with hm
      · exact hm
      · omega
    · intro hℓ
      have hℓ1 := hS1 ℓ hℓ
      have hℓn := hS_lt ℓ hℓ
      refine ⟨n - ℓ, ⟨by omega, ?_⟩, by omega⟩
      rw [hw_get (n - ℓ) (by omega), show n - (n - ℓ) = ℓ by omega, if_pos hℓ]
  rw [himg, hSsum] at hdefD
  have hD_add := OpenProb1Bridge.evalFun_add_wordDeficit (by omega : 1 ≤ D) hw_valid.2 le_rfl
  have hD1_add := OpenProb1Bridge.evalFun_add_wordDeficit (by omega : 1 ≤ D) hw_valid.2
    (by omega : D ≤ D + 1)
  rw [hw_len, hdefD] at hD_add
  rw [hw_len] at hD1_add
  refine ⟨w, hw_valid, hw_len, ?_, ?_⟩
  · rw [hD_eq_evalFun (by omega : 1 ≤ D)]; omega
  · rw [hD1_eq_evalFun (by omega : 1 ≤ D) (fun g hg => (hw_valid.2 g hg).2)]; omega

/-- **Theorem 6.3B(3) — Boundary-Hole Unbounded Dip Law (`D ≥ 3`):**
Every boundary hole `c ∈ H_D` with `c - 1 ∉ H_D` generates an unbounded non-monotonicity family:
for all `n ≥ 2 c + 1`,
`F_D^{nest}(N_D(n) - c + 1) + (n - c) ≤ F_D^{nest}(N_D(n) - c) + U_{D-1}(c)`. -/
theorem generalD_boundary_hole_dip {D n c : ℕ} (hD3 : 3 ≤ D) (hc1 : 1 ≤ c)
    (hhole : isSimplexHole D c) (hpred : isSimplexSum D (c - 1)) (hn : 2 * c + 1 ≤ n) :
    F_nest D (N_binom D n - c + 1) + (n - c) ≤
      F_nest D (N_binom D n - c) + Macaulay.up (D - 1) c := by
  have hNm : n ≤ N_binom (D - 1) n := (N_binom_strictMono (by omega : 1 ≤ D - 1)).id_le n
  have hpas := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas
  have hx_eq : N_binom D n - c + 1 = N_binom D n - (c - 1) := by omega
  obtain ⟨w_bin, hw_bin, _, hD_bin, hD1_bin⟩ :=
    exists_binary_word_of_simplexSum hD3 (by omega : c - 1 < n) hpred
  have hF_up : F_nest D (N_binom D n - c + 1) ≤ N_binom (D + 1) n := by
    rw [hx_eq]
    exact (F_nest_le_of_word hw_bin hD_bin).trans hD1_bin
  have hobs := (generalD_hole_obstruction hD3 hhole hn).2
  have hPhi_band :
      Macaulay.Phi D (N_binom D n - c) + Macaulay.up (D - 1) c = N_binom (D + 1) n := by
    have hb1 : Nat.choose (n + D - 1 - 1) D < N_binom D n - c := by
      rw [show n + D - 1 - 1 = (n - 1) + D - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ D)]
      omega
    have hb2 : N_binom D n - c ≤ Nat.choose (n + D - 1) D := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ D)]
      exact Nat.sub_le _ _
    have hband := Macaulay.Phi_band (D := D) (by omega : 2 ≤ D) (b := n + D - 1)
      (x := N_binom D n - c) (by simpa [Nat.add_sub_cancel] using hb1) hb2
    have hdiff : Nat.choose (n + D - 1) D - (N_binom D n - c) = c := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ D)]; omega
    rw [hdiff, show n + D - 1 + 1 = n + (D + 1) - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ D + 1)] at hband
    exact hband
  unfold delta_nest at hobs
  omega

private theorem up_N_binom_add_two {D k : ℕ} (hD4 : 4 ≤ D) (hk : 2 ≤ k) :
    Macaulay.up (D - 1) (N_binom (D - 1) k + 2) = N_binom D k + 2 := by
  have hN : N_binom (D - 1) k = Nat.choose (k + D - 2) (D - 1) := by
    rw [N_binom_eq_choose (by omega)]; congr 1; omega
  have hN_D : N_binom D k = Nat.choose (k + D - 1) D := by
    rw [N_binom_eq_choose (by omega)]
  have hlt2 : 2 < Nat.choose (k + D - 2) (D - 2) := by
    have h1 : Nat.choose (D - 2 + 2) (D - 2) ≤ Nat.choose (k + D - 2) (D - 2) :=
      Nat.choose_le_choose (D - 2) (by omega)
    have h2 : Nat.choose (D - 2 + 2) (D - 2) = Nat.choose D 2 := by
      rw [show D - 2 + 2 = D by omega, ← Nat.choose_symm (by omega : 2 ≤ D)]
    have h3 : 6 ≤ Nat.choose D 2 := by
      have := Nat.choose_le_choose 2 hD4
      have h42 : Nat.choose 4 2 = 6 := by decide
      omega
    omega
  rw [hN, hN_D]
  have hs1 := Macaulay.up_split (D := D - 2) (a := k + D - 2) (r := 2) hlt2
  rw [show D - 2 + 1 = D - 1 by omega, show k + D - 2 + 1 = k + D - 1 by omega,
    show D - 2 + 2 = D by omega] at hs1
  rw [hs1]
  have hup2 : Macaulay.up (D - 2) 2 = 2 := by
    have hlt1 : 1 < Nat.choose (D - 2) (D - 3) := by
      rw [show D - 3 = (D - 2) - 1 by omega, Nat.choose_symm (by omega : 1 ≤ D - 2),
        Nat.choose_one_right]
      omega
    have hs2 := Macaulay.up_split (D := D - 3) (a := D - 2) (r := 1) hlt1
    rw [show D - 3 + 1 = D - 2 by omega, show D - 2 + 1 = D - 1 by omega,
      show D - 3 + 2 = D - 1 by omega, Nat.choose_self, Nat.choose_self] at hs2
    have hup1 : Macaulay.up (D - 3) 1 = 1 := by
      have h1eq : (1 : ℕ) = Nat.choose (D - 3) (D - 3) := (Nat.choose_self (D - 3)).symm
      conv_lhs => rw [h1eq]
      rw [Macaulay.up_choose (by omega) (D - 3), Nat.choose_self]
    change Macaulay.up (D - 2) (1 + 1) = 1 + 1
    rw [hs2, hup1]
  rw [hup2]

private theorem mul_N_binom_eq {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 1 ≤ ℓ) :
    D * N_binom D ℓ = (ℓ + D - 1) * N_binom (D - 1) ℓ := by
  rw [N_binom_eq_choose (by omega : 1 ≤ D), N_binom_eq_choose (by omega : 1 ≤ D - 1)]
  have h := Nat.add_one_mul_choose_eq (ℓ + D - 2) (D - 1)
  have h1 : ℓ + D - 2 + 1 = ℓ + D - 1 := by omega
  have h2 : D - 1 + 1 = D := by omega
  have h3 : ℓ + (D - 1) - 1 = ℓ + D - 2 := by omega
  rw [h1, h2] at h
  rw [h3]
  linarith

private theorem N_binom_ge_two_mul_add {D k : ℕ} (hD4 : 4 ≤ D) (hk3 : 3 ≤ k) :
    2 * (k + D - 2) ≤ N_binom (D - 1) k := by
  induction D, hD4 using Nat.le_induction with
  | base =>
    induction k, hk3 using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hpas := N_binom_succ_n (j := 2) (n := k) (by omega)
      have h2 : 3 ≤ N_binom 2 (k + 1) :=
        le_trans (by omega : 3 ≤ k + 1) (le_N_binom (by omega : 1 ≤ 2))
      change 2 * (k + 2) ≤ N_binom 3 k at ih
      change N_binom 3 (k + 1) = N_binom 3 k + N_binom 2 (k + 1) at hpas
      change 2 * (k + 3) ≤ N_binom 3 (k + 1)
      omega
  | succ D hD ih =>
    have hpas := N_binom_pascal (j := D - 1) (n := k) (by omega) (by omega)
    rw [show D - 1 + 1 = D by omega] at hpas
    have hge : 2 ≤ N_binom D (k - 1) :=
      le_trans (by omega : 2 ≤ k - 1) (le_N_binom (by omega : 1 ≤ D))
    have hsub : D + 1 - 1 = D := by omega
    rw [hsub]
    omega

/-- **Theorem 6.3C — General-`D` Two-Parameter Non-Monotonicity Family (`D ≥ 4, k ≥ 2`):**
For every `D ≥ 4`, every `k ≥ 2`, and every `n ≥ 2 * (N_{D-1}(k) + 2) + 1`,
`F_D^{nest}(N_D(n) - N_{D-1}(k) - 1) < F_D^{nest}(N_D(n) - N_{D-1}(k) - 2)`. -/
theorem generalD_twoParam_dip {D k n : ℕ} (hD4 : 4 ≤ D) (hk2 : 2 ≤ k)
    (hn : 2 * (N_binom (D - 1) k + 2) + 1 ≤ n) :
    F_nest D (N_binom D n - N_binom (D - 1) k - 1) <
      F_nest D (N_binom D n - N_binom (D - 1) k - 2) := by
  set c := N_binom (D - 1) k + 2
  have hc_lt_n : c < n := by omega
  have hNm : n ≤ N_binom (D - 1) n := (N_binom_strictMono (by omega : 1 ≤ D - 1)).id_le n
  have hpas := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas
  have hx_eq : N_binom D n - N_binom (D - 1) k - 2 = N_binom D n - c := by omega
  have hx1_eq : N_binom D n - N_binom (D - 1) k - 1 = N_binom D n - (c - 1) := by omega
  have hk_lt_n : k < n := by
    have := le_N_binom (j := D - 1) (n := k) (by omega)
    omega
  -- Upper bound for `x + 1`: realized by length-`n` binary word with `2`s at `n - k` and `n - 1`.
  have hF_x1_le : F_nest D (N_binom D n - (c - 1)) ≤ N_binom (D + 1) n - N_binom D k - 1 := by
    let w : EntryWord := List.ofFn (fun i : Fin n => if i.val = n - k ∨ i.val = n - 1 then 2 else 1)
    have hw_len : w.length = n := List.length_ofFn
    have hw_get : ∀ i : ℕ, (hi : i < n) → w[i]! = if i = n - k ∨ i = n - 1 then 2 else 1 := by
      intro i hi
      have h1 : w[i]! = w[i]'(by rw [hw_len]; exact hi) := by simp [hw_len, hi]
      rw [h1]; simp [w]
    have hw_valid : ValidWord D w := by
      refine ⟨?_, ?_⟩
      · cases hweq : w with
        | nil => rw [hweq] at hw_len; simp only [List.length_nil] at hw_len; omega
        | cons a rest =>
          have h0 := hw_get 0 (by omega)
          rw [hweq] at h0
          simp only [List.getElem!_cons_zero] at h0
          rw [if_neg (by omega)] at h0
          simp [h0]
      · intro g hg
        rw [List.mem_ofFn] at hg
        rcases hg with ⟨i, rfl⟩
        split_ifs <;> omega
    have hbin : ∀ i < n, w[i]! ≤ 2 := by
      intro i hi; rw [hw_get i hi]; split_ifs <;> omega
    have himg : ((Finset.range n).filter (fun i => w[i]! = 2)).image (fun i => n - i) = {k, 1} := by
      ext ℓ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, ⟨hi, h2⟩, rfl⟩
        rw [hw_get i hi] at h2
        split_ifs at h2 with hor
        · rcases hor with h1 | h1
          · left; omega
          · right; omega
        · omega
      · rintro (hℓ | hℓ)
        · refine ⟨n - k, ⟨by omega, ?_⟩, by omega⟩
          rw [hw_get (n - k) (by omega), if_pos (Or.inl rfl)]
        · refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
          rw [hw_get (n - 1) (by omega), if_pos (Or.inr rfl)]
    obtain ⟨_, hdefD⟩ := binary_wordDeficit_eq_sum hw_valid hw_len hbin D
    obtain ⟨_, hdefD1⟩ := binary_wordDeficit_eq_sum hw_valid hw_len hbin (D + 1)
    rw [himg, Finset.sum_pair (by omega : k ≠ 1), N_binom_one_right] at hdefD hdefD1
    have hD_add := OpenProb1Bridge.evalFun_add_wordDeficit (by omega : 1 ≤ D) hw_valid.2 le_rfl
    have hD1_add := OpenProb1Bridge.evalFun_add_wordDeficit (by omega : 1 ≤ D) hw_valid.2
      (by omega : D ≤ D + 1)
    rw [hw_len, hdefD] at hD_add
    rw [hw_len, hdefD1, Nat.add_sub_cancel] at hD1_add
    have hD_eq : hD D w = N_binom D n - (c - 1) := by
      rw [hD_eq_evalFun (by omega : 1 ≤ D)]; omega
    have hD1_eq : hD1 D w = N_binom (D + 1) n - N_binom D k - 1 := by
      rw [hD1_eq_evalFun (by omega : 1 ≤ D) (fun g hg => (hw_valid.2 g hg).2)]; omega
    rw [← hD1_eq]
    exact F_nest_le_of_word hw_valid hD_eq
  -- Lower bound for `x`: every valid word realizing `N_D(n) - c` obeys `hD1 ≥ N_{D+1}(n) - N_D(k)`.
  have hx_pos : 1 ≤ N_binom D n - c := by omega
  have hPhi_x : Macaulay.Phi D (N_binom D n - c) + (N_binom D k + 2) = N_binom (D + 1) n := by
    have hb1 : Nat.choose (n + D - 1 - 1) D < N_binom D n - c := by
      rw [show n + D - 1 - 1 = (n - 1) + D - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ D)]
      omega
    have hb2 : N_binom D n - c ≤ Nat.choose (n + D - 1) D := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ D)]
      exact Nat.sub_le _ _
    have hband := Macaulay.Phi_band (D := D) (by omega : 2 ≤ D) (b := n + D - 1)
      (x := N_binom D n - c) (by simpa [Nat.add_sub_cancel] using hb1) hb2
    have hdiff : Nat.choose (n + D - 1) D - (N_binom D n - c) = c := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ D)]; omega
    rw [hdiff, up_N_binom_add_two hD4 hk2, show n + D - 1 + 1 = n + (D + 1) - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ D + 1)] at hband
    exact hband
  have hNDk_lt : N_binom D k + 2 ≤ N_binom (D + 1) n := by
    have h1 : N_binom D k ≤ N_binom D n := N_binom_mono D (by omega)
    have h2 : N_binom D n + 2 ≤ N_binom (D + 1) n := by
      have hp := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
      have h3 : 2 ≤ N_binom (D + 1) (n - 1) :=
        le_trans (by omega : 2 ≤ n - 1) (le_N_binom (by omega : 1 ≤ D + 1))
      omega
    omega
  have hF_x_ge : N_binom (D + 1) n - N_binom D k ≤ F_nest D (N_binom D n - c) := by
    refine le_F_nest_of_forall (exists_validWord_realizing (by omega) hx_pos) ?_
    intro w hw hwx
    have hge_n : n ≤ w.length := band_le_length (by omega : 1 ≤ D) (by omega)
    by_cases hlong : n + 1 ≤ w.length
    · have hov := oversized_peel_lower (by omega : 3 ≤ D) hn hw hwx hlong
      omega
    · have hlen : w.length = n := by omega
      have hdefD : OpenProb1Bridge.wordDeficit w D = c := by
        have hd := OpenProb1Bridge.deficit_deg_D (by omega : 1 ≤ D) hw
        rw [← hD_eq_evalFun (by omega : 1 ≤ D), hwx, hlen] at hd
        omega
      have hbin := length_n_excludes_ge3 (by omega : 3 ≤ D) hc_lt_n hw hlen hdefD
      obtain ⟨hS_b, hsumD⟩ := binary_wordDeficit_eq_sum hw hlen hbin D
      obtain ⟨_, hsumD1⟩ := binary_wordDeficit_eq_sum hw hlen hbin (D + 1)
      set S := ((Finset.range n).filter (fun i => w[i]! = 2)).image (fun i => n - i)
      have hS_sum : ∑ ℓ ∈ S, N_binom (D - 1) ℓ = N_binom (D - 1) k + 2 := by
        rw [← hsumD, hdefD]
      have hS_lt_k : ∀ ℓ ∈ S, ℓ < k := by
        intro ℓ hℓ
        by_contra hge
        push_neg at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have herase : ∑ x ∈ S.erase k, N_binom (D - 1) x = 2 := by
            have := Finset.add_sum_erase S (fun x => N_binom (D - 1) x) hℓ
            dsimp only at this
            omega
          have hsub1 : S.erase k ⊆ {1} := by
            intro x hx
            rw [Finset.mem_singleton]
            have hxS : x ∈ S := Finset.mem_of_mem_erase hx
            have hx1 := (hS_b x hxS).1
            by_contra hne1
            have hle_s : N_binom (D - 1) x ≤ ∑ y ∈ S.erase k, N_binom (D - 1) y :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
            have h2 : N_binom (D - 1) 2 ≤ N_binom (D - 1) x := N_binom_mono (D - 1) (by omega)
            have hN2 : N_binom (D - 1) 2 = D := by
              rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
                ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
                Nat.choose_one_right]
            omega
          have hle1 :
              ∑ x ∈ S.erase k, N_binom (D - 1) x ≤ ∑ x ∈ ({1} : Finset ℕ), N_binom (D - 1) x :=
            Finset.sum_le_sum_of_subset hsub1
          simp only [Finset.sum_singleton, N_binom_one_right] at hle1
          omega
        · have hle_s : N_binom (D - 1) ℓ ≤ ∑ x ∈ S, N_binom (D - 1) x :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hℓ
          have hstep : N_binom (D - 1) (k + 1) ≤ N_binom (D - 1) ℓ :=
            N_binom_mono (D - 1) (by omega)
          have hpas' := N_binom_succ_n (j := D - 2) (n := k) (by omega)
          rw [show D - 2 + 1 = D - 1 by omega] at hpas'
          have hbig : 3 ≤ N_binom (D - 2) (k + 1) :=
            le_trans (by omega : 3 ≤ k + 1) (le_N_binom (by omega : 1 ≤ D - 2))
          omega
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · exfalso
        have hsub1 : S ⊆ {1} := by
          intro ℓ hℓ
          rw [Finset.mem_singleton]
          have := hS_b ℓ hℓ
          have := hS_lt_k ℓ hℓ
          omega
        have hle1 : ∑ ℓ ∈ S, N_binom (D - 1) ℓ ≤ ∑ ℓ ∈ ({1} : Finset ℕ), N_binom (D - 1) ℓ :=
          Finset.sum_le_sum_of_subset hsub1
        simp only [Finset.sum_singleton, N_binom_one_right] at hle1
        have hpos : 1 ≤ N_binom (D - 1) 2 := N_binom_pos (by omega)
        omega
      · have hD_mul_sum : D * ∑ ℓ ∈ S, N_binom D ℓ ≤ (k + D - 2) * (N_binom (D - 1) k + 2) := by
          rw [Finset.mul_sum]
          calc ∑ ℓ ∈ S, D * N_binom D ℓ
              = ∑ ℓ ∈ S, (ℓ + D - 1) * N_binom (D - 1) ℓ := by
                refine Finset.sum_congr rfl fun ℓ hℓ =>
                  mul_N_binom_eq (by omega) (hS_b ℓ hℓ).1
            _ ≤ ∑ ℓ ∈ S, (k + D - 2) * N_binom (D - 1) ℓ := by
                refine Finset.sum_le_sum fun ℓ hℓ => ?_
                have := hS_lt_k ℓ hℓ
                exact Nat.mul_le_mul_right _ (by omega)
            _ = (k + D - 2) * ∑ ℓ ∈ S, N_binom (D - 1) ℓ := (Finset.mul_sum _ _ _).symm
            _ = (k + D - 2) * (N_binom (D - 1) k + 2) := by rw [hS_sum]
        have hD_mul_k := mul_N_binom_eq (D := D) (ℓ := k) (by omega) (by omega)
        have hge2 := N_binom_ge_two_mul_add hD4 (by omega : 3 ≤ k)
        have hsum_le_NDk : ∑ ℓ ∈ S, N_binom D ℓ ≤ N_binom D k := by
          have hkD : k + D - 1 = (k + D - 2) + 1 := by omega
          rw [hkD, Nat.add_mul, Nat.one_mul] at hD_mul_k
          rw [Nat.mul_add] at hD_mul_sum
          have hmul_le : D * ∑ ℓ ∈ S, N_binom D ℓ ≤ D * N_binom D k := by omega
          exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
        have hD1_add := OpenProb1Bridge.evalFun_add_wordDeficit (by omega : 1 ≤ D) hw.2
          (by omega : D ≤ D + 1)
        rw [hlen, hsumD1, Nat.add_sub_cancel] at hD1_add
        rw [hD1_eq_evalFun (by omega : 1 ≤ D) (fun g hg => (hw.2 g hg).2)]
        omega
  rw [hx_eq, hx1_eq]
  omega

end CbsLean.OpenProb1MixedWords

