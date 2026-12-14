import CbsLean.MacaulayDeficits

/-!
# Tail-Dominated Trees, Threshold Systems, and Hierarchy `TD ⊊ G ⊊ N`

This module formalizes ordered trees `OrdTree` and the tail-domination (`TD`) growth theory
(companion to `γ4.1`/`S7`, `γ5`, and `γ6`), using 0-based level indexing aligned with
`NestedChains.Phi_le_sum_prefix`:

* **Bottom pruning (`γ5` `L1`):** `pruneBottom`, `leftSub_prune`, and closure `td_prune`.
* **Level growth (`γ5` Theorem A):** `growth_of_td_and_R` under `IsTD D (truncTree D T)` and room
  condition `HasRoomCond D T`, plus `td_growth` for `IsTD h T`.
* **Cumulative growth & cb maximality (`γ5` Theorem B):** `augmentPlus_isTD`,
  `cumul_growth_of_td`, and `cb_maximality_of_td` via the `U^+` path-augmentation operator.
* **Nondecreasing-tuple downsets & extremality (`γ5` Theorems D & E):** `IsWhDownset`,
  `downsetOfTree_isWhDownset`, `treeOfDownset_isTD`, `colexInit_sum_one_add_head`, and
  `td_min_eq_Phi` (minimum depth-`(D + 1)` size over `TD` equals `Macaulay.Phi D`).
* **Threshold systems (`γ4.1` / `S7`):** `ThresholdParams`, `fwParams`, `thresholdTree_isTD`,
  `threshold_growth`, and `fw_growth`.
* **Tree hierarchy `TD ⊊ G ⊊ N` (`γ6` Theorem F):** depth-bounded embedding `embedTree h`,
  `td_subset_classG`, `classG_subset_classN`, `reduction_F`, `mu_eq_Phi`, `classN_growth`, and
  concrete separation witnesses `strict_hierarchy_witnesses` (`fullBinary 3` and `witnessNnotG`).

All references to `Macaulay.Phi` are explicitly qualified under `open Macaulay hiding Phi`.
-/

open Finset
open scoped BigOperators

namespace CbsLean

open Macaulay hiding Phi
open MacaulayDeficits
open NestedChains

namespace TailDom

/-! ### Ordered trees, 0-based levels, `leftSub`, and `IsTD` -/

/-- Finite ordered rooted tree with ordered children list. -/
inductive OrdTree : Type
  | node (children : List OrdTree) : OrdTree
  deriving Repr

/-- Structural decidable equality for `OrdTree`. -/
def decEqOrdTree : (a b : OrdTree) → Decidable (a = b)
  | .node cs, .node ds =>
    match decEqOrdTreeList cs ds with
    | isTrue h => isTrue (by cases h; rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
where
  decEqOrdTreeList : (cs ds : List OrdTree) → Decidable (cs = ds)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | c :: cs, d :: ds =>
      match decEqOrdTree c d, decEqOrdTreeList cs ds with
      | isTrue h1, isTrue h2 => isTrue (by cases h1; cases h2; rfl)
      | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
      | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)

instance : DecidableEq OrdTree := decEqOrdTree

/-- Number of immediate children of the root of `t`. -/
def rootRoom : OrdTree → ℕ
  | .node cs => cs.length

/-- Delete the first (leftmost) child of `t` (no-op on leaves). -/
def tailTree : OrdTree → OrdTree
  | .node [] => .node []
  | .node (_ :: cs) => .node cs

/-- Auxiliary 0-based level counter (`j = 0` gives root count `1`). -/
def levelCountAux : ℕ → OrdTree → ℕ
  | 0, _ => 1
  | j + 1, .node cs => (cs.map (levelCountAux j)).sum

/-- Number of nodes at depth `j` in `t` (`0`-based: `levelCount t 0 = 1`). -/
def levelCount (t : OrdTree) (j : ℕ) : ℕ := levelCountAux j t

@[simp] theorem levelCount_zero (t : OrdTree) : levelCount t 0 = 1 := rfl

theorem levelCount_node_succ (cs : List OrdTree) (j : ℕ) :
    levelCount (.node cs) (j + 1) = (cs.map (fun c => levelCount c j)).sum := rfl

theorem levelCount_tailTree_succ (c : OrdTree) (j : ℕ) :
    levelCount (tailTree c) (j + 1) ≤ levelCount c (j + 1) := by
  cases c with
  | node cs =>
    cases cs with
    | nil => simp [tailTree]
    | cons c0 cs' =>
      simp only [tailTree, levelCount_node_succ, List.map_cons, List.sum_cons]
      omega

/-- Cumulative node count `∑_{0 ≤ j ≤ D} levelCount t j`. -/
def cumLevelCount (t : OrdTree) (D : ℕ) : ℕ :=
  ∑ j ∈ range (D + 1), levelCount t j

/-- Truncate `t` at depth `h` (`truncTree 0 _ = .node []`). -/
def truncTree : ℕ → OrdTree → OrdTree
  | 0, _ => .node []
  | h + 1, .node cs => .node (cs.map (truncTree h))

theorem levelCount_trunc {h j : ℕ} (hjh : j ≤ h) (T : OrdTree) :
    levelCount (truncTree h T) j = levelCount T j := by
  induction h generalizing j T with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ h ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases T with
      | node cs =>
        simp only [truncTree, levelCount_node_succ, List.map_map, Function.comp_def]
        congr 1
        exact List.map_congr_left fun c _ => ih (by omega) c

theorem truncTree_tailTree (h : ℕ) (t : OrdTree) :
    truncTree h (tailTree t) = tailTree (truncTree h t) := by
  cases h with
  | zero => rfl
  | succ h =>
    cases t with
    | node cs =>
      cases cs <;> simp [truncTree, tailTree]

/-- List alignment `∀ i < ss.length, i < us.length ∧ f ss[i] us[i]`. -/
def leftSubList (f : OrdTree → OrdTree → Prop) : List OrdTree → List OrdTree → Prop
  | [], _ => True
  | _ :: _, [] => False
  | s :: ss, u :: us => f s u ∧ leftSubList f ss us

/-- Decidable `Bool` version of `leftSubList`. -/
def leftSubListBool (f : OrdTree → OrdTree → Bool) : List OrdTree → List OrdTree → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: ss, u :: us => f s u && leftSubListBool f ss us

/-- Left-aligned subtree embedding up to depth `h`. -/
def leftSub : ℕ → OrdTree → OrdTree → Prop
  | 0, _, _ => True
  | h + 1, .node ss, .node us => leftSubList (leftSub h) ss us

/-- Decidable `Bool` counterpart of `leftSub`. -/
def leftSubBool : ℕ → OrdTree → OrdTree → Bool
  | 0, _, _ => true
  | h + 1, .node ss, .node us => leftSubListBool (leftSubBool h) ss us

theorem leftSubList_iff_bool {f : OrdTree → OrdTree → Prop} {g : OrdTree → OrdTree → Bool}
    (hfg : ∀ S U, f S U ↔ g S U = true) (ss us : List OrdTree) :
    leftSubList f ss us ↔ leftSubListBool g ss us = true := by
  induction ss generalizing us with
  | nil => simp [leftSubList, leftSubListBool]
  | cons s ss ih =>
    cases us with
    | nil => simp [leftSubList, leftSubListBool]
    | cons u us =>
      simp only [leftSubList, leftSubListBool, Bool.and_eq_true, hfg, ih]

theorem leftSub_iff_bool (h : ℕ) (S U : OrdTree) :
    leftSub h S U ↔ leftSubBool h S U = true := by
  induction h generalizing S U with
  | zero => simp [leftSub, leftSubBool]
  | succ h ih =>
    cases S with | node ss =>
    cases U with | node us =>
      exact leftSubList_iff_bool ih ss us

instance (h : ℕ) (S U : OrdTree) : Decidable (leftSub h S U) :=
  decidable_of_iff (leftSubBool h S U = true) (leftSub_iff_bool h S U).symm

theorem leftSubList_refl {f : OrdTree → OrdTree → Prop} (hrefl : ∀ x, f x x)
    (xs : List OrdTree) : leftSubList f xs xs := by
  induction xs with
  | nil => simp [leftSubList]
  | cons x xs ih => exact ⟨hrefl x, ih⟩

theorem leftSub_refl (h : ℕ) (T : OrdTree) : leftSub h T T := by
  induction h generalizing T with
  | zero => simp [leftSub]
  | succ h ih =>
    cases T with | node cs => exact leftSubList_refl ih cs

theorem leftSubList_trans {f : OrdTree → OrdTree → Prop}
    (htrans : ∀ a b c, f a b → f b c → f a c) :
    ∀ ss us vs, leftSubList f ss us → leftSubList f us vs → leftSubList f ss vs
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h1, _ => False.elim h1
  | _ :: _, _ :: _, [], _, h2 => False.elim h2
  | s :: ss, u :: us, v :: vs, h1, h2 =>
      ⟨htrans s u v h1.1 h2.1, leftSubList_trans htrans ss us vs h1.2 h2.2⟩

theorem leftSub_trans {h : ℕ} : ∀ {A B C : OrdTree},
    leftSub h A B → leftSub h B C → leftSub h A C := by
  induction h with
  | zero => intro _ _ _ _ _; trivial
  | succ h ih =>
    intro A B C hAB hBC
    cases A with | node as =>
    cases B with | node bs =>
    cases C with | node cs =>
      exact leftSubList_trans (@ih) as bs cs hAB hBC

theorem leftSubList_tail {f : OrdTree → OrdTree → Prop} :
    ∀ ss us, leftSubList f ss us → leftSubList f ss.tail us.tail
  | [], _, _ => trivial
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, h => h.2

theorem leftSub_tailTree_right {h : ℕ} {S U : OrdTree} (hle : leftSub h S U) :
    leftSub h (tailTree S) (tailTree U) := by
  cases h with
  | zero => trivial
  | succ h =>
    cases S with | node ss =>
    cases U with | node us =>
      cases ss with
      | nil => cases us <;> simp [tailTree, leftSub, leftSubList]
      | cons s ss' =>
        cases us with
        | nil => exact False.elim hle
        | cons u us' => exact hle.2

theorem sum_map_one (l : List OrdTree) : (l.map (fun _ => 1)).sum = l.length := by
  induction l with
  | nil => simp
  | cons _ l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem leftSub_levelCount {h : ℕ} {S U : OrdTree} (hle : leftSub h S U) :
    ∀ j ≤ h, levelCount S j ≤ levelCount U j := by
  induction h generalizing S U with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp
  | succ h ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      cases S with | node ss =>
      cases U with | node us =>
        simp only [levelCount_node_succ]
        revert hle
        induction ss generalizing us with
        | nil => intro _; simp
        | cons s ss ihs =>
          intro hle
          cases us with
          | nil => exact False.elim hle
          | cons u us =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := ih hle.1 j (by omega)
            have h2 := ihs us hle.2
            omega

theorem leftSub_rootRoom {h : ℕ} (hh : 1 ≤ h) {S U : OrdTree} (hle : leftSub h S U) :
    rootRoom S ≤ rootRoom U := by
  have h1 := leftSub_levelCount hle 1 hh
  cases S with | node ss =>
  cases U with | node us =>
    simp only [levelCount_node_succ, levelCount_zero, rootRoom] at h1 ⊢
    rw [sum_map_one ss, sum_map_one us] at h1
    exact h1

theorem leftSub_trunc {h : ℕ} {S U : OrdTree} (hle : leftSub (h + 1) S U) :
    leftSub h (truncTree h S) (truncTree h U) := by
  induction h generalizing S U with
  | zero => trivial
  | succ h ih =>
    cases S with | node ss =>
    cases U with | node us =>
      simp only [truncTree, leftSub] at hle ⊢
      revert hle
      induction ss generalizing us with
      | nil => simp [leftSubList]
      | cons s ss ihs =>
        intro hle
        cases us with
        | nil => exact False.elim hle
        | cons u us => exact ⟨ih hle.1, ihs us hle.2⟩

/-- Helper predicate: every tree in `cs` satisfies `P`. -/
def allTree (P : OrdTree → Prop) : List OrdTree → Prop
  | [] => True
  | c :: cs => P c ∧ allTree P cs

/-- Decidable `Bool` helper for `allTree`. -/
def allTreeBool (P : OrdTree → Bool) : List OrdTree → Bool
  | [] => true
  | c :: cs => P c && allTreeBool P cs

theorem allTree_iff_mem {P : OrdTree → Prop} (cs : List OrdTree) :
    allTree P cs ↔ ∀ c ∈ cs, P c := by
  induction cs with
  | nil => simp [allTree]
  | cons c cs ih => simp [allTree, ih]

/-- Adjacent-pair tail domination `leftSub h c_{i+1} (tailTree c_i)`. -/
def adjLeftSub (h : ℕ) : List OrdTree → Prop
  | [] => True
  | [_] => True
  | c0 :: c1 :: cs => leftSub h c1 (tailTree c0) ∧ adjLeftSub h (c1 :: cs)

/-- Decidable `Bool` helper for `adjLeftSub`. -/
def adjLeftSubBool (h : ℕ) : List OrdTree → Bool
  | [] => true
  | [_] => true
  | c0 :: c1 :: cs => leftSubBool h c1 (tailTree c0) && adjLeftSubBool h (c1 :: cs)

/-- Every node at depth `< h` has at least one child. -/
def IsHTree : ℕ → OrdTree → Prop
  | 0, _ => True
  | h + 1, .node cs => cs ≠ [] ∧ allTree (IsHTree h) cs

/-- Tail-dominated `h`-tree (`γ5`): nonempty levels up to `h` and adjacent siblings
`c_{i+1} ≤_{left,h-1} tailTree c_i`. -/
def IsTD : ℕ → OrdTree → Prop
  | 0, _ => True
  | h + 1, .node cs => cs ≠ [] ∧ allTree (IsTD h) cs ∧ adjLeftSub h cs

/-- Decidable `Bool` counterpart of `IsTD`. -/
def isTDBool : ℕ → OrdTree → Bool
  | 0, _ => true
  | h + 1, .node cs => !cs.isEmpty && allTreeBool (isTDBool h) cs && adjLeftSubBool h cs

theorem allTree_iff_bool {P : OrdTree → Prop} {g : OrdTree → Bool}
    (hg : ∀ t, P t ↔ g t = true) (cs : List OrdTree) :
    allTree P cs ↔ allTreeBool g cs = true := by
  induction cs with
  | nil => simp [allTree, allTreeBool]
  | cons c cs ih => simp [allTree, allTreeBool, hg, ih]

theorem adjLeftSub_iff_bool (h : ℕ) (cs : List OrdTree) :
    adjLeftSub h cs ↔ adjLeftSubBool h cs = true := by
  match cs with
  | [] => simp [adjLeftSub, adjLeftSubBool]
  | [_] => simp [adjLeftSub, adjLeftSubBool]
  | c0 :: c1 :: rest =>
    have ih := adjLeftSub_iff_bool h (c1 :: rest)
    simp [adjLeftSub, adjLeftSubBool, leftSub_iff_bool, ih]

theorem isTD_iff_bool (h : ℕ) (t : OrdTree) : IsTD h t ↔ isTDBool h t = true := by
  induction h generalizing t with
  | zero => simp [IsTD, isTDBool]
  | succ h ih =>
    cases t with | node cs =>
      have hne : cs ≠ [] ↔ (!cs.isEmpty) = true := by cases cs <;> simp
      simp only [IsTD, isTDBool, Bool.and_eq_true, hne, allTree_iff_bool ih, adjLeftSub_iff_bool]
      tauto

instance (h : ℕ) (t : OrdTree) : Decidable (IsTD h t) :=
  decidable_of_iff (isTDBool h t = true) (isTD_iff_bool h t).symm

theorem isTD_tailTree {h : ℕ} {c : OrdTree} (hc : IsTD h c)
    (hne : 2 ≤ rootRoom c) : IsTD h (tailTree c) := by
  cases h with
  | zero => trivial
  | succ h =>
    cases c with | node cs =>
      cases cs with
      | nil => simp [rootRoom] at hne
      | cons c0 cs' =>
        cases cs' with
        | nil => simp [rootRoom] at hne
        | cons c1 cs'' =>
          simp only [tailTree, IsTD]
          refine ⟨by simp, hc.2.1.2, ?_⟩
          have hadj := hc.2.2
          exact hadj.2

theorem isTD_tailTree_leftSub {h : ℕ} {t : OrdTree} (ht : IsTD h t) :
    leftSub h (tailTree t) t := by
  induction h generalizing t with
  | zero => trivial
  | succ h ih =>
    cases t with | node cs =>
      cases cs with
      | nil => simp [tailTree, leftSub, leftSubList]
      | cons c0 cs' =>
        simp only [tailTree, leftSub]
        have hall := ht.2.1
        have hadj := ht.2.2
        clear ht
        revert hall hadj
        induction cs' generalizing c0 with
        | nil => simp [leftSubList]
        | cons c1 rest ihc =>
          intro hall hadj
          refine ⟨leftSub_trans hadj.1 (ih hall.1), ?_⟩
          exact ihc c1 hall.2 hadj.2

theorem isTD_pos_levelCount {h j : ℕ} (hjh : j ≤ h) {t : OrdTree} (ht : IsTD h t) :
    1 ≤ levelCount t j := by
  induction j generalizing h t with
  | zero => simp
  | succ j ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    cases t with | node cs =>
      cases cs with
      | nil => exact False.elim (ht.1 rfl)
      | cons c0 cs' =>
        simp only [levelCount_node_succ, List.map_cons, List.sum_cons]
        have h1 := ih (by omega : j ≤ h') ht.2.1.1
        omega

theorem leftSub_mono_depth {a b : ℕ} (hab : a ≤ b) {S U : OrdTree} (hle : leftSub b S U) :
    leftSub a S U := by
  induction a generalizing b S U with
  | zero => trivial
  | succ a ih =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    cases S with | node ss =>
    cases U with | node us =>
      simp only [leftSub] at hle ⊢
      revert hle
      induction ss generalizing us with
      | nil => simp [leftSubList]
      | cons s ss ihs =>
        intro hle
        cases us with
        | nil => exact False.elim hle
        | cons u us => exact ⟨ih (by omega) hle.1, ihs us hle.2⟩

theorem adjLeftSub_mono_depth {a b : ℕ} (hab : a ≤ b) {cs : List OrdTree}
    (h : adjLeftSub b cs) : adjLeftSub a cs := by
  match cs with
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: _ => exact ⟨leftSub_mono_depth hab h.1, adjLeftSub_mono_depth hab h.2⟩

theorem leftSub_trunc_left (h : ℕ) (t : OrdTree) : leftSub h (truncTree h t) t := by
  induction h generalizing t with
  | zero => trivial
  | succ h ih =>
    cases t with | node cs =>
      simp only [truncTree, leftSub]
      induction cs with
      | nil => simp [leftSubList]
      | cons c cs ihc => exact ⟨ih c, ihc⟩

theorem leftSub_trunc_right (h : ℕ) (t : OrdTree) : leftSub h t (truncTree h t) := by
  induction h generalizing t with
  | zero => trivial
  | succ h ih =>
    cases t with | node cs =>
      simp only [truncTree, leftSub]
      induction cs with
      | nil => simp [leftSubList]
      | cons c cs ihc => exact ⟨ih c, ihc⟩

theorem adjLeftSub_map_trunc {h : ℕ} {cs : List OrdTree} (hadj : adjLeftSub h cs) :
    adjLeftSub h (cs.map (truncTree h)) := by
  match cs with
  | [] => trivial
  | [_] => trivial
  | c0 :: c1 :: rest =>
    refine ⟨?_, adjLeftSub_map_trunc hadj.2⟩
    have h1 := leftSub_trunc_left h c1
    have h2 := leftSub_trunc_right h (tailTree c0)
    rw [truncTree_tailTree] at h2
    exact leftSub_trans h1 (leftSub_trans hadj.1 h2)

theorem isTD_trunc {h k : ℕ} (hkh : k ≤ h) {t : OrdTree} (ht : IsTD h t) :
    IsTD k (truncTree k t) := by
  induction k generalizing h t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    cases t with | node cs =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using ht.1
      · have hall := ht.2.1
        rw [allTree_iff_mem] at hall ⊢
        intro c hc
        rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩
        exact ih (by omega) (hall c0 hc0)
      · exact adjLeftSub_map_trunc (adjLeftSub_mono_depth (by omega : k ≤ h') ht.2.2)

/-! ### Room condition `(R_D)` and bottom pruning (`γ5` `L1`) -/

/-- Room condition `(R_D)` (`1 ≤ D`): every depth-`D` node has room at least its index count. -/
def HasRoomCond : ℕ → OrdTree → Prop
  | 0, _ => True
  | 1, .node cs => ∀ j (hj : j < cs.length), cs.length - j ≤ rootRoom (cs[j]'hj)
  | D + 2, .node cs => ∀ c ∈ cs, HasRoomCond (D + 1) c

theorem hasRoomCond_one_of_td2 {cs : List OrdTree}
    (hall : allTree (IsTD 1) cs) (hadj : adjLeftSub 1 cs) :
    HasRoomCond 1 (.node cs) := by
  induction cs with
  | nil =>
    intro j hj
    simp at hj
  | cons c0 rest ih =>
    intro j hj
    dsimp only [allTree] at hall
    cases j with
    | zero =>
      cases rest with
      | nil =>
        have hpos := isTD_pos_levelCount (le_refl 1) hall.1
        cases c0 with | node ds =>
          simp only [List.length_singleton, Nat.sub_zero, List.getElem_cons_zero, rootRoom]
          simpa [levelCount_node_succ] using hpos
      | cons c1 rest' =>
        dsimp only [adjLeftSub] at hadj
        have h1 := ih hall.2 hadj.2 0 (by simp)
        have hroom := leftSub_rootRoom (le_refl 1) hadj.1
        have hpos := isTD_pos_levelCount (le_refl 1) hall.1
        cases c0 with | node ds0 =>
          cases ds0 with
          | nil => simp [levelCount_node_succ] at hpos
          | cons d0 ds0' =>
            simp only [tailTree, rootRoom] at hroom
            simp only [List.length_cons, Nat.sub_zero, List.getElem_cons_zero, rootRoom] at h1 ⊢
            omega
    | succ j' =>
      cases rest with
      | nil => simp at hj
      | cons c1 rest' =>
        dsimp only [adjLeftSub] at hadj
        simpa using ih hall.2 hadj.2 j' (by simpa using hj)

theorem isTD_hasRoomCond {D : ℕ} (hD : 1 ≤ D) {T : OrdTree} (hT : IsTD (D + 1) T) :
    HasRoomCond D T := by
  induction D, hD using Nat.le_induction generalizing T with
  | base =>
    cases T with | node cs =>
      exact hasRoomCond_one_of_td2 hT.2.1 hT.2.2
  | succ D hD ih =>
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    cases T with | node cs =>
      intro c hc
      have hall := hT.2.1
      rw [allTree_iff_mem] at hall
      exact ih (hall c hc)

/-- Bottom pruning `V[r]` (`1 ≤ r`): at depth `h`, keep the largest branches surviving `r`. -/
def pruneBottom : ℕ → ℕ → OrdTree → Option OrdTree
  | 0, _, t => some t
  | 1, r, .node cs =>
    if cs.length < r then none else some (.node (cs.take (cs.length - (r - 1))))
  | h + 2, r, .node cs =>
    let cs' := cs.filterMap (pruneBottom (h + 1) r)
    if cs' = [] then none else some (.node cs')

theorem leftSubList_take {f : OrdTree → OrdTree → Prop} {ss us : List OrdTree}
    (hle : leftSubList f ss us) {m n : ℕ} (hmn : m ≤ n) :
    leftSubList f (ss.take m) (us.take n) := by
  induction ss generalizing us m n with
  | nil => simp [leftSubList]
  | cons s ss ih =>
    cases m with
    | zero => simp [leftSubList]
    | succ m =>
      have hn : 1 ≤ n := by omega
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      cases us with
      | nil => exact False.elim hle
      | cons u us => exact ⟨hle.1, ih hle.2 (by omega)⟩

theorem allTree_take {P : OrdTree → Prop} {cs : List OrdTree} (h : allTree P cs) (k : ℕ) :
    allTree P (cs.take k) := by
  induction cs generalizing k with
  | nil => simp [allTree]
  | cons c cs ih =>
    cases k with
    | zero => simp [allTree]
    | succ k => exact ⟨h.1, ih h.2 k⟩

theorem adjLeftSub_take {h : ℕ} {cs : List OrdTree} (hadj : adjLeftSub h cs) (k : ℕ) :
    adjLeftSub h (cs.take k) := by
  match cs, k with
  | _, 0 => simp [adjLeftSub]
  | [], _ => simp [adjLeftSub]
  | [_], _ + 1 => simp [adjLeftSub]
  | c0 :: c1 :: rest, k + 1 =>
    cases k with
    | zero => simp [adjLeftSub]
    | succ k' => exact ⟨hadj.1, adjLeftSub_take hadj.2 (k' + 1)⟩

theorem tailTree_pruneBottom_one {r : ℕ} (hr : 1 ≤ r) {V W' : OrdTree}
    (hpr : pruneBottom 1 r (tailTree V) = some W') :
    ∃ V', pruneBottom 1 r V = some V' ∧ tailTree V' = W' := by
  cases V with | node cs =>
    cases cs with
    | nil =>
      simp only [tailTree, pruneBottom, List.length_nil] at hpr
      by_cases hlt : 0 < r
      · rw [if_pos hlt] at hpr; simp at hpr
      · omega
    | cons c0 cs' =>
      simp only [tailTree, pruneBottom] at hpr
      by_cases hlt : cs'.length < r
      · rw [if_pos hlt] at hpr; simp at hpr
      · rw [if_neg hlt] at hpr
        have hw : W' = .node (cs'.take (cs'.length - (r - 1))) := by cases hpr; rfl
        have hlen : ¬ (c0 :: cs').length < r := by simp; omega
        refine ⟨.node ((c0 :: cs').take ((c0 :: cs').length - (r - 1))), ?_, ?_⟩
        · simp only [pruneBottom, if_neg hlen]
        · have hsub : (c0 :: cs').length - (r - 1) = (cs'.length - (r - 1)) + 1 := by
            simp; omega
          rw [hsub, List.take_succ_cons, tailTree, hw]

theorem prune_all_none_of_td_head_none {h r : ℕ}
    (hle_prune : ∀ {S V : OrdTree}, IsTD h S → IsTD h V → leftSub h S V →
      ∀ S', pruneBottom h r S = some S' → ∃ V', pruneBottom h r V = some V' ∧ leftSub h S' V')
    {c0 : OrdTree} {cs : List OrdTree}
    (hc0 : IsTD h c0) (hall : allTree (IsTD h) cs) (hadj : adjLeftSub h (c0 :: cs))
    (hnone : pruneBottom h r c0 = none) :
    cs.filterMap (pruneBottom h r) = [] := by
  induction cs generalizing c0 with
  | nil => rfl
  | cons c1 rest ih =>
    have hc1_le : leftSub h c1 c0 := leftSub_trans hadj.1 (isTD_tailTree_leftSub hc0)
    have hnone1 : pruneBottom h r c1 = none := by
      cases hpr1 : pruneBottom h r c1 with
      | none => rfl
      | some c1' =>
        obtain ⟨c0', hc0', _⟩ := hle_prune hall.1 hc0 hc1_le c1' hpr1
        rw [hnone] at hc0'
        simp at hc0'
    simp only [List.filterMap_cons, hnone1]
    exact ih hall.1 hall.2 hadj.2 hnone1

theorem td_prune_bundle {h r : ℕ} (hh : 1 ≤ h) (hr : 1 ≤ r) :
    (∀ {V : OrdTree}, IsTD h V →
      match pruneBottom h r V with
      | none => True
      | some V' => IsTD h V') ∧
    (∀ {S V : OrdTree}, IsTD h S → IsTD h V → leftSub h S V →
      ∀ S', pruneBottom h r S = some S' →
        ∃ V', pruneBottom h r V = some V' ∧ leftSub h S' V') ∧
    (∀ {V W' : OrdTree}, IsTD h V →
      pruneBottom h r (tailTree V) = some W' →
        ∃ V', pruneBottom h r V = some V' ∧ tailTree V' = W') := by
  induction h, hh using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_⟩
    · intro V hV
      cases V with | node cs =>
        simp only [pruneBottom]
        by_cases hlt : cs.length < r
        · rw [if_pos hlt]; trivial
        · rw [if_neg hlt]
          refine ⟨?_, allTree_take hV.2.1 _, adjLeftSub_take hV.2.2 _⟩
          cases cs with
          | nil => simp at hlt; omega
          | cons c0 cs' =>
            simp only [List.length_cons] at hlt ⊢
            intro heq
            have := congrArg List.length heq
            simp only [List.length_take, List.length_cons, List.length_nil] at this
            omega
    · intro S V hS hV hle S' hS'
      cases S with | node ss =>
      cases V with | node us =>
        simp only [pruneBottom] at hS' ⊢
        by_cases hlt : ss.length < r
        · rw [if_pos hlt] at hS'; simp at hS'
        · rw [if_neg hlt] at hS'
          have hlen : ss.length ≤ us.length := by
            simpa [rootRoom] using leftSub_rootRoom (le_refl 1) hle
          have hnot : ¬ us.length < r := by omega
          rw [if_neg hnot]
          have hS_eq : S' = .node (ss.take (ss.length - (r - 1))) := by cases hS'; rfl
          refine ⟨_, rfl, ?_⟩
          rw [hS_eq]
          exact leftSubList_take hle (by omega)
    · intro V W' _ hpr
      exact tailTree_pruneBottom_one hr hpr
  | succ h hh ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    obtain ⟨ih_td, ih_le, ih_tail⟩ := ih
    have htail_step :
        ∀ {V W' : OrdTree}, IsTD (h' + 2) V →
          pruneBottom (h' + 2) r (tailTree V) = some W' →
            ∃ V', pruneBottom (h' + 2) r V = some V' ∧ tailTree V' = W' := by
      intro V W' hV hpr
      cases V with | node cs =>
        cases cs with
        | nil => exact False.elim (hV.1 rfl)
        | cons c0 cs' =>
          simp only [tailTree, pruneBottom] at hpr
          by_cases hne : cs'.filterMap (pruneBottom (h' + 1) r) = []
          · rw [if_pos hne] at hpr; simp at hpr
          · rw [if_neg hne] at hpr
            have hW : W' = .node (cs'.filterMap (pruneBottom (h' + 1) r)) := by
              cases hpr; rfl
            have hc0_some : ∃ c0', pruneBottom (h' + 1) r c0 = some c0' := by
              cases hc0 : pruneBottom (h' + 1) r c0 with
              | some c0' => exact ⟨c0', rfl⟩
              | none =>
                have hempty := prune_all_none_of_td_head_none ih_le hV.2.1.1 hV.2.1.2 hV.2.2 hc0
                exact False.elim (hne hempty)
            rcases hc0_some with ⟨c0', hc0'⟩
            have hfull : (c0 :: cs').filterMap (pruneBottom (h' + 1) r) =
                c0' :: cs'.filterMap (pruneBottom (h' + 1) r) := by
              simp [hc0']
            refine ⟨.node (c0' :: cs'.filterMap (pruneBottom (h' + 1) r)), ?_, ?_⟩
            · simp only [pruneBottom, hfull]
              rw [if_neg (by simp)]
            · rw [tailTree, hW]
    have htd_step :
        ∀ {V : OrdTree}, IsTD (h' + 2) V →
          match pruneBottom (h' + 2) r V with
          | none => True
          | some V' => IsTD (h' + 2) V' := by
      intro V hV
      cases V with | node cs =>
        simp only [pruneBottom]
        by_cases hne : cs.filterMap (pruneBottom (h' + 1) r) = []
        · rw [if_pos hne]; trivial
        · rw [if_neg hne]
          refine ⟨hne, ?_, ?_⟩
          · rw [allTree_iff_mem]
            intro c' hc'
            rcases List.mem_filterMap.1 hc' with ⟨c, hc, hpr⟩
            have hall := hV.2.1
            rw [allTree_iff_mem] at hall
            have ht := ih_td (hall c hc)
            rw [hpr] at ht
            exact ht
          · have hall := hV.2.1
            have hadj := hV.2.2
            clear hne hV
            induction cs with
            | nil => simp [adjLeftSub]
            | cons c0 rest ihr =>
              dsimp only [allTree] at hall
              cases hc0 : pruneBottom (h' + 1) r c0 with
              | none =>
                have hempty := prune_all_none_of_td_head_none ih_le hall.1 hall.2 hadj hc0
                simp [hc0, hempty, adjLeftSub]
              | some c0' =>
                simp only [List.filterMap_cons, hc0]
                cases rest with
                | nil => simp [adjLeftSub]
                | cons c1 rest' =>
                  dsimp only [allTree] at hall
                  dsimp only [adjLeftSub] at hadj
                  cases hc1 : pruneBottom (h' + 1) r c1 with
                  | none =>
                    have hempty :=
                      prune_all_none_of_td_head_none ih_le hall.2.1 hall.2.2 hadj.2 hc1
                    simp [hc1, hempty, adjLeftSub]
                  | some c1' =>
                    simp only [List.filterMap_cons, hc1]
                    have hc1_tail : leftSub (h' + 1) c1 (tailTree c0) := hadj.1
                    have hc1_pos : 1 ≤ rootRoom c1 := by
                      have hpos1 := isTD_pos_levelCount (by omega : 1 ≤ h' + 1) hall.2.1
                      cases c1 with | node ds =>
                        simp only [levelCount_node_succ, levelCount_zero, rootRoom] at hpos1 ⊢
                        rwa [sum_map_one ds] at hpos1
                    have hc0_pos2 : 2 ≤ rootRoom c0 := by
                      have hroom := leftSub_rootRoom (by omega : 1 ≤ h' + 1) hc1_tail
                      cases c0 with | node ds =>
                        cases ds with
                        | nil =>
                          change rootRoom c1 ≤ 0 at hroom
                          omega
                        | cons _ ds' =>
                          change rootRoom c1 ≤ ds'.length at hroom
                          change 2 ≤ ds'.length + 1
                          omega
                    have htd_tail := isTD_tailTree hall.1 hc0_pos2
                    have hpr_c1 := ih_le hall.2.1 htd_tail hc1_tail c1' hc1
                    rcases hpr_c1 with ⟨w', hw', hle_w'⟩
                    obtain ⟨c0'', hc0'', htail_eq⟩ := ih_tail hall.1 hw'
                    rw [hc0] at hc0''
                    obtain rfl : c0'' = c0' := by cases hc0''; rfl
                    rw [← htail_eq] at hle_w'
                    have hrest := ihr hall.2 hadj.2
                    simp only [List.filterMap_cons, hc1] at hrest
                    dsimp only [adjLeftSub]
                    exact ⟨hle_w', hrest⟩
    have hle_step :
        ∀ {S V : OrdTree}, IsTD (h' + 2) S → IsTD (h' + 2) V →
          leftSub (h' + 2) S V →
          ∀ S', pruneBottom (h' + 2) r S = some S' →
            ∃ V', pruneBottom (h' + 2) r V = some V' ∧ leftSub (h' + 2) S' V' := by
      intro S V hS hV hle S' hS'
      cases S with | node ss =>
      cases V with | node us =>
        simp only [pruneBottom] at hS' ⊢
        by_cases hneS : ss.filterMap (pruneBottom (h' + 1) r) = []
        · rw [if_pos hneS] at hS'; simp at hS'
        · rw [if_neg hneS] at hS'
          have hS'_eq : S' = .node (ss.filterMap (pruneBottom (h' + 1) r)) := by
            cases hS'; rfl
          have hsub : ∀ (ss us : List OrdTree),
              allTree (IsTD (h' + 1)) ss → adjLeftSub (h' + 1) ss →
              allTree (IsTD (h' + 1)) us → leftSubList (leftSub (h' + 1)) ss us →
              leftSubList (leftSub (h' + 1))
                (ss.filterMap (pruneBottom (h' + 1) r))
                (us.filterMap (pruneBottom (h' + 1) r)) := by
            intro ss
            induction ss with
            | nil => intro _ _ _ _ _; simp [leftSubList]
            | cons s0 ss' ihss =>
              intro us hss hadjs hus hlist
              cases us with
              | nil => exact False.elim hlist
              | cons u0 us' =>
                dsimp only [allTree] at hss hus
                cases hs0 : pruneBottom (h' + 1) r s0 with
                | none =>
                  have hempty :=
                    prune_all_none_of_td_head_none ih_le hss.1 hss.2 hadjs hs0
                  simp [hs0, hempty, leftSubList]
                | some s0' =>
                  obtain ⟨u0', hu0', hle0⟩ := ih_le hss.1 hus.1 hlist.1 s0' hs0
                  simp only [List.filterMap_cons, hs0, hu0', leftSubList]
                  have hadjs' : adjLeftSub (h' + 1) ss' := by
                    cases ss' with
                    | nil => trivial
                    | cons _ _ => exact hadjs.2
                  exact ⟨hle0, ihss us' hss.2 hadjs' hus.2 hlist.2⟩
          have hlist := hsub ss us hS.2.1 hS.2.2 hV.2.1 hle
          have hneU : us.filterMap (pruneBottom (h' + 1) r) ≠ [] := by
            intro hem
            rw [hem] at hlist
            cases hss_ne : ss.filterMap (pruneBottom (h' + 1) r) with
            | nil => exact hneS hss_ne
            | cons _ _ => rw [hss_ne] at hlist; exact False.elim hlist
          rw [if_neg hneU]
          refine ⟨_, rfl, ?_⟩
          rw [hS'_eq]
          exact hlist
    exact ⟨htd_step, hle_step, htail_step⟩

/-- **γ5 L1**: `TD` is closed under bottom pruning `V[r]`. -/
theorem td_prune {h r : ℕ} (hh : 1 ≤ h) (hr : 1 ≤ r) {V : OrdTree} (hV : IsTD h V) :
    match pruneBottom h r V with
    | none => True
    | some V' => IsTD h V' :=
  (td_prune_bundle hh hr).1 hV

/-- Left-sub dominance `S ≤_{left} V` is preserved under bottom pruning `V[r]`. -/
theorem leftSub_prune {h r : ℕ} (hh : 1 ≤ h) (hr : 1 ≤ r) {S V : OrdTree}
    (hS : IsTD h S) (hV : IsTD h V) (hle : leftSub h S V) :
    ∀ S', pruneBottom h r S = some S' →
      ∃ V', pruneBottom h r V = some V' ∧ leftSub h S' V' :=
  (td_prune_bundle hh hr).2.1 hS hV hle

/-! ### Level growth under `TD` and `(R_D)` (`γ5` Theorem A) -/

/-- Level-`h` node count of `pruneBottom h r t` (`0` if pruned to `none`). -/
def pruneCount (h r : ℕ) (t : OrdTree) : ℕ :=
  match pruneBottom h r t with
  | none => 0
  | some t' => levelCount t' h

theorem pruneBottom_one_eq_some {h : ℕ} (hh : 1 ≤ h) {V : OrdTree} (hV : IsTD h V) :
    pruneBottom h 1 V = some V := by
  induction h, hh using Nat.le_induction generalizing V with
  | base =>
    cases V with | node cs =>
      have hlt : ¬ cs.length < 1 := by
        cases cs with
        | nil => exact False.elim (hV.1 rfl)
        | cons _ _ => simp
      simp [pruneBottom, hlt]
  | succ h hh ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    cases V with | node cs =>
      have hall := hV.2.1
      have hne : cs ≠ [] := hV.1
      clear hV
      have hmap : cs.filterMap (pruneBottom (h' + 1) 1) = cs := by
        rw [allTree_iff_mem] at hall
        clear hne
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          have hc1 : pruneBottom (h' + 1) 1 c = some c := ih (hall c (by simp))
          have hrest : cs.filterMap (pruneBottom (h' + 1) 1) = cs :=
            ihc (fun d hd => hall d (by simp [hd]))
          simp [hc1, hrest]
      simp only [pruneBottom, hmap, if_neg hne]

theorem pruneCount_one_eq {h : ℕ} (hh : 1 ≤ h) {V : OrdTree} (hV : IsTD h V) :
    pruneCount h 1 V = levelCount V h := by
  simp [pruneCount, pruneBottom_one_eq_some hh hV]

theorem pruneCount_succ {h r : ℕ} (hh : 1 ≤ h) (cs : List OrdTree) :
    pruneCount (h + 1) r (.node cs) = (cs.map (pruneCount h r)).sum := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [pruneCount, pruneBottom]
  split_ifs with hne
  · have hzero : ∀ c ∈ cs, pruneCount (h' + 1) r c = 0 := by
      intro c hc
      have hnone : pruneBottom (h' + 1) r c = none := by
        by_contra hne_c
        cases hpr : pruneBottom (h' + 1) r c with
        | none => exact hne_c hpr
        | some c' =>
          have hmem : c' ∈ cs.filterMap (pruneBottom (h' + 1) r) :=
            List.mem_filterMap.2 ⟨c, hc, hpr⟩
          rw [hne] at hmem
          simp at hmem
      simp [pruneCount, hnone]
    symm
    rw [List.sum_eq_zero_iff]
    intro x hx
    rcases List.mem_map.1 hx with ⟨c, hc, rfl⟩
    exact hzero c hc
  · simp only [levelCount_node_succ]
    clear hne
    induction cs with
    | nil => simp
    | cons c cs ih =>
      cases hpr : pruneBottom (h' + 1) r c with
      | none => simp [pruneCount, hpr, ih]
      | some c' => simp [pruneCount, hpr, ih]

theorem pruneBottom_isSome_le_levelCount {h r : ℕ} (hh : 1 ≤ h) {t t' : OrdTree}
    (hpr : pruneBottom h r t = some t') :
    r ≤ levelCount t h := by
  induction h, hh using Nat.le_induction generalizing t t' with
  | base =>
    cases t with | node cs =>
      simp only [pruneBottom] at hpr
      by_cases hlt : cs.length < r
      · rw [if_pos hlt] at hpr; simp at hpr
      · simp only [levelCount_node_succ, levelCount_zero, sum_map_one]
        omega
  | succ h hh ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    cases t with | node cs =>
      simp only [pruneBottom] at hpr
      by_cases hne : cs.filterMap (pruneBottom (h' + 1) r) = []
      · rw [if_pos hne] at hpr; simp at hpr
      · obtain ⟨c', hc'⟩ : ∃ c', c' ∈ cs.filterMap (pruneBottom (h' + 1) r) := by
          cases hfm : cs.filterMap (pruneBottom (h' + 1) r) with
          | nil => exact False.elim (hne hfm)
          | cons c' _ => exact ⟨c', by simp⟩
        rcases List.mem_filterMap.1 hc' with ⟨c, hc, hpc⟩
        have hr_c : r ≤ levelCount c (h' + 1) := ih hpc
        exact le_trans hr_c (by
          change levelCount c (h' + 1) ≤ (cs.map (fun c => levelCount c (h' + 1))).sum
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) (levelCount c (h' + 1))
            (List.mem_map.2 ⟨c, hc, rfl⟩))

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℕ) (hle : ∀ x ∈ l, g x ≤ f x) :
    (l.map g).sum ≤ (l.map f).sum ∧
      (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := hle a (by simp)
    obtain ⟨h2, h3⟩ := ih (fun x hx => hle x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, by omega⟩

theorem pruneCount_diff {h r : ℕ} (hh : 1 ≤ h) (hr : 1 ≤ r) (t : OrdTree) :
    pruneCount h (r + 1) t ≤ pruneCount h r t ∧
      pruneCount h r t - pruneCount h (r + 1) t =
        match pruneBottom h r t with
        | none => 0
        | some t' => levelCount t' (h - 1) := by
  induction h, hh using Nat.le_induction generalizing t with
  | base =>
    cases t with | node cs =>
      have hlen1 : ∀ (l : List OrdTree), levelCount (.node l) 1 = l.length := fun l => by
        simp only [levelCount_node_succ, levelCount_zero, sum_map_one]
      simp only [pruneCount, pruneBottom, Nat.sub_self]
      by_cases h1 : cs.length < r
      · have h2 : cs.length < r + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : cs.length < r + 1
        · have hlen_eq : cs.length = r := by omega
          rw [if_neg h1, if_pos h2]
          simp only [hlen1, levelCount_zero, List.length_take, Nat.sub_zero]
          omega
        · rw [if_neg h1, if_neg h2]
          simp only [hlen1, levelCount_zero, List.length_take]
          omega
  | succ h hh ih =>
    cases t with | node cs =>
      rw [pruneCount_succ hh, pruneCount_succ hh]
      obtain ⟨hle_sum, hsub⟩ :=
        list_sum_map_sub cs (pruneCount h r) (pruneCount h (r + 1)) (fun c _ => (ih c).1)
      refine ⟨hle_sum, ?_⟩
      rw [hsub]
      have hmap : (cs.map (fun c => pruneCount h r c - pruneCount h (r + 1) c)).sum =
          ((cs.filterMap (pruneBottom h r)).map (fun c' => levelCount c' (h - 1))).sum := by
        clear hle_sum hsub
        induction cs with
        | nil => simp
        | cons c cs ihc =>
          have hdiff := (ih c).2
          cases hc : pruneBottom h r c with
          | none =>
            rw [hc] at hdiff
            simp only [List.map_cons, List.sum_cons, hdiff, Nat.zero_add,
              List.filterMap_cons, hc, ihc]
          | some c' =>
            rw [hc] at hdiff
            simp only [List.map_cons, List.sum_cons, hdiff,
              List.filterMap_cons, hc, ihc]
      rw [hmap]
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [pruneBottom]
      by_cases hne : cs.filterMap (pruneBottom (h' + 1) r) = []
      · rw [if_pos hne]; simp [hne]
      · rw [if_neg hne]
        simp [levelCount_node_succ]

theorem sum_range_sub (m : ℕ) : ∑ j ∈ range m, (m - j) = Nat.choose (m + 1) 2 := by
  have h2 : 2 * ∑ j ∈ range m, (m - j) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      linarith
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
  omega

theorem sum_list_map_finset {α β : Type*} (s : Finset α) (l : List β) (f : β → α → ℕ) :
    ∑ a ∈ s, (l.map (fun b => f b a)).sum = (l.map (fun b => ∑ a ∈ s, f b a)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem sum_pruneCount_le_levelCount {D : ℕ} (hD : 1 ≤ D) (R : ℕ) {T : OrdTree}
    (hR : HasRoomCond D T) :
    ∑ r ∈ Finset.Icc 1 R, pruneCount D r (truncTree D T) ≤ levelCount T (D + 1) := by
  induction D, hD using Nat.le_induction generalizing T with
  | base =>
    cases T with | node cs =>
      have hterm : ∀ r, pruneCount 1 r (truncTree 1 (.node cs)) =
          if cs.length < r then 0 else cs.length - (r - 1) := by
        intro r
        simp only [truncTree, pruneCount, pruneBottom, List.length_map]
        split_ifs with hlt
        · rfl
        · simp only [levelCount_node_succ, levelCount_zero, sum_map_one,
            List.length_take, List.length_map]
          omega
      simp_rw [hterm]
      have hsub : ∑ r ∈ Finset.Icc 1 R, (if cs.length < r then 0 else cs.length - (r - 1)) ≤
          ∑ r ∈ Finset.Icc 1 cs.length, (cs.length - (r - 1)) := by
        calc
          ∑ r ∈ Finset.Icc 1 R, (if cs.length < r then 0 else cs.length - (r - 1))
              ≤ ∑ r ∈ Finset.Icc 1 (max R cs.length),
                  (if cs.length < r then 0 else cs.length - (r - 1)) := by
                apply Finset.sum_le_sum_of_subset
                intro r hr
                rw [Finset.mem_Icc] at hr ⊢
                exact ⟨hr.1, le_trans hr.2 (le_max_left _ _)⟩
          _ = ∑ r ∈ Finset.Icc 1 cs.length, (cs.length - (r - 1)) := by
                rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _))]
                · apply Finset.sum_congr rfl
                  intro r hr
                  rw [Finset.mem_Icc] at hr
                  rw [if_neg (by omega)]
                · intro r hr1 hr2
                  rw [Finset.mem_Icc] at hr1 hr2
                  rw [if_pos (by omega)]
      have hbij : ∑ r ∈ Finset.Icc 1 cs.length, (cs.length - (r - 1)) =
          ∑ j ∈ range cs.length, (cs.length - j) := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; dsimp only; omega
        · intro r1 hr1 r2 hr2 heq; rw [Finset.mem_Icc] at hr1 hr2; dsimp only at heq; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro r _; rfl
      have hrooms : ∑ j ∈ range cs.length, (cs.length - j) ≤
          ∑ j ∈ range cs.length,
            if hj : j < cs.length then rootRoom (cs[j]'hj) else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        have hlt := Finset.mem_range.1 hj
        rw [dif_pos hlt]
        exact hR j hlt
      have hsum_rooms : ∑ j ∈ range cs.length,
          (if hj : j < cs.length then rootRoom (cs[j]'hj) else 0) = levelCount (.node cs) 2 := by
        clear hsub hbij hrooms hterm hR
        induction cs with
        | nil => simp [levelCount_node_succ]
        | cons c cs ih =>
          simp only [List.length_cons]
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
            Nat.succ_lt_succ_iff, List.getElem_cons_succ, levelCount_node_succ,
            List.map_cons, List.sum_cons]
          have hc : rootRoom c = levelCount c 1 := by
            cases c with | node ds =>
              simp only [rootRoom, levelCount_node_succ, levelCount_zero, sum_map_one]
          rw [hc, ih, levelCount_node_succ]
          omega
      rw [show (1 : ℕ) + 1 = 2 by rfl]
      omega
  | succ D hD ih =>
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    cases T with | node cs =>
      have htrunc : ∀ r, pruneCount (D' + 2) r (truncTree (D' + 2) (.node cs)) =
          (cs.map (fun c => pruneCount (D' + 1) r (truncTree (D' + 1) c))).sum := by
        intro r
        simp only [truncTree, pruneCount_succ hD, List.map_map, Function.comp_def]
      simp_rw [htrunc, sum_list_map_finset]
      have hmem : ∀ c ∈ cs,
          ∑ r ∈ Finset.Icc 1 R, pruneCount (D' + 1) r (truncTree (D' + 1) c) ≤
            levelCount c (D' + 2) :=
        fun c hc => ih (hR c hc)
      calc
        (cs.map (fun c =>
            ∑ r ∈ Finset.Icc 1 R, pruneCount (D' + 1) r (truncTree (D' + 1) c))).sum
            ≤ (cs.map (fun c => levelCount c (D' + 2))).sum := by
              clear htrunc hR
              induction cs with
              | nil => simp
              | cons c cs ihc =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (hmem c (by simp)) (ihc (fun d hd => hmem d (by simp [hd])))
        _ = levelCount (.node cs) (D' + 1 + 1 + 1) := rfl

theorem telescope_antitone_Icc {R : ℕ} (f : ℕ → ℕ)
    (hanti : ∀ r, 1 ≤ r → f (r + 1) ≤ f r) (hzero : f (R + 1) = 0) :
    ∀ m ≤ R, ∑ θ ∈ Finset.Icc 1 m, (f (R + 1 - θ) - f (R + 2 - θ)) = f (R + 1 - m) := by
  intro m hm
  induction m with
  | zero => simp [hzero]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
    have hle : f (R + 2 - (m + 1)) ≤ f (R + 1 - (m + 1)) := by
      have heq : R + 2 - (m + 1) = (R + 1 - (m + 1)) + 1 := by omega
      rw [heq]
      exact hanti _ (by omega)
    have hprev : R + 2 - (m + 1) = R + 1 - m := by omega
    rw [hprev] at hle ⊢
    omega

/-- **γ5 Theorem A**: `TD` growth and complement bound under `IsTD D (truncTree D T)` and
`(R_D)`. -/
theorem growth_of_td_and_R {D : ℕ} (hD : 1 ≤ D) {T : OrdTree}
    (hTD : IsTD D (truncTree D T)) (hR : HasRoomCond D T) :
    Macaulay.Phi D (levelCount T D) ≤ levelCount T (D + 1) ∧
      Macaulay.up D (levelCount T D) ≤ levelCount T (D + 1) := by
  suffices hmain : Macaulay.Phi D (levelCount T D) ≤ levelCount T (D + 1) by
    exact ⟨hmain, (Macaulay.up_le_Phi hD _).trans hmain⟩
  induction D, hD using Nat.le_induction generalizing T with
  | base =>
    rw [Macaulay.Phi_one]
    have hup : Macaulay.up 1 (levelCount T 1) = Nat.choose (levelCount T 1 + 1) 2 := by
      have hch := Macaulay.Phi_choose (le_refl 1) (levelCount T 1)
      rw [Nat.choose_one_right, Macaulay.Phi_one] at hch
      exact hch
    rw [hup]
    cases T with | node cs =>
      have hlen1 : levelCount (.node cs) 1 = cs.length := by
        simp only [levelCount_node_succ, levelCount_zero, sum_map_one]
      rw [hlen1, ← sum_range_sub cs.length]
      have hrooms : ∑ j ∈ range cs.length, (cs.length - j) ≤
          ∑ j ∈ range cs.length,
            if hj : j < cs.length then rootRoom (cs[j]'hj) else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        have hlt := Finset.mem_range.1 hj
        rw [dif_pos hlt]
        exact hR j hlt
      have hsum_rooms : ∑ j ∈ range cs.length,
          (if hj : j < cs.length then rootRoom (cs[j]'hj) else 0) = levelCount (.node cs) 2 := by
        clear hrooms hup hlen1 hTD hR
        induction cs with
        | nil => simp [levelCount_node_succ]
        | cons c cs ih =>
          simp only [List.length_cons]
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
            Nat.succ_lt_succ_iff, List.getElem_cons_succ, levelCount_node_succ,
            List.map_cons, List.sum_cons]
          have hc : rootRoom c = levelCount c 1 := by
            cases c with | node ds =>
              simp only [rootRoom, levelCount_node_succ, levelCount_zero, sum_map_one]
          rw [hc, ih, levelCount_node_succ]
          omega
      rw [show (1 : ℕ) + 1 = 2 by rfl]
      omega
  | succ D hD ih =>
    set V := truncTree (D + 1) T
    set Rmax := levelCount V (D + 1)
    have hRpos : 1 ≤ Rmax := isTD_pos_levelCount (le_refl (D + 1)) hTD
    let X : ℕ → ℕ := fun r => pruneCount (D + 1) r V
    let e : ℕ → ℕ := fun θ => X (Rmax + 1 - θ) - X (Rmax + 2 - θ)
    have hanti : ∀ r, 1 ≤ r → X (r + 1) ≤ X r := fun r hr =>
      (pruneCount_diff (by omega : 1 ≤ D + 1) hr V).1
    have hzero : X (Rmax + 1) = 0 := by
      cases hpr : pruneBottom (D + 1) (Rmax + 1) V with
      | none => simp [X, pruneCount, hpr]
      | some V' =>
        have hlt := pruneBottom_isSome_le_levelCount (by omega : 1 ≤ D + 1) hpr
        omega
    have hpref : ∀ θ ∈ Finset.Icc 1 Rmax,
        ∑ θ' ∈ (Finset.Icc 1 Rmax).filter (· ≤ θ), e θ' = X (Rmax + 1 - θ) := by
      intro θ hθ
      rw [Finset.mem_Icc] at hθ
      have hfilt : (Finset.Icc 1 Rmax).filter (· ≤ θ) = Finset.Icc 1 θ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt]
      exact telescope_antitone_Icc X hanti hzero θ hθ.2
    have htot : ∑ θ ∈ Finset.Icc 1 Rmax, e θ = levelCount T (D + 1) := by
      have ht := telescope_antitone_Icc X hanti hzero Rmax (le_refl _)
      rw [Nat.add_sub_cancel_left] at ht
      rw [ht, show X 1 = pruneCount (D + 1) 1 V from rfl,
        pruneCount_one_eq (by omega : 1 ≤ D + 1) hTD]
      exact levelCount_trunc (le_refl _) T
    have he_Lmax : ∀ θ ∈ Finset.Icc 1 Rmax,
        e θ ≤ Macaulay.Lmax (D + 1) (∑ θ' ∈ (Finset.Icc 1 Rmax).filter (· ≤ θ), e θ') := by
      intro θ hθ
      rw [hpref θ hθ]
      rw [Finset.mem_Icc] at hθ
      let r := Rmax + 1 - θ
      have hr1 : 1 ≤ r := by omega
      have hr2 : Rmax + 2 - θ = r + 1 := by omega
      have he_eq : e θ = X r - X (r + 1) := by dsimp only [e, r]; rw [hr2]
      rw [he_eq]
      have hdiff := (pruneCount_diff (by omega : 1 ≤ D + 1) hr1 V).2
      change X r - X (r + 1) = _ at hdiff
      rw [hdiff]
      cases hpr : pruneBottom (D + 1) r V with
      | none => simp
      | some V' =>
        simp only [Nat.add_sub_cancel]
        have hV' : IsTD (D + 1) V' := by
          have htp := td_prune (by omega : 1 ≤ D + 1) hr1 hTD
          rwa [hpr] at htp
        have hPhi := ih (isTD_trunc (by omega : D ≤ D + 1) hV') (isTD_hasRoomCond hD hV')
        have hX : X r = levelCount V' (D + 1) := by simp [X, pruneCount, hpr]
        rw [hX]
        exact Macaulay.le_Lmax (by omega : 2 ≤ D + 1) (by simpa [Nat.add_sub_cancel] using hPhi)
    have hPhi := NestedChains.Phi_le_sum_prefix (by omega : 2 ≤ D + 1) (Finset.Icc 1 Rmax) e he_Lmax
    rw [htot] at hPhi
    have hsum_eq : ∑ θ ∈ Finset.Icc 1 Rmax, ∑ θ' ∈ (Finset.Icc 1 Rmax).filter (· ≤ θ), e θ' =
        ∑ r ∈ Finset.Icc 1 Rmax, X r := by
      calc
        ∑ θ ∈ Finset.Icc 1 Rmax, ∑ θ' ∈ (Finset.Icc 1 Rmax).filter (· ≤ θ), e θ'
            = ∑ θ ∈ Finset.Icc 1 Rmax, X (Rmax + 1 - θ) :=
              Finset.sum_congr rfl fun θ hθ => hpref θ hθ
        _ = ∑ r ∈ Finset.Icc 1 Rmax, X r := by
              refine Finset.sum_bij (fun θ _ => Rmax + 1 - θ) ?_ ?_ ?_ ?_
              · intro θ hθ; rw [Finset.mem_Icc] at hθ ⊢; dsimp only; omega
              · intro θ1 h1 θ2 h2 heq; rw [Finset.mem_Icc] at h1 h2; dsimp only at heq; omega
              · intro r hr; rw [Finset.mem_Icc] at hr
                refine ⟨Rmax + 1 - r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
              · intro θ _; rfl
    have hroom_bd := sum_pruneCount_le_levelCount (by omega : 1 ≤ D + 1) Rmax hR
    exact le_trans hPhi (by simpa [hsum_eq, X] using hroom_bd)

/-- Level-`D` Macaulay/complement lower bound on any `TD` `h`-tree (`D + 1 ≤ h`). -/
theorem td_growth {h D : ℕ} (hD : 1 ≤ D) (hDh : D + 1 ≤ h) {T : OrdTree} (hTD : IsTD h T) :
    Macaulay.Phi D (levelCount T D) ≤ levelCount T (D + 1) ∧
      Macaulay.up D (levelCount T D) ≤ levelCount T (D + 1) := by
  have htrunc := isTD_trunc hDh hTD
  have hres := growth_of_td_and_R hD (isTD_trunc (by omega : D ≤ D + 1) htrunc)
    (isTD_hasRoomCond hD htrunc)
  simpa [levelCount_trunc (by omega : D ≤ D + 1) T,
    levelCount_trunc (le_refl (D + 1)) T] using hres

/-! ### Cumulative path-augmentation operator `U^+` (`γ5` Theorem B) -/

/-- Single path of length `h` (`1` node at every depth `0 ≤ j ≤ h`). -/
def pathTree : ℕ → OrdTree
  | 0 => .node []
  | h + 1 => .node [pathTree h]

/-- Path-augmentation operator `U^+`: appends `pathTree h` at every node of depth `< h`. -/
def augmentPlus : ℕ → OrdTree → OrdTree
  | 0, t => t
  | h + 1, .node cs => .node (cs.map (augmentPlus h) ++ [pathTree h])

theorem levelCount_pathTree (h j : ℕ) (hj : j ≤ h) : levelCount (pathTree h) j = 1 := by
  induction h generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ h ih =>
    cases j with
    | zero => simp
    | succ j => simp [pathTree, levelCount_node_succ, ih j (by omega)]

theorem levelCount_augmentPlus {h j : ℕ} (hj : j ≤ h) (U : OrdTree) :
    levelCount (augmentPlus h U) j = cumLevelCount U j := by
  induction h generalizing j U with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [cumLevelCount]
  | succ h ih =>
    cases j with
    | zero => simp [cumLevelCount]
    | succ j =>
      cases U with | node cs =>
        simp only [augmentPlus, levelCount_node_succ, List.map_append, List.map_map,
          Function.comp_def, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [levelCount_pathTree h j (by omega)]
        have hmap : (cs.map (fun c => levelCount (augmentPlus h c) j)).sum =
            (cs.map (fun c => cumLevelCount c j)).sum := by
          congr 1
          exact List.map_congr_left fun c _ => ih (by omega) c
        rw [hmap]
        have hcum : cumLevelCount (.node cs) (j + 1) =
            (cs.map (fun c => cumLevelCount c j)).sum + 1 := by
          simp only [cumLevelCount, Finset.sum_range_succ', levelCount_zero, levelCount_node_succ]
          congr 1
          clear hmap ih hj
          induction cs with
          | nil => simp
          | cons c cs ihc =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
            rw [← ihc]
            omega
        exact hcum.symm

theorem leftSub_pathTree_augmentPlus (h : ℕ) (t : OrdTree) :
    leftSub h (pathTree h) (augmentPlus h t) := by
  induction h generalizing t with
  | zero => trivial
  | succ h ih =>
    cases t with | node cs =>
      cases cs with
      | nil =>
        simp [pathTree, augmentPlus, leftSub_refl]
      | cons c0 cs' =>
        simp [pathTree, augmentPlus, leftSub, leftSubList, ih c0]

theorem tailTree_augmentPlus {h : ℕ} {t : OrdTree} (hh : 1 ≤ h) (ht : IsTD h t) :
    tailTree (augmentPlus h t) = augmentPlus h (tailTree t) := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  cases t with | node cs =>
    cases cs with
    | nil => exact False.elim (ht.1 rfl)
    | cons c0 cs' =>
      simp [tailTree, augmentPlus]

theorem leftSub_augmentPlus {h : ℕ} {S U : OrdTree} (hle : leftSub h S U) :
    leftSub h (augmentPlus h S) (augmentPlus h U) := by
  induction h generalizing S U with
  | zero => trivial
  | succ h ih =>
    cases S with | node ss =>
    cases U with | node us =>
      simp only [augmentPlus, leftSub] at hle ⊢
      revert hle
      induction ss generalizing us with
      | nil =>
        intro _
        cases us with
        | nil => simp [leftSubList, leftSub_refl]
        | cons u us' => simp [leftSubList, leftSub_pathTree_augmentPlus]
      | cons s ss ihs =>
        intro hle
        cases us with
        | nil => exact False.elim hle
        | cons u us => exact ⟨ih hle.1, ihs us hle.2⟩

theorem adjLeftSub_zero (l : List OrdTree) : adjLeftSub 0 l := by
  match l with
  | [] => trivial
  | [_] => trivial
  | _ :: b :: r => exact ⟨trivial, adjLeftSub_zero (b :: r)⟩

theorem adjLeftSub_augmentPlus {h : ℕ} {cs : List OrdTree}
    (hall : allTree (IsTD h) cs) (hadj : adjLeftSub h cs) :
    adjLeftSub h (cs.map (augmentPlus h) ++ [pathTree h]) := by
  cases h with
  | zero => exact adjLeftSub_zero _
  | succ h =>
    induction cs with
    | nil => simp [adjLeftSub]
    | cons c0 rest ih =>
      cases rest with
      | nil =>
        simp only [List.map_singleton, List.cons_append, List.nil_append, adjLeftSub]
        refine ⟨?_, trivial⟩
        rw [tailTree_augmentPlus (by omega) hall.1]
        exact leftSub_pathTree_augmentPlus (h + 1) _
      | cons c1 rest' =>
        simp only [List.map_cons, List.cons_append, adjLeftSub]
        refine ⟨?_, ih hall.2 hadj.2⟩
        rw [tailTree_augmentPlus (by omega) hall.1]
        exact leftSub_augmentPlus hadj.1

/-- `TD` is preserved under path augmentation `U^+`. -/
theorem augmentPlus_isTD {h : ℕ} {U : OrdTree} (hU : IsTD h U) :
    IsTD h (augmentPlus h U) := by
  induction h generalizing U with
  | zero => trivial
  | succ h ih =>
    cases U with | node cs =>
      simp only [augmentPlus, IsTD]
      refine ⟨by simp, ?_, adjLeftSub_augmentPlus hU.2.1 hU.2.2⟩
      rw [allTree_iff_mem]
      intro c hc
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨c0, hc0, rfl⟩ | rfl
      · have hall := hU.2.1
        rw [allTree_iff_mem] at hall
        exact ih (hall c0 hc0)
      · have hpath : ∀ k, IsTD k (pathTree k) := by
          intro k
          induction k with
          | zero => trivial
          | succ k ihk => exact ⟨by simp, ⟨ihk, trivial⟩, trivial⟩
        exact hpath h

/-- **γ5 Theorem B (cumulative growth)**:
`Macaulay.Phi D (cumLevelCount U D) ≤ cumLevelCount U (D + 1)`. -/
theorem cumul_growth_of_td {h D : ℕ} (hD : 1 ≤ D) (hDh : D + 1 ≤ h) {U : OrdTree}
    (hU : IsTD h U) :
    Macaulay.Phi D (cumLevelCount U D) ≤ cumLevelCount U (D + 1) := by
  have h1 := (td_growth hD hDh (augmentPlus_isTD hU)).1
  rwa [levelCount_augmentPlus (by omega : D ≤ h) U,
    levelCount_augmentPlus hDh U] at h1

/-- **γ5 Theorem B (cb maximality)**: cumulative single-crossing bound for `TD` `h`-trees. -/
theorem cb_maximality_of_td {h L k : ℕ} {U : OrdTree} (hU : IsTD h U) (hLh : L ≤ h)
    (hL : cumLevelCount U L ≤ Nat.choose (k + L) L) :
    ∀ n ≤ L, cumLevelCount U n ≤ Nat.choose (k + n) n := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, n = L - m := ⟨L - n, by omega⟩
  subst hm
  clear hn
  induction m with
  | zero => simpa using hL
  | succ m ih =>
    by_cases h0 : L ≤ m
    · have hz : L - (m + 1) = 0 := by omega
      simp [hz, cumLevelCount]
    · have hlt : L - (m + 1) < L - m := by omega
      have hpos : 1 ≤ L - m := by omega
      have hprev := ih
      rcases eq_or_lt_of_le hpos with h1 | _
      · have hz : L - (m + 1) = 0 := by omega
        simp [hz, cumLevelCount]
      · have h1 : 1 ≤ L - (m + 1) := by omega
        have hstep := cumul_growth_of_td h1 (by omega : (L - (m + 1)) + 1 ≤ h) hU
        have heq : (L - (m + 1)) + 1 = L - m := by omega
        rw [heq] at hstep
        have hphi : Macaulay.Phi (L - (m + 1)) (cumLevelCount U (L - (m + 1))) ≤
            Macaulay.Phi (L - (m + 1)) (Nat.choose (k + (L - (m + 1))) (L - (m + 1))) := by
          have hch := Macaulay.Phi_choose h1 (k + (L - (m + 1)))
          have harg : k + (L - (m + 1)) + 1 = k + (L - m) := by omega
          rw [hch, harg, heq]
          exact le_trans hstep hprev
        by_contra hlt_n
        rw [not_le] at hlt_n
        have hstrict := (Macaulay.Phi_strictMono h1) hlt_n
        omega

/-! ### `W_h` downsets, colex segments, and extremal minimum (`γ5` Theorems D & E) -/

/-- Tuple membership in `W_h`: length `h` and nondecreasing coordinates. -/
def InWh (h : ℕ) (p : List ℕ) : Prop := p.length = h ∧ p.Pairwise (· ≤ ·)

/-- `W_h` downset: subset of `W_h` closed under valid single-coordinate decrements. -/
def IsWhDownset (h : ℕ) (I : Finset (List ℕ)) : Prop :=
  (∀ p ∈ I, InWh h p) ∧
  ∀ p ∈ I, ∀ j : ℕ, 0 < p.getD j 0 →
    InWh h (p.set j (p.getD j 0 - 1)) → p.set j (p.getD j 0 - 1) ∈ I

/-- Prefix projection of length `j` (`prefixSet h j I`). -/
def prefixSet (_h j : ℕ) (I : Finset (List ℕ)) : Finset (List ℕ) :=
  I.image (List.take j)

/-- Colex-ordered list of tuples in `W_k` with entries `≤ m`. -/
def colexList : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, m => (List.range (m + 1)).flatMap fun z =>
      (colexList k z).map fun q => q ++ [z]

/-- Bounded `W_k` box `{p ∈ W_k | ∀ x ∈ p, x ≤ m}`. -/
def boxW (k m : ℕ) : Finset (List ℕ) := (colexList k m).toFinset

/-- First `c` tuples in `W_k` in colex order (`1 ≤ k`). -/
def colexInit (k c : ℕ) : Finset (List ℕ) := ((colexList k c).take c).toFinset

/-- Downset representation `downsetOfTree h U ⊆ W_h` of an `OrdTree`. -/
def downsetOfTree : ℕ → OrdTree → Finset (List ℕ)
  | 0, _ => {[]}
  | h + 1, .node cs =>
    (Finset.range cs.length).biUnion fun i =>
      (downsetOfTree h (cs.getD i (.node []))).image fun q => i :: q.map (· + i)

/-- Child slice `I[i]` shifted back by `i` (`{q | i :: q.map (· + i) ∈ I}`). -/
def childSlice (I : Finset (List ℕ)) (i : ℕ) : Finset (List ℕ) :=
  (I.filter fun p => p.head? = some i).image fun p => p.tail.map (· - i)

/-- Canonical `TD` `h`-tree constructed from a nonempty `W_h`-downset. -/
def treeOfDownset : ℕ → Finset (List ℕ) → OrdTree
  | 0, _ => .node []
  | h + 1, I =>
    let m := if I.Nonempty then 1 + I.sup (fun p => p.headD 0) else 0
    .node ((List.range m).map fun i => treeOfDownset h (childSlice I i))

theorem pairwise_le_map_add {q : List ℕ} (hq : q.Pairwise (· ≤ ·)) (k : ℕ) :
    (q.map (· + k)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact hq.imp fun h => by omega

theorem pairwise_le_map_sub {q : List ℕ} (hq : q.Pairwise (· ≤ ·)) (k : ℕ) :
    (q.map (· - k)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact hq.imp fun h => by omega

theorem pairwise_le_cons_add {q : List ℕ} (hq : q.Pairwise (· ≤ ·)) (i : ℕ) :
    (i :: q.map (· + i)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_cons]
  refine ⟨fun y hy => ?_, pairwise_le_map_add hq i⟩
  rcases List.mem_map.1 hy with ⟨z, _, rfl⟩
  omega

theorem getD_map_add {q : List ℕ} {j : ℕ} (hj : j < q.length) (k : ℕ) :
    (q.map (· + k)).getD j 0 = q.getD j 0 + k := by
  induction q generalizing j with
  | nil => simp at hj
  | cons a q ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih (by simpa using hj)

theorem set_map_add (q : List ℕ) (j v k : ℕ) :
    (q.set j v).map (· + k) = (q.map (· + k)).set j (v + k) := by
  induction q generalizing j with
  | nil => simp
  | cons a q ih =>
    cases j with
    | zero => simp
    | succ j => simp [ih]

theorem inWh_shift_drop {i h : ℕ} {q : List ℕ} (hq : InWh h q)
    {j : ℕ} (hj_pos : 0 < (q.map (· + i)).getD j 0)
    (hstep : InWh (h + 1) ((i :: q.map (· + i)).set (j + 1) ((q.map (· + i)).getD j 0 - 1))) :
    0 < q.getD j 0 ∧ InWh h (q.set j (q.getD j 0 - 1)) := by
  have hlen_lt : j < q.length := by
    by_contra hge
    rw [not_lt] at hge
    have : (q.map (· + i)).getD j 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hge)]
    omega
  have hget : (q.map (· + i)).getD j 0 = q.getD j 0 + i := getD_map_add hlen_lt i
  rw [hget] at hj_pos
  have hp : (i :: q.map (· + i)).set (j + 1) ((q.map (· + i)).getD j 0 - 1) =
      i :: (q.map (· + i)).set j (q.getD j 0 + i - 1) := by
    rw [List.set_cons_succ, hget]
  rw [hp] at hstep
  have hpair := hstep.2
  rw [List.pairwise_cons] at hpair
  have hq0 : 0 < q.getD j 0 := by
    by_contra h0
    have hqz : q.getD j 0 = 0 := by omega
    rw [hqz, Nat.zero_add] at hpair hj_pos
    cases j with
    | zero =>
      have hmem : i - 1 ∈ (q.map (· + i)).set 0 (i - 1) := by
        cases q with
        | nil => simp at hlen_lt
        | cons _ _ => simp
      have hle := hpair.1 (i - 1) hmem
      omega
    | succ j' =>
      have hlen' : j' < q.length := by omega
      have hqj' : q.getD j' 0 = 0 := by
        have hle := List.pairwise_iff_getElem.1 hq.2 j' (j' + 1) hlen' hlen_lt (by omega)
        have hg1 : q.getD j' 0 = q[j'] := by simp [List.getD_eq_getElem?_getD, hlen']
        have hg2 : q.getD (j' + 1) 0 = q[j' + 1] := by
          simp [List.getD_eq_getElem?_getD, hlen_lt]
        omega
      have hsub := List.pairwise_iff_getElem.1 hpair.2 j' (j' + 1)
        (by simpa using hlen') (by simpa using hlen_lt) (by omega)
      have hget1 : ((q.map (· + i)).set (j' + 1) (i - 1))[j']'(by simpa using hlen') =
          q.getD j' 0 + i := by
        rw [List.getElem_set_ne (by omega)]
        simp [List.getD_eq_getElem?_getD, hlen']
      have hget2 :
          ((q.map (· + i)).set (j' + 1) (i - 1))[j' + 1]'(by simpa using hlen_lt) = i - 1 := by
        simp
      rw [hget1, hget2, hqj', Nat.zero_add] at hsub
      omega
  refine ⟨hq0, by simp [hq.1], ?_⟩
  have hset : (q.map (· + i)).set j (q.getD j 0 + i - 1) =
      (q.set j (q.getD j 0 - 1)).map (· + i) := by
    rw [set_map_add, Nat.sub_add_comm hq0]
  rw [hset, List.pairwise_map] at hpair
  exact hpair.2.imp fun h => by omega

theorem mem_downsetOfTree_iff_inWh {h : ℕ} {U : OrdTree} (hU : IsTD h U) :
    ∀ p ∈ downsetOfTree h U, InWh h p := by
  induction h generalizing U with
  | zero =>
    intro p hp
    simp only [downsetOfTree, Finset.mem_singleton] at hp
    subst hp
    exact ⟨rfl, List.Pairwise.nil⟩
  | succ h ih =>
    intro p hp
    cases U with | node cs =>
      simp only [downsetOfTree, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
      rcases hp with ⟨i, hi, q, hq, rfl⟩
      have hall := hU.2.1
      rw [allTree_iff_mem] at hall
      have hci : IsTD h (cs.getD i (.node [])) := by
        have hmem : cs.getD i (.node []) ∈ cs := by
          simp [List.getD_eq_getElem?_getD, hi]
        exact hall _ hmem
      have hq_in := ih hci q hq
      exact ⟨by simp [hq_in.1], pairwise_le_cons_add hq_in.2 i⟩

theorem mem_downsetOfTree_tailTree_iff {h : ℕ} {U : OrdTree} (hh : 1 ≤ h) (hU : IsTD h U)
    {q : List ℕ} (hq : q.length = h) :
    q ∈ downsetOfTree h (tailTree U) ↔ q.map (· + 1) ∈ downsetOfTree h U := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  cases U with | node cs =>
    cases cs with
    | nil => exact False.elim (hU.1 rfl)
    | cons c0 cs' =>
      cases q with
      | nil => simp at hq
      | cons x xs =>
        simp only [tailTree, downsetOfTree, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image, List.map_cons]
        constructor
        · rintro ⟨i, hi, r, hr, heq⟩
          simp only [List.cons.injEq] at heq
          rcases heq with ⟨hx, hxs⟩
          rw [hx] at hi hr hxs
          refine ⟨x + 1, by simpa using Nat.succ_lt_succ hi, r, ?_, ?_⟩
          · simpa [List.getD_eq_getElem?_getD, hi] using hr
          · have hrm : r.map (· + (x + 1)) = (r.map (· + x)).map (· + 1) := by
              simp [List.map_map, Function.comp_def, add_assoc]
            rw [List.cons.injEq, hrm, hxs]
            exact ⟨rfl, rfl⟩
        · rintro ⟨i, hi, r, hr, heq⟩
          cases i with
          | zero => simp only [List.cons.injEq] at heq; omega
          | succ i =>
            simp only [List.cons.injEq] at heq
            rcases heq with ⟨hx, hxs⟩
            have hix : i = x := by omega
            rw [hix] at hi hr hxs
            refine ⟨x, by simpa using Nat.lt_of_succ_lt_succ hi, r, ?_, ?_⟩
            · simpa [List.getD_eq_getElem?_getD, Nat.lt_of_succ_lt_succ hi] using hr
            · have hxs' : (r.map (· + x)).map (· + 1) = xs.map (· + 1) := by
                simpa [List.map_map, Function.comp_def, add_assoc] using hxs
              have hxs_eq : r.map (· + x) = xs :=
                List.map_injective_iff.2 (fun a b (h : a + 1 = b + 1) => by omega) hxs'
              rw [hxs_eq]

theorem leftSubList_getD {f : OrdTree → OrdTree → Prop} {ss us : List OrdTree}
    (hle : leftSubList f ss us) {i : ℕ} (hi : i < ss.length) :
    i < us.length ∧ f (ss.getD i (.node [])) (us.getD i (.node [])) := by
  induction ss generalizing us i with
  | nil => simp at hi
  | cons s ss ih =>
    cases us with
    | nil => exact False.elim hle
    | cons u us =>
      cases i with
      | zero => simpa using hle.1
      | succ i =>
        obtain ⟨h1, h2⟩ := ih hle.2 (by simpa using hi)
        exact ⟨Nat.succ_lt_succ h1, h2⟩

theorem leftSub_subset_downsetOfTree {h : ℕ} {S U : OrdTree} (hle : leftSub h S U) :
    downsetOfTree h S ⊆ downsetOfTree h U := by
  induction h generalizing S U with
  | zero => simp [downsetOfTree]
  | succ h ih =>
    cases S with | node ss =>
    cases U with | node us =>
      intro p hp
      simp only [downsetOfTree, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp ⊢
      rcases hp with ⟨i, hi, q, hq, rfl⟩
      have hlen := leftSubList_getD hle hi
      exact ⟨i, hlen.1, q, ih hlen.2 hq, rfl⟩

theorem downsetOfTree_nonempty {h : ℕ} {U : OrdTree} (hU : IsTD h U) :
    (downsetOfTree h U).Nonempty := by
  induction h generalizing U with
  | zero => exact ⟨[], by simp [downsetOfTree]⟩
  | succ h ih =>
    cases U with | node cs =>
      cases cs with
      | nil => exact False.elim (hU.1 rfl)
      | cons c0 cs' =>
        obtain ⟨q, hq⟩ := ih hU.2.1.1
        refine ⟨0 :: q.map (· + 0), ?_⟩
        simp only [downsetOfTree, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨0, by simp, q, by simpa using hq, rfl⟩

theorem adjLeftSub_getD {h : ℕ} {cs : List OrdTree} (hb : adjLeftSub h cs)
    {i' : ℕ} (hi : i' + 1 < cs.length) :
    leftSub h (cs.getD (i' + 1) (.node [])) (tailTree (cs.getD i' (.node []))) := by
  induction cs generalizing i' with
  | nil => simp at hi
  | cons c0 rest ih =>
    cases rest with
    | nil => simp at hi
    | cons c1 rest' =>
      cases i' with
      | zero => simpa using hb.1
      | succ i' => exact ih hb.2 (by simpa using hi)

/-- **γ5 Theorem D (forward)**: every `TD` `h`-tree defines a nonempty `W_h` downset. -/
theorem downsetOfTree_isWhDownset {h : ℕ} {U : OrdTree} (hU : IsTD h U) :
    IsWhDownset h (downsetOfTree h U) ∧ (downsetOfTree h U).Nonempty := by
  refine ⟨⟨mem_downsetOfTree_iff_inWh hU, ?_⟩, downsetOfTree_nonempty hU⟩
  induction h generalizing U with
  | zero =>
    intro p hp j hj _
    simp only [downsetOfTree, Finset.mem_singleton] at hp
    subst hp
    simp at hj
  | succ h ih =>
    cases U with | node cs =>
      intro p hp j hj hstep
      simp only [downsetOfTree, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp ⊢
      rcases hp with ⟨i, hi, q, hq, rfl⟩
      have hall := hU.2.1
      rw [allTree_iff_mem] at hall
      have hci : IsTD h (cs.getD i (.node [])) := hall _ (by simp [List.getD_eq_getElem?_getD, hi])
      have hq_in := mem_downsetOfTree_iff_inWh hci q hq
      cases j with
      | zero =>
        simp only [List.getD_cons_zero] at hj hstep ⊢
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel, List.set_cons_zero]
        have hadj := adjLeftSub_getD hU.2.2 hi
        have hq_tail : q ∈ downsetOfTree h (tailTree (cs.getD i' (.node []))) :=
          leftSub_subset_downsetOfTree hadj hq
        have hci' : IsTD h (cs.getD i' (.node [])) :=
          hall _ (by simp [List.getD_eq_getElem?_getD, (by omega : i' < cs.length)])
        rcases eq_or_lt_of_le (Nat.zero_le h) with h0 | hh
        · obtain rfl : h = 0 := h0.symm
          obtain rfl : q = [] := List.eq_nil_of_length_eq_zero hq_in.1
          exact ⟨i', by omega, [], by simp [downsetOfTree], rfl⟩
        · have hq_shift : q.map (· + 1) ∈ downsetOfTree h (cs.getD i' (.node [])) :=
            (mem_downsetOfTree_tailTree_iff hh hci' hq_in.1).1 hq_tail
          refine ⟨i', by omega, q.map (· + 1), hq_shift, ?_⟩
          simp [List.map_map, Function.comp_def, add_assoc, add_comm 1 i']
      | succ j' =>
        simp only [List.getD_cons_succ, List.set_cons_succ] at hj hstep ⊢
        obtain ⟨hq0, hqstep⟩ := inWh_shift_drop hq_in hj hstep
        have hq' := ih hci q hq j' hq0 hqstep
        refine ⟨i, hi, q.set j' (q.getD j' 0 - 1), hq', ?_⟩
        have hlen_lt : j' < q.length := by
          by_contra hge
          rw [not_lt] at hge
          have : q.getD j' 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          omega
        rw [set_map_add, getD_map_add hlen_lt i, Nat.sub_add_comm hq0]

theorem sum_set_dec {l : List ℕ} {j : ℕ} (hj : j < l.length) (hpos : 0 < l.getD j 0) :
    (l.set j (l.getD j 0 - 1)).sum < l.sum := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simp at hpos ⊢; omega
    | succ j =>
      simp only [List.set_cons_succ, List.getD_cons_succ, List.sum_cons]
      have := ih (by simpa using hj) (by simpa using hpos)
      omega

theorem exists_min_replicate_zero {h : ℕ} {I : Finset (List ℕ)}
    (hI : IsWhDownset h I) (hne : I.Nonempty) :
    List.replicate h 0 ∈ I := by
  obtain ⟨p0, hp0, hmin⟩ := I.exists_min_image List.sum hne
  have hzero : ∀ x ∈ p0, x = 0 := by
    by_contra hne_z
    push_neg at hne_z
    let bad := (Finset.range p0.length).filter (fun j => 0 < p0.getD j 0)
    have hbad : bad.Nonempty := by
      rcases hne_z with ⟨x, hx, hpos⟩
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩⟩
      simpa [List.getD_eq_getElem?_getD, hj] using Nat.pos_of_ne_zero hpos
    let j0 := bad.min' hbad
    have hj0_mem : j0 ∈ bad := Finset.min'_mem bad hbad
    have hj0_range : j0 < p0.length := Finset.mem_range.1 (Finset.mem_filter.1 hj0_mem).1
    have hj0_pos : 0 < p0.getD j0 0 := (Finset.mem_filter.1 hj0_mem).2
    have hstep_in : InWh h (p0.set j0 (p0.getD j0 0 - 1)) := by
      refine ⟨by simp [(hI.1 p0 hp0).1], ?_⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_set] at ha hb
      by_cases hbj : b = j0
      · subst hbj
        have ha_zero : p0[a] = 0 := by
          by_contra ha_pos
          have ha_mem : a ∈ bad :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, by
              simpa [List.getD_eq_getElem?_getD, ha] using Nat.pos_of_ne_zero ha_pos⟩
          have hle := Finset.min'_le bad a ha_mem
          change j0 ≤ a at hle
          omega
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
        omega
      · by_cases haj : a = j0
        · subst haj
          rw [List.getElem_set_self, List.getElem_set_ne (by omega)]
          have hle := List.pairwise_iff_getElem.1 (hI.1 p0 hp0).2 j0 b ha hb hab
          have hgj : p0.getD j0 0 = p0[j0] := by simp [List.getD_eq_getElem?_getD, hj0_range]
          omega
        · rw [List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
          exact List.pairwise_iff_getElem.1 (hI.1 p0 hp0).2 a b ha hb hab
    have hdec := hI.2 p0 hp0 j0 hj0_pos hstep_in
    have hsum_lt : (p0.set j0 (p0.getD j0 0 - 1)).sum < p0.sum := sum_set_dec hj0_range hj0_pos
    exact absurd (hmin _ hdec) (not_le_of_gt hsum_lt)
  have hrep : p0 = List.replicate h 0 := by
    apply List.ext_getElem (by rw [(hI.1 p0 hp0).1, List.length_replicate])
    intro i hi _
    simp [hzero p0[i] (List.getElem_mem hi)]
  rwa [← hrep]

theorem head_drop_mem {h : ℕ} {I : Finset (List ℕ)} (hI : IsWhDownset (h + 1) I)
    {p : List ℕ} (hp : p ∈ I) (i : ℕ) (hi : i ≤ p.headD 0) :
    ∃ q ∈ I, q.head? = some i := by
  obtain ⟨k, hk⟩ : ∃ k, i = p.headD 0 - k := ⟨p.headD 0 - i, by omega⟩
  subst hk
  clear hi
  induction k generalizing p with
  | zero =>
    have hlen : p.length = h + 1 := (hI.1 p hp).1
    cases p with
    | nil => simp at hlen
    | cons x xs => exact ⟨x :: xs, hp, rfl⟩
  | succ k ih =>
    by_cases h0 : p.headD 0 ≤ k
    · have hz : p.headD 0 - (k + 1) = 0 := by omega
      rw [hz]
      have hrep := exists_min_replicate_zero hI ⟨p, hp⟩
      exact ⟨_, hrep, rfl⟩
    · have hpos : 0 < p.getD 0 0 := by
        cases p with
        | nil => simp at h0
        | cons x xs => simp at h0 ⊢; omega
      have hstep : InWh (h + 1) (p.set 0 (p.getD 0 0 - 1)) := by
        have hin := hI.1 p hp
        cases p with
        | nil => simp at hpos
        | cons x xs =>
          simp only [List.getD_cons_zero, List.set_cons_zero, InWh, List.length_cons,
            List.pairwise_cons] at hin ⊢
          exact ⟨hin.1, fun y hy => by have := hin.2.1 y hy; omega, hin.2.2⟩
      have hmem' := hI.2 p hp 0 hpos hstep
      have hhead : (p.set 0 (p.getD 0 0 - 1)).headD 0 = p.headD 0 - 1 := by
        cases p <;> simp
      obtain ⟨q, hq, hqh⟩ := ih hmem'
      rw [hhead] at hqh
      have hsub : p.headD 0 - 1 - k = p.headD 0 - (k + 1) := by omega
      rw [hsub] at hqh
      exact ⟨q, hq, hqh⟩

theorem mem_list_set {α : Type*} {l : List α} {i : ℕ} {v x : α}
    (hx : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  induction l generalizing i with
  | nil => simp at hx
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx ⊢
      rcases hx with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at hx ⊢
      rcases hx with rfl | h
      · exact Or.inl (Or.inl rfl)
      · rcases ih h with hl | rfl
        · exact Or.inl (Or.inr hl)
        · exact Or.inr rfl

theorem list_map_id_of_mem {α : Type*} {l : List α} {f : α → α}
    (hf : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]

theorem map_sub_set {xs : List ℕ} {i j : ℕ} (hj : j < xs.length) (hxj : i ≤ xs[j]) :
    (xs.map (· - i)).set j (xs[j] - i - 1) = (xs.set j (xs[j] - 1)).map (· - i) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hxj
      simp only [List.set_cons_zero, List.map_cons, List.cons.injEq, and_true]
      omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.cons.injEq, true_and]
      exact ih (by simpa using hj) (by simpa using hxj)

theorem childSlice_isWhDownset {h : ℕ} {I : Finset (List ℕ)} (hI : IsWhDownset (h + 1) I)
    (i : ℕ) : IsWhDownset h (childSlice I i) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [childSlice, Finset.mem_image, Finset.mem_filter] at hq
    rcases hq with ⟨p, ⟨hp, hhead⟩, rfl⟩
    have hin := hI.1 p hp
    cases p with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hxi : x = i := hhead
      rw [hxi] at hin
      exact ⟨by simpa using hin.1, pairwise_le_map_sub (List.pairwise_cons.1 hin.2).2 i⟩
  · intro q hq j hj hstep
    simp only [childSlice, Finset.mem_image, Finset.mem_filter] at hq ⊢
    rcases hq with ⟨p, ⟨hp, hhead⟩, rfl⟩
    have hin := hI.1 p hp
    cases p with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hxi : x = i := hhead
      rw [hxi] at hp hin
      simp only [List.tail_cons] at hj hstep ⊢
      have hxs_ge : ∀ y ∈ xs, i ≤ y := (List.pairwise_cons.1 hin.2).1
      have hlen_xs : xs.length = h := by simpa using hin.1
      have hj_lt : j < xs.length := by
        by_contra hge
        rw [not_lt] at hge
        have : (xs.map (· - i)).getD j 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hge)]
        omega
      have hxj : i < xs[j] := by
        have h1 : (xs.map (· - i)).getD j 0 = xs[j] - i := by
          simp [List.getD_eq_getElem?_getD, hj_lt]
        omega
      have hp_pos : 0 < (i :: xs).getD (j + 1) 0 := by
        simp [List.getD_eq_getElem?_getD, hj_lt]; omega
      have hxs_set : (xs.map (· - i)).set j ((xs.map (· - i)).getD j 0 - 1) =
          (xs.set j (xs[j] - 1)).map (· - i) := by
        have hg : (xs.map (· - i)).getD j 0 = xs[j] - i := by
          simp [List.getD_eq_getElem?_getD, hj_lt]
        rw [hg]
        exact map_sub_set hj_lt (by omega)
      have hp_step : InWh (h + 1) ((i :: xs).set (j + 1) ((i :: xs).getD (j + 1) 0 - 1)) := by
        have hp_get : (i :: xs).getD (j + 1) 0 = xs[j] := by
          simp [List.getD_eq_getElem?_getD, hj_lt]
        rw [hp_get, List.set_cons_succ]
        refine ⟨by simp [hlen_xs], List.pairwise_cons.2 ⟨?_, ?_⟩⟩
        · intro y hy
          rcases mem_list_set hy with hmem | rfl
          · exact hxs_ge y hmem
          · omega
        · rw [hxs_set] at hstep
          have hge_set : ∀ y ∈ xs.set j (xs[j] - 1), i ≤ y := fun y hy => by
            rcases mem_list_set hy with hmem | rfl
            · exact hxs_ge y hmem
            · omega
          have hmap_back : xs.set j (xs[j] - 1) =
              ((xs.set j (xs[j] - 1)).map (· - i)).map (· + i) := by
            simp only [List.map_map, Function.comp_def]
            symm
            exact list_map_id_of_mem fun y hy => by have := hge_set y hy; omega
          rw [hmap_back]
          exact pairwise_le_map_add hstep.2 i
      refine ⟨_, ⟨hI.2 (i :: xs) hp (j + 1) hp_pos hp_step, rfl⟩, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hj_lt] using hxs_set.symm

theorem childSlice_nonempty {h : ℕ} {I : Finset (List ℕ)} (hI : IsWhDownset (h + 1) I)
    (hne : I.Nonempty) {i : ℕ} (hi : i < 1 + I.sup (fun p => p.headD 0)) :
    (childSlice I i).Nonempty := by
  have hle : i ≤ I.sup (fun p => p.headD 0) := by omega
  rcases eq_or_lt_of_le (Nat.zero_le (I.sup (fun p => p.headD 0))) with h0 | hpos
  · obtain rfl : i = 0 := by omega
    refine ⟨List.replicate h 0, Finset.mem_image.2 ⟨List.replicate (h + 1) 0,
      Finset.mem_filter.2 ⟨exists_min_replicate_zero hI hne, by simp [List.replicate_succ]⟩,
      by simp⟩⟩
  · obtain ⟨pmax, hpmax, hsup⟩ := I.exists_mem_eq_sup hne (fun p => p.headD 0)
    have hip : i ≤ pmax.headD 0 := by rw [← hsup]; exact hle
    obtain ⟨q, hq, hqh⟩ := head_drop_mem hI hpmax i hip
    exact ⟨q.tail.map (· - i), Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hqh⟩, rfl⟩⟩

theorem leftSubList_iff_getElem {f : OrdTree → OrdTree → Prop} (ss us : List OrdTree) :
    leftSubList f ss us ↔
      ∃ h : ss.length ≤ us.length, ∀ i (hi : i < ss.length), f (ss[i]'hi) (us[i]'(by omega)) := by
  induction ss generalizing us with
  | nil => simp [leftSubList]
  | cons s ss ih =>
    cases us with
    | nil => simp [leftSubList]
    | cons u us =>
      rw [leftSubList, ih]
      constructor
      · rintro ⟨hsu, hlen, hall⟩
        refine ⟨Nat.succ_le_succ hlen, fun i hi => ?_⟩
        cases i with
        | zero => simpa using hsu
        | succ i => exact hall i (by simpa using hi)
      · rintro ⟨hlen, hall⟩
        refine ⟨by simpa using hall 0 (by simp), Nat.le_of_succ_le_succ hlen, fun i hi => ?_⟩
        exact hall (i + 1) (Nat.succ_lt_succ hi)

theorem adjLeftSub_iff_getElem (h : ℕ) (cs : List OrdTree) :
    adjLeftSub h cs ↔
      ∀ i (hi : i + 1 < cs.length), leftSub h (cs[i + 1]'hi) (tailTree (cs[i]'(by omega))) := by
  match cs with
  | [] => simp [adjLeftSub]
  | [c0] => simp [adjLeftSub]
  | c0 :: c1 :: rest =>
    rw [adjLeftSub, adjLeftSub_iff_getElem h (c1 :: rest)]
    constructor
    · rintro ⟨h01, hrest⟩ i hi
      cases i with
      | zero => simpa using h01
      | succ i => simpa using hrest i (by simpa using hi)
    · intro hall
      refine ⟨by simpa using hall 0 (by simp), fun i hi => ?_⟩
      simpa using hall (i + 1) (Nat.succ_lt_succ hi)

theorem childSlice_mono {A B : Finset (List ℕ)} (hsub : A ⊆ B) (i : ℕ) :
    childSlice A i ⊆ childSlice B i := by
  intro q hq
  simp only [childSlice, Finset.mem_image, Finset.mem_filter] at hq ⊢
  rcases hq with ⟨p, ⟨hp, hhead⟩, rfl⟩
  exact ⟨p, ⟨hsub hp, hhead⟩, rfl⟩

theorem treeOfDownset_mono {h : ℕ} {A B : Finset (List ℕ)}
    (hA : IsWhDownset h A) (hB : IsWhDownset h B) (hsub : A ⊆ B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    leftSub h (treeOfDownset h A) (treeOfDownset h B) := by
  induction h generalizing A B with
  | zero => trivial
  | succ h ih =>
    simp only [treeOfDownset, if_pos hneA, if_pos hneB, leftSub]
    rw [leftSubList_iff_getElem]
    have hsup : A.sup (fun p => p.headD 0) ≤ B.sup (fun p => p.headD 0) := Finset.sup_mono hsub
    have hm : 1 + A.sup (fun p => p.headD 0) ≤ 1 + B.sup (fun p => p.headD 0) :=
      Nat.add_le_add_left hsup 1
    refine ⟨by simpa using hm, fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact ih (childSlice_isWhDownset hA i) (childSlice_isWhDownset hB i) (childSlice_mono hsub i)
      (childSlice_nonempty hA hneA hi) (childSlice_nonempty hB hneB (by omega))

/-- Shift down by `1` on nonempty `1 ≤ head` tuples (`shiftDown J`). -/
def shiftDown (J : Finset (List ℕ)) : Finset (List ℕ) :=
  (J.filter fun r => 1 ≤ r.headD 0).image fun r => r.map (· - 1)

theorem shiftDown_isWhDownset {h : ℕ} {J : Finset (List ℕ)} (hJ : IsWhDownset (h + 1) J) :
    IsWhDownset (h + 1) (shiftDown J) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [shiftDown, Finset.mem_image, Finset.mem_filter] at hq
    rcases hq with ⟨r, ⟨hr, _⟩, rfl⟩
    have hin := hJ.1 r hr
    exact ⟨by simpa using hin.1, pairwise_le_map_sub hin.2 1⟩
  · intro q hq j hj hstep
    simp only [shiftDown, Finset.mem_image, Finset.mem_filter] at hq ⊢
    rcases hq with ⟨r, ⟨hr, hrpos⟩, rfl⟩
    have hin := hJ.1 r hr
    have hlen_lt : j < r.length := by
      by_contra hge
      rw [not_lt] at hge
      have : (r.map (· - 1)).getD j 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hge)]
      omega
    have hge1 : ∀ x ∈ r, 1 ≤ x := by
      intro x hx
      cases r with
      | nil => simp at hrpos
      | cons r0 rs =>
        simp only [List.headD_cons] at hrpos
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact hrpos
        · have := (List.pairwise_cons.1 hin.2).1 x hmem
          omega
    have hrj_gt1 : 1 < r[j] := by
      have hg : (r.map (· - 1)).getD j 0 = r[j] - 1 := by
        simp [List.getD_eq_getElem?_getD, hlen_lt]
      omega
    have hr_pos_j : 0 < r.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, hlen_lt]; omega
    have hr_set_eq : (r.map (· - 1)).set j ((r.map (· - 1)).getD j 0 - 1) =
        (r.set j (r.getD j 0 - 1)).map (· - 1) := by
      have hg1 : (r.map (· - 1)).getD j 0 = r[j] - 1 := by
        simp [List.getD_eq_getElem?_getD, hlen_lt]
      have hg2 : r.getD j 0 = r[j] := by simp [List.getD_eq_getElem?_getD, hlen_lt]
      rw [hg1, hg2]
      exact map_sub_set hlen_lt (by omega)
    have hr_step : InWh (h + 1) (r.set j (r.getD j 0 - 1)) := by
      refine ⟨by simp [hin.1], ?_⟩
      rw [hr_set_eq] at hstep
      have hpair_add := pairwise_le_map_add hstep.2 1
      have hback : ((r.set j (r.getD j 0 - 1)).map (· - 1)).map (· + 1) =
          r.set j (r.getD j 0 - 1) := by
        simp only [List.map_map, Function.comp_def]
        exact list_map_id_of_mem fun x hx => by
          rcases mem_list_set hx with hmx | rfl
          · have := hge1 x hmx; omega
          · have hg2 : r.getD j 0 = r[j] := by simp [List.getD_eq_getElem?_getD, hlen_lt]
            omega
      rwa [hback] at hpair_add
    refine ⟨r.set j (r.getD j 0 - 1), ⟨hJ.2 r hr j hr_pos_j hr_step, ?_⟩, ?_⟩
    · cases r with
      | nil => simp at hrpos
      | cons a r =>
        simp only [List.headD_cons] at hrpos
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hrj_gt1
          simp only [List.set_cons_zero, List.getD_cons_zero, List.headD_cons]
          omega
        | succ j => simp [hrpos]
    · exact hr_set_eq.symm

theorem tailTree_treeOfDownset_eq_shiftDown {h : ℕ} {J : Finset (List ℕ)}
    (hJ : IsWhDownset (h + 1) J) (hsd : (shiftDown J).Nonempty) :
    tailTree (treeOfDownset (h + 1) J) = treeOfDownset (h + 1) (shiftDown J) := by
  have hJne : J.Nonempty := by
    obtain ⟨q, hq⟩ := hsd
    simp only [shiftDown, Finset.mem_image, Finset.mem_filter] at hq
    exact ⟨hq.choose, hq.choose_spec.1.1⟩
  have hsup_pos : 1 ≤ J.sup (fun p => p.headD 0) := by
    obtain ⟨q, hq⟩ := hsd
    simp only [shiftDown, Finset.mem_image, Finset.mem_filter] at hq
    rcases hq with ⟨r, ⟨hr, hrpos⟩, _⟩
    have hle : r.headD 0 ≤ J.sup (fun p => p.headD 0) :=
      Finset.le_sup (f := fun p : List ℕ => p.headD 0) hr
    omega
  have hsup_eq : (shiftDown J).sup (fun p => p.headD 0) = J.sup (fun p => p.headD 0) - 1 := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro q hq
      simp only [shiftDown, Finset.mem_image, Finset.mem_filter] at hq
      rcases hq with ⟨r, ⟨hr, _⟩, rfl⟩
      have hlen : r.length = h + 1 := (hJ.1 r hr).1
      have hhead : (r.map (· - 1)).headD 0 = r.headD 0 - 1 := by
        cases r with | nil => simp at hlen | cons _ _ => simp
      have hle : r.headD 0 ≤ J.sup (fun p => p.headD 0) :=
        Finset.le_sup (f := fun p : List ℕ => p.headD 0) hr
      omega
    · obtain ⟨rmax, hrmax, hsup⟩ := J.exists_mem_eq_sup hJne (fun p => p.headD 0)
      have hlen : rmax.length = h + 1 := (hJ.1 rmax hrmax).1
      have hrpos : 1 ≤ rmax.headD 0 := by omega
      have hmem : rmax.map (· - 1) ∈ shiftDown J :=
        Finset.mem_image.2 ⟨rmax, Finset.mem_filter.2 ⟨hrmax, hrpos⟩, rfl⟩
      have hle : (rmax.map (· - 1)).headD 0 ≤ (shiftDown J).sup (fun p => p.headD 0) :=
        Finset.le_sup (f := fun p : List ℕ => p.headD 0) hmem
      have hhead : (rmax.map (· - 1)).headD 0 = rmax.headD 0 - 1 := by
        cases rmax with | nil => simp at hlen | cons _ _ => simp
      omega
  have hchild_eq : ∀ k : ℕ, childSlice (shiftDown J) k = childSlice J (k + 1) := by
    intro k
    ext q
    simp only [childSlice, shiftDown, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨⟨r, ⟨hr, hrpos⟩, rfl⟩, hhead⟩, rfl⟩
      have hlen : r.length = h + 1 := (hJ.1 r hr).1
      cases r with
      | nil => simp at hlen
      | cons r0 rs =>
        simp only [List.map_cons, List.head?_cons, Option.some.injEq, List.headD_cons]
          at hhead hrpos
        have hr0 : r0 = k + 1 := by omega
        subst hr0
        refine ⟨(k + 1) :: rs, ⟨hr, rfl⟩, ?_⟩
        simp [List.map_map, Function.comp_def, show ∀ x, x - 1 - k = x - (k + 1) by omega]
    · rintro ⟨r, ⟨hr, hhead⟩, rfl⟩
      cases r with
      | nil => simp at hhead
      | cons r0 rs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        obtain rfl : r0 = k + 1 := hhead
        refine ⟨((k + 1) :: rs).map (· - 1),
          ⟨⟨(k + 1) :: rs, ⟨hr, by simp⟩, rfl⟩, by simp⟩, ?_⟩
        simp [List.map_map, Function.comp_def, show ∀ x, x - 1 - k = x - (k + 1) by omega]
  set M := J.sup (fun p => p.headD 0)
  have hm1 : 1 + J.sup (fun p => p.headD 0) = M + 1 := by omega
  have hm2 : 1 + (shiftDown J).sup (fun p => p.headD 0) = M := by omega
  simp only [treeOfDownset, if_pos hJne, if_pos hsd]
  rw [hm1, hm2, List.range_succ_eq_map]
  simp only [List.map_cons, tailTree, List.map_map, Function.comp_def]
  congr 1
  exact List.map_congr_left fun k _ => by rw [hchild_eq k]

theorem downsetOfTree_treeOfDownset {h : ℕ} {I : Finset (List ℕ)}
    (hI : IsWhDownset h I) (hne : I.Nonempty) :
    downsetOfTree h (treeOfDownset h I) = I := by
  induction h generalizing I with
  | zero =>
    ext p
    simp only [downsetOfTree, Finset.mem_singleton]
    constructor
    · rintro rfl
      obtain ⟨q, hq⟩ := hne
      have := List.eq_nil_of_length_eq_zero (hI.1 q hq).1
      rwa [← this]
    · intro hp
      exact List.eq_nil_of_length_eq_zero (hI.1 p hp).1
  | succ h ih =>
    ext p
    simp only [treeOfDownset, if_pos hne, downsetOfTree, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, List.length_map, List.length_range]
    constructor
    · rintro ⟨i, hi, q, hq, rfl⟩
      have hget : (((List.range (1 + I.sup fun p => p.headD 0)).map fun i =>
          treeOfDownset h (childSlice I i)).getD i (.node [])) =
          treeOfDownset h (childSlice I i) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
      rw [hget, ih (childSlice_isWhDownset hI i) (childSlice_nonempty hI hne hi)] at hq
      simp only [childSlice, Finset.mem_image, Finset.mem_filter] at hq
      rcases hq with ⟨r, ⟨hr, hhead⟩, hreq⟩
      have hin := hI.1 r hr
      cases r with
      | nil => simp at hhead
      | cons r0 rs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have hr0 : r0 = i := hhead
        rw [hr0] at hr hin
        simp only [List.tail_cons] at hreq ⊢
        have hge : ∀ x ∈ rs, i ≤ x := (List.pairwise_cons.1 hin.2).1
        rw [← hreq]
        have hback : (rs.map (· - i)).map (· + i) = rs := by
          simp only [List.map_map, Function.comp_def]
          exact list_map_id_of_mem fun x hx => by have := hge x hx; omega
        rwa [hback]
    · intro hp
      have hin := hI.1 p hp
      cases p with
      | nil => exact False.elim (by simp [InWh] at hin)
      | cons p0 ps =>
        have hi : p0 < 1 + I.sup (fun p => p.headD 0) := by
          have := Finset.le_sup (f := fun p : List ℕ => p.headD 0) hp
          simp only [List.headD_cons] at this
          omega
        have hq : ps.map (· - p0) ∈ childSlice I p0 :=
          Finset.mem_image.2 ⟨p0 :: ps, Finset.mem_filter.2 ⟨hp, rfl⟩, rfl⟩
        have hget : (((List.range (1 + I.sup fun p => p.headD 0)).map fun i =>
            treeOfDownset h (childSlice I i)).getD p0 (.node [])) =
            treeOfDownset h (childSlice I p0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
        refine ⟨p0, hi, ps.map (· - p0), ?_, ?_⟩
        · rw [hget, ih (childSlice_isWhDownset hI p0) (childSlice_nonempty hI hne hi)]
          exact hq
        · have hge : ∀ x ∈ ps, p0 ≤ x := (List.pairwise_cons.1 hin.2).1
          simp only [List.map_map, Function.comp_def]
          congr 1
          exact list_map_id_of_mem fun x hx => by have := hge x hx; omega

theorem levelCount_eq_card_prefixSet {h : ℕ} {U : OrdTree} (hU : IsTD h U) :
    ∀ j ≤ h, levelCount U j = (prefixSet h j (downsetOfTree h U)).card := by
  induction h generalizing U with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [prefixSet, downsetOfTree]
  | succ h ih =>
    intro j hj
    cases j with
    | zero =>
      have hne := downsetOfTree_nonempty hU
      have himg : prefixSet (h + 1) 0 (downsetOfTree (h + 1) U) = {[]} := by
        ext x
        simp only [prefixSet, Finset.mem_image, Finset.mem_singleton, List.take_zero]
        exact ⟨fun ⟨_, _, h⟩ => h.symm,
          fun h => by obtain ⟨y, hy⟩ := hne; exact ⟨y, hy, h.symm⟩⟩
      simp [himg]
    | succ j =>
      cases U with | node cs =>
        have hpref : prefixSet (h + 1) (j + 1) (downsetOfTree (h + 1) (.node cs)) =
            (Finset.range cs.length).biUnion fun i =>
              (prefixSet h j (downsetOfTree h (cs.getD i (.node [])))).image
                fun r => i :: r.map (· + i) := by
          ext x
          simp only [prefixSet, downsetOfTree, Finset.mem_image, Finset.mem_biUnion,
            Finset.mem_range]
          constructor
          · rintro ⟨p, ⟨i, hi, q, hq, rfl⟩, rfl⟩
            refine ⟨i, hi, q.take j, ⟨q, hq, rfl⟩, ?_⟩
            simp [List.map_take]
          · rintro ⟨i, hi, r, ⟨q, hq, rfl⟩, rfl⟩
            exact ⟨i :: q.map (· + i), ⟨i, hi, q, hq, rfl⟩, by simp [List.map_take]⟩
        rw [hpref, Finset.card_biUnion]
        · have hall := hU.2.1
          rw [allTree_iff_mem] at hall
          have hsum_range : ∑ i ∈ Finset.range cs.length,
              ((prefixSet h j (downsetOfTree h (cs.getD i (.node [])))).image
                fun r => i :: r.map (· + i)).card =
              ∑ i ∈ Finset.range cs.length, levelCount (cs.getD i (.node [])) j := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_range] at hi
            rw [Finset.card_image_of_injective]
            · exact (ih (hall _ (by simp [List.getD_eq_getElem?_getD, hi])) j (by omega)).symm
            · intro a b hab
              simp only [List.cons.injEq] at hab
              exact List.map_injective_iff.2 (fun _ _ h => by omega) hab.2
          rw [hsum_range]
          symm
          clear hpref hsum_range hall hU
          simp only [levelCount_node_succ]
          induction cs using List.reverseRecOn with
          | nil => simp
          | append_singleton cs c ihc =>
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              List.length_append, List.length_singleton, Finset.sum_range_succ]
            congr 1
            · rw [← ihc]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mem_range] at hi
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_left hi]
              simp only [Option.getD_some, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
                List.getElem_append_right (le_refl _)]
              simp
        · intro i1 _ i2 _ hne_i
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨a, _, rfl⟩
          rcases hx2 with ⟨b, _, hab⟩
          simp only [List.cons.injEq] at hab
          exact hne_i hab.1.symm

/-- **γ5 Theorem D (converse)**: every nonempty `W_h` downset yields a `TD` `h`-tree matching
all `0`-based level counts via `prefixSet`. -/
theorem treeOfDownset_isTD {h : ℕ} {I : Finset (List ℕ)}
    (hI : IsWhDownset h I) (hne : I.Nonempty) :
    IsTD h (treeOfDownset h I) ∧
      ∀ j ≤ h, levelCount (treeOfDownset h I) j = (prefixSet h j I).card := by
  have htd : IsTD h (treeOfDownset h I) := by
    induction h generalizing I with
    | zero => trivial
    | succ h ih =>
      simp only [treeOfDownset, if_pos hne, IsTD]
      refine ⟨by intro hcon; have := congrArg List.length hcon; simp at this, ?_, ?_⟩
      · rw [allTree_iff_mem]
        intro c hc
        rcases List.mem_map.1 hc with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        exact ih (childSlice_isWhDownset hI i) (childSlice_nonempty hI hne hi)
      · rw [adjLeftSub_iff_getElem]
        intro i hi
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range]
        cases h with
        | zero => trivial
        | succ h' =>
          have hsub : childSlice I (i + 1) ⊆ shiftDown (childSlice I i) := by
            intro q hq
            simp only [childSlice, Finset.mem_image, Finset.mem_filter] at hq
            rcases hq with ⟨p, ⟨hp, hhead⟩, rfl⟩
            have hin := hI.1 p hp
            cases p with
            | nil => simp at hhead
            | cons p0 ps =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              obtain rfl : p0 = i + 1 := hhead
              have hstep : InWh (h' + 2) (((i + 1) :: ps).set 0 ((i + 1) - 1)) := by
                refine ⟨by simpa using hin.1, ?_⟩
                simp only [List.set_cons_zero, Nat.add_sub_cancel]
                exact List.pairwise_cons.2 ⟨fun y hy => by
                  have := (List.pairwise_cons.1 hin.2).1 y hy; omega,
                  (List.pairwise_cons.1 hin.2).2⟩
              have hp' := hI.2 ((i + 1) :: ps) hp 0 (by simp) (by simpa using hstep)
              simp only [List.set_cons_zero, List.getD_cons_zero, Nat.add_sub_cancel] at hp'
              have hq_in : ps.map (· - i) ∈ childSlice I i :=
                Finset.mem_image.2 ⟨i :: ps, Finset.mem_filter.2 ⟨hp', rfl⟩, rfl⟩
              have hge : ∀ y ∈ ps, i + 1 ≤ y := (List.pairwise_cons.1 hin.2).1
              have hlen_ps : ps.length = h' + 1 := by simpa using hin.1
              have hpos_q : 1 ≤ (ps.map (· - i)).headD 0 := by
                cases ps with
                | nil => simp at hlen_ps
                | cons y ys =>
                  have := hge y (by simp)
                  simp; omega
              refine Finset.mem_image.2 ⟨ps.map (· - i), Finset.mem_filter.2 ⟨hq_in, hpos_q⟩, ?_⟩
              simp [List.map_map, Function.comp_def, show ∀ x, x - i - 1 = x - (i + 1) by omega]
          have hi' : i + 1 < 1 + I.sup (fun p => p.headD 0) := by
            simpa [List.length_map, List.length_range] using hi
          have hne_i1 := childSlice_nonempty hI hne hi'
          have hsd_ne : (shiftDown (childSlice I i)).Nonempty :=
            ⟨_, hsub hne_i1.choose_spec⟩
          rw [tailTree_treeOfDownset_eq_shiftDown (childSlice_isWhDownset hI i) hsd_ne]
          exact treeOfDownset_mono (childSlice_isWhDownset hI (i + 1))
            (shiftDown_isWhDownset (childSlice_isWhDownset hI i)) hsub hne_i1 hsd_ne
  refine ⟨htd, fun j hj => ?_⟩
  have hl := levelCount_eq_card_prefixSet htd j hj
  rwa [downsetOfTree_treeOfDownset hI hne] at hl

/-! ### Colex identities and extremal minimum `td_min_eq_Phi` (`γ5` Theorem E) -/

theorem sum_range_add_choose (k m : ℕ) :
    ∑ z ∈ range (m + 1), Nat.choose (z + k) k = Nat.choose (m + k + 1) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm (Nat.choose (m + k + 1) (k + 1))]
    rw [show m + 1 + k = m + k + 1 by omega]
    exact (Nat.choose_succ_succ' (m + k + 1) k).symm

theorem colexList_length (k m : ℕ) : (colexList k m).length = Nat.choose (m + k) k := by
  induction k generalizing m with
  | zero => simp [colexList]
  | succ k ih =>
    simp only [colexList, List.length_flatMap, List.length_map]
    have hsum : (List.map (fun z => (colexList k z).length) (List.range (m + 1))).sum =
        ∑ z ∈ range (m + 1), Nat.choose (z + k) k := by
      have hcongr : List.map (fun z => (colexList k z).length) (List.range (m + 1)) =
          List.map (fun z => Nat.choose (z + k) k) (List.range (m + 1)) :=
        List.map_congr_left fun z _ => ih z
      rw [hcongr]
      clear hcongr ih
      induction (m + 1) with
      | zero => simp
      | succ n ihn => simp [List.range_succ, Finset.sum_range_succ, ihn]
    rw [hsum, sum_range_add_choose, add_assoc]

theorem pairwise_append_singleton {q : List ℕ} {z : ℕ} :
    (q ++ [z]).Pairwise (· ≤ ·) ↔ q.Pairwise (· ≤ ·) ∧ ∀ y ∈ q, y ≤ z := by
  rw [List.pairwise_append]
  simp

theorem mem_colexList_iff {k m : ℕ} {p : List ℕ} :
    p ∈ colexList k m ↔ InWh k p ∧ ∀ x ∈ p, x ≤ m := by
  induction k generalizing m p with
  | zero =>
    simp only [colexList, List.mem_singleton, InWh, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨⟨rfl, List.Pairwise.nil⟩, fun _ h => by simp at h⟩
    · rintro ⟨⟨rfl, _⟩, _⟩; rfl
  | succ k ih =>
    cases p using List.reverseRecOn with
    | nil =>
      simp only [colexList, List.mem_flatMap, List.mem_range, List.mem_map, InWh, List.length_nil]
      constructor
      · rintro ⟨_, _, _, _, h⟩; simp at h
      · rintro ⟨⟨h, _⟩, _⟩; simp at h
    | append_singleton q z =>
      simp only [colexList, List.mem_flatMap, List.mem_range, List.mem_map, InWh,
        List.length_append, List.length_singleton, Nat.add_right_cancel_iff,
        pairwise_append_singleton, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨z', hz', q', hq', heq⟩
        have hq_eq : q' = q := List.append_inj_left' heq rfl
        have hz_eq : z' = z := by simpa using List.append_inj_right' heq rfl
        rw [hq_eq] at hq'
        rw [hz_eq] at hq' hz'
        obtain ⟨⟨hqlen, hqpair⟩, hqle⟩ := (ih (m := z) (p := q)).1 hq'
        refine ⟨⟨hqlen, hqpair, hqle⟩, ?_⟩
        intro x hx
        rcases hx with hx | rfl
        · exact le_trans (hqle x hx) (by omega)
        · omega
      · rintro ⟨⟨hqlen, hqpair, hqle⟩, hle⟩
        have hz : z < m + 1 := Nat.lt_succ_of_le (hle z (Or.inr rfl))
        refine ⟨z, hz, q, (ih (m := z) (p := q)).2 ⟨⟨hqlen, hqpair⟩, hqle⟩, rfl⟩

theorem colexList_nodup (k m : ℕ) : (colexList k m).Nodup := by
  induction k generalizing m with
  | zero => simp [colexList]
  | succ k ih =>
    rw [colexList, List.nodup_flatMap]
    refine ⟨fun z _ => (ih z).map fun a b hab => List.append_inj_left' hab rfl, ?_⟩
    apply List.Pairwise.imp (fun hne => ?_) List.nodup_range
    intro x hx1 hx2
    rcases List.mem_map.1 hx1 with ⟨q1, _, rfl⟩
    rcases List.mem_map.1 hx2 with ⟨q2, _, heq⟩
    have hsplit := List.append_inj_right' heq rfl
    exact hne (by simpa using hsplit.symm)

theorem le_choose_add {m k : ℕ} (hk : 1 ≤ k) : m ≤ Nat.choose (m + k) k := by
  induction k, hk using Nat.le_induction generalizing m with
  | base => simp [Nat.choose_one_right]
  | succ k hk ih =>
    induction m with
    | zero => simp
    | succ m ihm =>
      have h1 : m + 1 ≤ Nat.choose (m + 1 + k) k + Nat.choose (m + k + 1) (k + 1) := by
        have := ih (m := m + 1)
        omega
      have hpas := Nat.choose_succ_succ' (m + k + 1) k
      rw [show m + 1 + k = m + k + 1 by omega] at h1
      rw [show m + 1 + (k + 1) = m + k + 1 + 1 by omega]
      omega

theorem colexList_prefix_mono {k m1 m2 : ℕ} (hm : m1 ≤ m2) :
    ∃ rest, colexList k m2 = colexList k m1 ++ rest := by
  obtain ⟨d, rfl⟩ : ∃ d, m2 = m1 + d := ⟨m2 - m1, by omega⟩
  clear hm
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    rcases ih with ⟨rest, hrest⟩
    cases k with
    | zero => exact ⟨[], by simp [colexList]⟩
    | succ k =>
      have hstep : colexList (k + 1) (m1 + d + 1) =
          colexList (k + 1) (m1 + d) ++ (colexList k (m1 + d + 1)).map (· ++ [m1 + d + 1]) := by
        simp [colexList, List.range_succ, List.flatMap_append]
      rw [← add_assoc, hstep, hrest, List.append_assoc]
      exact ⟨_, rfl⟩

theorem colexList_take_eq {k m1 m2 c : ℕ}
    (hc1 : c ≤ (colexList k m1).length) (hc2 : c ≤ (colexList k m2).length) :
    (colexList k m1).take c = (colexList k m2).take c := by
  rcases le_total m1 m2 with hm | hm
  · obtain ⟨rest, hrest⟩ := colexList_prefix_mono (k := k) hm
    rw [hrest, List.take_append_of_le_length hc1]
  · obtain ⟨rest, hrest⟩ := colexList_prefix_mono (k := k) hm
    rw [hrest, List.take_append_of_le_length hc2]

theorem mem_boxW_iff {k m : ℕ} {p : List ℕ} :
    p ∈ boxW k m ↔ InWh k p ∧ ∀ x ∈ p, x ≤ m := by
  rw [boxW, List.mem_toFinset, mem_colexList_iff]

theorem card_boxW (k m : ℕ) : (boxW k m).card = Nat.choose (m + k) k := by
  rw [boxW, List.toFinset_card_of_nodup (colexList_nodup k m), colexList_length]

theorem sum_boxW_one_add_head {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∑ p ∈ boxW k m, (1 + p.headD 0) = Nat.choose (m + k + 1) (k + 1) := by
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    have hbox : boxW 1 m = (Finset.range (m + 1)).image (fun i => [i]) := by
      ext p
      simp only [mem_boxW_iff, InWh, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hlen, _⟩, hle⟩
        cases p with
        | nil => simp at hlen
        | cons x xs =>
          have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst hnil
          exact ⟨x, Nat.lt_succ_of_le (hle x (by simp)), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨rfl, List.pairwise_singleton _ _⟩, fun x hx => by simp at hx; omega⟩
    rw [hbox, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    have hsum : ∑ i ∈ Finset.range (m + 1), (1 + ([i] : List ℕ).headD 0) =
        ∑ j ∈ Finset.range (m + 1), (m + 1 - j) := by
      refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; dsimp only; omega
      · intro a ha b hb heq; rw [Finset.mem_range] at ha hb; dsimp only at heq; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨m - j, Finset.mem_range.2 (by omega), by dsimp only; omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; simp only [List.headD_cons]; omega
    rw [hsum, sum_range_sub]
  | succ k hk ih =>
    induction m with
    | zero =>
      have hbox : boxW (k + 1) 0 = {List.replicate (k + 1) 0} := by
        ext p
        simp only [mem_boxW_iff, InWh, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hlen, _⟩, hle⟩
          apply List.ext_getElem (by rw [hlen, List.length_replicate])
          intro i hi _
          have := hle p[i] (List.getElem_mem hi)
          simp; omega
        · rintro rfl
          exact ⟨⟨List.length_replicate, List.pairwise_replicate.2 (by simp)⟩,
            fun x hx => by rcases List.mem_replicate.1 hx with ⟨_, rfl⟩; simp⟩
      rw [hbox, Finset.sum_singleton]
      simp [Nat.choose_self, List.replicate_succ]
    | succ m ihm =>
      have hbox_split : boxW (k + 1) (m + 1) =
          boxW (k + 1) m ∪ (boxW k (m + 1)).image (· ++ [m + 1]) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_image, mem_boxW_iff, InWh]
        constructor
        · rintro ⟨⟨hlen, hpair⟩, hle⟩
          cases p using List.reverseRecOn with
          | nil => simp at hlen
          | append_singleton q z =>
            have hzm := hle z (by simp)
            rcases Nat.lt_or_eq_of_le hzm with hlt | rfl
            · left
              refine ⟨⟨hlen, hpair⟩, fun x hx => ?_⟩
              rcases List.mem_append.1 hx with hx | hx
              · exact le_trans ((pairwise_append_singleton.1 hpair).2 x hx) (by omega)
              · simp at hx; omega
            · right
              obtain ⟨hpair_q, hqle⟩ := pairwise_append_singleton.1 hpair
              exact ⟨q, ⟨⟨by simpa using hlen, hpair_q⟩, hqle⟩, rfl⟩
        · rintro (⟨⟨hlen, hpair⟩, hle⟩ | ⟨q, ⟨⟨hlen, hpair⟩, hle⟩, rfl⟩)
          · exact ⟨⟨hlen, hpair⟩, fun x hx => le_trans (hle x hx) (by omega)⟩
          · refine ⟨⟨by simp [hlen], pairwise_append_singleton.2 ⟨hpair, hle⟩⟩, fun x hx => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hle x hx
            · exact le_refl _
      have hdisj : Disjoint (boxW (k + 1) m) ((boxW k (m + 1)).image (· ++ [m + 1])) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [mem_boxW_iff] at hp1
        rcases Finset.mem_image.1 hp2 with ⟨q, _, rfl⟩
        have := hp1.2 (m + 1) (by simp)
        omega
      rw [hbox_split, Finset.sum_union hdisj, ihm, Finset.sum_image]
      · have hhead : ∑ q ∈ boxW k (m + 1), (1 + (q ++ [m + 1]).headD 0) =
            ∑ q ∈ boxW k (m + 1), (1 + q.headD 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hlen : q.length = k := (mem_boxW_iff.1 hq).1.1
          cases q with
          | nil => simp at hlen; omega
          | cons _ _ => simp
        rw [hhead, ih (m + 1)]
        have hpas := Nat.choose_succ_succ' (m + k + 2) (k + 1)
        rw [show m + 1 + (k + 1) + 1 = m + k + 2 + 1 by omega,
          show m + (k + 1) + 1 = m + k + 2 by omega,
          show m + 1 + k + 1 = m + k + 2 by omega]
        omega
      · intro a _ b _ heq
        exact List.append_inj_left' heq rfl

theorem colexInit_sum_one_add_head {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    ∑ p ∈ colexInit k c, (1 + p.headD 0) = Macaulay.up k c := by
  induction k, hk using Nat.le_induction generalizing c with
  | base =>
    have htake : (colexList 1 c).take c = (List.range c).map (fun i => [i]) := by
      have h1 : colexList 1 c = (List.range (c + 1)).map (fun i => [i]) := by
        simp only [colexList, List.map_cons, List.map_nil, List.nil_append]
        induction (List.range (c + 1)) with
        | nil => simp
        | cons z zs ihz => simp [ihz]
      rw [h1, List.range_succ, List.map_append, List.take_append_of_le_length (by simp)]
      simp
    rw [colexInit, htake]
    have hfin : ((List.range c).map (fun i => [i])).toFinset =
        (Finset.range c).image (fun i => [i]) := by
      ext p; simp
    rw [hfin, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    have hsum : ∑ i ∈ Finset.range c, (1 + ([i] : List ℕ).headD 0) =
        ∑ j ∈ Finset.range c, (c - j) := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp
      · refine Finset.sum_bij (fun i _ => c - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; dsimp only; omega
        · intro a ha b hb heq; rw [Finset.mem_range] at ha hb; dsimp only at heq; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨c - 1 - j, Finset.mem_range.2 (by omega), by dsimp only; omega⟩
        · intro i hi; rw [Finset.mem_range] at hi; simp only [List.headD_cons]; omega
    rw [hsum, sum_range_sub]
    have hch := Macaulay.Phi_choose (le_refl 1) c
    rw [Nat.choose_one_right, Macaulay.Phi_one] at hch
    exact hch.symm
  | succ k hk ih =>
    induction c using Nat.strong_induction_on with
    | _ c ihc =>
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp [colexInit, Macaulay.up_zero_right]
      · set m := Nat.findGreatest (fun t => Nat.choose (t + k + 1) (k + 1) ≤ c) c
        have hm_spec : Nat.choose (m + k + 1) (k + 1) ≤ c := by
          exact Nat.findGreatest_spec (P := fun t => Nat.choose (t + k + 1) (k + 1) ≤ c)
            (Nat.zero_le c) (by simpa [Nat.choose_self] using hc)
        have hlt_succ : c < Nat.choose (m + 1 + k + 1) (k + 1) := by
          by_cases hmc : m = c
          · have hle := le_choose_add (m := c + 1) (k := k + 1) (by omega)
            rw [show c + 1 + (k + 1) = c + 1 + k + 1 by omega] at hle
            rw [hmc]
            omega
          · have hm_lt : m < c := lt_of_le_of_ne (Nat.findGreatest_le c) hmc
            have hnot :=
              Nat.findGreatest_is_greatest (P := fun t => Nat.choose (t + k + 1) (k + 1) ≤ c)
              (Nat.lt_succ_self m) (Nat.succ_le_of_lt hm_lt)
            simpa [Nat.not_le] using hnot
        set r := c - Nat.choose (m + k + 1) (k + 1)
        have hc_eq : c = Nat.choose (m + k + 1) (k + 1) + r := (Nat.add_sub_cancel' hm_spec).symm
        have hr_lt : r < Nat.choose (m + k + 1) k := by
          have hpas := Nat.choose_succ_succ' (m + k + 1) k
          rw [show m + 1 + k + 1 = m + k + 1 + 1 by omega] at hlt_succ
          omega
        have hlen1 : c ≤ (colexList (k + 1) (m + 1)).length := by
          rw [colexList_length, show m + 1 + (k + 1) = m + 1 + k + 1 by omega]
          exact le_of_lt hlt_succ
        have hlen2 : c ≤ (colexList (k + 1) c).length := by
          rw [colexList_length]
          exact le_choose_add (by omega)
        have htake_eq := colexList_take_eq hlen2 hlen1
        have hsplit_list : colexList (k + 1) (m + 1) =
            colexList (k + 1) m ++ (colexList k (m + 1)).map (· ++ [m + 1]) := by
          simp [colexList, List.range_succ, List.flatMap_append]
        have htake_split : (colexList (k + 1) (m + 1)).take c =
            colexList (k + 1) m ++ ((colexList k (m + 1)).take r).map (· ++ [m + 1]) := by
          have hl : (colexList (k + 1) m).length = Nat.choose (m + k + 1) (k + 1) := by
            rw [colexList_length, show m + (k + 1) = m + k + 1 by omega]
          rw [hsplit_list, hc_eq, List.take_append, hl, List.take_of_length_le (by omega),
            Nat.add_sub_cancel_left, List.map_take]
        have htake_r : ((colexList k (m + 1)).take r).toFinset = colexInit k r := by
          have hl1 : r ≤ (colexList k (m + 1)).length := by
            rw [colexList_length, show m + 1 + k = m + k + 1 by omega]; exact le_of_lt hr_lt
          have hl2 : r ≤ (colexList k r).length := by
            rw [colexList_length]; exact le_choose_add hk
          rw [colexList_take_eq hl1 hl2, colexInit]
        have hto : (((colexList k (m + 1)).take r).map (· ++ [m + 1])).toFinset =
            (colexInit k r).image (· ++ [m + 1]) := by
          rw [← htake_r]
          ext p
          simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
        have hfin_split : colexInit (k + 1) c =
            boxW (k + 1) m ∪ (colexInit k r).image (· ++ [m + 1]) := by
          rw [colexInit, htake_eq, htake_split, List.toFinset_append, boxW, hto]
        have hdisj : Disjoint (boxW (k + 1) m) ((colexInit k r).image (· ++ [m + 1])) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [mem_boxW_iff] at hp1
          rcases Finset.mem_image.1 hp2 with ⟨q, _, rfl⟩
          have := hp1.2 (m + 1) (by simp)
          omega
        rw [hfin_split, Finset.sum_union hdisj, sum_boxW_one_add_head (by omega) m]
        rw [Finset.sum_image (fun a _ b _ heq => List.append_inj_left' heq rfl)]
        have hhead : ∑ q ∈ colexInit k r, (1 + (q ++ [m + 1]).headD 0) =
            ∑ q ∈ colexInit k r, (1 + q.headD 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqmem : q ∈ colexList k r := by
            rw [colexInit, List.mem_toFinset] at hq
            exact List.mem_of_mem_take hq
          have hlenq : q.length = k := (mem_colexList_iff.1 hqmem).1.1
          cases q with
          | nil => simp at hlenq; omega
          | cons _ _ => simp
        rw [hhead, ih r, hc_eq]
        have hups := Macaulay.up_split (D := k) (a := m + k + 1) (r := r)
          (by simpa using hr_lt)
        rw [show m + k + 1 + 1 = m + (k + 1) + 1 by omega,
          show k + 1 + 1 = k + 2 by omega] at hups
        rw [show m + (k + 1) + 1 = m + k + 1 + 1 by omega]
        exact hups.symm

/-- Strict colex order on `List ℕ` of matching length. -/
def ColexLt : List ℕ → List ℕ → Prop
  | [], _ => False
  | _, [] => False
  | x :: xs, y :: ys => ColexLt xs ys ∨ (xs = ys ∧ x < y)

theorem colexLt_irrefl (p : List ℕ) : ¬ ColexLt p p := by
  induction p with
  | nil => simp [ColexLt]
  | cons x xs ih =>
    rintro (h | ⟨_, h⟩)
    · exact ih h
    · omega

theorem colexLt_trans {a b c : List ℕ} (hab : ColexLt a b) (hbc : ColexLt b c) : ColexLt a c := by
  induction a generalizing b c with
  | nil => simp [ColexLt] at hab
  | cons x xs ih =>
    cases b with
    | nil => simp [ColexLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [ColexLt] at hbc
      | cons z zs =>
        rcases hab with h1 | ⟨rfl, h1⟩ <;> rcases hbc with h2 | ⟨rfl, h2⟩
        · exact Or.inl (ih h1 h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, lt_trans h1 h2⟩

theorem colexLt_append_singleton {a b : List ℕ} (hlen : a.length = b.length) {z1 z2 : ℕ}
    (h : z1 < z2 ∨ (z1 = z2 ∧ ColexLt a b)) :
    ColexLt (a ++ [z1]) (b ++ [z2]) := by
  induction a generalizing b with
  | nil =>
    obtain rfl : b = [] := List.eq_nil_of_length_eq_zero hlen.symm
    rcases h with hz | ⟨_, h⟩
    · exact Or.inr ⟨rfl, hz⟩
    · simp [ColexLt] at h
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, ColexLt]
      rcases h with hz | ⟨rfl, hlt⟩
      · exact Or.inl (ih (by simpa using hlen) (Or.inl hz))
      · rcases hlt with hlt | ⟨rfl, hxy⟩
        · exact Or.inl (ih (by simpa using hlen) (Or.inr ⟨rfl, hlt⟩))
        · exact Or.inr ⟨rfl, hxy⟩

theorem colexLt_set_drop {p : List ℕ} {j : ℕ} (hj : j < p.length) (hpos : 0 < p[j]) :
    ColexLt (p.set j (p[j] - 1)) p := by
  induction p generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, ColexLt] at hpos ⊢
      exact Or.inr ⟨trivial, by omega⟩
    | succ j =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, ColexLt] at hpos ⊢
      exact Or.inl (ih (by simpa using hj) hpos)

theorem pairwise_map_append_singleton {l : List (List ℕ)} {k z : ℕ}
    (hlen : ∀ p ∈ l, p.length = k) (hp : l.Pairwise ColexLt) :
    (l.map (· ++ [z])).Pairwise ColexLt := by
  induction hp with
  | nil => simp
  | @cons a l ha _ ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map]
    refine ⟨?_, ih fun p hp => hlen p (by simp [hp])⟩
    rintro _ ⟨b, hb, rfl⟩
    exact colexLt_append_singleton (by rw [hlen a (by simp), hlen b (by simp [hb])])
      (Or.inr ⟨rfl, ha b hb⟩)

theorem colexList_pairwise_lt (k m : ℕ) : (colexList k m).Pairwise ColexLt := by
  induction k generalizing m with
  | zero => simp [colexList]
  | succ k ih =>
    rw [colexList, List.pairwise_flatMap]
    refine ⟨fun z _ => pairwise_map_append_singleton
      (fun p hp => (mem_colexList_iff.1 hp).1.1) (ih z), ?_⟩
    apply List.Pairwise.imp (fun hlt => ?_) List.pairwise_lt_range
    intro x hx y hy
    rcases List.mem_map.1 hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.1 hy with ⟨b, hb, rfl⟩
    have hlena : a.length = k := (mem_colexList_iff.1 ha).1.1
    have hlenb : b.length = k := (mem_colexList_iff.1 hb).1.1
    exact colexLt_append_singleton (by rw [hlena, hlenb]) (Or.inl hlt)

theorem colexInit_take_isWhDownset (k m c : ℕ) :
    IsWhDownset k ((colexList k m).take c).toFinset := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [List.mem_toFinset] at hp
    exact (mem_colexList_iff.1 (List.mem_of_mem_take hp)).1
  · intro p hp j hj hstep
    rw [List.mem_toFinset] at hp ⊢
    have hpmem : p ∈ colexList k m := List.mem_of_mem_take hp
    have hpin := mem_colexList_iff.1 hpmem
    have hj_lt : j < p.length := by
      by_contra hge
      rw [not_lt] at hge
      have : p.getD j 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      omega
    have hpj_pos : 0 < p[j] := by simpa [List.getD_eq_getElem?_getD, hj_lt] using hj
    have hp'_le : ∀ x ∈ p.set j (p.getD j 0 - 1), x ≤ m := by
      intro x hx
      rcases mem_list_set hx with hmx | rfl
      · exact hpin.2 x hmx
      · have hpg : p.getD j 0 = p[j] := by simp [List.getD_eq_getElem?_getD, hj_lt]
        rw [hpg]
        exact le_trans (Nat.sub_le _ _) (hpin.2 _ (List.getElem_mem hj_lt))
    have hp'_mem : p.set j (p.getD j 0 - 1) ∈ colexList k m :=
      mem_colexList_iff.2 ⟨hstep, hp'_le⟩
    have hlt : ColexLt (p.set j (p.getD j 0 - 1)) p := by
      have hg : p.getD j 0 = p[j] := by simp [List.getD_eq_getElem?_getD, hj_lt]
      rw [hg]
      exact colexLt_set_drop hj_lt hpj_pos
    rcases List.mem_iff_getElem.1 hp with ⟨i, hi, hip⟩
    rcases List.mem_iff_getElem.1 hp'_mem with ⟨i', hi', hi'p⟩
    have hi_c : i < c := by
      have := List.length_take_le c (colexList k m)
      omega
    have hij' : i' < i := by
      by_contra hge
      rw [not_lt] at hge
      rcases eq_or_lt_of_le hge with heq | hlt_idx
      · subst heq
        have hi_len : i < (colexList k m).length := by
          have := List.length_take_le' c (colexList k m); omega
        have hpi : (colexList k m)[i]'hi_len = ((colexList k m).take c)[i]'hi := by
          simp [List.getElem_take]
        rw [hpi, hip] at hi'p
        rw [← hi'p] at hlt
        exact colexLt_irrefl _ hlt
      · have hi_len : i < (colexList k m).length := by
          have := List.length_take_le' c (colexList k m); omega
        have hp_eq : (colexList k m)[i] = p := by
          rw [← hip]; simp [List.getElem_take]
        have hpair :=
          List.pairwise_iff_getElem.1 (colexList_pairwise_lt k m) i i' hi_len hi' hlt_idx
        rw [hp_eq, hi'p] at hpair
        exact colexLt_irrefl _ (colexLt_trans hlt hpair)
    rw [← hi'p]
    have hi'_take : i' < ((colexList k m).take c).length := by
      rw [List.length_take]
      have := List.length_take_le' c (colexList k m)
      omega
    have hget : ((colexList k m).take c)[i']'hi'_take = (colexList k m)[i'] := by
      simp [List.getElem_take]
    rw [← hget]
    exact List.getElem_mem hi'_take

theorem colexInit_isWhDownset (k c : ℕ) : IsWhDownset k (colexInit k c) :=
  colexInit_take_isWhDownset k c c

theorem list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_append, ih]

theorem colexList_succ_eq_flatMap_cons {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    colexList (k + 1) m =
      (colexList k m).flatMap fun q => (List.range (q.headD 0 + 1)).map fun x0 => x0 :: q := by
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    have hflat1 : ∀ l : List ℕ, l.flatMap (fun z => [[z]]) = l.map (fun z => [z]) := fun l => by
      induction l with
      | nil => simp
      | cons a l ihl => simp [ihl]
    simp only [colexList, List.map_cons, List.map_nil, List.nil_append, hflat1,
      List.flatMap_map, List.map_map, Function.comp_def]
    apply list_flatMap_congr
    intro z _
    simp
  | succ k hk ih =>
    conv_lhs => rw [colexList]
    have h1 : (List.range (m + 1)).flatMap (fun z => (colexList (k + 1) z).map (· ++ [z])) =
        (List.range (m + 1)).flatMap (fun z =>
          ((colexList k z).flatMap fun q =>
            (List.range (q.headD 0 + 1)).map fun x0 => x0 :: q).map (· ++ [z])) := by
      apply list_flatMap_congr
      intro z _
      rw [ih z]
    rw [h1]
    conv_rhs => rw [colexList]
    rw [list_flatMap_flatMap]
    simp only [List.map_flatMap, List.flatMap_map, Function.comp_def, List.map_map]
    apply list_flatMap_congr
    intro z _
    apply list_flatMap_congr
    intro q hq
    have hlen : q.length = k := (mem_colexList_iff.1 hq).1.1
    cases q with
    | nil => simp at hlen; omega
    | cons _ _ =>
      simp only [List.headD_cons, List.cons_append]

theorem length_flatMap_range_head (l : List (List ℕ)) (hnod : l.Nodup) :
    (l.flatMap fun q => (List.range (q.headD 0 + 1)).map fun x0 => x0 :: q).length =
      ∑ q ∈ l.toFinset, (1 + q.headD 0) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.nodup_cons] at hnod
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnod.1), ih hnod.2]
    omega

/-- Reversal-complement involution `p ↦ (m - p_{k-1}, ..., m - p_0)` on `boxW k m`. -/
def revComp (m : ℕ) (p : List ℕ) : List ℕ := p.reverse.map (m - ·)

theorem revComp_involutive {m : ℕ} {p : List ℕ} (hle : ∀ x ∈ p, x ≤ m) :
    revComp m (revComp m p) = p := by
  simp only [revComp, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]
  exact list_map_id_of_mem fun x hx => by have := hle x hx; omega

theorem revComp_mem_boxW {k m : ℕ} {p : List ℕ} (hp : p ∈ boxW k m) :
    revComp m p ∈ boxW k m := by
  rw [mem_boxW_iff] at hp ⊢
  refine ⟨⟨by simp [revComp, hp.1.1], ?_⟩, ?_⟩
  · simp only [revComp, List.pairwise_map, List.pairwise_reverse]
    exact hp.1.2.imp fun h => by omega
  · intro y hy
    simp only [revComp, List.mem_map, List.mem_reverse] at hy
    rcases hy with ⟨x, _, rfl⟩
    omega

theorem revComp_set_drop {k m : ℕ} {p : List ℕ} (hp : p ∈ boxW k m)
    {j : ℕ} (hj : j < p.length) (hpos : 0 < p.getD j 0) :
    revComp m p =
      (revComp m (p.set j (p.getD j 0 - 1))).set (k - 1 - j)
        ((revComp m (p.set j (p.getD j 0 - 1))).getD (k - 1 - j) 0 - 1) := by
  have hlen : p.length = k := (mem_boxW_iff.1 hp).1.1
  have hle : ∀ x ∈ p, x ≤ m := (mem_boxW_iff.1 hp).2
  apply List.ext_getElem (by simp [revComp, hlen])
  intro idx hidx _
  simp only [revComp, List.length_map, List.length_reverse, hlen] at hidx
  have hk_idx : k - 1 - idx < p.length := by omega
  have hrev_get : ∀ (l : List ℕ) (hl : l.length = k) (i : ℕ) (hi : i < k),
      (revComp m l)[i]'(by simp [revComp, hl, hi]) = m - l[k - 1 - i]'(by omega) := by
    intro l hl i hi
    simp [revComp, List.getElem_reverse, hl]
  have hp_set_len : (p.set j (p.getD j 0 - 1)).length = k := by simp [hlen]
  have hget_j' : (revComp m (p.set j (p.getD j 0 - 1))).getD (k - 1 - j) 0 =
      m - (p.getD j 0 - 1) := by
    have hlt' : k - 1 - j < (revComp m (p.set j (p.getD j 0 - 1))).length := by
      simp [revComp, hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
    rw [hrev_get _ hp_set_len (k - 1 - j) (by omega)]
    have heq : k - 1 - (k - 1 - j) = j := by omega
    simp [heq, hj]
  simp only [hget_j', hrev_get _ hlen idx hidx]
  by_cases hidx_j : idx = k - 1 - j
  · subst hidx_j
    rw [List.getElem_set_self]
    have heq : k - 1 - (k - 1 - j) = j := by omega
    have hle_j : p[j] ≤ m := hle p[j] (List.getElem_mem hj)
    have hpg : p.getD j 0 = p[j] := by simp [List.getD_eq_getElem?_getD, hj]
    simp only [heq, hpg]
    omega
  · rw [List.getElem_set_ne (Ne.symm hidx_j), hrev_get _ hp_set_len idx hidx]
    rw [List.getElem_set_ne (by omega)]

theorem revComp_complement_isWhDownset {k m : ℕ} {Krev : Finset (List ℕ)}
    (hKsub : Krev ⊆ boxW k m) (hK : IsWhDownset k Krev) :
    IsWhDownset k (boxW k m \ Krev.image (revComp m)) := by
  refine ⟨fun p hp => (mem_boxW_iff.1 (Finset.mem_sdiff.1 hp).1).1, ?_⟩
  intro p hp j hj hstep
  rw [Finset.mem_sdiff] at hp ⊢
  have hp_box := mem_boxW_iff.1 hp.1
  have hp_le : ∀ x ∈ p, x ≤ m := hp_box.2
  have hj_lt : j < p.length := by
    by_contra hge
    rw [not_lt] at hge
    have : p.getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    omega
  have hp'_le : ∀ x ∈ p.set j (p.getD j 0 - 1), x ≤ m := by
    intro x hx
    rcases mem_list_set hx with hmx | rfl
    · exact hp_le x hmx
    · have hpg : p.getD j 0 = p[j] := by simp [List.getD_eq_getElem?_getD, hj_lt]
      rw [hpg]
      exact le_trans (Nat.sub_le _ _) (hp_le _ (List.getElem_mem hj_lt))
  have hp'_box : p.set j (p.getD j 0 - 1) ∈ boxW k m := mem_boxW_iff.2 ⟨hstep, hp'_le⟩
  refine ⟨hp'_box, ?_⟩
  intro hp'_mem
  rcases Finset.mem_image.1 hp'_mem with ⟨s, hs, hrev_eq⟩
  have hs_box := hKsub hs
  have hrev_inv : revComp m (p.set j (p.getD j 0 - 1)) = s := by
    rw [← hrev_eq]
    exact revComp_involutive (mem_boxW_iff.1 hs_box).2
  have hdrop := revComp_set_drop hp.1 hj_lt hj
  rw [hrev_inv] at hdrop
  have hs_len : s.length = k := (hK.1 s hs).1
  have hp_len : p.length = k := hp_box.1.1
  have hk_j_lt : k - 1 - j < s.length := by omega
  have hpos_s : 0 < s.getD (k - 1 - j) 0 := by
    have hs'_pos : 0 < (revComp m (p.set j (p.getD j 0 - 1))).getD (k - 1 - j) 0 := by
      have hlen_r : (revComp m (p.set j (p.getD j 0 - 1))).length = k := by
        simp [revComp, hp_box.1.1]
      have hlt' : k - 1 - j < (revComp m (p.set j (p.getD j 0 - 1))).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      simp only [revComp, List.getElem_map, List.getElem_reverse, List.length_set, hp_box.1.1]
      have hj_eq : (p.set j (p.getD j 0 - 1))[k - 1 - (k - 1 - j)]'(by simp [hp_box.1.1]; omega) =
          p.getD j 0 - 1 := by
        have : k - 1 - (k - 1 - j) = j := by rw [hp_box.1.1] at hj_lt; omega
        simp [this]
      rw [hj_eq]
      have hle_j : p.getD j 0 ≤ m := by
        simpa [List.getD_eq_getElem?_getD, hj_lt] using hp_le _ (List.getElem_mem hj_lt)
      omega
    rwa [← hrev_inv]
  have hrev_in : InWh k (revComp m p) := (mem_boxW_iff.1 (revComp_mem_boxW hp.1)).1
  have hs_drop := hK.2 s hs (k - 1 - j) hpos_s (by rwa [← hdrop])
  rw [← hdrop] at hs_drop
  have hin_img : p ∈ Krev.image (revComp m) :=
    Finset.mem_image.2 ⟨revComp m p, hs_drop, revComp_involutive hp_le⟩
  exact hp.2 hin_img

theorem getLastD_append_singleton (u : List ℕ) (z : ℕ) : (u ++ [z]).getLastD 0 = z := by
  induction u with
  | nil => rfl
  | cons _ u ih =>
    cases u with
    | nil => rfl
    | cons _ _ => exact ih

theorem td_witness_of_Phi_band {D x : ℕ} (hD : 2 ≤ D) (hx : 1 ≤ x) :
    ∃ T : OrdTree, IsTD (D + 1) T ∧ levelCount T D = x ∧
      levelCount T (D + 1) = Macaulay.Phi D x := by
  set b := Macaulay.ctop D x
  obtain ⟨hb1, hb2⟩ := Macaulay.ctop_spec (by omega : 1 ≤ D) hx
  change Nat.choose (b - 1) D < x at hb1
  change x ≤ Nat.choose b D at hb2
  have hDb : D ≤ b := Macaulay.le_ctop (by omega : 1 ≤ D) hx
  set m := b - D
  have hmb : m + D = b := Nat.sub_add_cancel hDb
  set c := Nat.choose b D - x
  have hpas : Nat.choose b D = Nat.choose (b - 1) D + Nat.choose (b - 1) (D - 1) := by
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨D', hD'⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    rw [hb', hD']
    simp only [Nat.add_sub_cancel]
    exact (Nat.choose_succ_succ' b' D').trans (Nat.add_comm _ _)
  have hc_lt : c < Nat.choose (m + (D - 1)) (D - 1) := by
    rw [show m + (D - 1) = b - 1 by omega]
    omega
  have hup_lt : Macaulay.up (D - 1) c < Nat.choose (m + D) D := by
    have hm_eq : Nat.choose (m + D) D =
        Macaulay.up (D - 1) (Nat.choose (m + (D - 1)) (D - 1)) := by
      have := Macaulay.up_choose (by omega : 1 ≤ D - 1) (m + (D - 1))
      rw [show m + (D - 1) + 1 = m + D by omega, show D - 1 + 1 = D by omega] at this
      exact this.symm
    rw [hm_eq]
    exact Macaulay.up_strictMono (by omega : 1 ≤ D - 1) hc_lt
  have hc_len : c ≤ (colexList (D - 1) m).length := by
    rw [colexList_length]; exact le_of_lt hc_lt
  have hup_len : Macaulay.up (D - 1) c ≤ (colexList D m).length := by
    rw [colexList_length]; exact le_of_lt hup_lt
  set L := (colexList (D - 1) m).take c
  have hL_fin : L.toFinset = colexInit (D - 1) c := by
    have hc_c : c ≤ (colexList (D - 1) c).length := by
      rw [colexList_length]; exact le_choose_add (by omega)
    rw [colexInit, ← colexList_take_eq hc_len hc_c]
  set K_list := L.flatMap fun q => (List.range (q.headD 0 + 1)).map fun x0 => x0 :: q
  have hcol_split : colexList D m =
      K_list ++ ((colexList (D - 1) m).drop c).flatMap
        (fun q => (List.range (q.headD 0 + 1)).map fun x0 => x0 :: q) := by
    have heq := colexList_succ_eq_flatMap_cons (by omega : 1 ≤ D - 1) m
    rw [show D - 1 + 1 = D by omega] at heq
    rw [heq, ← List.flatMap_append, List.take_append_drop]
  have hK_len : K_list.length = Macaulay.up (D - 1) c := by
    rw [length_flatMap_range_head L ((colexList_nodup _ _).sublist (List.take_sublist _ _)),
      hL_fin, colexInit_sum_one_add_head (by omega : 1 ≤ D - 1) c]
  have hK_eq_take : K_list = (colexList D m).take (Macaulay.up (D - 1) c) := by
    rw [hcol_split, ← hK_len, List.take_append_of_le_length (le_refl _)]
    simp
  have hKbase_sub : K_list.toFinset ⊆ boxW D m := by
    intro s hs
    rw [boxW, List.mem_toFinset]
    rw [List.mem_toFinset, hK_eq_take] at hs
    exact List.mem_of_mem_take hs
  have hKbase_wh : IsWhDownset D K_list.toFinset := by
    rw [hK_eq_take]
    exact colexInit_take_isWhDownset D m (Macaulay.up (D - 1) c)
  set Krev := K_list.toFinset.image (0 :: ·)
  have hKrev_sub : Krev ⊆ boxW (D + 1) m := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨s, hs, rfl⟩
    have hsb := mem_boxW_iff.1 (hKbase_sub hs)
    rw [mem_boxW_iff]
    refine ⟨⟨by simp [hsb.1.1], List.pairwise_cons.2 ⟨fun y _ => Nat.zero_le y, hsb.1.2⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact Nat.zero_le _
    · exact hsb.2 x hmem
  have hKrev_wh : IsWhDownset (D + 1) Krev := by
    refine ⟨fun p hp => (mem_boxW_iff.1 (hKrev_sub hp)).1, ?_⟩
    intro p hp j hj hstep
    rcases Finset.mem_image.1 hp with ⟨s, hs, rfl⟩
    cases j with
    | zero => simp at hj
    | succ j =>
      have hs_wh := hKbase_wh.1 s hs
      have hpos_s : 0 < s.getD j 0 := by simpa using hj
      have hs_step : InWh D (s.set j (s.getD j 0 - 1)) := by
        simpa [InWh] using (by
          refine ⟨by simp [hs_wh.1], ?_⟩
          have hp2 := hstep.2
          simp only [List.set_cons_succ, List.getD_cons_succ, List.pairwise_cons] at hp2
          exact hp2.2)
      refine Finset.mem_image.2 ⟨s.set j (s.getD j 0 - 1), hKbase_wh.2 s hs j hpos_s hs_step, ?_⟩
      simp
  set Kset := Krev.image (revComp m)
  set I := boxW (D + 1) m \ Kset
  have hI_wh : IsWhDownset (D + 1) I := revComp_complement_isWhDownset hKrev_sub hKrev_wh
  have hKset_sub : Kset ⊆ boxW (D + 1) m := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨s, hs, rfl⟩
    exact revComp_mem_boxW (hKrev_sub hs)
  have hKset_card : Kset.card = Macaulay.up (D - 1) c := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_image_of_injective _ (fun a b hab => by cases hab; rfl)]
      rw [List.toFinset_card_of_nodup ((colexList_nodup D m).sublist (by
        rw [hK_eq_take]; exact List.take_sublist _ _)), hK_len]
    · intro a ha b hb hab
      have ha1 := revComp_involutive (mem_boxW_iff.1 (hKrev_sub ha)).2
      have hb1 := revComp_involutive (mem_boxW_iff.1 (hKrev_sub hb)).2
      rw [hab, hb1] at ha1
      exact ha1.symm
  have hI_card : I.card = Macaulay.Phi D x := by
    have hpb := Macaulay.Phi_band hD hb1 hb2
    change Macaulay.Phi D x + Macaulay.up (D - 1) c = Nat.choose (b + 1) (D + 1) at hpb
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hKset_sub, card_boxW, hKset_card,
      show m + (D + 1) = b + 1 by omega]
    omega
  have hpref_sub : prefixSet (D + 1) D I ⊆ boxW D m := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
    have hpb := mem_boxW_iff.1 (Finset.mem_sdiff.1 hp).1
    exact mem_boxW_iff.2 ⟨⟨by simp [hpb.1.1], hpb.1.2.sublist (List.take_sublist _ _)⟩,
      fun y hy => hpb.2 y (List.mem_of_mem_take hy)⟩
  have hkilled_eq : boxW D m \ prefixSet (D + 1) D I =
      (L.toFinset.image (0 :: ·)).image (revComp m) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_image, prefixSet]
    constructor
    · rintro ⟨hr, hnot⟩
      have hrb := mem_boxW_iff.1 hr
      have hlast_eq : r.getLastD 0 = m := by
        by_contra hne
        have hlt : r.getLastD 0 < m := by
          have hle_m : r.getLastD 0 ≤ m := by
            cases r using List.reverseRecOn with
            | nil => simp
            | append_singleton u z =>
              rw [getLastD_append_singleton]
              exact hrb.2 z (by simp)
          omega
        have hext : r ++ [r.getLastD 0] ∈ boxW (D + 1) m := by
          rw [mem_boxW_iff]
          refine ⟨⟨by simp [hrb.1.1], pairwise_append_singleton.2 ⟨hrb.1.2, ?_⟩⟩, ?_⟩
          · intro y hy
            cases r using List.reverseRecOn with
            | nil => simp at hy
            | append_singleton u z =>
              rw [getLastD_append_singleton]
              simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hyu | rfl
              · exact (pairwise_append_singleton.1 hrb.1.2).2 y hyu
              · exact le_refl _
          · intro y hy
            rcases List.mem_append.1 hy with hy | hy
            · exact hrb.2 y hy
            · simp only [List.mem_singleton] at hy
              rw [hy]
              omega
        have hnot_k : r ++ [r.getLastD 0] ∉ Kset := by
          intro hmem
          rcases Finset.mem_image.1 hmem with ⟨s, hs, hreq⟩
          have hs_mem := revComp_involutive (mem_boxW_iff.1 (hKrev_sub hs)).2
          rw [hreq] at hs_mem
          rcases Finset.mem_image.1 hs with ⟨t, ht, rfl⟩
          have heq_head : (revComp m (r ++ [r.getLastD 0])).headD 0 = 0 := by
            rw [← hreq, revComp_involutive (mem_boxW_iff.1 (hKrev_sub (Finset.mem_image.2
              ⟨t, ht, rfl⟩))).2]
            simp
          simp only [revComp, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, List.headD_cons] at heq_head
          omega
        exact hnot ⟨r ++ [r.getLastD 0], Finset.mem_sdiff.2 ⟨hext, hnot_k⟩,
          by simp [hrb.1.1]⟩
      have hext_m : r ++ [m] ∈ boxW (D + 1) m := by
        rw [mem_boxW_iff]
        exact ⟨⟨by simp [hrb.1.1], pairwise_append_singleton.2 ⟨hrb.1.2, fun y hy => hrb.2 y hy⟩⟩,
          fun y hy => by
            rcases List.mem_append.1 hy with hy | hy
            · exact hrb.2 y hy
            · simp at hy; omega⟩
      have hin_k : r ++ [m] ∈ Kset := by
        by_contra hnotin
        exact hnot ⟨r ++ [m], Finset.mem_sdiff.2 ⟨hext_m, hnotin⟩, by simp [hrb.1.1]⟩
      rcases Finset.mem_image.1 hin_k with ⟨s, hs, hrev_s⟩
      rcases Finset.mem_image.1 hs with ⟨t, ht, rfl⟩
      have hs_eq : revComp m (r ++ [m]) = 0 :: t := by
        rw [← hrev_s, revComp_involutive (mem_boxW_iff.1 (hKrev_sub (Finset.mem_image.2
          ⟨t, ht, rfl⟩))).2]
      have ht_rev : t = revComp m r := by
        simp only [revComp, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, Nat.sub_self, List.cons.injEq, true_and] at hs_eq
        exact hs_eq.symm
      have ht_head : t.headD 0 = 0 := by
        rw [ht_rev, revComp]
        cases r using List.reverseRecOn with
        | nil => have := hrb.1.1; simp at this; omega
        | append_singleton u z =>
          rw [getLastD_append_singleton] at hlast_eq
          rw [hlast_eq]
          simp
      have ht_L : ∃ q ∈ L.toFinset, t = 0 :: q := by
        rw [List.mem_toFinset] at ht
        simp only [K_list, List.mem_flatMap, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨q, hqL, x0, _, rfl⟩
        simp only [List.headD_cons] at ht_head
        subst ht_head
        exact ⟨q, List.mem_toFinset.2 hqL, rfl⟩
      rcases ht_L with ⟨q, hqL, rfl⟩
      refine ⟨0 :: q, ⟨q, hqL, rfl⟩, ?_⟩
      rw [ht_rev, revComp_involutive hrb.2]
    · rintro ⟨_, ⟨q, hqL, rfl⟩, rfl⟩
      have hq_box : q ∈ boxW (D - 1) m := by
        rw [List.mem_toFinset] at hqL
        exact mem_boxW_iff.2 (mem_colexList_iff.1 (List.mem_of_mem_take hqL))
      have h0q_box : (0 :: q) ∈ boxW D m := by
        have hqb := mem_boxW_iff.1 hq_box
        rw [mem_boxW_iff]
        refine ⟨⟨by simp [hqb.1.1]; omega,
          List.pairwise_cons.2 ⟨fun y _ => Nat.zero_le y, hqb.1.2⟩⟩,
          fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact Nat.zero_le _
            · exact hqb.2 y hy⟩
      refine ⟨revComp_mem_boxW h0q_box, ?_⟩
      rintro ⟨p, hp, hpt⟩
      rw [Finset.mem_sdiff] at hp
      have hpb := mem_boxW_iff.1 hp.1
      have hp_take : p.take D = revComp m (0 :: q) := hpt
      have hp_last : p.getLastD 0 = m := by
        cases p using List.reverseRecOn with
        | nil => have := hpb.1.1; simp at this
        | append_singleton pref z =>
          have hpref_len : pref.length = D := by simpa using hpb.1.1
          have hpref_eq : pref = revComp m (0 :: q) := by simpa [hpref_len] using hp_take
          have hlast_pref : pref.getLastD 0 = m := by
            rw [hpref_eq, revComp]
            simp
          have hz_ge : pref.getLastD 0 ≤ z := by
            cases pref using List.reverseRecOn with
            | nil => simp at hpref_len; omega
            | append_singleton _ z0 =>
              have := (pairwise_append_singleton.1 hpb.1.2).2 z0 (by simp)
              simpa using this
          have hz_le : z ≤ m := hpb.2 z (by simp)
          have hz_eq : z = m := by omega
          subst hz_eq
          simp
      have hp_eq : p = revComp m (0 :: q) ++ [m] := by
        cases p using List.reverseRecOn with
        | nil => have := hpb.1.1; simp at this
        | append_singleton pref z =>
          have hpref_len : pref.length = D := by simpa using hpb.1.1
          have hpref_eq : pref = revComp m (0 :: q) := by simpa [hpref_len] using hp_take
          rw [getLastD_append_singleton] at hp_last
          rw [hpref_eq, hp_last]
      have hp_in_K : p ∈ Kset := by
        have h0q_K : (0 :: q) ∈ K_list.toFinset := by
          rw [List.mem_toFinset]
          simp only [K_list, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨q, List.mem_toFinset.1 hqL, 0, Nat.zero_lt_succ _, rfl⟩
        refine Finset.mem_image.2 ⟨0 :: 0 :: q, Finset.mem_image.2 ⟨0 :: q, h0q_K, rfl⟩, ?_⟩
        rw [hp_eq, revComp, revComp]
        simp [List.reverse_cons, List.append_assoc]
      exact hp.2 hp_in_K
  have hpref_card : (prefixSet (D + 1) D I).card = x := by
    have hsub : (boxW D m \ prefixSet (D + 1) D I).card =
        (boxW D m).card - (prefixSet (D + 1) D I).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hpref_sub]
    rw [hkilled_eq, card_boxW, hmb] at hsub
    have hkill_card : ((L.toFinset.image (0 :: ·)).image (revComp m)).card = c := by
      rw [Finset.card_image_of_injOn,
        Finset.card_image_of_injective _ (fun a b hab => by cases hab; rfl),
        hL_fin, colexInit, List.toFinset_card_of_nodup ((colexList_nodup _ _).sublist
          (List.take_sublist _ _)), List.length_take_of_le (by
            rw [colexList_length]; exact le_choose_add (by omega : 1 ≤ D - 1))]
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_image] at ha hb
      rcases ha with ⟨qa, hqa, rfl⟩
      rcases hb with ⟨qb, hqb, rfl⟩
      have ha_le : ∀ y ∈ 0 :: qa, y ≤ m := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.zero_le _
        · rw [List.mem_toFinset] at hqa
          exact (mem_colexList_iff.1 (List.mem_of_mem_take hqa)).2 y hy
      have hb_le : ∀ y ∈ 0 :: qb, y ≤ m := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.zero_le _
        · rw [List.mem_toFinset] at hqb
          exact (mem_colexList_iff.1 (List.mem_of_mem_take hqb)).2 y hy
      have h1 := revComp_involutive ha_le
      have h2 := revComp_involutive hb_le
      rw [hab, h2] at h1
      exact h1.symm
    have hle_box : (prefixSet (D + 1) D I).card ≤ Nat.choose b D := by
      have h1 := Finset.card_le_card hpref_sub
      rwa [card_boxW, hmb] at h1
    omega
  have hI_ne : I.Nonempty := by
    have hne_pref : (prefixSet (D + 1) D I).Nonempty := Finset.card_pos.1 (by omega)
    rcases hne_pref with ⟨r, hr⟩
    rcases Finset.mem_image.1 hr with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  obtain ⟨hT_td, hT_cnt⟩ := treeOfDownset_isTD hI_wh hI_ne
  refine ⟨treeOfDownset (D + 1) I, hT_td, ?_, ?_⟩
  · rw [hT_cnt D (by omega), hpref_card]
  · rw [hT_cnt (D + 1) (le_refl _)]
    have hpref_all : prefixSet (D + 1) (D + 1) I = I := by
      ext p
      simp only [prefixSet, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rwa [List.take_of_length_le (le_of_eq (hI_wh.1 q hq).1)]
      · intro hp
        exact ⟨p, hp, List.take_of_length_le (le_of_eq (hI_wh.1 p hp).1)⟩
    rw [hpref_all, hI_card]

/-- **γ5 Theorem E**: minimum depth-`(D + 1)` leaf count over `TD` trees equals `Macaulay.Phi D`. -/
theorem td_min_eq_Phi {D x : ℕ} (hD : 1 ≤ D) (hx : 1 ≤ x) :
    (∀ T : OrdTree, IsTD (D + 1) T → levelCount T D = x →
      Macaulay.Phi D x ≤ levelCount T (D + 1)) ∧
    (∃ T : OrdTree, IsTD (D + 1) T ∧ levelCount T D = x ∧
      levelCount T (D + 1) = Macaulay.Phi D x) := by
  refine ⟨fun T hT hl => ?_, ?_⟩
  · rw [← hl]
    exact (td_growth hD (le_refl (D + 1)) hT).1
  · rcases eq_or_lt_of_le hD with rfl | hD2
    · let cs := (List.range x).map fun i => OrdTree.node (List.replicate (x - i) (.node []))
      refine ⟨.node cs, ?_, ?_, ?_⟩
      · refine ⟨by simp [cs]; omega, ?_, ?_⟩
        · rw [allTree_iff_mem]
          intro c hc
          rcases List.mem_map.1 hc with ⟨i, hi, rfl⟩
          rw [List.mem_range] at hi
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [allTree_iff_mem]; intro _ _; trivial
          · clear hi; induction (x - i) with
            | zero => simp [adjLeftSub]
            | succ k ihk =>
              cases k with
              | zero => simp [adjLeftSub]
              | succ k =>
                simp only [List.replicate_succ, adjLeftSub, leftSub]
                exact ⟨trivial, ihk⟩
        · rw [adjLeftSub_iff_getElem]
          intro i hi
          simp only [cs, List.length_map, List.length_range] at hi
          simp only [cs, List.getElem_map, List.getElem_range]
          have hsub : x - (i + 1) = x - i - 1 := by omega
          cases hk : x - i with
          | zero => omega
          | succ k =>
            simp only [tailTree, List.replicate_succ, hsub, hk, Nat.add_sub_cancel, leftSub]
            exact leftSubList_refl (fun _ => trivial) _
      · simp only [cs, levelCount_node_succ, levelCount_zero, List.map_map, Function.comp_def]
        have hsum1 : (List.map (fun _ => 1) (List.range x)).sum = x := by
          clear hx
          induction x with
          | zero => simp
          | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append, ihn]; simp
        exact hsum1
      · have hlen_rep : ∀ m, levelCount (.node (List.replicate m (.node []))) 1 = m := by
          intro m
          simp only [levelCount_node_succ, levelCount_zero]
          induction m with
          | zero => simp
          | succ m ihm => rw [List.replicate_succ]; simp only [List.map_cons, List.sum_cons]; omega
        have hsum_eq : levelCount (.node cs) 2 =
            (List.map (fun i => x - i) (List.range x)).sum := by
          simp only [cs]
          rw [levelCount_node_succ, List.map_map]
          congr 1
          exact List.map_congr_left fun i _ => hlen_rep (x - i)
        rw [hsum_eq]
        have hsum_range : (List.map (fun i => x - i) (List.range x)).sum =
            ∑ i ∈ range x, (x - i) := by
          clear hx
          have : ∀ k, (List.map (fun i => x - i) (List.range k)).sum = ∑ i ∈ range k, (x - i) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk => simp [List.range_succ, Finset.sum_range_succ, ihk]
          exact this x
        rw [hsum_range, sum_range_sub, Macaulay.Phi_one]
        have hch := Macaulay.Phi_choose (le_refl 1) x
        rw [Nat.choose_one_right, Macaulay.Phi_one] at hch
        exact hch.symm
    · exact td_witness_of_Phi_band hD2 hx

/-! ### Threshold systems `G(δ, b)` and `F_w` (`γ4.1` / `S7`) -/

/-- Threshold parameter family `(δ, b)` with `0 < δ`, `Antitone δ`, `0 ≤ b 0`, `Monotone b`. -/
structure ThresholdParams where
  delta : ℕ → ℝ
  b : ℕ → ℝ
  delta_pos : ∀ j, 0 < delta j
  delta_anti : Antitone delta
  b_nonneg : 0 ≤ b 0
  b_mono : Monotone b

theorem threshold_exceeds (P : ThresholdParams) (j : ℕ) (x : ℝ) :
    ∃ N : ℕ, P.b j < x + (N : ℝ) * P.delta j := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((P.b j - x) / P.delta j)
  refine ⟨N, ?_⟩
  have hd := P.delta_pos j
  have h1 : P.b j - x < (N : ℝ) * P.delta j := (div_lt_iff₀ hd).1 hN
  linarith

/-- Number of children `r : ℕ` satisfying `x + r * P.delta j ≤ P.b j`. -/
noncomputable def thresholdCount (P : ThresholdParams) (j : ℕ) (x : ℝ) : ℕ :=
  by classical exact Nat.find (threshold_exceeds P j x)

theorem lt_thresholdCount_iff (P : ThresholdParams) (j : ℕ) (x : ℝ) (r : ℕ) :
    r < thresholdCount P j x ↔ x + (r : ℝ) * P.delta j ≤ P.b j := by
  classical
  unfold thresholdCount
  constructor
  · intro hr
    have hnot := Nat.find_min (threshold_exceeds P j x) hr
    exact le_of_not_gt hnot
  · intro hle
    by_contra hge
    rw [not_lt] at hge
    have hspec := Nat.find_spec (threshold_exceeds P j x)
    have hr_le : (Nat.find (threshold_exceeds P j x) : ℝ) ≤ r := Nat.cast_le.2 hge
    have hmul : (Nat.find (threshold_exceeds P j x) : ℝ) * P.delta j ≤ (r : ℝ) * P.delta j :=
      mul_le_mul_of_nonneg_right hr_le (le_of_lt (P.delta_pos j))
    linarith

/-- Subtree generated from state `(j, x)` with remaining depth `rem`. -/
noncomputable def thresholdSubtree (P : ThresholdParams) (j : ℕ) (x : ℝ) : ℕ → OrdTree
  | 0 => .node []
  | rem + 1 =>
    let m := thresholdCount P j x
    .node ((List.range m).map fun (r : ℕ) =>
      thresholdSubtree P (j + 1) (x + (r : ℝ) * P.delta j) rem)

/-- Threshold tree `thresholdTree P h` (`γ4.1` / `S7`). -/
noncomputable def thresholdTree (P : ThresholdParams) (h : ℕ) : OrdTree :=
  thresholdSubtree P 0 0 h

/-- Positive monotone rectification of `w : ℕ → ℕ` for total `fwParams`. -/
def wAdj (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (w 0)
  | j + 1 => max (wAdj w j) (w (j + 1))

theorem wAdj_pos (w : ℕ → ℕ) : ∀ j, 0 < wAdj w j
  | 0 => by simp [wAdj]
  | j + 1 => by simp only [wAdj]; exact lt_of_lt_of_le (wAdj_pos w j) (le_max_left _ _)

theorem wAdj_mono (w : ℕ → ℕ) : Monotone (wAdj w) := by
  intro a b hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    exact le_trans ih (le_max_left _ _)

theorem wAdj_eq {w : ℕ → ℕ} (hw_pos : ∀ j, 0 < w j) (hw_mono : Monotone w) (j : ℕ) :
    wAdj w j = w j := by
  induction j with
  | zero => simp only [wAdj]; exact max_eq_right (hw_pos 0)
  | succ j ih =>
    simp only [wAdj, ih]
    exact max_eq_right (hw_mono (Nat.le_succ j))

/-- `F_w` threshold parameters `δ_j = 1 / w_j`, `b_j = 1 - 1 / w_j`. -/
noncomputable def fwParams (w : ℕ → ℕ) : ThresholdParams where
  delta j := 1 / (wAdj w j : ℝ)
  b j := 1 - 1 / (wAdj w j : ℝ)
  delta_pos j := by positivity [wAdj_pos w j]
  delta_anti i j hij := by
    have hi : (0 : ℝ) < wAdj w i := by exact_mod_cast wAdj_pos w i
    have hle : (wAdj w i : ℝ) ≤ wAdj w j := by exact_mod_cast wAdj_mono w hij
    exact one_div_le_one_div_of_le hi hle
  b_nonneg := by
    have h1 : (1 : ℝ) ≤ wAdj w 0 := by exact_mod_cast wAdj_pos w 0
    have : 1 / (wAdj w 0 : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  b_mono i j hij := by
    have hi : (0 : ℝ) < wAdj w i := by exact_mod_cast wAdj_pos w i
    have hle : (wAdj w i : ℝ) ≤ wAdj w j := by exact_mod_cast wAdj_mono w hij
    have hdiv := one_div_le_one_div_of_le hi hle
    linarith

theorem thresholdSubtree_mono (P : ThresholdParams) (rem j : ℕ) {x y : ℝ} (hyx : y ≤ x) :
    leftSub rem (thresholdSubtree P j x rem) (thresholdSubtree P j y rem) := by
  induction rem generalizing j x y with
  | zero => trivial
  | succ rem ih =>
    simp only [thresholdSubtree, leftSub]
    rw [leftSubList_iff_getElem]
    have hcnt : thresholdCount P j x ≤ thresholdCount P j y := by
      by_contra hgt
      rw [not_le] at hgt
      have hx := (lt_thresholdCount_iff P j x (thresholdCount P j y)).1 hgt
      have hy := (lt_thresholdCount_iff P j y (thresholdCount P j y)).2 (by linarith)
      exact lt_irrefl _ hy
    refine ⟨by simp [hcnt], fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact ih (j + 1) (by linarith)

theorem thresholdSubtree_isTD (P : ThresholdParams) (rem j : ℕ) (x : ℝ) (hx : x ≤ P.b j) :
    IsTD rem (thresholdSubtree P j x rem) := by
  induction rem generalizing j x with
  | zero => trivial
  | succ rem ih =>
    simp only [thresholdSubtree, IsTD]
    have hm_pos : 0 < thresholdCount P j x :=
      (lt_thresholdCount_iff P j x 0).2 (by simpa using hx)
    refine ⟨by intro hcon; have := congrArg List.length hcon; simp at this; omega, ?_, ?_⟩
    · rw [allTree_iff_mem]
      intro c hc
      rcases List.mem_map.1 hc with ⟨r, hr, rfl⟩
      rw [List.mem_range] at hr
      have hr_le := (lt_thresholdCount_iff P j x r).1 hr
      exact ih (j + 1) _ (le_trans hr_le (P.b_mono (Nat.le_succ j)))
    · rw [adjLeftSub_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      cases rem with
      | zero => trivial
      | succ rem' =>
        have hci_pos : 0 < thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) := by
          have hle := (lt_thresholdCount_iff P j x i).1 (by omega)
          exact (lt_thresholdCount_iff P (j + 1) _ 0).2
            (by simpa using le_trans hle (P.b_mono (Nat.le_succ j)))
        have hrange_succ : List.range (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j)) =
            0 :: (List.range (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1)).map
              (· + 1) := by
          obtain ⟨m', hm'⟩ : ∃ m', thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) = m' + 1 :=
            ⟨_, (Nat.sub_add_cancel hci_pos).symm⟩
          rw [hm', List.range_succ_eq_map, Nat.add_sub_cancel]
        have htail_eq : tailTree (thresholdSubtree P (j + 1) (x + (i : ℝ) * P.delta j) (rem' + 1)) =
            thresholdSubtree P (j + 1) (x + (i : ℝ) * P.delta j + P.delta (j + 1)) (rem' + 1) := by
          simp only [thresholdSubtree, hrange_succ, List.map_cons, tailTree, List.map_map,
            Function.comp_def]
          have hcnt_sub : thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j + P.delta (j + 1)) =
              thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1 := by
            apply le_antisymm
            · by_contra hgt
              rw [not_le] at hgt
              have hlt1 : thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1 <
                  thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j + P.delta (j + 1)) := by omega
              have hle1 := (lt_thresholdCount_iff P (j + 1)
                (x + (i : ℝ) * P.delta j + P.delta (j + 1))
                (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1)).1 hlt1
              have hfalse := (lt_thresholdCount_iff P (j + 1) (x + (i : ℝ) * P.delta j)
                (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j))).2 (by
                  have h1 :
                      (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1 : ℕ) + 1 =
                        thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) :=
                    Nat.sub_add_cancel hci_pos
                  have hcast :
                      ((thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1 : ℕ) : ℝ) + 1 =
                        (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) : ℝ) := by
                    exact_mod_cast h1
                  have hprod : P.delta (j + 1) +
                      ((thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) - 1 : ℕ) : ℝ) *
                        P.delta (j + 1) =
                      (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j) : ℝ) *
                        P.delta (j + 1) := by
                    rw [← hcast]; ring
                  linarith)
              exact lt_irrefl _ hfalse
            · rw [Nat.sub_le_iff_le_add]
              by_contra hgt
              rw [not_le] at hgt
              have hle := (lt_thresholdCount_iff P (j + 1) (x + (i : ℝ) * P.delta j)
                (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j + P.delta (j + 1)) + 1)).1
                hgt
              have hfalse := (lt_thresholdCount_iff P (j + 1)
                (x + (i : ℝ) * P.delta j + P.delta (j + 1))
                (thresholdCount P (j + 1) (x + (i : ℝ) * P.delta j + P.delta (j + 1)))).2
                (by push_cast at hle ⊢; ring_nf at hle ⊢; linarith)
              exact lt_irrefl _ hfalse
          rw [hcnt_sub]
          congr 1
          apply List.map_congr_left
          intro r _
          dsimp only [Function.comp_def]
          exact congrArg (fun z => thresholdSubtree P (j + 1 + 1) z rem') (by push_cast; ring)
        rw [htail_eq]
        have hdelta := P.delta_anti (Nat.le_succ j)
        apply thresholdSubtree_mono
        have hmul : ((i + 1 : ℕ) : ℝ) * P.delta j = (i : ℝ) * P.delta j + P.delta j := by
          push_cast; ring
        rw [hmul]
        linarith

/-- Every threshold tree `thresholdTree P h` is `TD`. -/
theorem thresholdTree_isTD (P : ThresholdParams) (h : ℕ) :
    IsTD h (thresholdTree P h) :=
  thresholdSubtree_isTD P h 0 0 (P.b_nonneg)

/-- **γ4.1 / S7**: Macaulay and complement level growth on `thresholdTree P h`. -/
theorem threshold_growth (P : ThresholdParams) {h D : ℕ} (hD : 1 ≤ D) (hDh : D + 1 ≤ h) :
    Macaulay.Phi D (levelCount (thresholdTree P h) D) ≤
      levelCount (thresholdTree P h) (D + 1) ∧
    Macaulay.up D (levelCount (thresholdTree P h) D) ≤
      levelCount (thresholdTree P h) (D + 1) :=
  td_growth hD hDh (thresholdTree_isTD P h)

/-- **S7 (`F_w`)**: Macaulay complement lower bound for width-threshold trees `F_w`. -/
theorem fw_growth {w : ℕ → ℕ} (hw_pos : ∀ j, 0 < w j) (hw_mono : Monotone w)
    {h D : ℕ} (hD : 1 ≤ D) (hDh : D + 1 ≤ h) :
    Macaulay.Phi D (levelCount (thresholdTree (fwParams w) h) D) ≤
      levelCount (thresholdTree (fwParams w) h) (D + 1) := by
  have _ : ∀ j, (fwParams w).delta j = 1 / (w j : ℝ) ∧
      (fwParams w).b j = 1 - 1 / (w j : ℝ) := fun j => by
    simp [fwParams, wAdj_eq hw_pos hw_mono j]
  exact (threshold_growth (fwParams w) hD hDh).1

/-! ### Hierarchy `TD ⊊ G ⊊ N`, reduction `F`, and `μ_d = Macaulay.Phi d` (`γ6` Theorem F) -/

/-- Injective unordered list matching for `embedTree`. -/
def embedList (f : OrdTree → OrdTree → Prop) : List OrdTree → List OrdTree → Prop
  | [], _ => True
  | s :: ss, ts => ∃ j : Fin ts.length, f s ts[j] ∧ embedList f ss (ts.eraseIdx j.val)

/-- Decidable `Bool` counterpart of `embedList`. -/
def embedListBool (f : OrdTree → OrdTree → Bool) : List OrdTree → List OrdTree → Bool
  | [], _ => true
  | s :: ss, ts => (List.finRange ts.length).any fun j =>
      f s ts[j] && embedListBool f ss (ts.eraseIdx j.val)

/-- Depth-bounded unordered root-preserving tree embedding up to depth `h`. -/
def embedTree : ℕ → OrdTree → OrdTree → Prop
  | 0, _, _ => True
  | h + 1, .node ss, .node ts => embedList (embedTree h) ss ts

/-- Decidable `Bool` counterpart of `embedTree`. -/
def embedTreeBool : ℕ → OrdTree → OrdTree → Bool
  | 0, _, _ => true
  | h + 1, .node ss, .node ts => embedListBool (embedTreeBool h) ss ts

theorem embedList_iff_bool {f : OrdTree → OrdTree → Prop} {g : OrdTree → OrdTree → Bool}
    (hfg : ∀ S T, f S T ↔ g S T = true) (ss ts : List OrdTree) :
    embedList f ss ts ↔ embedListBool g ss ts = true := by
  induction ss generalizing ts with
  | nil => simp [embedList, embedListBool]
  | cons s ss ih =>
    simp only [embedList, embedListBool, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, hfg, ih]

theorem embedTree_iff_bool (h : ℕ) (S T : OrdTree) :
    embedTree h S T ↔ embedTreeBool h S T = true := by
  induction h generalizing S T with
  | zero => simp [embedTree, embedTreeBool]
  | succ h ih =>
    cases S with | node ss =>
    cases T with | node ts =>
      exact embedList_iff_bool ih ss ts

instance (h : ℕ) (S T : OrdTree) : Decidable (embedTree h S T) :=
  decidable_of_iff (embedTreeBool h S T = true) (embedTree_iff_bool h S T).symm

/-- Adjacent sibling embeddings `c_{i+1} ≼_h c_i`. -/
def adjEmbed (h : ℕ) : List OrdTree → Prop
  | [] => True
  | [_] => True
  | c0 :: c1 :: cs => embedTree h c1 c0 ∧ adjEmbed h (c1 :: cs)

/-- Decidable `Bool` helper for `adjEmbed`. -/
def adjEmbedBool (h : ℕ) : List OrdTree → Bool
  | [] => true
  | [_] => true
  | c0 :: c1 :: cs => embedTreeBool h c1 c0 && adjEmbedBool h (c1 :: cs)

theorem adjEmbed_iff_bool (h : ℕ) (cs : List OrdTree) :
    adjEmbed h cs ↔ adjEmbedBool h cs = true := by
  match cs with
  | [] => simp [adjEmbed, adjEmbedBool]
  | [_] => simp [adjEmbed, adjEmbedBool]
  | c0 :: c1 :: rest =>
    simp [adjEmbed, adjEmbedBool, embedTree_iff_bool, adjEmbed_iff_bool h (c1 :: rest)]

/-- Suffix truncation condition `∀ i < cs.length, truncTree L (.node (cs.drop i)) ≼_L cs[i]`. -/
def dropEmbed (L : ℕ) (cs : List OrdTree) : Prop :=
  ∀ i (hi : i < cs.length), embedTree L (truncTree L (.node (cs.drop i))) (cs[i]'hi)

/-- Decidable `Bool` helper for `dropEmbed`. -/
def dropEmbedBool (L : ℕ) (cs : List OrdTree) : Bool :=
  (List.finRange cs.length).all fun i =>
    embedTreeBool L (truncTree L (.node (cs.drop i.val))) cs[i]

theorem dropEmbed_iff_bool (L : ℕ) (cs : List OrdTree) :
    dropEmbed L cs ↔ dropEmbedBool L cs = true := by
  simp only [dropEmbed, dropEmbedBool, List.all_eq_true, List.mem_finRange, forall_const,
    embedTree_iff_bool]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- Class `G_L` (`γ6`): hereditary unordered subtree embedding property up to depth `L`. -/
def IsClassG : ℕ → OrdTree → Prop
  | 0, _ => True
  | L + 1, .node cs => cs ≠ [] ∧ allTree (IsClassG L) cs ∧ adjEmbed L cs ∧ dropEmbed L cs

/-- Decidable `Bool` counterpart of `IsClassG`. -/
def isClassGBool : ℕ → OrdTree → Bool
  | 0, _ => true
  | L + 1, .node cs =>
    !cs.isEmpty && allTreeBool (isClassGBool L) cs && adjEmbedBool L cs && dropEmbedBool L cs

theorem isClassG_iff_bool (L : ℕ) (t : OrdTree) : IsClassG L t ↔ isClassGBool L t = true := by
  induction L generalizing t with
  | zero => simp [IsClassG, isClassGBool]
  | succ L ih =>
    cases t with | node cs =>
      have hne : cs ≠ [] ↔ (!cs.isEmpty) = true := by cases cs <;> simp
      simp only [IsClassG, isClassGBool, Bool.and_eq_true, hne, allTree_iff_bool ih,
        adjEmbed_iff_bool, dropEmbed_iff_bool]
      tauto

instance (L : ℕ) (t : OrdTree) : Decidable (IsClassG L t) :=
  decidable_of_iff (isClassGBool L t = true) (isClassG_iff_bool L t).symm

/-- Suffix level-count dominance `levelCount (.node (cs.drop i)) k ≤ levelCount cs[i] k`. -/
def dropLevelLe (L : ℕ) (cs : List OrdTree) : Prop :=
  ∀ i (hi : i < cs.length), ∀ k ∈ Finset.Icc 1 L,
    levelCount (.node (cs.drop i)) k ≤ levelCount (cs[i]'hi) k

/-- Decidable `Bool` helper for `dropLevelLe`. -/
def dropLevelLeBool (L : ℕ) (cs : List OrdTree) : Bool :=
  (List.finRange cs.length).all fun i =>
    (List.range L).all fun k' =>
      levelCount (.node (cs.drop i.val)) (k' + 1) ≤ levelCount cs[i] (k' + 1)

theorem dropLevelLe_iff_bool (L : ℕ) (cs : List OrdTree) :
    dropLevelLe L cs ↔ dropLevelLeBool L cs = true := by
  simp only [dropLevelLe, dropLevelLeBool, List.all_eq_true, List.mem_finRange, List.mem_range,
    forall_const, decide_eq_true_eq, Finset.mem_Icc]
  constructor
  · intro h i k' hk'
    exact h i.val i.isLt (k' + 1) ⟨by omega, by omega⟩
  · intro h i hi k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact h ⟨i, hi⟩ k' (by omega)

/-- Class `N_L` (`γ6`): hereditary level-count suffix dominance up to depth `L`. -/
def IsClassN : ℕ → OrdTree → Prop
  | 0, _ => True
  | L + 1, .node cs => cs ≠ [] ∧ allTree (IsClassN L) cs ∧ dropLevelLe L cs

/-- Decidable `Bool` counterpart of `IsClassN`. -/
def isClassNBool : ℕ → OrdTree → Bool
  | 0, _ => true
  | L + 1, .node cs =>
    !cs.isEmpty && allTreeBool (isClassNBool L) cs && dropLevelLeBool L cs

theorem isClassN_iff_bool (L : ℕ) (t : OrdTree) : IsClassN L t ↔ isClassNBool L t = true := by
  induction L generalizing t with
  | zero => simp [IsClassN, isClassNBool]
  | succ L ih =>
    cases t with | node cs =>
      have hne : cs ≠ [] ↔ (!cs.isEmpty) = true := by cases cs <;> simp
      simp only [IsClassN, isClassNBool, Bool.and_eq_true, hne, allTree_iff_bool ih,
        dropLevelLe_iff_bool]
      tauto

instance (L : ℕ) (t : OrdTree) : Decidable (IsClassN L t) :=
  decidable_of_iff (isClassNBool L t = true) (isClassN_iff_bool L t).symm

theorem leftSub_impl_embedTree {h : ℕ} {S T : OrdTree} (hle : leftSub h S T) :
    embedTree h S T := by
  induction h generalizing S T with
  | zero => trivial
  | succ h ih =>
    cases S with | node ss =>
    cases T with | node ts =>
      simp only [leftSub, embedTree] at hle ⊢
      induction ss generalizing ts with
      | nil => simp [embedList]
      | cons s ss ihs =>
        cases ts with
        | nil => exact False.elim hle
        | cons t ts =>
          exact ⟨⟨0, by simp⟩, ih hle.1, by simpa using ihs ts hle.2⟩

theorem isTD_drop {h : ℕ} {cs : List OrdTree} (htd : IsTD (h + 1) (.node cs))
    (i : ℕ) (hi : i < cs.length) :
    IsTD (h + 1) (.node (cs.drop i)) := by
  induction i generalizing cs with
  | zero => simpa using htd
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons c0 cs' =>
      cases cs' with
      | nil => simp at hi
      | cons c1 cs'' =>
        have htail : IsTD (h + 1) (.node (c1 :: cs'')) := ⟨by simp, htd.2.1.2, htd.2.2.2⟩
        simpa using ih htail (by simpa using hi)

theorem td_trunc_leftSub_head (h : ℕ) : ∀ (cs : List OrdTree),
    IsTD (h + 1) (.node cs) →
      ∀ c0 cs', cs = c0 :: cs' → leftSub h (truncTree h (.node cs)) c0 := by
  induction h with
  | zero => intro _ _ _ _ _; trivial
  | succ h ih =>
    intro cs
    induction cs with
    | nil => intro htd _ _ hcs; simp at hcs
    | cons c cs' ihcs =>
      intro htd c0 cs'' hcs
      obtain ⟨rfl, rfl⟩ : c0 = c ∧ cs'' = cs' := by cases hcs; exact ⟨rfl, rfl⟩
      have hc0_td : IsTD (h + 1) c0 := htd.2.1.1
      cases c0 with | node ds =>
        cases ds with
        | nil => exact False.elim (hc0_td.1 rfl)
        | cons d0 ds' =>
          simp only [truncTree, leftSub, List.map_cons, leftSubList]
          refine ⟨ih (d0 :: ds') hc0_td d0 ds' rfl, ?_⟩
          cases cs'' with
          | nil => simp [leftSubList]
          | cons c1 rest =>
            have htail_td : IsTD (h + 1 + 1) (.node (c1 :: rest)) :=
              ⟨by simp, htd.2.1.2, htd.2.2.2⟩
            have hleft_tail : leftSub (h + 1) (truncTree (h + 1) (.node (c1 :: rest))) c1 :=
              ihcs htail_td c1 rest rfl
            have hc1_ds' : leftSub (h + 1) c1 (.node ds') := htd.2.2.1
            have hcomb := leftSub_trans hleft_tail hc1_ds'
            simpa [truncTree, leftSub] using hcomb

/-- **γ6 Theorem F (`TD ⊆ G`)**: every `TD` `L`-tree belongs to `G_L`. -/
theorem td_subset_classG {L : ℕ} {T : OrdTree} (hT : IsTD L T) : IsClassG L T := by
  induction L generalizing T with
  | zero => trivial
  | succ L ih =>
    cases T with | node cs =>
      refine ⟨hT.1, ?_, ?_, ?_⟩
      · have hall := hT.2.1
        rw [allTree_iff_mem] at hall ⊢
        intro c hc
        exact ih (hall c hc)
      · have hall := hT.2.1
        have hadj := hT.2.2
        clear ih
        induction cs with
        | nil => simp [adjEmbed]
        | cons c0 cs' ihcs =>
          cases cs' with
          | nil => simp [adjEmbed]
          | cons c1 rest =>
            refine ⟨leftSub_impl_embedTree (leftSub_trans hadj.1 (isTD_tailTree_leftSub hall.1)),
              ihcs ⟨by simp, hall.2, hadj.2⟩ hall.2 hadj.2⟩
      · intro i hi
        have hdrop := isTD_drop hT i hi
        have hcons : cs.drop i = (cs[i]'hi) :: cs.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi]
        have hleft := td_trunc_leftSub_head L (cs.drop i) hdrop (cs[i]'hi) (cs.drop (i + 1)) hcons
        exact leftSub_impl_embedTree hleft

theorem sum_map_eraseIdx (f : OrdTree → ℕ) (ts : List OrdTree) (j : Fin ts.length) :
    (ts.map f).sum = f ts[j] + ((ts.eraseIdx j.val).map f).sum := by
  have aux : ∀ (l : List OrdTree) (i : ℕ) (hi : i < l.length),
      (l.map f).sum = f (l[i]'hi) + ((l.eraseIdx i).map f).sum := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons t ts ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih i (by simpa using hi)
        omega
  exact aux ts j.val j.isLt

theorem embedList_sum_le {h : ℕ} (k : ℕ)
    (hle : ∀ {s t : OrdTree}, embedTree h s t → levelCount s k ≤ levelCount t k) :
    ∀ ss ts, embedList (embedTree h) ss ts →
      (ss.map (fun s => levelCount s k)).sum ≤ (ts.map (fun t => levelCount t k)).sum := by
  intro ss
  induction ss with
  | nil => intro _ _; simp
  | cons s ss ih =>
    intro ts hemb
    rcases hemb with ⟨j, hst, hrest⟩
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_eraseIdx (fun t => levelCount t k) ts j]
    exact Nat.add_le_add (hle hst) (ih (ts.eraseIdx j.val) hrest)

theorem embedTree_levelCount {h : ℕ} {S T : OrdTree} (hemb : embedTree h S T) :
    ∀ k ≤ h, levelCount S k ≤ levelCount T k := by
  induction h generalizing S T with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp
  | succ h ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      cases S with | node ss =>
      cases T with | node ts =>
        simp only [levelCount_node_succ]
        exact embedList_sum_le k (fun hst => ih hst k (by omega)) ss ts hemb

/-- **γ6 Theorem F (`G ⊆ N`)**: every `G_L` tree belongs to `N_L`. -/
theorem classG_subset_classN {L : ℕ} {T : OrdTree} (hT : IsClassG L T) : IsClassN L T := by
  induction L generalizing T with
  | zero => trivial
  | succ L ih =>
    cases T with | node cs =>
      refine ⟨hT.1, ?_, ?_⟩
      · have hall := hT.2.1
        rw [allTree_iff_mem] at hall ⊢
        intro c hc
        exact ih (hall c hc)
      · intro i hi k hk
        rw [Finset.mem_Icc] at hk
        have hemb := hT.2.2.2 i hi
        have hlev := embedTree_levelCount hemb k hk.2
        rwa [levelCount_trunc hk.2] at hlev

/-- Auxiliary row builder for `mu (d + 2)` (`[mu (d+2) 0, ..., mu (d+2) n]`). -/
def muAux (prev : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let acc := muAux prev n
    let val := (List.range (n + 1)).foldl
      (fun best x => min best (acc.getD x 0 + max (prev (n + 1 - x)) (n + 1)))
      (max (prev (n + 1)) (n + 1))
    acc ++ [val]

/-- Minimum-growth recursion `μ_d(n)` (`γ6` Theorem F). -/
def mu : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => n * (n + 1) / 2
  | d + 2, n => (muAux (mu (d + 1)) n).getD n 0

theorem muAux_length (prev : ℕ → ℕ) (n : ℕ) : (muAux prev n).length = n + 1 := by
  induction n with
  | zero => simp [muAux]
  | succ n ih => simp [muAux, ih]

theorem muAux_getD_le (prev : ℕ → ℕ) : ∀ {k n : ℕ}, k ≤ n →
    (muAux prev n).getD k 0 = (muAux prev k).getD k 0 := by
  intro k n hkn
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  clear hkn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, muAux]
    have hlt : k < (muAux prev (k + d)).length := by rw [muAux_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simpa [List.getD_eq_getElem?_getD] using ih

theorem foldl_min_le_init (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun b x => min b (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min init (f a))) (min_le_left _ _)

theorem foldl_min_le_mem (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    ∀ x ∈ l, l.foldl (fun b x => min b (f x)) init ≤ f x := by
  induction l generalizing init with
  | nil => intro _ hx; simp at hx
  | cons a l ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact le_trans (foldl_min_le_init l f _) (min_le_right _ _)
    · exact ih (min init (f a)) x hmem

theorem le_foldl_min (l : List ℕ) (f : ℕ → ℕ) (init bound : ℕ)
    (hinit : bound ≤ init) (hmem : ∀ x ∈ l, bound ≤ f x) :
    bound ≤ l.foldl (fun b x => min b (f x)) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (min init (f a)) (le_min hinit (hmem a (by simp))) (fun x hx => hmem x (by simp [hx]))

theorem mu_succ_le {d n : ℕ} (hd : 2 ≤ d) :
    ∀ x ≤ n, mu d (n + 1) ≤ mu d x + max (mu (d - 1) (n + 1 - x)) (n + 1) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  intro x hx
  rw [show d' + 2 - 1 = d' + 1 by rfl]
  simp only [mu, muAux]
  have hlen : n + 1 = (muAux (mu (d' + 1)) n).length := (muAux_length _ _).symm
  rw [List.getD_eq_getElem?_getD, hlen, List.getElem?_append_right (le_refl _)]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · have hz : (muAux (mu (d' + 1)) 0).getD 0 0 = 0 := by simp [muAux]
    rw [hz, Nat.zero_add, Nat.sub_zero, ← hlen]
    exact foldl_min_le_init _ _ _
  · have hle := foldl_min_le_mem (List.range (n + 1))
      (fun y => (muAux (mu (d' + 1)) n).getD y 0 + max (mu (d' + 1) (n + 1 - y)) (n + 1))
      (max (mu (d' + 1) (n + 1)) (n + 1)) x (List.mem_range.2 (by omega))
    dsimp only at hle
    rw [muAux_getD_le _ hx, hlen] at hle
    exact hle

theorem le_mu_succ {d n bound : ℕ} (hd : 2 ≤ d)
    (hinit : bound ≤ max (mu (d - 1) (n + 1)) (n + 1))
    (hstep : ∀ x ≤ n, bound ≤ mu d x + max (mu (d - 1) (n + 1 - x)) (n + 1)) :
    bound ≤ mu d (n + 1) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [show d' + 2 - 1 = d' + 1 by rfl] at hinit hstep
  simp only [mu, muAux] at hinit hstep ⊢
  have hlen : n + 1 = (muAux (mu (d' + 1)) n).length := (muAux_length _ _).symm
  rw [List.getD_eq_getElem?_getD, hlen, List.getElem?_append_right (le_refl _)]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ← hlen]
  apply le_foldl_min _ _ _ _ hinit
  intro x hx
  rw [List.mem_range] at hx
  rw [muAux_getD_le _ (by omega : x ≤ n)]
  exact hstep x (by omega)

theorem isClassN_pos_levelCount {L j : ℕ} (hj : j ≤ L) {T : OrdTree} (hN : IsClassN L T) :
    1 ≤ levelCount T j := by
  induction j generalizing L T with
  | zero => simp
  | succ j ih =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    cases T with | node cs =>
      cases cs with
      | nil => exact False.elim (hN.1 rfl)
      | cons c0 cs' =>
        simp only [levelCount_node_succ, List.map_cons, List.sum_cons]
        have h1 := ih (by omega : j ≤ L') hN.2.1.1
        omega

theorem isClassN_tail {L : ℕ} {c0 : OrdTree} {cs' : List OrdTree}
    (hN : IsClassN (L + 1) (.node (c0 :: cs'))) (hne : cs' ≠ []) :
    IsClassN (L + 1) (.node cs') := by
  refine ⟨hne, hN.2.1.2, ?_⟩
  intro i hi k hk
  have horig := hN.2.2 (i + 1) (Nat.succ_lt_succ hi) k hk
  simpa using horig

/-- **γ6 Theorem F (reduction `F`)**: any `N_L` tree obeys `μ_d(σ_d(T)) ≤ σ_{d+1}(T)`. -/
theorem reduction_F {L d : ℕ} {T : OrdTree} (hN : IsClassN L T) (hd1 : 1 ≤ d) (hdL : d + 1 ≤ L) :
    mu d (levelCount T d) ≤ levelCount T (d + 1) := by
  induction d, hd1 using Nat.le_induction generalizing L T with
  | base =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    cases T with | node cs =>
      have hlen1 : levelCount (.node cs) 1 = cs.length := by
        simp only [levelCount_node_succ, levelCount_zero, sum_map_one]
      rw [hlen1, mu]
      have h1_le : 1 ≤ L' := by omega
      have hrooms : ∀ j (hj : j < cs.length), cs.length - j ≤ levelCount (cs[j]'hj) 1 := by
        intro j hj
        have hdrop := hN.2.2 j hj 1 (Finset.mem_Icc.2 ⟨le_refl 1, h1_le⟩)
        have hlen_drop : levelCount (.node (cs.drop j)) 1 = cs.length - j := by
          simp only [levelCount_node_succ, levelCount_zero, sum_map_one, List.length_drop]
        rwa [hlen_drop] at hdrop
      have hsum_rooms : ∑ j ∈ range cs.length, (cs.length - j) ≤ levelCount (.node cs) 2 := by
        have h1 : ∑ j ∈ range cs.length, (cs.length - j) ≤
            ∑ j ∈ range cs.length,
              if hj : j < cs.length then levelCount (cs[j]'hj) 1 else 0 :=
          Finset.sum_le_sum fun j hj => by
            rw [dif_pos (Finset.mem_range.1 hj)]
            exact hrooms j (Finset.mem_range.1 hj)
        have h2 : ∑ j ∈ range cs.length,
            (if hj : j < cs.length then levelCount (cs[j]'hj) 1 else 0) =
            levelCount (.node cs) 2 := by
          clear h1 hrooms hN h1_le hdL hlen1
          induction cs with
          | nil => simp [levelCount_node_succ]
          | cons c cs ih =>
            simp only [List.length_cons]
            rw [Finset.sum_range_succ']
            simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
              Nat.succ_lt_succ_iff, List.getElem_cons_succ, levelCount_node_succ,
              List.map_cons, List.sum_cons]
            rw [ih, levelCount_node_succ]
            omega
        omega
      rw [sum_range_sub, Nat.choose_two_right, Nat.add_sub_cancel] at hsum_rooms
      have hcomm : (cs.length + 1) * cs.length = cs.length * (cs.length + 1) := Nat.mul_comm _ _
      rw [show (1 : ℕ) + 1 = 2 by rfl]
      omega
  | succ d hd1 ih =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    cases T with | node cs =>
      induction cs with
      | nil => exact False.elim (hN.1 rfl)
      | cons c0 cs' ihcs =>
        have hc0_N : IsClassN L' c0 := hN.2.1.1
        have hc0_ih := ih hc0_N (by omega : d + 1 ≤ L')
        have hdrop0 := hN.2.2 0 (by simp) (d + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        simp only [List.drop_zero, List.getElem_cons_zero] at hdrop0
        cases cs' with
        | nil =>
          have hpos : 1 ≤ levelCount c0 d := isClassN_pos_levelCount (by omega : d ≤ L') hc0_N
          obtain ⟨m, hm⟩ : ∃ m, levelCount (.node [c0]) (d + 1) = m + 1 :=
            ⟨levelCount c0 d - 1, by simp [levelCount_node_succ]; omega⟩
          rw [hm]
          have hmu0 := mu_succ_le (d := d + 1) (n := m) (by omega) 0 (Nat.zero_le _)
          have hm0 : mu (d + 1) 0 = 0 := by
            obtain ⟨d'', rfl⟩ : ∃ d'', d = d'' + 1 := ⟨d - 1, by omega⟩
            simp [mu, muAux]
          rw [hm0, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, ← hm] at hmu0
          have hlev1 : levelCount (.node [c0]) (d + 1) = levelCount c0 d := by
            simp [levelCount_node_succ]
          have hlev2 : levelCount (.node [c0]) (d + 2) = levelCount c0 (d + 1) := by
            simp [levelCount_node_succ]
          rw [hlev1] at hdrop0 hmu0
          rw [← hm, hlev1, hlev2]
          exact le_trans hmu0 (max_le (by simpa [Nat.add_sub_cancel] using hc0_ih) hdrop0)
        | cons c1 rest =>
          have htail_N := isClassN_tail hN (by simp : c1 :: rest ≠ [])
          have htail_ih := ihcs htail_N
          set x := levelCount (.node (c1 :: rest)) (d + 1)
          set y := levelCount c0 d
          have hx_pos : 1 ≤ x := isClassN_pos_levelCount (by omega : d + 1 ≤ L' + 1) htail_N
          have hy_pos : 1 ≤ y := isClassN_pos_levelCount (by omega : d ≤ L') hc0_N
          have hsum_d : levelCount (.node (c0 :: c1 :: rest)) (d + 1) = x + y := by
            simp [levelCount_node_succ, x, y, add_comm]
          have hsum_d1 : levelCount (.node (c0 :: c1 :: rest)) (d + 2) =
              levelCount (.node (c1 :: rest)) (d + 2) + levelCount c0 (d + 1) := by
            simp [levelCount_node_succ, add_comm]
          rw [hsum_d] at hdrop0 ⊢
          obtain ⟨m, hm⟩ : ∃ m, x + y = m + 1 := ⟨x + y - 1, by omega⟩
          rw [hm]
          have hmu_le := mu_succ_le (d := d + 1) (n := m) (by omega) x (by omega)
          rw [← hm, show x + y - x = y by omega, Nat.add_sub_cancel] at hmu_le
          rw [← hm, hsum_d1]
          exact le_trans hmu_le (Nat.add_le_add htail_ih (max_le hc0_ih hdrop0))

theorem mu_eq_Phi {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : mu d n = Macaulay.Phi d n := by
  induction d, hd using Nat.le_induction generalizing n with
  | base =>
    have hch := Macaulay.Phi_choose (le_refl 1) n
    rw [Nat.choose_one_right, Macaulay.Phi_one] at hch
    rw [mu, Macaulay.Phi_one, hch, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  | succ d hd ih =>
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        simp [mu, muAux, Macaulay.Phi_zero_right]
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        apply le_antisymm
        · set L := Macaulay.Lmax (d + 1) (n' + 1)
          have hL_pos : 1 ≤ L := by
            apply Macaulay.le_Lmax (by omega : 2 ≤ d + 1)
            have h1 := Macaulay.Phi_choose hd d
            simp only [Nat.choose_self] at h1
            rw [Nat.add_sub_cancel, h1]
            omega
          have hL_le : L ≤ n' + 1 := Macaulay.Lmax_le (d + 1) (n' + 1)
          set x := n' + 1 - L
          have hx_le : x ≤ n' := by omega
          have hmu := mu_succ_le (d := d + 1) (n := n') (by omega) x hx_le
          rw [Nat.add_sub_cancel, show n' + 1 - x = L by omega] at hmu
          have hPhi_L := Macaulay.Phi_Lmax_le (by omega : 2 ≤ d + 1) (n' + 1)
          rw [Nat.add_sub_cancel] at hPhi_L
          have hPhi_fix := Macaulay.Phi_fixed (by omega : 2 ≤ d + 1) hn
          rw [ih L, ihn x (by omega), max_eq_right hPhi_L] at hmu
          change Macaulay.Phi (d + 1) (n' + 1) = n' + 1 + Macaulay.Phi (d + 1) x at hPhi_fix
          omega
        · apply le_mu_succ (d := d + 1) (n := n') (by omega)
          · have hpeel := MacaulayDeficits.phi_subadditive_peel (by omega : 2 ≤ d + 1) 0 (n' + 1)
            rw [Nat.zero_add, Macaulay.Phi_zero_right, Nat.zero_add, Nat.add_sub_cancel,
              ← ih (n' + 1)] at hpeel
            exact hpeel
          · intro x hx
            have hpeel :=
              MacaulayDeficits.phi_subadditive_peel (by omega : 2 ≤ d + 1) x (n' + 1 - x)
            have hxy : x + (n' + 1 - x) = n' + 1 := by omega
            rw [hxy, Nat.add_sub_cancel, ← ih (n' + 1 - x), ← ihn x (by omega)] at hpeel
            exact hpeel

/-- All trees in `N_L` satisfy `Macaulay.Phi d` and `Macaulay.up d` growth (`d + 1 ≤ L`). -/
theorem classN_growth {L d : ℕ} {T : OrdTree} (hN : IsClassN L T)
    (hd1 : 1 ≤ d) (hdL : d + 1 ≤ L) :
    Macaulay.Phi d (levelCount T d) ≤ levelCount T (d + 1) ∧
      Macaulay.up d (levelCount T d) ≤ levelCount T (d + 1) := by
  have h1 := reduction_F hN hd1 hdL
  rw [mu_eq_Phi hd1] at h1
  exact ⟨h1, (Macaulay.up_le_Phi hd1 _).trans h1⟩

/-- Helper star tree `.node (replicate m leaf)`. -/
def leafStar (m : ℕ) : OrdTree := .node (List.replicate m (.node []))

/-- Concrete `TD` depth-3 witness `I4` with level counts `[1, 3, 8, 23]`. -/
def witnessI4 : OrdTree :=
  .node [
    .node [leafStar 5, leafStar 4, leafStar 3, leafStar 2, leafStar 1],
    .node [leafStar 4, leafStar 3],
    .node [leafStar 1]
  ]

/-- Full binary tree of height `h` (`fullBinary 3 ∈ G_3 \ TD_3`). -/
def fullBinary : ℕ → OrdTree
  | 0 => .node []
  | h + 1 => .node [fullBinary h, fullBinary h]

/-- Depth-3 witness `[4, 3]` vs `[3, 2, 1]` separating `N_3 \ G_3`. -/
def witnessNnotG : OrdTree :=
  .node [
    .node [leafStar 4, leafStar 3],
    .node [leafStar 3, leafStar 2, leafStar 1]
  ]

theorem strict_hierarchy_witnesses :
    (IsClassG 3 (fullBinary 3) ∧ ¬ IsTD 3 (fullBinary 3)) ∧
    (IsClassN 3 witnessNnotG ∧ ¬ IsClassG 3 witnessNnotG) := by
  decide

/-! ### Anti-vacuity sanity checks (`rfl` / `decide`) -/

/-- `I4` has level counts `[1, 3, 8, 23]` and is `IsTD 3`. -/
example : [0, 1, 2, 3].map (levelCount witnessI4) = [1, 3, 8, 23] ∧ IsTD 3 witnessI4 := by decide

/-- Minimum growth `mu 3 8 = 13` agrees with `Macaulay.Phi 3 8 = 13`. -/
example : mu 3 8 = 13 ∧ Macaulay.Phi 3 8 = 13 := by decide

end TailDom
end CbsLean







