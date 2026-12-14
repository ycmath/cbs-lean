import CbsLean.OpenProb1

/-!
# Macaulay Open Problem 1 (`CBS-O04`): Sharp Linear Cutoff and Asymptotic Excess Laws

This module extends `CbsLean.OpenProb1` with:

* **Part 3 (Theorem B2):** Sharp linear optimality cutoff `max (2 * D + 2) (3 * D - 6)` for
  `W_{D,n}` (`top_minus_two_optimal_linear`, `top_minus_two_exact_linear`) via weighted deletion,
  endgame offset forcing, four-regime plateau elimination, and closed-form climb/cap bounds.
* **Part 2 (Theorem A & Exact Leading Constants):** Exact `Θ_D(n^{D-1})` band-maximum excess
  (`theorem_A_lower`, `theorem_A_upper`, `theorem_A_band_asymptotic`) and exact leading constants
  `1 / 32`, `1 / 384`, and `1 / 48` (`delta3_z_limit_1_32`, `delta4_z_limit_1_384`,
  `delta4_tilde_z_limit_1_48`).
-/

open Finset
open scoped BigOperators

namespace CbsLean
namespace OpenProb1Asymp

open CbsLean.OpenProb1
open CbsLean.Macaulay hiding Phi Lmax

/-! ### Part 3: Sharp Linear Cutoff `max (2 * D + 2) (3 * D - 6)` (Theorem B2) -/

private theorem asymp_getElem!_pos (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l[i]! = l[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem asymp_choose_absorption (a k : ℕ) :
    (k + 1) * Nat.choose (a + 1) (k + 1) = (a + 1) * Nat.choose a k := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ a ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hp1 : Nat.choose (a + 2) (k + 2) =
          Nat.choose (a + 1) (k + 1) + Nat.choose (a + 1) (k + 2) :=
        Nat.choose_succ_succ (a + 1) (k + 1)
      have hp0 : Nat.choose (a + 1) (k + 1) = Nat.choose a k + Nat.choose a (k + 1) :=
        Nat.choose_succ_succ a k
      have ih1 := ih k
      have ih2 := ih (k + 1)
      have hmul : (k + 2) * (Nat.choose (a + 1) (k + 1) + Nat.choose (a + 1) (k + 2)) =
          (a + 2) * Nat.choose (a + 1) (k + 1) := by nlinarith
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, hp1] using hmul

private theorem asymp_N_binom_two_mul (n : ℕ) : 2 * N_binom 2 n = n * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := asymp_choose_absorption n 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two n] at h
    linarith

private theorem asymp_N_binom_three_mul (n : ℕ) :
    6 * N_binom 3 n = n * (n + 1) * (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := asymp_choose_absorption (n + 1) 2
    have h2 := asymp_N_binom_two_mul n
    rw [show (2 : ℕ) + 1 = 3 by rfl, ← N_binom_two n, N_binom_eq_choose (by omega : 1 ≤ 3)] at *
    rw [show n + 3 - 1 = n + 2 by omega]
    nlinarith

private theorem asymp_sum_N_binom_Icc {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, N_binom D k = N_binom (D + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, N_binom_succ_n hD, Nat.add_comm]

private theorem asymp_sum_Icc_two (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  have h := asymp_sum_N_binom_Icc (D := 1) le_rfl n
  simp only [N_binom_one_left] at h
  rw [h, asymp_N_binom_two_mul]

private theorem asymp_up_le_id {D c : ℕ} (hD : 1 ≤ D) (hc : c ≤ D) :
    Macaulay.up D c = c := by
  rw [← Macaulay.kk_add_self hD c,
    CbsLean.MacaulayDeficits.kk_eq_zero_of_le (by omega) hc, Nat.zero_add]

private theorem asymp_up_D_add_one {D : ℕ} (hD : 3 ≤ D) :
    Macaulay.up (D - 1) (D + 1) = D + 2 := by
  have hlt : 1 < Nat.choose D (D - 2) := by
    rw [← Nat.choose_symm (by omega : D - 2 ≤ D), show D - (D - 2) = 2 by omega]
    have h2 : 2 * Nat.choose D 2 = D * (D - 1) := by
      have ha := asymp_choose_absorption (D - 1) 1
      rw [show D - 1 + 1 = D by omega, Nat.choose_one_right,
        show (1 : ℕ) + 1 = 2 by rfl] at ha
      linarith
    have h6 : 6 ≤ D * (D - 1) := by
      set r := D - 3
      have hDeq : D = r + 3 := by omega
      rw [hDeq, show r + 3 - 1 = r + 2 by omega]
      nlinarith
    omega
  have hs := Macaulay.up_split (D := D - 2) (a := D) (r := 1) hlt
  rw [show D - 2 + 1 = D - 1 by omega, show D - 2 + 2 = D by omega,
    ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
    Nat.choose_one_right, ← Nat.choose_symm (by omega : D ≤ D + 1),
    show D + 1 - D = 1 by omega, Nat.choose_one_right] at hs
  rw [hs, asymp_up_le_id (by omega : 1 ≤ D - 2) (by omega : 1 ≤ D - 2)]

private theorem asymp_Phi_N_sub_le {D n c : ℕ} (hD2 : 2 ≤ D) (hn : 1 ≤ n)
    (hc : c < N_binom (D - 1) n) :
    Macaulay.Phi D (N_binom D n - c) + Macaulay.up (D - 1) c = N_binom (D + 1) n := by
  have hp := N_binom_pascal (j := D - 1) (n := n) (by omega) hn
  rw [show D - 1 + 1 = D by omega] at hp
  have h1 : Nat.choose (n + D - 1 - 1) D < N_binom D n - c := by
    rw [show n + D - 1 - 1 = (n - 1) + D - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ D) (n - 1)]
    omega
  have h2 : N_binom D n - c ≤ Nat.choose (n + D - 1) D := by
    rw [← N_binom_eq_choose (by omega : 1 ≤ D) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band hD2 (b := n + D - 1) (x := N_binom D n - c)
    (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + D - 1) D - (N_binom D n - c) = c := by
    rw [← N_binom_eq_choose (by omega : 1 ≤ D) n]
    omega
  rw [hdiff, show n + D - 1 + 1 = n + (D + 1) - 1 by omega,
    ← N_binom_eq_choose (by omega : 1 ≤ D + 1) n] at hb
  exact hb

private theorem asymp_N_binom_D_sub_one_two {D : ℕ} (hD2 : 2 ≤ D) :
    N_binom (D - 1) 2 = D := by
  rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
    ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
    Nat.choose_one_right]

private theorem asymp_N_binom_D_sub_one_three {D : ℕ} (hD2 : 2 ≤ D) :
    2 * N_binom (D - 1) 3 = D * (D + 1) := by
  rw [N_binom_eq_choose (by omega), show 3 + (D - 1) - 1 = D + 1 by omega,
    ← Nat.choose_symm (by omega : D - 1 ≤ D + 1), show D + 1 - (D - 1) = 2 by omega,
    ← N_binom_two D, asymp_N_binom_two_mul]

private theorem asymp_N_binom_D_sub_one_four {D : ℕ} (hD2 : 2 ≤ D) :
    6 * N_binom (D - 1) 4 = D * (D + 1) * (D + 2) := by
  have h3D : N_binom 3 D = Nat.choose (D + 2) 3 := by
    rw [N_binom_eq_choose (by omega), show D + 3 - 1 = D + 2 by omega]
  rw [N_binom_eq_choose (by omega), show 4 + (D - 1) - 1 = D + 2 by omega,
    ← Nat.choose_symm (by omega : D - 1 ≤ D + 2), show D + 2 - (D - 1) = 3 by omega,
    ← h3D, asymp_N_binom_three_mul]

private theorem asymp_five_mul_le_N4 {D : ℕ} (hD4 : 4 ≤ D) :
    5 * D ≤ N_binom (D - 1) 4 := by
  have h := asymp_N_binom_D_sub_one_four (by omega : 2 ≤ D)
  have h12 : 30 ≤ (D + 1) * (D + 2) := by nlinarith
  have h30 : 30 * D ≤ D * ((D + 1) * (D + 2)) := by nlinarith
  linarith

private theorem asymp_two_le_N_binom {D n : ℕ} (hD2 : 2 ≤ D) (hn2 : 2 ≤ n) :
    2 ≤ N_binom D n := by
  have h1 := N_binom_mono D hn2
  have h2 := asymp_N_binom_D_sub_one_two (D := D + 1) (by omega)
  rw [Nat.add_sub_cancel] at h2
  omega

private theorem asymp_two_mul_add_one_lt_N3 {D : ℕ} (hD4 : 4 ≤ D) :
    2 * D + 1 < N_binom (D - 1) 3 := by
  have h := asymp_N_binom_D_sub_one_three (by omega : 2 ≤ D)
  nlinarith

private def asympBinSum (w : EntryWord) (i : ℕ) : ℕ :=
  ∑ t ∈ (Finset.range w.length).filter (fun t => w[t]! = 2), N_binom (i - 1) (w.length - t)

private theorem asymp_binSum_succ_one (w : EntryWord) {i : ℕ} (hi : 1 ≤ i) :
    asympBinSum (w ++ [1]) i =
      if i = 1 then asympBinSum w 1
      else asympBinSum w i + asympBinSum (w ++ [1]) (i - 1) := by
  unfold asympBinSum
  have hlen : (w ++ [1]).length = w.length + 1 := by simp
  have hfilt : (Finset.range (w ++ [1]).length).filter (fun t => (w ++ [1])[t]! = 2) =
      (Finset.range w.length).filter (fun t => w[t]! = 2) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, hlen]
    constructor
    · rintro ⟨ht, hval⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · have he1 : (w ++ [1])[t]! = w[t]! := by
          rw [asymp_getElem!_pos (w ++ [1]) t (by simp; omega),
            List.getElem_append_left hlt, asymp_getElem!_pos w t hlt]
        exact ⟨hlt, he1 ▸ hval⟩
      · have he2 : (w ++ [1])[w.length]! = 1 := by
          rw [asymp_getElem!_pos (w ++ [1]) w.length (by simp), List.getElem_append_right le_rfl]
          simp
        omega
    · rintro ⟨ht, hval⟩
      have he1 : (w ++ [1])[t]! = w[t]! := by
        rw [asymp_getElem!_pos (w ++ [1]) t (by simp; omega),
          List.getElem_append_left ht, asymp_getElem!_pos w t ht]
      exact ⟨by omega, he1 ▸ hval⟩
  rw [hfilt]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [if_pos rfl]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    rw [show (1 : ℕ) - 1 = 0 by rfl, N_binom_zero_left (by omega), N_binom_zero_left (by omega)]
  · rw [if_neg (by omega), hlen, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
    · rw [show (2 : ℕ) - 1 = 1 by rfl, show (1 : ℕ) - 1 = 0 by rfl,
        N_binom_one_left, N_binom_one_left, N_binom_zero_left (by omega)]
      omega
    · have hp := N_binom_succ_n (j := i - 2) (n := w.length - t) (by omega)
      rw [show i - 2 + 1 = i - 1 by omega,
        show w.length - t + 1 = w.length + 1 - t by omega] at hp
      rw [show i - 1 - 1 = i - 2 by omega]
      exact hp

private theorem asymp_binSum_succ_two (w : EntryWord) {i : ℕ} (hi : 1 ≤ i) :
    asympBinSum (w ++ [2]) i =
      if i = 1 then asympBinSum w 1 + 1
      else asympBinSum w i + asympBinSum (w ++ [2]) (i - 1) := by
  unfold asympBinSum
  have hlen : (w ++ [2]).length = w.length + 1 := by simp
  have hfilt : (Finset.range (w ++ [2]).length).filter (fun t => (w ++ [2])[t]! = 2) =
      insert w.length ((Finset.range w.length).filter (fun t => w[t]! = 2)) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hlen]
    constructor
    · rintro ⟨ht, hval⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · right
        have he1 : (w ++ [2])[t]! = w[t]! := by
          rw [asymp_getElem!_pos (w ++ [2]) t (by simp; omega),
            List.getElem_append_left hlt, asymp_getElem!_pos w t hlt]
        exact ⟨hlt, he1 ▸ hval⟩
      · left; rfl
    · rintro (rfl | ⟨ht, hval⟩)
      · refine ⟨by omega, ?_⟩
        rw [asymp_getElem!_pos (w ++ [2]) w.length (by simp), List.getElem_append_right le_rfl]
        simp
      · refine ⟨by omega, ?_⟩
        rw [asymp_getElem!_pos (w ++ [2]) t (by simp; omega),
          List.getElem_append_left ht, asymp_getElem!_pos w t ht] at *
        exact hval
  have hnot : w.length ∉ (Finset.range w.length).filter (fun t => w[t]! = 2) := fun h => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
  rw [hfilt, Finset.sum_insert hnot]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [if_pos rfl, show (1 : ℕ) - 1 = 0 by rfl, hlen, show w.length + 1 - w.length = 1 by omega,
      N_binom_zero_left le_rfl]
    have hs : ∑ t ∈ (Finset.range w.length).filter (fun t => w[t]! = 2),
          N_binom 0 (w.length + 1 - t) =
        ∑ t ∈ (Finset.range w.length).filter (fun t => w[t]! = 2),
          N_binom 0 (w.length - t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      rw [N_binom_zero_left (by omega), N_binom_zero_left (by omega)]
    rw [hs]; omega
  · rw [if_neg (by omega), Finset.sum_insert hnot, hlen, show w.length + 1 - w.length = 1 by omega,
      N_binom_one_right, N_binom_one_right]
    have hsum_eq : ∑ t ∈ (Finset.range w.length).filter (fun t => w[t]! = 2),
          N_binom (i - 1) (w.length + 1 - t) =
        ∑ t ∈ (Finset.range w.length).filter (fun t => w[t]! = 2),
          (N_binom (i - 1) (w.length - t) + N_binom (i - 2) (w.length + 1 - t)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
      · rw [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
          N_binom_one_left, N_binom_one_left, N_binom_zero_left (by omega)]
        omega
      · have hp := N_binom_succ_n (j := i - 2) (n := w.length - t) (by omega)
        rw [show i - 2 + 1 = i - 1 by omega,
          show w.length - t + 1 = w.length + 1 - t by omega] at hp
        exact hp
    rw [hsum_eq, Finset.sum_add_distrib, show i - 1 - 1 = i - 2 by omega]
    omega

private theorem asymp_evalFun_binary_exact {w : EntryWord} (hw : ∀ g ∈ w, g = 1 ∨ g = 2) :
    ∀ i, 1 ≤ i → evalFun w i + asympBinSum w i = N_binom i w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i hi
    simp [asympBinSum, evalFun_nil, Nat.ne_of_gt hi]
  | append_singleton w g ih =>
    have hw_sub : ∀ x ∈ w, x = 1 ∨ x = 2 := fun x hx => hw x (List.mem_append_left _ hx)
    have hg : g = 1 ∨ g = 2 := hw g (by simp)
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      rw [List.length_append, List.length_singleton, N_binom_one_left]
      rcases hg with rfl | rfl
      · have hs := evalFun_succ w 1 0
        rw [if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl] at hs
        have hb := asymp_binSum_succ_one w le_rfl
        rw [if_pos rfl] at hb
        have h1 := ih hw_sub 1 le_rfl
        rw [N_binom_one_left] at h1
        omega
      · have hs := evalFun_succ w 2 0
        rw [if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl] at hs
        have hb := asymp_binSum_succ_two w le_rfl
        rw [if_pos rfl] at hb
        have h1 := ih hw_sub 1 le_rfl
        rw [N_binom_one_left] at h1
        omega
    | succ i hi ihi =>
      have hp := N_binom_succ_n (j := i) (n := w.length) hi
      rcases hg with rfl | rfl
      · have hs := evalFun_succ w 1 i
        rw [if_neg (by omega)] at hs
        have hb := asymp_binSum_succ_one w (by omega : 1 ≤ i + 1)
        rw [if_neg (by omega), show i + 1 - 1 = i by rfl] at hb
        have h2 := ih hw_sub (i + 1) (by omega)
        rw [List.length_append, List.length_singleton] at ihi ⊢
        omega
      · have hs := evalFun_succ w 2 i
        rw [if_neg (by omega)] at hs
        have hb := asymp_binSum_succ_two w (by omega : 1 ≤ i + 1)
        rw [if_neg (by omega), show i + 1 - 1 = i by rfl] at hb
        have h2 := ih hw_sub (i + 1) (by omega)
        rw [List.length_append, List.length_singleton] at ihi ⊢
        omega

private theorem asymp_evalFun_singleThree_one {b m : ℕ} (_ : 1 ≤ b) :
    evalFun (List.replicate b 1 ++ [3] ++ List.replicate m 1) 1 = b + m := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
    rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one b 1 le_rfl, N_binom_one_left]
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, evalFun_succ, if_neg (by omega),
      evalFun_zero, ih]
    omega

private theorem asymp_evalFun_singleThree_eq {b m i : ℕ} (hb : 1 ≤ b) (hi : 2 ≤ i) :
    evalFun (List.replicate b 1 ++ [3] ++ List.replicate m 1) i +
      N_binom (i - 1) (m + 1) + b * N_binom (i - 2) (m + 1) = N_binom i (b + 1 + m) := by
  induction m generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero, Nat.zero_add, N_binom_one_right]
    have h := evalFun_lastThree hb hi
    omega
  | succ m ihm =>
    have hsp : List.replicate b 1 ++ [3] ++ List.replicate (m + 1) 1 =
        (List.replicate b 1 ++ [3] ++ List.replicate m 1) ++ [1] := by
      rw [List.replicate_succ', ← List.append_assoc]
    rw [hsp]
    set w₀ := List.replicate b 1 ++ [3] ++ List.replicate m 1
    induction i, hi using Nat.le_induction with
    | base =>
      have h1_eval : evalFun (w₀ ++ [1]) 1 = b + (m + 1) := by
        dsimp only [w₀]
        rw [← hsp, asymp_evalFun_singleThree_one hb]
      have hs := evalFun_succ w₀ 1 1
      rw [if_neg (by omega), show (1 : ℕ) + 1 = 2 by rfl, h1_eval] at hs
      rw [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
        N_binom_one_left, N_binom_zero_left (by omega)]
      have h1 := ihm (i := 2) le_rfl
      change evalFun w₀ 2 + N_binom (2 - 1) (m + 1) + b * N_binom (2 - 2) (m + 1) =
        N_binom 2 (b + 1 + m) at h1
      rw [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
        N_binom_one_left, N_binom_zero_left (by omega)] at h1
      have hp := N_binom_succ_n (j := 1) (n := b + 1 + m) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
      rw [show b + 1 + (m + 1) = (b + 1 + m) + 1 by omega]
      omega
    | succ i hi ihi =>
      have hs := evalFun_succ w₀ 1 i
      rw [if_neg (by omega)] at hs
      rw [show i + 1 - 1 = i by rfl, show i + 1 - 2 = i - 1 by rfl]
      have h1 := ihm (i := i + 1) (by omega)
      change evalFun w₀ (i + 1) + N_binom (i + 1 - 1) (m + 1) + b * N_binom (i + 1 - 2) (m + 1) =
        N_binom (i + 1) (b + 1 + m) at h1
      rw [show i + 1 - 1 = i by rfl, show i + 1 - 2 = i - 1 by rfl] at h1
      have hp_i := N_binom_succ_n (by omega : 1 ≤ i) (n := b + 1 + m)
      have hp_1 := N_binom_succ_n (j := i - 1) (n := m + 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hp_1
      have hp_2 : N_binom (i - 1) (m + 1 + 1) =
          N_binom (i - 1) (m + 1) + N_binom (i - 2) (m + 1 + 1) := by
        rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
        · rw [N_binom_one_left, N_binom_one_left, N_binom_zero_left (by omega)]
        · have hp := N_binom_succ_n (j := i - 2) (n := m + 1) (by omega)
          rwa [show i - 2 + 1 = i - 1 by omega] at hp
      have hmul_b : b * N_binom (i - 1) (m + 1 + 1) =
          b * N_binom (i - 1) (m + 1) + b * N_binom (i - 2) (m + 1 + 1) := by
        rw [hp_2, Nat.mul_add]
      rw [show b + 1 + (m + 1) = (b + 1 + m) + 1 by omega] at ihi ⊢
      omega

private theorem asymp_forall₂_of_getElem {w₁ w₂ : EntryWord} (hlen : w₁.length = w₂.length)
    (hle : ∀ i (h1 : i < w₁.length) (h2 : i < w₂.length), w₁[i] ≤ w₂[i]) :
    List.Forall₂ (· ≤ ·) w₁ w₂ := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => exact List.Forall₂.nil | cons => simp at hlen
  | cons a u ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b v =>
      refine List.Forall₂.cons (hle 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i h1 h2 => ?_)
      simpa using hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

/-- Single-`3` complement lower bound: any entry `≥ 3` in a length-`n` valid word (`D ≥ 4`)
forces complement `N_D(n) - evalFun u D ≥ n`, strictly if non-terminal (`ℓ ≥ 2`). -/
theorem single_three_complement_ge {D : ℕ} (hD4 : 4 ≤ D) {u : EntryWord} (hu : ValidWord D u)
    {t : ℕ} (ht : t < u.length) (h3 : 3 ≤ u[t]) :
    u.length ≤ N_binom D u.length - evalFun u D ∧
      (t < u.length - 1 → u.length < N_binom D u.length - evalFun u D) := by
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · cases u with
      | nil => simp at ht
      | cons hd tl =>
        simp only [ValidWord, List.head?_cons, Option.some.injEq] at hu
        obtain ⟨rfl, _⟩ := hu
        simp at h3
    · exact hpos
  let m := u.length - 1 - t
  let u₀ := List.replicate t 1 ++ [3] ++ List.replicate m 1
  have hu₀_len : u₀.length = u.length := by simp [u₀, m]; omega
  have hfa : List.Forall₂ (· ≤ ·) u₀ u := by
    refine asymp_forall₂_of_getElem hu₀_len fun idx h1 h2 => ?_
    rcases lt_trichotomy idx t with hlt | rfl | hgt
    · have hval : u₀[idx] = 1 := by
        dsimp only [u₀]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hval]
      exact (hu.2 u[idx] (List.getElem_mem h2)).1
    · have hval : u₀[idx] = 3 := by
        dsimp only [u₀]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      rw [hval]
      exact h3
    · have hval : u₀[idx] = 1 := by
        dsimp only [u₀]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rw [hval]
      exact (hu.2 u[idx] (List.getElem_mem h2)).1
  have hle := evalFun_le_of_forall₂ hfa D
  dsimp only [u₀] at hle
  have h3eq := asymp_evalFun_singleThree_eq (b := t) (m := m) (i := D) ht1 (by omega)
  rw [show t + 1 + m = u.length by omega] at h3eq
  have hN1 : m + 1 ≤ N_binom (D - 1) (m + 1) := by
    induction m with
    | zero => simp
    | succ m' ih =>
      have hp := N_binom_succ_n (j := D - 2) (n := m' + 1) (by omega)
      rw [show D - 2 + 1 = D - 1 by omega] at hp
      have hpos := N_binom_pos (by omega : 1 ≤ m' + 1 + 1) (j := D - 2)
      omega
  have hN2 : 1 ≤ N_binom (D - 2) (m + 1) := N_binom_pos (by omega)
  have hge1 : u.length ≤ N_binom (D - 1) (m + 1) + t * N_binom (D - 2) (m + 1) := by
    have hmul : t ≤ t * N_binom (D - 2) (m + 1) := Nat.le_mul_of_pos_right t hN2
    omega
  refine ⟨by omega, fun hnt => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hN2_ge3 : 3 ≤ N_binom (D - 2) (m + 1) := by
    have hm := N_binom_mono (D - 2) (by omega : 2 ≤ m + 1)
    have h2 : N_binom (D - 2) 2 = D - 1 := asymp_N_binom_D_sub_one_two (by omega : 2 ≤ D - 1)
    omega
  have hmul : t + 1 ≤ t * N_binom (D - 2) (m + 1) := by nlinarith
  omega

/-- Binary complement additive weight formula for `{1, 2}` words of length `n`. -/
theorem binary_complement_subset_eq {D : ℕ} (hD1 : 1 ≤ D) {u : EntryWord} (hu : ValidWord D u)
    (hbin : ∀ g ∈ u, g = 1 ∨ g = 2) :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ u.length - 1) ∧
      evalFun u D + ∑ ℓ ∈ S, N_binom (D - 1) ℓ = N_binom D u.length := by
  let idxSet := (Finset.range u.length).filter (fun t => u[t]! = 2)
  let S := idxSet.image (fun t => u.length - t)
  refine ⟨S, fun ℓ hℓ => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hℓ
    have hflt := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp hflt.1
    have ht_ne0 : t ≠ 0 := by
      rintro rfl
      cases u with
      | nil => simp at hlt
      | cons hd tl =>
        simp only [ValidWord, List.head?_cons, Option.some.injEq] at hu
        obtain ⟨rfl, _⟩ := hu
        have h0 := asymp_getElem!_pos (1 :: tl) 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have := hflt.2
        omega
    omega
  · have hex := asymp_evalFun_binary_exact hbin D hD1
    have hsum_eq : asympBinSum u D = ∑ ℓ ∈ S, N_binom (D - 1) ℓ := by
      unfold asympBinSum
      rw [Finset.sum_image]
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
      dsimp only at heq
      omega
    rwa [← hsum_eq]

/-- Small complement classification for length-`n` words (`c < n`, `c ≤ 2D + 1`, `D ≥ 4`):
only `{0, 1, D, D + 1}` are achievable. -/
theorem length_n_small_complement_cases {D : ℕ} (hD4 : 4 ≤ D) {u : EntryWord}
    (hu : ValidWord D u) (hcn : N_binom D u.length - evalFun u D < u.length)
    (hc2D : N_binom D u.length - evalFun u D ≤ 2 * D + 1) :
    let c := N_binom D u.length - evalFun u D
    c = 0 ∨ c = 1 ∨ c = D ∨ c = D + 1 := by
  intro c
  have hbin : ∀ g ∈ u, g = 1 ∨ g = 2 := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hg
    have h1 := (hu.2 u[t] hg).1
    by_contra hnot
    have h3 : 3 ≤ u[t] := by omega
    have hle := (single_three_complement_ge hD4 hu ht h3).1
    omega
  obtain ⟨S, hS_bd, hS_eq⟩ := binary_complement_subset_eq (by omega : 1 ≤ D) hu hbin
  have hle_N : evalFun u D ≤ N_binom D u.length := evalFun_le_N_binom u (by omega)
  have hc_sum : ∑ ℓ ∈ S, N_binom (D - 1) ℓ = c := by omega
  have hS_sub : S ⊆ {1, 2} := by
    intro ℓ hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    have hℓ3 : 3 ≤ ℓ := by
      have := (hS_bd ℓ hℓ).1
      omega
    have hlt := asymp_two_mul_add_one_lt_N3 hD4
    have hmono := N_binom_mono (D - 1) hℓ3
    have hsingle : N_binom (D - 1) ℓ ≤ ∑ j ∈ S, N_binom (D - 1) j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hℓ
    omega
  have h12 : S = ∅ ∨ S = {1} ∨ S = {2} ∨ S = {1, 2} := by
    by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S
    · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx => by simpa using hS_sub hx, by rintro (rfl | rfl) <;> assumption⟩
    · right; left; ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => by have := hS_sub hx; simp only [Finset.mem_insert,
        Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [rfl; contradiction],
        by rintro rfl; exact h1⟩
    · right; right; left; ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => by have := hS_sub hx; simp only [Finset.mem_insert,
        Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [contradiction; rfl],
        by rintro rfl; exact h2⟩
    · left; ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := hS_sub hx; simp only [Finset.mem_insert,
        Finset.mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
  have hN1 : N_binom (D - 1) 1 = 1 := N_binom_one_right (D - 1)
  have hN2 : N_binom (D - 1) 2 = D := asymp_N_binom_D_sub_one_two (by omega)
  rcases h12 with rfl | rfl | rfl | rfl
  · left; simp at hc_sum; omega
  · right; left; simp [hN1] at hc_sum; omega
  · right; right; left; simp [hN2] at hc_sum; omega
  · right; right; right
    have hdisj : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
    rw [Finset.sum_insert hdisj, Finset.sum_singleton, hN1, hN2] at hc_sum
    omega

private theorem asymp_replicate_one_of_evalFun_eq {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    {u : EntryWord} (hu : ValidWord j u) (hlen : u.length = k) (heq : evalFun u j = N_binom j k) :
    u = List.replicate k 1 := by
  by_contra hne
  have hex : ∃ t, ∃ (_ : t < k), 2 ≤ u[t]! := by
    by_contra hall
    push_neg at hall
    apply hne
    apply List.ext_getElem (by simp [hlen])
    intro idx hi1 hi2
    rw [List.getElem_replicate]
    have hlt_u : idx < u.length := by omega
    have h1 := (hu.2 u[idx] (List.getElem_mem hlt_u)).1
    have h2 := hall idx (by omega)
    rw [asymp_getElem!_pos u idx hlt_u] at h2
    omega
  obtain ⟨t, ht, ht2⟩ := hex
  have htu : t < u.length := by omega
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · cases u with
      | nil => simp at hlen; omega
      | cons hd tl =>
        simp only [ValidWord, List.head?_cons, Option.some.injEq] at hu
        obtain ⟨rfl, _⟩ := hu
        simp at ht2
    · exact hpos
  let w₁ := List.replicate t 1 ++ [2] ++ List.replicate (k - 1 - t) 1
  have hfa : List.Forall₂ (· ≤ ·) w₁ u := by
    refine asymp_forall₂_of_getElem (by simp [w₁, hlen]; omega) fun idx h1 h2 => ?_
    rcases lt_trichotomy idx t with hlt | rfl | hgt
    · have hval : w₁[idx] = 1 := by
        dsimp only [w₁]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hval]
      exact (hu.2 u[idx] (List.getElem_mem h2)).1
    · have hval : w₁[idx] = 2 := by
        dsimp only [w₁]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      rw [hval]
      rw [asymp_getElem!_pos u idx h2] at ht2
      exact ht2
    · have hval : w₁[idx] = 1 := by
        dsimp only [w₁]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rw [hval]
      exact (hu.2 u[idx] (List.getElem_mem h2)).1
  have hle := evalFun_le_of_forall₂ hfa j
  have hs := evalFun_singleTwo ht1 (k - 1 - t) (i := j) hj
  rw [show t + 1 + (k - 1 - t) = k by omega] at hs
  have hpos := N_binom_pos (by omega : 1 ≤ k - 1 - t + 1) (j := j - 1)
  dsimp only [w₁] at hle
  omega

/-- Step operator for weighted deletion of pure `D`s from a `{1, D}` prefix:
tracks `(ones_count, weight_sum s, cost_increment ΔH_{D+1})`. -/
def delStep (D n : ℕ) (st : ℕ × ℕ × ℕ) (g : ℕ) : ℕ × ℕ × ℕ :=
  let (k, s, cost) := st
  if g = 1 then (k + 1, s, cost)
  else
    let w := N_binom (D - 1) k
    (k, s + w, cost + (N_binom D k + (n - k + 1) * w + s))

private theorem asymp_count_one_singleton_ne {x : ℕ} (hx : x ≠ 1) : [x].count 1 = 0 := by
  simp [List.count_cons, beq_false_of_ne hx]

private theorem weighted_deletion_prefix_eval {D n : ℕ} (hD2 : 2 ≤ D) :
    ∀ p : EntryWord, p.head? = some 1 → (∀ g ∈ p, g = 1 ∨ g = D) → p.count 1 ≤ n →
      let (k, s, cost) := p.foldl (delStep D n) (0, 0, 0)
      k = p.count 1 ∧ 1 ≤ k ∧
      (∀ i, i < D → evalFun p i = evalFun (List.replicate k 1) i) ∧
      evalFun p D = N_binom D k + s ∧
      evalFun p (D + 1) + s * (n - k) = N_binom (D + 1) k + cost := by
  intro p hp h1D hkn
  induction p using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton p g ih =>
    have hg : g = 1 ∨ g = D := h1D g (by simp)
    cases p with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      simp [delStep, evalFun_singleton, N_binom_one_right]
    | cons a rest =>
      have hp' : (a :: rest).head? = some 1 := by simpa using hp
      have h1D' : ∀ x ∈ a :: rest, x = 1 ∨ x = D := fun x hx =>
        h1D x (List.mem_append_left [g] hx)
      have hkn' : (a :: rest).count 1 ≤ n := by
        rw [List.count_append] at hkn
        omega
      obtain ⟨ih_k, ih_1, ih_lt, ih_D, ih_D1⟩ := ih hp' h1D' hkn'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (a :: rest).foldl (delStep D n) (0, 0, 0)
      set k := st.1
      set s := st.2.1
      set cost := st.2.2
      change k = (a :: rest).count 1 at ih_k
      change 1 ≤ k at ih_1
      change ∀ i, i < D → evalFun (a :: rest) i = evalFun (List.replicate k 1) i at ih_lt
      change evalFun (a :: rest) D = N_binom D k + s at ih_D
      change evalFun (a :: rest) (D + 1) + s * (n - k) = N_binom (D + 1) k + cost at ih_D1
      rcases hg with hg1 | hgD
      · rw [hg1]
        simp only [delStep, ↓reduceIte]
        have hcnt : ((a :: rest) ++ [1]).count 1 = (a :: rest).count 1 + 1 := by
          rw [List.count_append]; simp
        have hk1 : k + 1 ≤ n := by
          rw [hg1, List.count_append] at hkn; simp at hkn; omega
        have h_lt' : ∀ i, i < D →
            evalFun ((a :: rest) ++ [1]) i = evalFun (List.replicate (k + 1) 1) i := by
          intro i hi
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · simp
          · induction i, hi_pos using Nat.le_induction with
            | base =>
              rw [evalFun_succ, if_neg (by omega), evalFun_zero,
                show (0 : ℕ) + 1 = 1 by rfl, ih_lt 1 (by omega),
                evalFun_replicate_one k 1 le_rfl, N_binom_one_left,
                evalFun_replicate_one (k + 1) 1 le_rfl, N_binom_one_left]
            | succ j hj ihj =>
              rw [evalFun_succ, if_neg (by omega), ih_lt (j + 1) hi,
                evalFun_replicate_one k (j + 1) (by omega), ihj (by omega),
                evalFun_replicate_one (k + 1) j hj,
                evalFun_replicate_one (k + 1) (j + 1) (by omega), N_binom_succ_n hj (n := k)]
        have hD' : evalFun ((a :: rest) ++ [1]) D = N_binom D (k + 1) + s := by
          have hs := evalFun_succ (a :: rest) 1 (D - 1)
          rw [show D - 1 + 1 = D by omega, if_neg (by omega),
            h_lt' (D - 1) (by omega), evalFun_replicate_one (k + 1) (D - 1) (by omega)] at hs
          have hp := N_binom_succ_n (j := D - 1) (n := k) (by omega)
          rw [show D - 1 + 1 = D by omega] at hp
          omega
        have hD1' : evalFun ((a :: rest) ++ [1]) (D + 1) + s * (n - (k + 1)) =
            N_binom (D + 1) (k + 1) + cost := by
          have hs := evalFun_succ (a :: rest) 1 D
          rw [if_neg (by omega), hD'] at hs
          have hp := N_binom_succ_n (j := D) (n := k) (by omega)
          have hmul : s * (n - k) = s + s * (n - (k + 1)) := by
            rw [show n - k = 1 + (n - (k + 1)) by omega, Nat.mul_add, Nat.mul_one]
          omega
        refine ⟨by omega, by omega, h_lt', hD', hD1'⟩
      · rw [hgD]
        have hne1 : D ≠ 1 := by omega
        simp only [delStep, if_neg hne1]
        have hcnt : ((a :: rest) ++ [D]).count 1 = (a :: rest).count 1 := by
          rw [List.count_append, asymp_count_one_singleton_ne hne1, Nat.add_zero]
        have h_lt' : ∀ i, i < D →
            evalFun ((a :: rest) ++ [D]) i = evalFun (List.replicate k 1) i := by
          intro i hi
          cases i with
          | zero => simp
          | succ i =>
            rw [evalFun_succ, if_pos hi, ih_lt (i + 1) hi]
        have hD' : evalFun ((a :: rest) ++ [D]) D = N_binom D k + (s + N_binom (D - 1) k) := by
          have hs := evalFun_succ (a :: rest) D (D - 1)
          rw [show D - 1 + 1 = D by omega, if_neg (by omega), h_lt' (D - 1) (by omega),
            evalFun_replicate_one k (D - 1) (by omega)] at hs
          omega
        have hD1' : evalFun ((a :: rest) ++ [D]) (D + 1) +
              (s + N_binom (D - 1) k) * (n - k) =
            N_binom (D + 1) k +
              (cost + (N_binom D k + (n - k + 1) * N_binom (D - 1) k + s)) := by
          have hs := evalFun_succ (a :: rest) D D
          rw [if_neg (by omega), hD'] at hs
          have hmul1 : (s + N_binom (D - 1) k) * (n - k) =
              s * (n - k) + N_binom (D - 1) k * (n - k) := Nat.add_mul _ _ _
          have hmul2 : (n - k + 1) * N_binom (D - 1) k =
              N_binom (D - 1) k * (n - k) + N_binom (D - 1) k := by ring
          omega
        refine ⟨by omega, by omega, h_lt', hD', hD1'⟩

private theorem asymp_evalFun_ge_replicate_one {D k : ℕ} (hD2 : 2 ≤ D) :
    ∀ p : EntryWord, p.head? = some 1 → (∀ g ∈ p, g = 1 ∨ g = D) → p.count 1 = k →
      evalFun (List.replicate k 1) (D + 1) ≤ evalFun p (D + 1) := by
  intro p hp h1D hcnt
  induction p using List.reverseRecOn generalizing k with
  | nil => simp at hp
  | append_singleton p g ih =>
    have hg : g = 1 ∨ g = D := h1D g (by simp)
    cases p with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      simp only [List.nil_append, List.count_cons_self, List.count_nil, Nat.zero_add] at hcnt
      subst hcnt
      simp
    | cons a rest =>
      have hp' : (a :: rest).head? = some 1 := by simpa using hp
      have h1D' : ∀ x ∈ a :: rest, x = 1 ∨ x = D := fun x hx =>
        h1D x (List.mem_append_left [g] hx)
      rcases hg with hg1 | hgD
      · rw [hg1]
        have hcnt' : (a :: rest).count 1 = k - 1 := by
          rw [hg1, List.count_append] at hcnt; simp at hcnt; omega
        have hge1 : 1 ≤ (a :: rest).count 1 := by
          have ha1 : a = 1 := by simpa using hp'
          subst ha1
          simp
        have ih' := ih hp' h1D' hcnt'
        have hs := evalFun_succ (a :: rest) 1 D
        rw [if_neg (by omega)] at hs
        have hcnt_le : ((a :: rest) ++ [1]).count 1 ≤ k := by
          rw [List.count_append, List.count_cons_self, List.count_nil, Nat.zero_add]
          omega
        have hpref := weighted_deletion_prefix_eval (n := k) hD2 ((a :: rest) ++ [1])
          (by simpa using hp') (by simpa [hg1] using h1D) hcnt_le
        have hD_ge : N_binom D k ≤ evalFun ((a :: rest) ++ [1]) D := by
          have := hpref.2.2.2.1
          rw [hpref.1, List.count_append, List.count_cons_self, List.count_nil, Nat.zero_add,
            hcnt', show k - 1 + 1 = k by omega] at this
          omega
        have hpas := N_binom_succ_n (j := D) (n := k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hpas
        rw [evalFun_replicate_one k (D + 1) (by omega)]
        rw [evalFun_replicate_one (k - 1) (D + 1) (by omega)] at ih'
        omega
      · rw [hgD]
        have hcnt' : (a :: rest).count 1 = k := by
          have hne1 : D ≠ 1 := by omega
          rw [hgD, List.count_append, asymp_count_one_singleton_ne hne1, Nat.add_zero] at hcnt
          exact hcnt
        exact (ih hp' h1D' hcnt').trans (evalFun_mono_append _ D (D + 1))

/-- Weighted deletion identity `(10)` via `evalFun_shift_append`. -/
theorem weighted_deletion_identity {D n k : ℕ} (hD2 : 2 ≤ D) (hk : 1 ≤ k) (hkn : k ≤ n)
    {p q : EntryWord} (hp : p.head? = some 1) (h1D : ∀ g ∈ p, g = 1 ∨ g = D)
    (hcnt : p.count 1 = k) (hq_len : q.length = n - k) (hq : ∀ g ∈ q, 1 ≤ g ∧ g ≤ D) :
    let st := p.foldl (delStep D n) (0, 0, 0)
    let w' := List.replicate k 1 ++ q
    ValidWord D w' ∧ w'.length = n ∧
      evalFun w' D + st.2.1 = evalFun (p ++ q) D ∧
      evalFun (p ++ q) (D + 1) = evalFun w' (D + 1) + st.2.2 := by
  intro st w'
  obtain ⟨k₀, s₀, c₀, hst⟩ :
      ∃ k₀ s₀ c₀, p.foldl (delStep D n) (0, 0, 0) = (k₀, s₀, c₀) := ⟨_, _, _, rfl⟩
  have hpref := weighted_deletion_prefix_eval (n := n) hD2 p hp h1D (by omega)
  dsimp only [st] at hpref ⊢
  rw [hst] at hpref ⊢
  dsimp only at hpref
  obtain ⟨hk_eq, -, h_lt, h_D, h_D1⟩ := hpref
  rw [hcnt] at hk_eq
  rw [hk_eq] at h_lt h_D h_D1
  dsimp only
  have hw'_valid : ValidWord D w' := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨by simp [w', List.replicate_succ], fun g hg => ?_⟩
    simp only [w', List.mem_append, List.mem_replicate] at hg
    rcases hg with ⟨-, rfl⟩ | hgq
    · exact ⟨by omega, by omega⟩
    · exact hq g hgq
  have hw'_len : w'.length = n := by simp [w', hq_len]; omega
  have hrep_D : evalFun (List.replicate k 1) D = N_binom D k :=
    evalFun_replicate_one k D (by omega)
  have hrep_D1 : evalFun (List.replicate k 1) (D + 1) = N_binom (D + 1) k :=
    evalFun_replicate_one k (D + 1) (by omega)
  have hge := asymp_evalFun_ge_replicate_one hD2 p hp h1D hcnt
  rw [hrep_D1] at hge
  have hle_cost : s₀ * (n - k) ≤ c₀ := by omega
  have h_D_sh : evalFun p D = evalFun (List.replicate k 1) D + s₀ := by rw [hrep_D]; exact h_D
  have h_D1_sh : evalFun p (D + 1) =
      evalFun (List.replicate k 1) (D + 1) + (c₀ - s₀ * (n - k)) := by
    rw [hrep_D1]
    omega
  have hsh := evalFun_shift_append (by omega : 1 ≤ D) s₀ (c₀ - s₀ * (n - k))
    h_lt h_D_sh h_D1_sh q (fun g hg => (hq g hg).2)
  obtain ⟨-, hsh_D, hsh_D1⟩ := hsh
  rw [hq_len] at hsh_D1
  dsimp only [w']
  refine ⟨hw'_valid, hw'_len, ?_, ?_⟩
  · exact hsh_D.symm
  · rw [hsh_D1]
    omega

private theorem delStep_small_weight {D n : ℕ} (hD2 : 2 ≤ D) :
    ∀ p : EntryWord, p.head? = some 1 → (∀ g ∈ p, g = 1 ∨ g = D) → p.count 1 ≤ n →
      let (_, s, cost) := p.foldl (delStep D n) (0, 0, 0)
      s < D → 2 * cost = 2 * s * (n + 1) + s * (s - 1) := by
  intro p hp h1D hkn
  induction p using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton p g ih =>
    have hg : g = 1 ∨ g = D := h1D g (by simp)
    cases p with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      simp [delStep]
    | cons a rest =>
      have hp' : (a :: rest).head? = some 1 := by simpa using hp
      have h1D' : ∀ x ∈ a :: rest, x = 1 ∨ x = D := fun x hx =>
        h1D x (List.mem_append_left [g] hx)
      have hkn' : (a :: rest).count 1 ≤ n := by
        rw [List.count_append] at hkn; omega
      have hpref := weighted_deletion_prefix_eval (n := n) hD2 (a :: rest) hp' h1D' hkn'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨k₀, s₀, c₀, hst⟩ :
          ∃ k₀ s₀ c₀, (a :: rest).foldl (delStep D n) (0, 0, 0) = (k₀, s₀, c₀) :=
        ⟨_, _, _, rfl⟩
      rw [hst] at hpref ⊢
      dsimp only at hpref ⊢
      obtain ⟨hk_eq, hk1, -, -, -⟩ := hpref
      rcases hg with hg1 | hgD
      · rw [hg1]
        simp only [delStep, ↓reduceIte]
        intro hs
        have ih' := ih hp' h1D' hkn'
        rw [hst] at ih'
        exact ih' hs
      · rw [hgD]
        have hne1 : D ≠ 1 := by omega
        simp only [delStep, if_neg hne1]
        intro hs
        have hkw : N_binom (D - 1) k₀ < D := by omega
        have hk_lt2 : k₀ < 2 := by
          by_contra hk2
          push_neg at hk2
          have hmono := N_binom_mono (D - 1) hk2
          rw [asymp_N_binom_D_sub_one_two hD2] at hmono
          omega
        have hk_one : k₀ = 1 := by omega
        have ih' := ih hp' h1D' hkn'
        rw [hst] at ih'
        dsimp only at ih'
        have ih_s := ih' (by omega)
        rw [hk_one, N_binom_one_right, N_binom_one_right]
        have hsub : s₀ + 1 - 1 = s₀ := by omega
        rw [hsub]
        have hn1 : n - 1 + 1 = n := by omega
        rw [hn1]
        rcases Nat.eq_zero_or_pos s₀ with rfl | hs1
        · simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at ih_s ⊢
          omega
        · obtain ⟨r, hr⟩ : ∃ r, s₀ = r + 1 := ⟨s₀ - 1, by omega⟩
          rw [hr] at ih_s ⊢
          have hsub_r : r + 1 - 1 = r := by omega
          rw [hsub_r] at ih_s
          have h_alg : 2 * (r + 1 + 1) * (n + 1) + (r + 1 + 1) * (r + 1) =
              (2 * (r + 1) * (n + 1) + (r + 1) * r) + 2 * (1 + n + (r + 1)) := by ring
          omega

private theorem delStep_three_bound {D n : ℕ} (hD4 : 4 ≤ D) (hn1 : 1 ≤ n) :
    ∀ p : EntryWord, p.head? = some 1 → (∀ g ∈ p, g = 1 ∨ g = D) → p.count 1 ≤ n →
      let (_, s, cost) := p.foldl (delStep D n) (0, 0, 0)
      s < N_binom (D - 1) 4 → (n - 1) * s ≤ cost := by
  intro p hp h1D hkn
  induction p using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton p g ih =>
    have hg : g = 1 ∨ g = D := h1D g (by simp)
    cases p with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      simp [delStep]
    | cons a rest =>
      have hp' : (a :: rest).head? = some 1 := by simpa using hp
      have h1D' : ∀ x ∈ a :: rest, x = 1 ∨ x = D := fun x hx =>
        h1D x (List.mem_append_left [g] hx)
      have hkn' : (a :: rest).count 1 ≤ n := by
        rw [List.count_append] at hkn; omega
      have hpref := weighted_deletion_prefix_eval (n := n) (by omega : 2 ≤ D)
        (a :: rest) hp' h1D' hkn'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨k₀, s₀, c₀, hst⟩ :
          ∃ k₀ s₀ c₀, (a :: rest).foldl (delStep D n) (0, 0, 0) = (k₀, s₀, c₀) :=
        ⟨_, _, _, rfl⟩
      rw [hst] at hpref ⊢
      dsimp only at hpref ⊢
      obtain ⟨hk_eq, hk1, -, -, -⟩ := hpref
      rcases hg with hg1 | hgD
      · rw [hg1]
        simp only [delStep, ↓reduceIte]
        intro hs
        have ih' := ih hp' h1D' hkn'
        rw [hst] at ih'
        exact ih' hs
      · rw [hgD]
        have hne1 : D ≠ 1 := by omega
        simp only [delStep, if_neg hne1]
        intro hs
        have hkw : N_binom (D - 1) k₀ < N_binom (D - 1) 4 := by omega
        have hk_lt4 : k₀ < 4 := by
          by_contra hk4
          push_neg at hk4
          have hmono := N_binom_mono (D - 1) hk4
          omega
        have ih' := ih hp' h1D' hkn'
        rw [hst] at ih'
        dsimp only at ih'
        have ih_s := ih' (by omega)
        have hstep_cost : (n - 1) * N_binom (D - 1) k₀ ≤
            N_binom D k₀ + (n - k₀ + 1) * N_binom (D - 1) k₀ := by
          have hk_le3 : k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 := by omega
          rcases hk_le3 with hk1' | hk2' | hk3'
          · rw [hk1', N_binom_one_right, N_binom_one_right]
            omega
          · have hND2 : N_binom D 2 = D + 1 := by
              simpa [Nat.add_sub_cancel] using
                asymp_N_binom_D_sub_one_two (D := D + 1) (by omega)
            rw [hk2', asymp_N_binom_D_sub_one_two (by omega), hND2]
            have : n - 2 + 1 = n - 1 := by omega
            rw [this]
            omega
          · have hpas := N_binom_pascal (j := D - 1) (n := 3) (by omega) (by omega)
            rw [show D - 1 + 1 = D by omega, show (3 : ℕ) - 1 = 2 by rfl] at hpas
            have h2pos : 0 < N_binom D 2 := N_binom_pos (by omega)
            have h3n : 3 ≤ n := by omega
            have hsub : n - 3 + 1 = n - 2 := by omega
            rw [hk3', hsub]
            have hmul : (n - 2) * N_binom (D - 1) 3 + N_binom (D - 1) 3 =
                (n - 1) * N_binom (D - 1) 3 := by
              rw [show n - 1 = (n - 2) + 1 by omega]
              ring
            omega
        have hmul_sum : (n - 1) * (s₀ + N_binom (D - 1) k₀) =
            (n - 1) * s₀ + (n - 1) * N_binom (D - 1) k₀ := Nat.mul_add _ _ _
        omega

private theorem validWord_head_two_ge {D : ℕ} (hD2 : 2 ≤ D) {u : EntryWord}
    (hu : ValidWord D u) (hlen : 2 ≤ u.length) : 2 ≤ hD D u := by
  have htake2 := validWord_take hu (t := 2) (by omega)
  have h1 : (u.take 2).length = 2 := by simp [hlen]
  cases h : u.take 2 with
  | nil => simp [h] at h1
  | cons a rest =>
    cases rest with
    | nil => simp [h] at h1
    | cons b rest' =>
      cases rest' with
      | cons _ _ => simp [h] at h1
      | nil =>
        have ha : a = 1 := by
          have := htake2.1
          rw [h] at this
          simpa using this
        subst ha
        have hb_le : b ≤ D := (htake2.2 b (by rw [h]; simp)).2
        have hle2 : 2 ≤ hD D (u.take 2) := by
          rw [h, hD_eq_evalFun (by omega)]
          have hs := evalFun_succ [1] b (D - 1)
          rw [show D - 1 + 1 = D by omega, if_neg (by omega)] at hs
          have he1 : evalFun [1] D = 1 := evalFun_singleton D
          have he2 : 1 ≤ evalFun ([1] ++ [b]) (D - 1) :=
            evalFun_pos_of_head (by simp) (D - 1)
          change 2 ≤ evalFun ([1] ++ [b]) D
          omega
        have hge : ∀ k, 2 ≤ k → k ≤ u.length → 2 ≤ hD D (u.take k) := by
          intro k hk2 hku
          induction k, hk2 using Nat.le_induction with
          | base => exact hle2
          | succ k hk2 ih =>
            have ht := List.take_add_one (l := u) (i := k)
            rw [List.getElem?_eq_getElem (by omega), Option.toList_some] at ht
            rw [hD_eq_evalFun (by omega), ht]
            have ih' := ih (by omega)
            rw [hD_eq_evalFun (by omega)] at ih'
            exact ih'.trans (evalFun_mono_append (u.take k) u[k] D)
        have hfull := hge u.length hlen le_rfl
        rw [List.take_length] at hfull
        exact hfull

private theorem aligned_offsets_spec {D n : ℕ} (hD3 : 3 ≤ D) (hn3 : 3 ≤ n) {w : EntryWord}
    (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2) :
    let e := w.length - n
    1 ≤ e ∧
    (∀ k, 1 ≤ k → k ≤ n - 1 → N_binom D k ≤ hD D (w.take (e + k))) ∧
    1 ≤ hD D (w.take (e + 1)) - N_binom D 1 ∧
    (∀ k, 2 ≤ k → k ≤ n - 1 →
      P_peel D (hD D (w.take (e + k))) ≤ hD D (w.take (e + (k - 1)))) ∧
    hD1 D w = Macaulay.Phi D (N_binom D n - 2) +
      (∑ t ∈ Finset.Icc 1 e, hD D (w.take t)) +
      ∑ k ∈ Finset.Icc 1 (n - 1), (hD D (w.take (e + k)) - N_binom D k) := by
  intro e
  have hlen : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two hD3 hn3 hw hx
  have he1 : 1 ≤ e := by omega
  have hpeel_down : ∀ r, r ≤ n - 2 →
      N_binom D (n - 1 - r) ≤ hD D (w.take (w.length - 1 - r)) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.sub_zero]
      have hp := P_peel_take_le (by omega : 2 ≤ D) hw (t := w.length) (by omega) le_rfl
      rw [List.take_length, hx, P_peel_N_sub_two hD3 hn3] at hp
      exact hp
    | succ r ih =>
      have ih' := ih (by omega)
      have hp := P_peel_take_le (by omega : 2 ≤ D) hw (t := w.length - 1 - r)
        (by omega) (by omega)
      have hm := P_peel_mono (by omega : 2 ≤ D) ih'
      have hpn := P_peel_N_add (D := D) (k := n - 1 - r) (s := 0)
        (by omega) (by omega) (Nat.zero_le _)
      simp only [Nat.add_zero] at hpn
      rw [hpn] at hm
      rw [show n - 1 - (r + 1) = n - 1 - r - 1 by omega,
        show w.length - 1 - (r + 1) = w.length - 1 - r - 1 by omega]
      exact hm.trans hp
  have hge_all : ∀ k, 1 ≤ k → k ≤ n - 1 → N_binom D k ≤ hD D (w.take (e + k)) := by
    intro k hk1 hk2
    have h := hpeel_down (n - 1 - k) (by omega)
    rw [show n - 1 - (n - 1 - k) = k by omega,
      show w.length - 1 - (n - 1 - k) = e + k by omega] at h
    exact h
  have ha1 : 1 ≤ hD D (w.take (e + 1)) - N_binom D 1 := by
    have h2 := validWord_head_two_ge (by omega : 2 ≤ D)
      (validWord_take hw (t := e + 1) (by omega)) (by simp; omega)
    rw [N_binom_one_right]
    omega
  have hpeel_k : ∀ k, 2 ≤ k → k ≤ n - 1 →
      P_peel D (hD D (w.take (e + k))) ≤ hD D (w.take (e + (k - 1))) := by
    intro k hk2 hkn
    have hp := P_peel_take_le (by omega : 2 ≤ D) hw (t := e + k) (by omega) (by omega)
    rwa [show e + k - 1 = e + (k - 1) by omega] at hp
  have hsum : hD1 D w = Macaulay.Phi D (N_binom D n - 2) +
      (∑ t ∈ Finset.Icc 1 e, hD D (w.take t)) +
      ∑ k ∈ Finset.Icc 1 (n - 1), (hD D (w.take (e + k)) - N_binom D k) := by
    rw [hD1_eq_sum_take (by omega : 1 ≤ D) w]
    have hsplit1 : Finset.Icc 1 w.length =
        insert w.length (Finset.Icc 1 (e + (n - 1))) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : w.length ∉ Finset.Icc 1 (e + (n - 1)) := by
      simp only [Finset.mem_Icc]; omega
    have hsplit2 : Finset.Icc 1 (e + (n - 1)) =
        Finset.Icc 1 e ∪ Finset.Icc (e + 1) (e + (n - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 e) (Finset.Icc (e + 1) (e + (n - 1))) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1 ht2; omega
    have hbij : ∑ t ∈ Finset.Icc (e + 1) (e + (n - 1)), hD D (w.take t) =
        ∑ k ∈ Finset.Icc 1 (n - 1), hD D (w.take (e + k)) := by
      refine Finset.sum_bij (fun t _ => t - e) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [Finset.mem_Icc] at ht₁ ht₂; dsimp only at heq; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨e + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro t ht; simp only [Finset.mem_Icc] at ht
        rw [show e + (t - e) = t by omega]
    have hsplit_a : ∑ k ∈ Finset.Icc 1 (n - 1), hD D (w.take (e + k)) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (N_binom D k + (hD D (w.take (e + k)) - N_binom D k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have := hge_all k hk.1 hk.2
      omega
    have hsum_N := asymp_sum_N_binom_Icc (D := D) (by omega) n
    have hsplit_N : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_N : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit_N, Finset.sum_insert hnot_N] at hsum_N
    have hpos_N : 2 ≤ N_binom D n := by
      have := N_binom_mono D (by omega : 2 ≤ n)
      have h2 : N_binom D 2 = D + 1 := asymp_N_binom_D_sub_one_two (by omega : 2 ≤ D + 1)
      omega
    rw [hsplit1, Finset.sum_insert hnot1, List.take_length, hx, hsplit2,
      Finset.sum_union hdisj2, hbij, hsplit_a, Finset.sum_add_distrib,
      Phi_N_sub_two hD3 hn3]
    omega
  exact ⟨he1, hge_all, ha1, hpeel_k, hsum⟩

private theorem count_one_filter_le {l : List ℕ} {B : ℕ} (h1 : 1 ≤ B) :
    (l.filter (· ≤ B)).count 1 = l.count 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a ≤ B
    · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.count_cons, ih]
    · have hne : a ≠ 1 := by omega
      simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, if_false,
        List.count_cons, beq_false_of_ne hne, Nat.add_zero, ih]

private theorem plateau_weighted_deletion {D n k s : ℕ} (hD4 : 4 ≤ D) (hk2 : 2 ≤ k)
    (hkn : k ≤ n - 1) (hsk : s < k) {w : EntryWord} (hw : ValidWord D w)
    (he_len : n + 1 ≤ w.length)
    (hk_eq : hD D (w.take (w.length - n + k)) = N_binom D k + s)
    (hk_prev : hD D (w.take (w.length - n + (k - 1))) = N_binom D (k - 1) + s) :
    let p := w.take (w.length - n + k)
    let q := w.drop (w.length - n + k)
    let w' := List.replicate k 1 ++ q
    p.head? = some 1 ∧ (∀ g ∈ p, g = 1 ∨ g = D) ∧ p.count 1 = k ∧
    ValidWord D w' ∧ w'.length = n ∧
    (p.foldl (delStep D n) (0, 0, 0)).2.1 = s ∧
    evalFun w' D + s = evalFun w D ∧
    evalFun w (D + 1) = evalFun w' (D + 1) + (p.foldl (delStep D n) (0, 0, 0)).2.2 := by
  intro p q w'
  set e := w.length - n
  have hp_len : p.length = e + k := by simp [p]; omega
  have hw_eq : w = p ++ q := (List.take_append_drop (e + k) w).symm
  have hq_len : q.length = n - k := by simp [q]; omega
  have hq_mem : ∀ g ∈ q, 1 ≤ g ∧ g ≤ D := fun g hg => hw.2 g (List.mem_of_mem_drop hg)
  have hp_valid : ValidWord D p := validWord_take hw (by omega)
  have hp_drop : p.dropLast = w.take (e + (k - 1)) := by
    rw [List.dropLast_eq_take, hp_len]
    simp [p, List.take_take]
    omega
  have hlt_p : e + k - 1 < p.length := by omega
  have hp_split : p = p.dropLast ++ [p[e + k - 1]] := by
    have ht := List.take_add_one (l := p) (i := e + k - 1)
    rw [List.getElem?_eq_getElem hlt_p, Option.toList_some] at ht
    have h1 : p.take (e + k - 1 + 1) = p := by
      rw [show e + k - 1 + 1 = p.length by omega, List.take_length]
    have h2 : p.take (e + k - 1) = p.dropLast := by
      rw [List.dropLast_eq_take, hp_len]
    rw [h1, h2] at ht
    exact ht
  have hg_le : p[e + k - 1] ≤ D := (hp_valid.2 p[e + k - 1] (List.getElem_mem hlt_p)).2
  have hstep_sum : evalFun p D = evalFun p.dropLast D + evalFun p (D - 1) := by
    conv_lhs => rw [hp_split, show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
      ← hp_split, show (D - 1) + 1 = D by omega]
  have hpas := N_binom_pascal (j := D - 1) (n := k) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas
  rw [← hD_eq_evalFun (by omega) p, hk_eq, ← hD_eq_evalFun (by omega) p.dropLast, hp_drop,
    hk_prev] at hstep_sum
  have hp_sub_val : evalFun p (D - 1) = N_binom (D - 1) k := by omega
  set p_sub := p.filter (· ≤ D - 1)
  have hp_sub_valid : ValidWord (D - 1) p_sub := validWord_filter_le hp_valid (by omega)
  have hp_sub_eval : evalFun p_sub (D - 1) = N_binom (D - 1) k := by
    rw [evalFun_filter_le p (D - 1) (D - 1) le_rfl, hp_sub_val]
  have hlen_ge : k ≤ p_sub.length := by
    have hle := evalFun_le_N_binom p_sub (i := D - 1) (by omega)
    rw [hp_sub_eval] at hle
    by_contra hlt
    push_neg at hlt
    have hs := N_binom_strictMono (by omega : 1 ≤ D - 1) hlt
    omega
  have hlen_le : p_sub.length ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hov := (oversized_prefix_ambient (D := D) (j := D - 1) (k := k)
      (by omega) (by omega) (by omega) hp_valid hlt
      (by rw [hD_eq_evalFun (by omega), hp_sub_val])).2
    rw [show D - 1 + 1 = D by omega, ← hD_eq_evalFun (by omega), hk_eq] at hov
    omega
  have hp_sub_len : p_sub.length = k := le_antisymm hlen_le hlen_ge
  have hp_sub_rep : p_sub = List.replicate k 1 :=
    asymp_replicate_one_of_evalFun_eq (by omega) (by omega) hp_sub_valid hp_sub_len hp_sub_eval
  have hp_1D : ∀ g ∈ p, g = 1 ∨ g = D := by
    intro g hg
    have hg_bd := hp_valid.2 g hg
    rcases eq_or_lt_of_le hg_bd.2 with rfl | hlt
    · right; rfl
    · left
      have hmem : g ∈ p_sub := List.mem_filter.mpr ⟨hg, decide_eq_true (by omega)⟩
      rw [hp_sub_rep, List.mem_replicate] at hmem
      exact hmem.2
  have hp_cnt : p.count 1 = k := by
    rw [← count_one_filter_le (l := p) (B := D - 1) (by omega)]
    change p_sub.count 1 = k
    rw [hp_sub_rep, List.count_replicate]
    simp
  obtain ⟨k₀, s₀, c₀, hst⟩ :
      ∃ k₀ s₀ c₀, p.foldl (delStep D n) (0, 0, 0) = (k₀, s₀, c₀) := ⟨_, _, _, rfl⟩
  have hdel := weighted_deletion_identity (D := D) (n := n) (k := k) (by omega) (by omega)
    (by omega) hp_valid.1 hp_1D hp_cnt hq_len hq_mem
  have hpref := weighted_deletion_prefix_eval (n := n) (by omega : 2 ≤ D) p hp_valid.1 hp_1D
    (by rw [hp_cnt]; omega)
  rw [hst] at hpref hdel ⊢
  dsimp only at hpref hdel
  rw [hpref.1, hp_cnt] at hpref
  have hs_eq : s₀ = s := by
    have := hpref.2.2.2.1
    rw [← hD_eq_evalFun (by omega) p, hk_eq] at this
    omega
  rw [← hw_eq] at hdel
  have hD_w' : evalFun w' D + s = evalFun w D := by
    rw [← hs_eq]
    exact hdel.2.2.1
  exact ⟨hp_valid.1, hp_1D, hp_cnt, hdel.1, hdel.2.1, hs_eq, hD_w', hdel.2.2.2⟩

/-- Uniform `D ≥ 4` endgame offset forcing (`a_{n-1} ≥ D - 3` for `n ≥ D`). -/
theorem endgame_offset_ge {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n) {w : EntryWord}
    (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2) :
    D - 3 ≤ hD D (w.take (w.length - n + (n - 1))) - N_binom D (n - 1) := by
  have hn3 : 3 ≤ n := by omega
  have hN_ge2 : 2 ≤ N_binom D n := asymp_two_le_N_binom (by omega) (by omega)
  obtain ⟨he1, hge_all, -, hpeel_k, -⟩ := aligned_offsets_spec (by omega) hn3 hw hx
  set e := w.length - n
  set s := hD D (w.take (e + (n - 1))) - N_binom D (n - 1)
  by_contra hlt
  push_neg at hlt
  have hs_le : s ≤ D - 4 := by omega
  have hge_nm1 := hge_all (n - 1) (by omega) le_rfl
  have hw_eq : w = w.take (w.length - 1) ++ [w[w.length - 1]] := by
    have ht := List.take_add_one (l := w) (i := w.length - 1)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some,
      show w.length - 1 + 1 = w.length by omega, List.take_length] at ht
    exact ht
  have hg_le : w[w.length - 1] ≤ D := (hw.2 w[w.length - 1] (List.getElem_mem (by omega))).2
  have hstep1 : evalFun w D = evalFun (w.take (w.length - 1)) D + evalFun w (D - 1) := by
    have hs := evalFun_succ (w.take (w.length - 1)) w[w.length - 1] (D - 1)
    rw [show D - 1 + 1 = D by omega, if_neg (by omega), ← hw_eq] at hs
    exact hs
  have hpas_D := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas_D
  have hw_prev_eq : w.length - 1 = e + (n - 1) := by omega
  have hDm1 : evalFun w (D - 1) = N_binom (D - 1) n - (s + 2) := by
    rw [← hD_eq_evalFun (by omega) w, hx, ← hD_eq_evalFun (by omega) (w.take (w.length - 1)),
      hw_prev_eq] at hstep1
    omega
  have hphi_le : Macaulay.Phi (D - 2) (evalFun w (D - 2)) ≤ evalFun w (D - 1) := by
    have h1 := Phi_evalFun_le_succ (D := D) (j := D - 2) (by omega) (by omega) hw
    rwa [show D - 2 + 1 = D - 1 by omega] at h1
  have hN_ge_n : ∀ d, 1 ≤ d → n ≤ N_binom d n := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => simp [N_binom_one_left]
    | succ d hd ih =>
      have hp := N_binom_pascal hd (by omega : 1 ≤ n)
      omega
  have hNm3_gt : s + 1 < N_binom (D - 3) n := by
    have := hN_ge_n (D - 3) (by omega)
    omega
  have hphi_sub := asymp_Phi_N_sub_le (D := D - 2) (n := n) (c := s + 1)
    (by omega) (by omega) hNm3_gt
  rw [show D - 2 - 1 = D - 3 by omega, show D - 2 + 1 = D - 1 by omega,
    asymp_up_le_id (by omega : 1 ≤ D - 3) (by omega : s + 1 ≤ D - 3)] at hphi_sub
  have hDm2_lt : evalFun w (D - 2) < N_binom (D - 2) n - (s + 1) := by
    by_contra hge2
    push_neg at hge2
    have hm := (Macaulay.Phi_strictMono (by omega : 1 ≤ D - 2)).monotone hge2
    have hN1pos : s + 2 ≤ N_binom (D - 1) n := by
      have h1 : D ≤ N_binom (D - 1) 2 := by rw [asymp_N_binom_D_sub_one_two (by omega)]
      have h2 := N_binom_mono (D - 1) (by omega : 2 ≤ n)
      omega
    omega
  have hDm2_le : evalFun w (D - 2) ≤ N_binom (D - 2) n - (s + 2) := by omega
  have hprev_Dm1 : N_binom (D - 1) (n - 1) ≤ evalFun (w.take (w.length - 1)) (D - 1) := by
    have hpas_Dm1 := N_binom_pascal (j := D - 2) (n := n) (by omega) (by omega)
    rw [show D - 2 + 1 = D - 1 by omega] at hpas_Dm1
    have hs_step : evalFun (w.take (w.length - 1)) (D - 1) + evalFun w (D - 2) ≥
        evalFun w (D - 1) := by
      conv_rhs => rw [hw_eq, show D - 1 = (D - 2) + 1 by omega, evalFun_succ]
      rw [← hw_eq, show D - 2 + 1 = D - 1 by omega]
      split_ifs <;> omega
    omega
  have hw_m2_eq : w.length - 1 = e + (n - 2) + 1 := by omega
  have hw_prev2_eq : w.take (e + (n - 1)) =
      w.take (e + (n - 2)) ++ [w[e + (n - 2)]] := by
    have ht := List.take_add_one (l := w) (i := e + (n - 2))
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some,
      show e + (n - 2) + 1 = e + (n - 1) by omega] at ht
    exact ht
  have hg2_le : w[e + (n - 2)] ≤ D := (hw.2 w[e + (n - 2)] (List.getElem_mem (by omega))).2
  have hstep2 : evalFun (w.take (e + (n - 1))) D =
      evalFun (w.take (e + (n - 2))) D + evalFun (w.take (e + (n - 1))) (D - 1) := by
    have hs := evalFun_succ (w.take (e + (n - 2))) w[e + (n - 2)] (D - 1)
    rw [show D - 1 + 1 = D by omega, if_neg (by omega), ← hw_prev2_eq] at hs
    exact hs
  have hpas_nm1 := N_binom_pascal (j := D - 1) (n := n - 1) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega, show n - 1 - 1 = n - 2 by omega] at hpas_nm1
  rw [hw_prev_eq] at hprev_Dm1
  have hle_m2 : hD D (w.take (e + (n - 2))) ≤ N_binom D (n - 2) + s := by
    rw [hD_eq_evalFun (by omega)]
    rw [← hD_eq_evalFun (by omega) (w.take (e + (n - 1)))] at hstep2
    omega
  have hge_m2 : N_binom D (n - 2) + s ≤ hD D (w.take (e + (n - 2))) := by
    have hp := hpeel_k (n - 1) (by omega) le_rfl
    have hpn := P_peel_N_add (D := D) (k := n - 1) (s := s) (by omega) (by omega) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hpn hp
    have hprev_eq : hD D (w.take (e + (n - 1))) = N_binom D (n - 1) + s := by omega
    rw [hprev_eq, hpn] at hp
    exact hp
  have heq_m2 : hD D (w.take (e + (n - 2))) = N_binom D (n - 2) + s := le_antisymm hle_m2 hge_m2
  have heq_nm1 : hD D (w.take (w.length - n + (n - 1))) = N_binom D (n - 1) + s := by
    change hD D (w.take (e + (n - 1))) = N_binom D (n - 1) + s
    omega
  have heq_nm2 : hD D (w.take (w.length - n + (n - 1 - 1))) = N_binom D (n - 1 - 1) + s := by
    rw [show n - 1 - 1 = n - 2 by omega]
    exact heq_m2
  have hdel := plateau_weighted_deletion hD4 (by omega : 2 ≤ n - 1) le_rfl (by omega : s < n - 1)
    hw (by omega) heq_nm1 heq_nm2
  obtain ⟨-, -, -, hw'_valid, hw'_len, -, hD_w', -⟩ := hdel
  set w' := List.replicate (n - 1) 1 ++ w.drop (w.length - n + (n - 1))
  rw [← hD_eq_evalFun (by omega) w, hx] at hD_w'
  have hle_N := evalFun_le_N_binom w' (i := D) (by omega)
  rw [hw'_len] at hle_N
  have hcomp_eq : N_binom D n - evalFun w' D = 2 + s := by omega
  have hcases := length_n_small_complement_cases hD4 hw'_valid
    (by rw [hw'_len, hcomp_eq]; omega) (by rw [hw'_len, hcomp_eq]; omega)
  dsimp only at hcases
  rw [hw'_len, hcomp_eq] at hcases
  omega

private theorem two_BW_eval_eq {D n : ℕ} (hD4 : 4 ≤ D) (hn3 : 3 ≤ n) :
    2 * hD1 D (W_Dn D n) =
      2 * Macaulay.Phi D (N_binom D n - 2) + (2 * (D - 2) * n + (D - 1) * (D - 4)) := by
  obtain ⟨-, hW1⟩ := W_Dn_eval (by omega : 3 ≤ D) hn3
  have hphi := Phi_N_sub_two (by omega : 3 ≤ D) hn3
  have hN2 := asymp_N_binom_two_mul (D - 1)
  rw [show D - 1 + 1 = D by omega] at hN2
  have hpos : 2 ≤ N_binom (D + 1) n := by
    have := N_binom_mono (D + 1) (by omega : 2 ≤ n)
    have h2 : N_binom (D + 1) 2 = D + 2 := asymp_N_binom_D_sub_one_two (by omega : 2 ≤ D + 2)
    omega
  have hD4' : (D - 1) * D = (D - 1) * (D - 4) + 4 * (D - 1) := by
    set r := D - 4
    have hr : D = r + 4 := by omega
    rw [hr, show r + 4 - 1 = r + 3 by omega]
    ring
  have hmul_n : 2 * (D - 2) * n = 2 * ((D - 2) * (n - 1)) + 2 * (D - 2) := by
    calc 2 * (D - 2) * n = 2 * (D - 2) * ((n - 1) + 1) := by congr 1; omega
      _ = 2 * ((D - 2) * (n - 1)) + 2 * (D - 2) := by ring
  have hW2 : 2 * hD1 D (W_Dn D n) + 2 * (D + 2) =
      2 * N_binom (D + 1) n + 2 * ((D - 2) * (n - 1)) + (D - 1) * D := by linarith
  have hP2 : 2 * Macaulay.Phi D (N_binom D n - 2) + 4 = 2 * N_binom (D + 1) n := by omega
  have hlin_D : 4 + 4 * (D - 1) = 2 * (D - 2) + 2 * (D + 2) := by omega
  omega

private theorem plateau_elim_small {D n k s : ℕ} (hD4 : 4 ≤ D) (hn : 2 * D + 2 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) (hsk : s < k) (hs2D : s ≤ 2 * D - 1)
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2)
    (hk_eq : hD D (w.take (w.length - n + k)) = N_binom D k + s)
    (hk_prev : hD D (w.take (w.length - n + (k - 1))) = N_binom D (k - 1) + s) :
    hD1 D (W_Dn D n) ≤ hD1 D w := by
  have hn3 : 3 ≤ n := by omega
  have hN_ge2 : 2 ≤ N_binom D n := asymp_two_le_N_binom (by omega) (by omega)
  have he_len : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two (by omega) hn3 hw hx
  have hdel := plateau_weighted_deletion hD4 hk2 hkn hsk hw he_len hk_eq hk_prev
  obtain ⟨hp1, h1D, hcnt, hw'_valid, hw'_len, hs_eq, hD_w', hD1_w'⟩ := hdel
  obtain ⟨k₀, s₀, c₀, hst⟩ :
      ∃ k₀ s₀ c₀, (w.take (w.length - n + k)).foldl (delStep D n) (0, 0, 0) = (k₀, s₀, c₀) :=
    ⟨_, _, _, rfl⟩
  rw [hst] at hs_eq hD1_w'
  dsimp only at hs_eq hD1_w'
  have hw_le : ∀ g ∈ w, g ≤ D := fun g hg => (hw.2 g hg).2
  have hw'_le : ∀ g ∈ List.replicate k 1 ++ w.drop (w.length - n + k), g ≤ D :=
    fun g hg => (hw'_valid.2 g hg).2
  rw [← hD_eq_evalFun (by omega) w, hx] at hD_w'
  have hcomp_eq : N_binom D n - evalFun (List.replicate k 1 ++ w.drop (w.length - n + k)) D =
      2 + s := by
    have hle := evalFun_le_N_binom (List.replicate k 1 ++ w.drop (w.length - n + k)) (i := D)
      (by omega)
    rw [hw'_len] at hle
    omega
  rcases lt_or_ge s (D - 1) with hs_lt | hs_ge
  · have hcases := length_n_small_complement_cases hD4 hw'_valid
      (by rw [hw'_len, hcomp_eq]; omega) (by rw [hw'_len, hcomp_eq]; omega)
    dsimp only at hcases
    rw [hw'_len, hcomp_eq] at hcases
    have hs_val : s = D - 2 := by omega
    subst hs_val
    have hcost := delStep_small_weight (n := n) (by omega : 2 ≤ D)
      (w.take (w.length - n + k)) hp1 h1D (by omega)
    rw [hst] at hcost
    dsimp only at hcost
    have hcost' := hcost (by omega)
    have hphi_bnd := asymp_Phi_N_sub_le (D := D) (n := n) (c := D) (by omega) (by omega) (by
      have h1 : D < N_binom (D - 1) 3 := by
        have := asymp_two_mul_add_one_lt_N3 hD4
        omega
      have h2 := N_binom_mono (D - 1) (by omega : 3 ≤ n)
      omega)
    have hup_D : Macaulay.up (D - 1) D = D + 1 := by
      have h1 : D = Nat.choose D (D - 1) := by
        rw [← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
          Nat.choose_one_right]
      conv_lhs => rhs; rw [h1]
      rw [Macaulay.up_choose (by omega : 1 ≤ D - 1), show D - 1 + 1 = D by omega,
        ← Nat.choose_symm (by omega : D ≤ D + 1), show D + 1 - D = 1 by omega,
        Nat.choose_one_right]
    rw [hup_D] at hphi_bnd
    have hphi_w' := Phi_hD_le_hD1 (by omega : 1 ≤ D) hw'_valid
    rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) hw'_le] at hphi_w'
    have hw'_eval_D : evalFun (List.replicate k 1 ++ w.drop (w.length - n + k)) D =
        N_binom D n - D := by omega
    rw [hw'_eval_D] at hphi_w'
    have hW := two_BW_eval_eq hD4 hn3
    have hphi2 := Phi_N_sub_two (by omega : 3 ≤ D) hn3
    have hN1_ge2 : 2 ≤ N_binom (D + 1) n := asymp_two_le_N_binom (by omega) (by omega)
    rw [hD1_eq_evalFun (by omega) hw_le]
    rw [hs_eq, show D - 2 - 1 = D - 3 by omega] at hcost'
    have h_alg : (D - 2) * (D - 3) = (D - 1) * (D - 4) + 2 := by
      set d := D - 4
      rw [show D = d + 4 by omega, show d + 4 - 2 = d + 2 by omega,
        show d + 4 - 3 = d + 1 by omega, show d + 4 - 1 = d + 3 by omega]
      ring
    have h_mul : 2 * (D - 2) * (n + 1) = 2 * (D - 2) * n + 2 * (D - 2) := by ring
    have h_lin : 2 * (D + 1) = 2 * (D - 2) + 6 := by omega
    omega
  · rcases eq_or_lt_of_le hs_ge with rfl | hs_gt
    · have hcost := delStep_small_weight (n := n) (by omega : 2 ≤ D)
        (w.take (w.length - n + k)) hp1 h1D (by omega)
      rw [hst] at hcost
      dsimp only at hcost
      have hcost' := hcost (by omega)
      have hphi_bnd := asymp_Phi_N_sub_le (D := D) (n := n) (c := D + 1) (by omega) (by omega) (by
        have h1 : D + 1 < N_binom (D - 1) 3 := by
          have := asymp_two_mul_add_one_lt_N3 hD4
          omega
        have h2 := N_binom_mono (D - 1) (by omega : 3 ≤ n)
        omega)
      rw [asymp_up_D_add_one (by omega : 3 ≤ D)] at hphi_bnd
      have hphi_w' := Phi_hD_le_hD1 (by omega : 1 ≤ D) hw'_valid
      rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) hw'_le] at hphi_w'
      have hw'_eval_D : evalFun (List.replicate k 1 ++ w.drop (w.length - n + k)) D =
          N_binom D n - (D + 1) := by omega
      rw [hw'_eval_D] at hphi_w'
      have hW := two_BW_eval_eq hD4 hn3
      have hphi2 := Phi_N_sub_two (by omega : 3 ≤ D) hn3
      have hN1_ge2 : 2 ≤ N_binom (D + 1) n := asymp_two_le_N_binom (by omega) (by omega)
      rw [hD1_eq_evalFun (by omega) hw_le]
      rw [hs_eq, show D - 1 - 1 = D - 2 by omega] at hcost'
      have h_alg : (D - 1) * (D - 2) = (D - 1) * (D - 4) + 2 * (D - 1) := by
        set d := D - 4
        rw [show D = d + 4 by omega, show d + 4 - 1 = d + 3 by omega,
          show d + 4 - 2 = d + 2 by omega]
        ring
      have h_mul : 2 * (D - 1) * (n + 1) = 2 * (D - 2) * n + 2 * n + 2 * (D - 1) := by
        set d := D - 4
        rw [show D = d + 4 by omega, show d + 4 - 1 = d + 3 by omega,
          show d + 4 - 2 = d + 2 by omega]
        ring
      have h_lin : 2 * (D + 2) + 4 ≤ 2 * n + 4 * (D - 1) + 4 := by omega
      omega
    · exfalso
      have hcases := length_n_small_complement_cases hD4 hw'_valid
        (by rw [hw'_len, hcomp_eq]; omega) (by rw [hw'_len, hcomp_eq]; omega)
      dsimp only at hcases
      rw [hw'_len, hcomp_eq] at hcases
      omega

private theorem asymp_large_plateau_ineq (d t v : ℕ) :
    (d + 4) * (2 * (d + 2) * (2 * d + 10 + t) + (d + 3) * d) +
      2 * (d + 7) * (2 * d + 10 + v) <
    2 * (d + 4) * ((2 * d + 9 + t) * (2 * d + 8 + v)) + 4 * (d + 4) := by
  have hid :
      2 * (d + 4) * ((2 * d + 9 + t) * (2 * d + 8 + v)) + 4 * (d + 4) =
        ((d + 4) * (2 * (d + 2) * (2 * d + 10 + t) + (d + 3) * d) +
          2 * (d + 7) * (2 * d + 10 + v)) +
        (3 * d ^ 3 + 45 * d ^ 2 + 208 * d + 292 + 2 * (d + 4) * (d + 6) * t +
          2 * (2 * d ^ 2 + 16 * d + 29 + (d + 4) * t) * v) := by ring
  omega

private theorem plateau_elim_large {D n k s : ℕ} (hD4 : 4 ≤ D) (hn : 2 * D + 2 ≤ n)
    (_ : n ≤ 5 * D) (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) (hsk : s < k) (hs2D : 2 * D ≤ s)
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2)
    (hk_eq : hD D (w.take (w.length - n + k)) = N_binom D k + s)
    (hk_prev : hD D (w.take (w.length - n + (k - 1))) = N_binom D (k - 1) + s) :
    hD1 D (W_Dn D n) < hD1 D w := by
  have hn3 : 3 ≤ n := by omega
  have hN_ge2 : 2 ≤ N_binom D n := asymp_two_le_N_binom (by omega) (by omega)
  have he_len : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two (by omega) hn3 hw hx
  have hdel := plateau_weighted_deletion hD4 hk2 hkn hsk hw he_len hk_eq hk_prev
  obtain ⟨hp1, h1D, hcnt, hw'_valid, hw'_len, hs_eq, hD_w', hD1_w'⟩ := hdel
  have hw_le : ∀ g ∈ w, g ≤ D := fun g hg => (hw.2 g hg).2
  have hw'_le : ∀ g ∈ List.replicate k 1 ++ w.drop (w.length - n + k), g ≤ D :=
    fun g hg => (hw'_valid.2 g hg).2
  rw [← hD_eq_evalFun (by omega) w, hx] at hD_w'
  have hN4 : 5 * D ≤ N_binom (D - 1) 4 := asymp_five_mul_le_N4 hD4
  have hs_lt_N4 : s < N_binom (D - 1) 4 := by omega
  have h2s_le_N4 : 2 + s ≤ N_binom (D - 1) 4 := by omega
  set st := (w.take (w.length - n + k)).foldl (delStep D n) (0, 0, 0)
  set cost := st.2.2
  change st.2.1 = s at hs_eq
  have hcost := delStep_three_bound (n := n) hD4 (by omega : 1 ≤ n)
    (w.take (w.length - n + k)) hp1 h1D (by omega) (by rw [hs_eq]; exact hs_lt_N4)
  change (n - 1) * st.2.1 ≤ cost at hcost
  rw [hs_eq] at hcost
  have h2s_lt_Nn : 2 + s < N_binom (D - 1) n := by
    have hmono := N_binom_mono (D - 1) (by omega : 5 ≤ n)
    have hlt45 := N_binom_strictMono (by omega : 1 ≤ D - 1) (by omega : 4 < 5)
    omega
  have hphi_bnd := asymp_Phi_N_sub_le (D := D) (n := n) (c := 2 + s) (by omega) (by omega)
    h2s_lt_Nn
  have hsec := (binomial_lift_secant (m := D - 1) (u := 4) (y := 2 + s)
    (by omega) (by omega) h2s_le_N4).1
  rw [show D - 1 + 1 = D by omega, show 4 + (D - 1) = D + 3 by omega] at hsec
  have hphi_w' := Phi_hD_le_hD1 (by omega : 1 ≤ D) hw'_valid
  rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) hw'_le] at hphi_w'
  have hw'_eval_D : evalFun (List.replicate k 1 ++ w.drop (w.length - n + k)) D =
      N_binom D n - (2 + s) := by
    have hle := evalFun_le_N_binom (List.replicate k 1 ++ w.drop (w.length - n + k)) (i := D)
      (by omega)
    rw [hw'_len] at hle
    omega
  rw [hw'_eval_D] at hphi_w'
  have hW := two_BW_eval_eq hD4 hn3
  have hphi2 := Phi_N_sub_two (by omega : 3 ≤ D) hn3
  rw [hD1_eq_evalFun (by omega) hw_le]
  set E := evalFun w (D + 1)
  set W := hD1 D (W_Dn D n)
  set P2 := Macaulay.Phi D (N_binom D n - 2)
  set U := Macaulay.up (D - 1) (2 + s)
  set N1 := N_binom (D + 1) n
  have hN1_ge2 : 2 ≤ N1 := asymp_two_le_N_binom (by omega) (by omega)
  have h_sum : N1 + cost ≤ E + U := by omega
  set t := n - (2 * D + 2)
  have hn_eq : n = 2 * D + 2 + t := by omega
  set d := D - 4
  have hD_eq : D = d + 4 := by omega
  set v := s - 2 * D
  have hs_eq2 : s = 2 * D + v := by omega
  have h_alg1 : 2 * D * W = 2 * D * P2 + D * (2 * (D - 2) * n + (D - 1) * (D - 4)) := by
    calc 2 * D * W = D * (2 * W) := by ring
      _ = D * (2 * P2 + (2 * (D - 2) * n + (D - 1) * d)) := by rw [hW]
      _ = 2 * D * P2 + D * (2 * (D - 2) * n + (D - 1) * (D - 4)) := by ring
  have h_alg2 : 2 * D * P2 + 4 * D = 2 * D * N1 := by
    have hP2 : 2 * P2 + 4 = 2 * N1 := by omega
    calc 2 * D * P2 + 4 * D = D * (2 * P2 + 4) := by ring
      _ = D * (2 * N1) := by rw [hP2]
      _ = 2 * D * N1 := by ring
  have h_alg3 : 2 * D * N1 + 2 * D * cost ≤ 2 * D * E + 2 * D * U := by
    have := Nat.mul_le_mul_left (2 * D) h_sum
    linarith
  have h_alg4 : 2 * D * U ≤ 2 * (D + 3) * (2 + s) := by
    have := Nat.mul_le_mul_left 2 hsec
    linarith
  have h_alg5 : 2 * D * ((n - 1) * s) ≤ 2 * D * cost := by
    have := Nat.mul_le_mul_left (2 * D) hcost
    linarith
  have h_num : D * (2 * (D - 2) * n + (D - 1) * (D - 4)) + 2 * (D + 3) * (2 + s) <
      2 * D * ((n - 1) * s) + 4 * D := by
    rw [hn_eq, hs_eq2, hD_eq]
    rw [show d + 4 - 2 = d + 2 by omega, show d + 4 - 1 = d + 3 by omega,
      show d + 4 - 4 = d by omega, show 2 * (d + 4) + 2 + t = 2 * d + 10 + t by omega,
      show 2 * d + 10 + t - 1 = 2 * d + 9 + t by omega,
      show 2 * (d + 4) + v = 2 * d + 8 + v by omega,
      show d + 4 + 3 = d + 7 by omega,
      show 2 + (2 * d + 8 + v) = 2 * d + 10 + v by omega]
    exact asymp_large_plateau_ineq d t v
  have h_key : 2 * D * W < 2 * D * E := by omega
  exact Nat.lt_of_mul_lt_mul_left h_key

private def L_climb (D n : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Icc 1 (n - 1), min (k + 1) (n + D - 4 - k)

private theorem L_climb_base {D : ℕ} (hD4 : 4 ≤ D) :
    2 * L_climb D (3 * D - 6) = 2 * (D - 2) * (3 * D - 6) + (D - 1) * (D - 4) := by
  unfold L_climb
  have hsplit : Finset.Icc 1 (3 * D - 6 - 1) =
      Finset.Icc 1 (2 * D - 6) ∪ Finset.Icc (2 * D - 5) (3 * D - 7) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (2 * D - 6)) (Finset.Icc (2 * D - 5) (3 * D - 7)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum1 : ∑ k ∈ Finset.Icc 1 (2 * D - 6),
        min (k + 1) (3 * D - 6 + D - 4 - k) =
      ∑ k ∈ Finset.Icc 1 (2 * D - 6), (k + 1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    exact min_eq_left (show k + 1 ≤ 3 * D - 6 + D - 4 - k by omega)
  have hsum1' : 1 + ∑ k ∈ Finset.Icc 1 (2 * D - 6), (k + 1) =
      ∑ j ∈ Finset.Icc 1 (2 * D - 5), j := by
    have hbij : ∑ k ∈ Finset.Icc 1 (2 * D - 6), (k + 1) =
        ∑ j ∈ Finset.Icc 2 (2 * D - 5), j := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    have hIcc : Finset.Icc 1 (2 * D - 5) = insert 1 (Finset.Icc 2 (2 * D - 5)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (2 * D - 5) := by simp
    rw [hbij, hIcc, Finset.sum_insert hnot]
  have hsum2 : ∑ k ∈ Finset.Icc (2 * D - 5) (3 * D - 7),
        min (k + 1) (3 * D - 6 + D - 4 - k) =
      ∑ k ∈ Finset.Icc (2 * D - 5) (3 * D - 7), (4 * D - 10 - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [show 3 * D - 6 + D - 4 - k = 4 * D - 10 - k by omega]
    exact min_eq_right (show 4 * D - 10 - k ≤ k + 1 by omega)
  have hsum2' : ∑ k ∈ Finset.Icc (2 * D - 5) (3 * D - 7), (4 * D - 10 - k) =
      ∑ j ∈ Finset.Icc (D - 3) (2 * D - 5), j := by
    refine Finset.sum_bij (fun k _ => 4 * D - 10 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; dsimp only at heq; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨4 * D - 10 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  have htail : ∑ j ∈ Finset.Icc 1 (D - 4), j + ∑ j ∈ Finset.Icc (D - 3) (2 * D - 5), j =
      ∑ j ∈ Finset.Icc 1 (2 * D - 5), j := by
    have hsp : Finset.Icc 1 (2 * D - 5) =
        Finset.Icc 1 (D - 4) ∪ Finset.Icc (D - 3) (2 * D - 5) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 1 (D - 4)) (Finset.Icc (D - 3) (2 * D - 5)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj]
  rw [hsplit, Finset.sum_union hdisj, hsum1, hsum2, hsum2', ← Nat.add_assoc, hsum1']
  have hsA := asymp_sum_Icc_two (2 * D - 5)
  have hsB := asymp_sum_Icc_two (D - 4)
  set d := D - 4
  have hD_eq : D = d + 4 := by omega
  rw [hD_eq] at hsA htail ⊢
  rw [show 2 * (d + 4) - 5 = 2 * d + 3 by omega] at hsA htail ⊢
  rw [show d + 4 - 3 = d + 1 by omega] at htail ⊢
  rw [show d + 4 - 2 = d + 2 by omega, show 3 * (d + 4) - 6 = 3 * d + 6 by omega,
    show d + 4 - 1 = d + 3 by omega]
  have h2AC : 2 * (∑ j ∈ Finset.Icc 1 (2 * d + 3), j +
        ∑ j ∈ Finset.Icc (d + 1) (2 * d + 3), j) + 2 * ∑ j ∈ Finset.Icc 1 d, j =
      2 * (2 * ∑ j ∈ Finset.Icc 1 (2 * d + 3), j) := by omega
  rw [hsA, hsB] at h2AC
  have halg : 2 * ((2 * d + 3) * (2 * d + 3 + 1)) =
      (2 * (d + 2) * (3 * d + 6) + (d + 3) * d) + d * (d + 1) := by ring
  omega

private theorem L_climb_step {D n : ℕ} (hD4 : 4 ≤ D) (hn : D - 2 ≤ n) :
    L_climb D n + (D - 2) ≤ L_climb D (n + 1) := by
  unfold L_climb
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc, not_and]; omega
  rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert hnot]
  have hlast : min (n + 1) (n + 1 + D - 4 - n) = D - 3 := by omega
  rw [hlast]
  set m := (n + D - 5) / 2
  have hm_le : m ≤ n - 1 := by omega
  have hsplit_m : Finset.Icc 1 (n - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hs_lo : ∑ k ∈ Finset.Icc 1 m, min (k + 1) (n + 1 + D - 4 - k) =
      ∑ k ∈ Finset.Icc 1 m, min (k + 1) (n + D - 4 - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have h2k : 2 * k ≤ n + D - 5 := by omega
    rw [min_eq_left (show k + 1 ≤ n + 1 + D - 4 - k by omega),
      min_eq_left (show k + 1 ≤ n + D - 4 - k by omega)]
  have hs_hi : ∑ k ∈ Finset.Icc (m + 1) (n - 1), min (k + 1) (n + 1 + D - 4 - k) =
      ∑ k ∈ Finset.Icc (m + 1) (n - 1), (min (k + 1) (n + D - 4 - k) + 1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have h2k : n + D - 4 ≤ 2 * k := by omega
    rw [min_eq_right (show n + 1 + D - 4 - k ≤ k + 1 by omega),
      min_eq_right (show n + D - 4 - k ≤ k + 1 by omega)]
    omega
  have h_rhs : ∑ k ∈ Finset.Icc 1 (n - 1), min (k + 1) (n + 1 + D - 4 - k) =
      ∑ k ∈ Finset.Icc 1 (n - 1), min (k + 1) (n + D - 4 - k) + (n - 1 - m) := by
    calc ∑ k ∈ Finset.Icc 1 (n - 1), min (k + 1) (n + 1 + D - 4 - k)
        = ∑ k ∈ Finset.Icc 1 m, min (k + 1) (n + 1 + D - 4 - k) +
          ∑ k ∈ Finset.Icc (m + 1) (n - 1), min (k + 1) (n + 1 + D - 4 - k) := by
          rw [hsplit_m, Finset.sum_union hdj]
      _ = ∑ k ∈ Finset.Icc 1 m, min (k + 1) (n + D - 4 - k) +
          (∑ k ∈ Finset.Icc (m + 1) (n - 1), min (k + 1) (n + D - 4 - k) + (n - 1 - m)) := by
          rw [hs_lo, hs_hi, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            smul_eq_mul, Nat.mul_one, show n - 1 + 1 - (m + 1) = n - 1 - m by omega]
      _ = ∑ k ∈ Finset.Icc 1 (n - 1), min (k + 1) (n + D - 4 - k) + (n - 1 - m) := by
          rw [← Nat.add_assoc, ← Finset.sum_union hdj, ← hsplit_m]
  rw [h_rhs]
  omega

private theorem L_climb_ge_BW {D n : ℕ} (hD4 : 4 ≤ D) (hn : 3 * D - 6 ≤ n) :
    2 * (D - 2) * n + (D - 1) * (D - 4) ≤ 2 * L_climb D n := by
  induction n, hn using Nat.le_induction with
  | base => exact (L_climb_base hD4).symm.le
  | succ n hn ih =>
    have hstep := L_climb_step hD4 (by omega : D - 2 ≤ n)
    have hmul : 2 * (D - 2) * (n + 1) = 2 * (D - 2) * n + 2 * (D - 2) := by ring
    omega

private theorem asymp_cap_tail_ineq (d t : ℕ) :
    let D := d + 4
    let n := 5 * D + t
    2 * (D - 2) * n + (D - 1) * (D - 4) <
      4 * D * (n - 3 * D - 3) + (D + 4) * (3 * D - 3) := by
  dsimp only
  rw [show d + 4 - 2 = d + 2 by omega, show d + 4 - 1 = d + 3 by omega,
    show d + 4 - 4 = d by omega,
    show 5 * (d + 4) + t - 3 * (d + 4) - 3 = 2 * d + 5 + t by omega,
    show d + 4 + 4 = d + 8 by omega, show 3 * (d + 4) - 3 = 3 * d + 9 by omega]
  have hid :
      4 * (d + 4) * (2 * d + 5 + t) + (d + 8) * (3 * d + 9) =
        (2 * (d + 2) * (5 * (d + 4) + t) + (d + 3) * d) +
        (22 * d + 72 + (2 * d + 12) * t) := by ring
  omega

/-- **Theorem B2 (Sharp Linear Optimality of `W_{D,n}`):**
For every `D ≥ 4` and `n ≥ max (2 * D + 2) (3 * D - 6)`, `W_{D,n}` minimizes `hD1 D w`
over all normalized words realizing `hD D w = N_binom D n - 2`. -/
theorem top_minus_two_optimal_linear {D n : ℕ} (hD4 : 4 ≤ D)
    (hn : max (2 * D + 2) (3 * D - 6) ≤ n) {w : EntryWord}
    (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2) :
    hD1 D (W_Dn D n) ≤ hD1 D w := by
  have hn2D : 2 * D + 2 ≤ n := (le_max_left _ _).trans hn
  have hn3D : 3 * D - 6 ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := by omega
  by_contra hlt
  push_neg at hlt
  obtain ⟨he1, hge_all, ha1, hpeel_k, hsum⟩ := aligned_offsets_spec (by omega) hn3 hw hx
  set e := w.length - n
  let a : ℕ → ℕ := fun k => hD D (w.take (e + k)) - N_binom D k
  have ha_spec : ∀ k, 1 ≤ k → k ≤ n - 1 → hD D (w.take (e + k)) = N_binom D k + a k := by
    intro k hk1 hkn
    dsimp only [a]
    have := hge_all k hk1 hkn
    omega
  have ha_sum : ∑ k ∈ Finset.Icc 1 (n - 1), a k =
      ∑ k ∈ Finset.Icc 1 (n - 1), (hD D (w.take (e + k)) - N_binom D k) := rfl
  have hpref_pos : 1 ≤ ∑ t ∈ Finset.Icc 1 e, hD D (w.take t) := by
    have h1_mem : 1 ∈ Finset.Icc 1 e := Finset.mem_Icc.mpr ⟨le_rfl, he1⟩
    have h1_pos : 1 ≤ hD D (w.take 1) := hD_pos_of_valid (validWord_take hw le_rfl)
    exact h1_pos.trans
      (Finset.single_le_sum (f := fun t => hD D (w.take t)) (fun _ _ => Nat.zero_le _) h1_mem)
  have hend : D - 3 ≤ a (n - 1) := endgame_offset_ge hD4 (by omega) hw hx
  have hno_small : ∀ k, 2 ≤ k → k ≤ n - 1 → a k < k → a (k - 1) ≤ a k →
      ¬ (a k ≤ 2 * D - 1) := by
    intro k hk2 hkn hsk hle hs2D
    have hpeel := hpeel_k k hk2 hkn
    have hpn := P_peel_N_add (D := D) (k := k) (s := a k) (by omega) (by omega) (by omega)
    have hk_eq := ha_spec k (by omega) hkn
    have hk_prev := ha_spec (k - 1) (by omega) (by omega)
    rw [hk_eq, hpn, hk_prev] at hpeel
    have ha_eq : a k = a (k - 1) := by omega
    have hopt := plateau_elim_small hD4 hn2D hk2 hkn hsk hs2D hw hx hk_eq
      (by rw [ha_eq]; exact hk_prev)
    omega
  by_cases hn5D : n ≤ 5 * D
  · have hno_plat : ∀ k, 2 ≤ k → k ≤ n - 1 → a k < k → a k + 1 ≤ a (k - 1) := by
      intro k hk2 hkn hsk
      by_contra hlt_k
      push_neg at hlt_k
      have hpeel := hpeel_k k hk2 hkn
      have hpn := P_peel_N_add (D := D) (k := k) (s := a k) (by omega) (by omega) (by omega)
      have hk_eq := ha_spec k (by omega) hkn
      have hk_prev := ha_spec (k - 1) (by omega) (by omega)
      rw [hk_eq, hpn, hk_prev] at hpeel
      have ha_eq : a k = a (k - 1) := by omega
      rcases le_or_gt (a k) (2 * D - 1) with hs_le | hs_gt
      · exact hno_small k hk2 hkn hsk (by omega) hs_le
      · have hopt := plateau_elim_large hD4 hn2D hn5D hk2 hkn hsk (by omega)
          hw hx hk_eq (by rw [ha_eq]; exact hk_prev)
        omega
    have hstep : ∀ k, 2 ≤ k → k ≤ n - 1 → min k (a k + 1) ≤ a (k - 1) := by
      intro k hk2 hkn
      rcases lt_or_ge (a k) k with hlt_k | hge_k
      · exact (min_le_right _ _).trans (hno_plat k hk2 hkn hlt_k)
      · have hpeel := hpeel_k k hk2 hkn
        have hk_eq := ha_spec k (by omega) hkn
        have hk_prev := ha_spec (k - 1) (by omega) (by omega)
        have hm := P_peel_mono (by omega : 2 ≤ D)
          (by rw [hk_eq]; omega : N_binom D k + k ≤ hD D (w.take (e + k)))
        have hpn := P_peel_N_add (D := D) (k := k) (s := k) (by omega) (by omega) le_rfl
        rw [hpn] at hm
        rw [hk_prev] at hpeel
        exact (min_le_left _ _).trans (by omega)
    have hclimb : ∀ r, r ≤ n - 2 →
        min (n - 1 - r + 1) (n + D - 4 - (n - 1 - r)) ≤ a (n - 1 - r) := by
      intro r hr
      induction r with
      | zero =>
        simp only [Nat.sub_zero]
        have : n + D - 4 - (n - 1) = D - 3 := by omega
        rw [this]
        exact (min_le_right _ _).trans hend
      | succ r ih =>
        have ih' := ih (by omega)
        have hst := hstep (n - 1 - r) (by omega) (by omega)
        rw [show n - 1 - (r + 1) = n - 1 - r - 1 by omega]
        omega
    have hclimb_all : ∀ k ∈ Finset.Icc 1 (n - 1), min (k + 1) (n + D - 4 - k) ≤ a k := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have h := hclimb (n - 1 - k) (by omega)
      rwa [show n - 1 - (n - 1 - k) = k by omega] at h
    have hL_le : L_climb D n ≤ ∑ t ∈ Finset.Icc 1 e, hD D (w.take t) +
        ∑ k ∈ Finset.Icc 1 (n - 1), a k := by
      unfold L_climb
      have hs := Finset.sum_le_sum hclimb_all
      omega
    have hBW := L_climb_ge_BW hD4 hn3D
    have hW := two_BW_eval_eq hD4 hn3
    rw [← ha_sum] at hsum
    omega
  · push_neg at hn5D
    have hk0_ge : 2 * D ≤ n - D - 4 := by omega
    have hk0_le : n - D - 4 ≤ n - 1 := by omega
    have hstep_cap : ∀ k, 2 * D ≤ k → k ≤ n - 1 → min (2 * D) (a k + 1) ≤ a (k - 1) := by
      intro k hk2D hkn
      rcases lt_or_ge (a k) (2 * D) with hlt_2D | hge_2D
      · by_contra hlt_k
        push_neg at hlt_k
        have hlt_min : a k + 1 ≤ min (2 * D) (a k + 1) := by omega
        have hnot : ¬ (a k + 1 ≤ a (k - 1)) := by omega
        have hsk : a k < k := by omega
        have hpeel := hpeel_k k (by omega) hkn
        have hpn := P_peel_N_add (D := D) (k := k) (s := a k) (by omega) (by omega) (by omega)
        have hk_eq := ha_spec k (by omega) hkn
        have hk_prev := ha_spec (k - 1) (by omega) (by omega)
        rw [hk_eq, hpn, hk_prev] at hpeel
        exact hno_small k (by omega) hkn hsk (by omega) (by omega)
      · have hpeel := hpeel_k k (by omega) hkn
        have hk_eq := ha_spec k (by omega) hkn
        have hk_prev := ha_spec (k - 1) (by omega) (by omega)
        have hm := P_peel_mono (by omega : 2 ≤ D)
          (by rw [hk_eq]; omega : N_binom D k + 2 * D ≤ hD D (w.take (e + k)))
        have hpn := P_peel_N_add (D := D) (k := k) (s := 2 * D) (by omega) (by omega) (by omega)
        rw [hpn] at hm
        rw [hk_prev] at hpeel
        exact (min_le_left _ _).trans (by omega)
    have htail : ∀ r, r ≤ D + 3 →
        min (2 * D) (n + D - 4 - (n - 1 - r)) ≤ a (n - 1 - r) := by
      intro r hr
      induction r with
      | zero =>
        simp only [Nat.sub_zero]
        have : n + D - 4 - (n - 1) = D - 3 := by omega
        rw [this]
        exact (min_le_right _ _).trans hend
      | succ r ih =>
        have ih' := ih (by omega)
        have hst := hstep_cap (n - 1 - r) (by omega) (by omega)
        rw [show n - 1 - (r + 1) = n - 1 - r - 1 by omega]
        omega
    have hk0_val : 2 * D ≤ a (n - D - 4) := by
      have h := htail (D + 3) le_rfl
      rw [show n - 1 - (D + 3) = n - D - 4 by omega,
        show n + D - 4 - (n - D - 4) = 2 * D by omega, min_self] at h
      exact h
    have hflat : ∀ k, 2 * D - 1 ≤ k → k ≤ n - D - 4 → 2 * D ≤ a k := by
      intro k hk1 hk2
      have hdown : ∀ r, r ≤ (n - D - 4) - k → 2 * D ≤ a (n - D - 4 - r) := by
        intro r hr
        induction r with
        | zero => simpa using hk0_val
        | succ r ih =>
          have ih' := ih (by omega)
          have hst := hstep_cap (n - D - 4 - r) (by omega) (by omega)
          rw [show n - D - 4 - (r + 1) = n - D - 4 - r - 1 by omega]
          omega
      have h := hdown (n - D - 4 - k) le_rfl
      rwa [show n - D - 4 - (n - D - 4 - k) = k by omega] at h
    have hIcc_flat : Finset.Icc (2 * D - 1) (n - D - 5) ⊆ Finset.Icc 1 (n - 1) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    have hIcc_tail : Finset.Icc (n - D - 4) (n - 1) ⊆ Finset.Icc 1 (n - 1) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    have hdisj : Disjoint (Finset.Icc (2 * D - 1) (n - D - 5))
        (Finset.Icc (n - D - 4) (n - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_sub : ∑ k ∈ Finset.Icc (2 * D - 1) (n - D - 5), a k +
          ∑ k ∈ Finset.Icc (n - D - 4) (n - 1), a k ≤
        ∑ k ∈ Finset.Icc 1 (n - 1), a k := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.union_subset hIcc_flat hIcc_tail)
    have hflat_lb : 2 * D * (n - 3 * D - 3) ≤
        ∑ k ∈ Finset.Icc (2 * D - 1) (n - D - 5), a k := by
      have hs : ∑ k ∈ Finset.Icc (2 * D - 1) (n - D - 5), 2 * D ≤
          ∑ k ∈ Finset.Icc (2 * D - 1) (n - D - 5), a k := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        exact hflat k hk.1 (by omega)
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hs
      rw [show n - D - 5 + 1 - (2 * D - 1) = n - 3 * D - 3 by omega, mul_comm] at hs
      exact hs
    have htail_lb : 2 * ∑ k ∈ Finset.Icc (n - D - 4) (n - 1), a k ≥
        (D + 4) * (3 * D - 3) := by
      have hs : ∑ k ∈ Finset.Icc (n - D - 4) (n - 1), (n + D - 4 - k) ≤
          ∑ k ∈ Finset.Icc (n - D - 4) (n - 1), a k := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have ht := htail (n - 1 - k) (by omega)
        rw [show n - 1 - (n - 1 - k) = k by omega,
          min_eq_right (show n + D - 4 - k ≤ 2 * D by omega)] at ht
        exact ht
      have hbij : ∑ k ∈ Finset.Icc (n - D - 4) (n - 1), (n + D - 4 - k) =
          ∑ j ∈ Finset.Icc (D - 3) (2 * D), j := by
        refine Finset.sum_bij (fun k _ => n + D - 4 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; dsimp only at heq; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨n + D - 4 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro _ _; rfl
      have hsplit_t : Finset.Icc 1 (2 * D) =
          Finset.Icc 1 (D - 4) ∪ Finset.Icc (D - 3) (2 * D) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdj_t : Disjoint (Finset.Icc 1 (D - 4)) (Finset.Icc (D - 3) (2 * D)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hs2D := asymp_sum_Icc_two (2 * D)
      have hsD4 := asymp_sum_Icc_two (D - 4)
      rw [hsplit_t, Finset.sum_union hdj_t] at hs2D
      have hsum_val : 2 * ∑ j ∈ Finset.Icc (D - 3) (2 * D), j = (D + 4) * (3 * D - 3) := by
        set d := D - 4
        have hD_eq : D = d + 4 := by omega
        rw [hD_eq] at hs2D ⊢
        rw [show 2 * (d + 4) = 2 * d + 8 by omega, show d + 4 - 3 = d + 1 by omega] at hs2D ⊢
        rw [show d + 4 + 4 = d + 8 by omega, show 3 * (d + 4) - 3 = 3 * d + 9 by omega]
        have h2sub : 2 * ∑ j ∈ Finset.Icc (d + 1) (2 * d + 8), j +
              2 * ∑ k ∈ Finset.Icc 1 d, k =
            (2 * d + 8) * (2 * d + 8 + 1) := by
          have := show 2 * (∑ x ∈ Finset.Icc 1 d, x +
              ∑ j ∈ Finset.Icc (d + 1) (2 * d + 8), j) =
            (2 * d + 8) * (2 * d + 8 + 1) from hs2D
          omega
        rw [hsD4] at h2sub
        have halg : (d + 8) * (3 * d + 9) + d * (d + 1) = (2 * d + 8) * (2 * d + 8 + 1) := by ring
        omega
      linarith
    have hW := two_BW_eval_eq hD4 hn3
    have hflat_lb2 : 4 * D * (n - 3 * D - 3) ≤
        2 * ∑ k ∈ Finset.Icc (2 * D - 1) (n - D - 5), a k := by linarith
    have h2_gap : 2 * (D - 2) * n + (D - 1) * (D - 4) <
        4 * D * (n - 3 * D - 3) + (D + 4) * (3 * D - 3) := by
      have hid := asymp_cap_tail_ineq (D - 4) (n - 5 * D)
      have h1 : D - 4 + 4 = D := by omega
      have h2 : 5 * D + (n - 5 * D) = n := by omega
      dsimp only at hid
      rwa [h1, h2] at hid
    rw [← ha_sum] at hsum
    omega

/-- **Theorem B2 (Exact `F_D^{nest}(N_D(n) - 2)` for `n ≥ max (2 * D + 2) (3 * D - 6)`):** -/
theorem top_minus_two_exact_linear {D n : ℕ} (hD4 : 4 ≤ D)
    (hn : max (2 * D + 2) (3 * D - 6) ≤ n) :
    hD D (W_Dn D n) = N_binom D n - 2 ∧
    hD1 D (W_Dn D n) + (D + 2) =
      N_binom (D + 1) n + (D - 2) * (n - 1) + N_binom 2 (D - 1) ∧
    (∀ w : EntryWord, ValidWord D w → hD D w = N_binom D n - 2 →
      hD1 D (W_Dn D n) ≤ hD1 D w) := by
  have hn3 : 3 ≤ n := by
    have := (le_max_left _ _).trans hn
    omega
  obtain ⟨h1, h2⟩ := W_Dn_eval (by omega : 3 ≤ D) hn3
  exact ⟨h1, h2, fun _ hw hx => top_minus_two_optimal_linear hD4 hn hw hx⟩

/-!
## Part 2: Asymptotic Deficit Band `Θ_D(n^{D-1})` and Exact Leading Constants

This part formalizes the full asymptotic characterization of the Problem 1 deficit
`delta_nest D x := F_nest D x - Macaulay.Phi D x` over all `D ≥ 3`, together with the sharp
limits `delta_3(z_n) / n^2 → 1 / 32`, `delta_4(z_n) / n^3 → 1 / 384`, and
`delta_4(tilde_z_n) / n^3 → 1 / 48`.
-/

/-! ### Section 1: Problem 1 Extremal Definitions and Integer Binomial Kernel `K_binom_int` -/

/-- Minimum `(D+1)`-sum achievable by a valid nested-chain word realizing `x` at level `D`. -/
noncomputable def F_nest (D x : ℕ) : ℕ :=
  sInf {y : ℕ | ∃ w : EntryWord, ValidWord D w ∧ hD D w = x ∧ hD1 D w = y}

/-- Deficit `F_nest D x - Macaulay.Phi D x` above the Macaulay lower bound. -/
noncomputable def delta_nest (D x : ℕ) : ℕ :=
  F_nest D x - Macaulay.Phi D x

/-- Word-level excess above `Macaulay.Phi D (hD D w)`. -/
def wordDeficit (D : ℕ) (w : EntryWord) : ℕ :=
  hD1 D w - Macaulay.Phi D (hD D w)

/-- Alias clarifying `OpenProb1Asymp.wordDeficit` as the Macaulay excess. -/
abbrev wordExcess := wordDeficit

theorem F_nest_le_of_word {D x : ℕ} {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = x) :
    F_nest D x ≤ hD1 D w :=
  Nat.sInf_le ⟨w, hw, hx, rfl⟩

theorem le_F_nest_of_forall {D x m : ℕ}
    (hne : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x)
    (hm : ∀ w : EntryWord, ValidWord D w → hD D w = x → m ≤ hD1 D w) :
    m ≤ F_nest D x := by
  obtain ⟨w0, hw0, hx0⟩ := hne
  exact le_csInf ⟨hD1 D w0, w0, hw0, hx0, rfl⟩ fun y ⟨w, hw, hx, hy⟩ => hy ▸ hm w hw hx

theorem Phi_le_F_nest {D x : ℕ} (hD_pos : 1 ≤ D)
    (hne : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x) :
    Macaulay.Phi D x ≤ F_nest D x :=
  le_F_nest_of_forall hne fun _ hw hx => hx ▸ Phi_hD_le_hD1 hD_pos hw

theorem le_delta_nest_of_forall {D x L : ℕ}
    (hne : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x)
    (hL : ∀ w : EntryWord, ValidWord D w → hD D w = x → Macaulay.Phi D x + L ≤ hD1 D w) :
    L ≤ delta_nest D x := by
  have hF := le_F_nest_of_forall hne hL
  dsimp [delta_nest]
  omega

theorem delta_nest_le_of_word {D x U : ℕ} {w : EntryWord}
    (hw : ValidWord D w) (hx : hD D w = x) (hU : hD1 D w ≤ Macaulay.Phi D x + U) :
    delta_nest D x ≤ U := by
  have hF := F_nest_le_of_word hw hx
  dsimp [delta_nest]
  omega

/-- Signed integer binomial kernel `K_binom_int a s`: `1` at `a = 0`, `(N_binom a s : ℤ)` for
`a ≥ 1`. Satisfies Pascal's recurrence
`K_binom_int (a + 1) (s + 1) = K_binom_int (a + 1) s + K_binom_int a (s + 1)`
for all `a, s : ℕ`. -/
def K_binom_int (a s : ℕ) : ℤ :=
  if a = 0 then 1 else (N_binom a s : ℤ)

@[simp] theorem K_binom_int_zero_left (s : ℕ) : K_binom_int 0 s = 1 := by
  simp [K_binom_int]

@[simp] theorem K_binom_int_succ_zero (a : ℕ) : K_binom_int (a + 1) 0 = 0 := by
  simp [K_binom_int]

@[simp] theorem K_binom_int_one_left (s : ℕ) : K_binom_int 1 s = (s : ℤ) := by
  simp [K_binom_int, N_binom_one_left]

@[simp] theorem K_binom_int_succ (a s : ℕ) : K_binom_int (a + 1) s = (N_binom (a + 1) s : ℤ) := rfl

theorem K_binom_int_nonneg (a s : ℕ) : 0 ≤ K_binom_int a s := by
  unfold K_binom_int
  split_ifs <;> positivity

theorem K_binom_int_pascal (a s : ℕ) :
    K_binom_int (a + 1) (s + 1) = K_binom_int (a + 1) s + K_binom_int a (s + 1) := by
  cases a with
  | zero =>
    simp [K_binom_int, N_binom_one_left]
  | succ a =>
    simp only [K_binom_int, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hpas := N_binom_pascal (j := a + 1) (n := s + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hpas
    omega

theorem K_binom_int_sum_Icc (m S : ℕ) :
    ∑ s ∈ Finset.Icc 1 S, K_binom_int m s = K_binom_int (m + 1) S := by
  cases m with
  | zero =>
    simp [K_binom_int, N_binom_one_left]
  | succ m =>
    have hsum := asymp_sum_N_binom_Icc (D := m + 1) (by omega) S
    simp only [K_binom_int, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact_mod_cast hsum

theorem K_binom_int_sum_range {D : ℕ} (hD : 1 ≤ D) (ℓ : ℕ) :
    ∑ m ∈ Finset.range D, K_binom_int m ℓ = (N_binom (D - 1) (ℓ + 1) : ℤ) := by
  induction D with
  | zero => omega
  | succ D ih =>
    cases D with
    | zero => simp [K_binom_int, N_binom_zero_left]
    | succ D =>
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [Nat.add_sub_cancel, K_binom_int, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      have hpas := N_binom_pascal (j := D) (n := ℓ + 1)
      cases D with
      | zero =>
        simp [N_binom_zero_left, N_binom_one_left]
        ring
      | succ D =>
        have h := hpas (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h
        omega

private theorem asymp_pascal_table_sum (F : ℕ → ℕ → ℤ)
    (h0 : ∀ s, F s 0 = 1)
    (hrec : ∀ s j, F (s + 1) (j + 1) = F s (j + 1) + F (s + 1) j) :
    ∀ s a, F s a = ∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a - k) s := by
  intro s
  induction s with
  | zero =>
    intro a
    rw [Finset.sum_range_succ, Nat.sub_self, K_binom_int_zero_left, mul_one]
    have hzero : ∑ k ∈ Finset.range a, F 0 k * K_binom_int (a - k) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hka : k < a := Finset.mem_range.mp hk
      obtain ⟨d, hd⟩ : ∃ d, a - k = d + 1 := ⟨a - k - 1, by omega⟩
      rw [hd, K_binom_int_succ_zero, mul_zero]
    rw [hzero, zero_add]
  | succ s ihs =>
    intro a
    induction a with
    | zero =>
      simp [h0]
    | succ a iha =>
      rw [hrec s a, ihs (a + 1), iha]
      calc
        ∑ k ∈ Finset.range (a + 1 + 1), F 0 k * K_binom_int (a + 1 - k) s +
            ∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a - k) (s + 1)
            = (∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a + 1 - k) s +
                F 0 (a + 1) * K_binom_int (a + 1 - (a + 1)) s) +
              ∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a - k) (s + 1) := by
              rw [Finset.sum_range_succ (fun k => F 0 k * K_binom_int (a + 1 - k) s) (a + 1)]
        _ = (∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a + 1 - k) s +
                ∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a - k) (s + 1)) +
              F 0 (a + 1) * K_binom_int 0 (s + 1) := by
              simp only [Nat.sub_self, K_binom_int_zero_left]
              ring
        _ = ∑ k ∈ Finset.range (a + 1), F 0 k * K_binom_int (a + 1 - k) (s + 1) +
              F 0 (a + 1) * K_binom_int (a + 1 - (a + 1)) (s + 1) := by
              congr 1
              · rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k hk => ?_
                have hka : k < a + 1 := Finset.mem_range.mp hk
                have hsub : a + 1 - k = (a - k) + 1 := by omega
                rw [hsub, K_binom_int_pascal, mul_add]
              · simp
        _ = ∑ k ∈ Finset.range (a + 1 + 1), F 0 k * K_binom_int (a + 1 - k) (s + 1) := by
              rw [Finset.sum_range_succ (fun k => F 0 k * K_binom_int (a + 1 - k) (s + 1))
                (a + 1)]

private theorem asymp_replicate_append_one (s : ℕ) :
    List.replicate (s + 1) 1 = List.replicate s 1 ++ [1] := by
  induction s with
  | zero => rfl
  | succ s ih =>
    calc
      List.replicate (s + 2) 1 = 1 :: List.replicate (s + 1) 1 := rfl
      _ = 1 :: (List.replicate s 1 ++ [1]) := by rw [ih]
      _ = List.replicate (s + 1) 1 ++ [1] := rfl

private theorem asymp_evalFun_append_one_succ (w : EntryWord) (j : ℕ) :
    evalFun (w ++ [1]) (j + 1) = evalFun w (j + 1) + evalFun (w ++ [1]) j := by
  rw [evalFun_succ]
  simp

theorem asymp_evalFun_append_ones_int (P : EntryWord) (s a : ℕ) :
    (evalFun (P ++ List.replicate s 1) a : ℤ) =
      ∑ k ∈ Finset.range (a + 1), (evalFun P k : ℤ) * K_binom_int (a - k) s := by
  let F : ℕ → ℕ → ℤ := fun t j => (evalFun (P ++ List.replicate t 1) j : ℤ)
  have h0 : ∀ t, F t 0 = 1 := fun t => by simp [F]
  have hrec : ∀ t j, F (t + 1) (j + 1) = F t (j + 1) + F (t + 1) j := by
    intro t j
    dsimp [F]
    rw [asymp_replicate_append_one, ← List.append_assoc, asymp_evalFun_append_one_succ]
    push_cast
    ring
  simpa [F] using asymp_pascal_table_sum F h0 hrec s a

/-- Natural-number buffer trajectory `N_binom j i - N_binom (j - 1) u`. -/
def X_buf_nat (i u j : ℕ) : ℕ :=
  N_binom j i - N_binom (j - 1) u

/-- Signed integer buffer trajectory `1` at `j = 0` and
`K_binom_int j i - K_binom_int (j - 1) u` for `j ≥ 1`. -/
def X_buf_int (i u : ℕ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => K_binom_int (j + 1) i - K_binom_int j u

theorem X_buf_nat_cast_eq {i u j : ℕ} (hj : 1 ≤ j) (hu : 1 ≤ u) (hui : u ≤ i) :
    (X_buf_nat i u j : ℤ) = X_buf_int i u j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi1 : 1 ≤ i := le_trans hu hui
      have h0u : N_binom 0 u = 1 := N_binom_zero_left hu
      simp only [X_buf_nat, X_buf_int, Nat.sub_self, h0u, K_binom_int_zero_left]
      simp only [show (0 + 1 : ℕ) = 1 by rfl, N_binom_one_left, K_binom_int_one_left]
      omega
    | succ j =>
      have hi1 : 1 ≤ i := le_trans hu hui
      have hmono : N_binom (j + 1) u ≤ N_binom (j + 1) i := N_binom_mono (j + 1) hui
      have hpas := N_binom_pascal (j := j + 1) (n := i) (by omega) hi1
      have hj2 : j + 1 + 1 = j + 2 := by omega
      have hpas' : N_binom (j + 2) i = N_binom (j + 2) (i - 1) + N_binom (j + 1) i := by
        rwa [hj2] at hpas
      have hle2 : N_binom (j + 1) u ≤ N_binom (j + 2) i := by omega
      have hle : N_binom (j + 1 + 1 - 1) u ≤ N_binom (j + 1 + 1) i := by
        rwa [Nat.add_sub_cancel, hj2]
      dsimp only [X_buf_nat, X_buf_int]
      rw [Nat.cast_sub hle, Nat.add_sub_cancel, K_binom_int_succ, K_binom_int_succ]

theorem X_buf_int_expand (i₁ u₁ s a : ℕ) :
    X_buf_int (i₁ + s) (u₁ + s) a =
      ∑ k ∈ Finset.range (a + 1), X_buf_int i₁ u₁ k * K_binom_int (a - k) s := by
  let G : ℕ → ℕ → ℤ := fun t j => X_buf_int (i₁ + t) (u₁ + t) j
  have h0 : ∀ t, G t 0 = 1 := fun _ => rfl
  have hrec : ∀ t j, G (t + 1) (j + 1) = G t (j + 1) + G (t + 1) j := by
    intro t j
    cases j with
    | zero =>
      simp only [G, X_buf_int, K_binom_int_zero_left, K_binom_int_succ,
        show (0 + 1 : ℕ) = 1 by rfl, N_binom_one_left]
      omega
    | succ j =>
      simp only [G, X_buf_int]
      have h1 := K_binom_int_pascal (j + 1) (i₁ + t)
      have h2 := K_binom_int_pascal j (u₁ + t)
      have hi : i₁ + (t + 1) = i₁ + t + 1 := by omega
      have hu : u₁ + (t + 1) = u₁ + t + 1 := by omega
      rw [hi, hu, h1, h2]
      ring
  simpa [G] using asymp_pascal_table_sum G h0 hrec s a

/-- Signed prefix excess coefficients `d_k := evalFun P k - X_buf_int i₁ u₁ k`. -/
def asymp_d (P : EntryWord) (i₁ u₁ k : ℕ) : ℤ :=
  (evalFun P k : ℤ) - X_buf_int i₁ u₁ k

/-- Signed discrepancy `Q_asymp := X_buf_int (i₁ + s) (u₁ + s) D - evalFun (P ++ [1]*s) D`.
Non-positive (`≤ 0`) on aligned prefixes where `evalFun ≥ twoTermTarget`. -/
def Q_asymp (D : ℕ) (P : EntryWord) (i₁ u₁ s : ℕ) : ℤ :=
  X_buf_int (i₁ + s) (u₁ + s) D - (evalFun (P ++ List.replicate s 1) D : ℤ)

theorem Q_poly_eq (D : ℕ) (P : EntryWord) (i₁ u₁ s : ℕ) :
    Q_asymp D P i₁ u₁ s =
      ∑ k ∈ Finset.Icc 1 D, (- asymp_d P i₁ u₁ k) * K_binom_int (D - k) s := by
  unfold Q_asymp asymp_d
  rw [X_buf_int_expand, asymp_evalFun_append_ones_int, ← Finset.sum_sub_distrib]
  have hk0 :
      (X_buf_int i₁ u₁ 0 * K_binom_int (D - 0) s -
        (evalFun P 0 : ℤ) * K_binom_int (D - 0) s) = 0 := by
    simp [X_buf_int]
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos D), hk0, zero_add]
  have hIco : Finset.Ico 1 (D + 1) = Finset.Icc 1 D := Finset.Ico_succ_right_eq_Icc 1 D
  rw [hIco]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem neg_Q_poly_eq (D : ℕ) (P : EntryWord) (i₁ u₁ s : ℕ) :
    - Q_asymp D P i₁ u₁ s =
      ∑ k ∈ Finset.Icc 1 D, asymp_d P i₁ u₁ k * K_binom_int (D - k) s := by
  rw [Q_poly_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem neg_Q_sum_Icc (D : ℕ) (P : EntryWord) (i₁ u₁ S : ℕ) :
    (evalFun (P ++ List.replicate S 1) (D + 1) : ℤ) - X_buf_int (i₁ + S) (u₁ + S) (D + 1) =
      ((evalFun P (D + 1) : ℤ) - X_buf_int i₁ u₁ (D + 1)) +
        ∑ s ∈ Finset.Icc 1 S, (- Q_asymp D P i₁ u₁ s) := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hIcc : Finset.Icc 1 (S + 1) = insert (S + 1) (Finset.Icc 1 S) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : S + 1 ∉ Finset.Icc 1 S := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hev : evalFun (P ++ List.replicate (S + 1) 1) (D + 1) =
        evalFun (P ++ List.replicate S 1) (D + 1) +
          evalFun (P ++ List.replicate (S + 1) 1) D := by
      rw [asymp_replicate_append_one, ← List.append_assoc, asymp_evalFun_append_one_succ]
    have hx : X_buf_int (i₁ + (S + 1)) (u₁ + (S + 1)) (D + 1) =
        X_buf_int (i₁ + S) (u₁ + S) (D + 1) +
          X_buf_int (i₁ + (S + 1)) (u₁ + (S + 1)) D := by
      have hi : i₁ + (S + 1) = i₁ + S + 1 := by omega
      have hu : u₁ + (S + 1) = u₁ + S + 1 := by omega
      cases D with
      | zero =>
        simp only [X_buf_int, K_binom_int_zero_left, K_binom_int_succ,
          show (0 + 1 : ℕ) = 1 by rfl, N_binom_one_left]
        omega
      | succ j =>
        simp only [X_buf_int, hi, hu]
        rw [K_binom_int_pascal (j + 1) (i₁ + S), K_binom_int_pascal j (u₁ + S)]
        ring
    simp only [Q_asymp] at ih ⊢
    omega

/-! ### Section 2: Two-Term Trajectory, Downward Stability, and Suffix Localization -/

/-- Canonical two-term count `N_binom D i - N_binom (D - 1) u - N_binom (D - 2) v`. -/
def twoTermTarget (D i u v : ℕ) : ℕ :=
  N_binom D i - N_binom (D - 1) u - N_binom (D - 2) v

private theorem twoTerm_rem_lt {D i u v : ℕ} (hD : 3 ≤ D) (hui : u + 1 ≤ i) (hvu : v ≤ u) :
    N_binom (D - 1) u + N_binom (D - 2) v < N_binom (D - 1) i := by
  have h1 : N_binom (D - 1) (u + 1) = N_binom (D - 1) u + N_binom (D - 2) (u + 1) := by
    have hp := N_binom_pascal (j := D - 2) (n := u + 1) (by omega) (by omega)
    have hD1 : D - 2 + 1 = D - 1 := by omega
    rw [hD1, Nat.add_sub_cancel] at hp
    exact hp
  have h2 : N_binom (D - 2) v < N_binom (D - 2) (u + 1) :=
    N_binom_strictMono (j := D - 2) (by omega) (by omega)
  have h3 : N_binom (D - 1) (u + 1) ≤ N_binom (D - 1) i := N_binom_mono (D - 1) hui
  omega

theorem twoTermTarget_band {D i u v : ℕ} (hD : 3 ≤ D) (hui : u + 1 ≤ i) (hvu : v ≤ u) :
    N_binom D (i - 1) < twoTermTarget D i u v ∧ twoTermTarget D i u v ≤ N_binom D i := by
  have hrem := twoTerm_rem_lt hD hui hvu
  have hpas := N_binom_pascal (j := D - 1) (n := i) (by omega) (by omega)
  have hD1 : D - 1 + 1 = D := by omega
  rw [hD1] at hpas
  dsimp [twoTermTarget]
  omega

theorem twoTermCan_Phi {D i u v : ℕ} (hD : 3 ≤ D) (hui : u + 1 ≤ i) (hvu : v ≤ u) :
    Macaulay.Phi D (twoTermTarget D i u v) = twoTermTarget (D + 1) i u v := by
  have hrem := twoTerm_rem_lt hD hui hvu
  have hsub : twoTermTarget D i u v = N_binom D i - (N_binom (D - 1) u + N_binom (D - 2) v) := by
    dsimp [twoTermTarget]
    omega
  rw [hsub]
  have hphi := asymp_Phi_N_sub_le (D := D) (n := i) (c := N_binom (D - 1) u + N_binom (D - 2) v)
    (by omega) (by omega) hrem
  have hup : Macaulay.up (D - 1) (N_binom (D - 1) u + N_binom (D - 2) v) =
      N_binom D u + N_binom (D - 1) v := by
    cases u with
    | zero =>
      have hv0 : v = 0 := by omega
      simp [hv0]
    | succ u =>
      have hD1 : D - 1 = (D - 2) + 1 := by omega
      have hch1 : N_binom (D - 1) (u + 1) = Nat.choose (u + 1 + D - 2) (D - 1) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
      have hch2 : N_binom (D - 2) (u + 2) = Nat.choose (u + 1 + D - 2) (D - 2) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
      have hlt : N_binom (D - 2) v < Nat.choose (u + 1 + D - 2) (D - 2) := by
        rw [← hch2]
        exact N_binom_strictMono (j := D - 2) (by omega) (by omega)
      rw [hch1, hD1, Macaulay.up_split hlt]
      have hleft : Nat.choose (u + 1 + D - 2 + 1) (D - 2 + 2) = N_binom D (u + 1) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1 <;> omega
      have hright : Macaulay.up (D - 2) (N_binom (D - 2) v) = N_binom (D - 1) v := by
        cases v with
        | zero =>
          rw [N_binom_zero_right, N_binom_zero_right]
          cases D - 2 <;> simp [Macaulay.up]
        | succ v =>
          rw [N_binom_eq_choose (by omega), Macaulay.up_choose (by omega),
            N_binom_eq_choose (by omega)]
          congr 1 <;> omega
      have hD21 : D - 2 + 1 = D - 1 := by omega
      rw [hleft, hright, hD21]
  rw [hup] at hphi
  dsimp [twoTermTarget]
  rw [show D + 1 - 2 = D - 1 by omega]
  omega

theorem twoTermCan_peel {D i u v : ℕ} (hD3 : 3 ≤ D) (hui : u + 1 ≤ i) (hvu : v ≤ u) :
    P_peel D (twoTermTarget D i u v) = twoTermTarget D (i - 1) (u - 1) (v - 1) := by
  have hband := twoTermTarget_band hD3 hui hvu
  have hrem := twoTerm_rem_lt hD3 hui hvu
  let b := i + D - 1
  have hcb1 : Nat.choose (b - 1) D = N_binom D (i - 1) := by
    rw [N_binom_eq_choose (by omega)]
    congr 1; omega
  have hcb : Nat.choose b D = N_binom D i := by
    rw [N_binom_eq_choose (by omega)]
  have hlmax := Macaulay.Lmax_eq (D := D) (x := twoTermTarget D i u v) (b := b)
    (by omega) (hcb1 ▸ hband.1) (hcb ▸ hband.2)
  have hb1 : Nat.choose (b - 1) (D - 1) = N_binom (D - 1) i := by
    rw [N_binom_eq_choose (by omega)]
    congr 1; omega
  have hdiff : Nat.choose b D - twoTermTarget D i u v =
      N_binom (D - 1) u + N_binom (D - 2) v := by
    rw [hcb]
    have hpas := N_binom_pascal (j := D - 1) (n := i) (by omega) (by omega)
    have hD1 : D - 1 + 1 = D := by omega
    rw [hD1] at hpas
    dsimp [twoTermTarget]
    omega
  rw [hb1, hdiff] at hlmax
  have hlow : Macaulay.low (D - 1) (N_binom (D - 1) u + N_binom (D - 2) v) =
      N_binom (D - 2) u + (if v = 0 then 0 else N_binom (D - 3) v) := by
    cases u with
    | zero =>
      have hv0 : v = 0 := by omega
      simp [hv0]
    | succ u =>
      have hD1 : D - 1 = (D - 2) + 1 := by omega
      have hch1 : N_binom (D - 1) (u + 1) = Nat.choose (u + 1 + D - 2) (D - 1) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
      have hch2 : N_binom (D - 2) (u + 2) = Nat.choose (u + 1 + D - 2) (D - 2) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
      have hlt : N_binom (D - 2) v < Nat.choose (u + 1 + D - 2) (D - 2) := by
        rw [← hch2]
        exact N_binom_strictMono (j := D - 2) (by omega) (by omega)
      have ha : D - 2 + 1 ≤ u + 1 + D - 2 := by omega
      rw [hch1, hD1, Macaulay.low_split hlt ha]
      have hleft : Nat.choose (u + 1 + D - 2 - 1) (D - 2) = N_binom (D - 2) (u + 1) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
      have hright : Macaulay.low (D - 2) (N_binom (D - 2) v) =
          if v = 0 then 0 else N_binom (D - 3) v := by
        cases v with
        | zero => simp
        | succ v =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          by_cases hD3' : D = 3
          · subst hD3'
            simp [N_binom_one_left, N_binom_zero_left, Macaulay.low_one]
          · have hD4 : 4 ≤ D := by omega
            have hD2 : D - 2 = (D - 3) + 1 := by omega
            have hvch : N_binom (D - 2) (v + 1) =
                Nat.choose (v + 1 + D - 3) (D - 2) + 0 := by
              rw [N_binom_eq_choose (by omega), add_zero]
              congr 1; omega
            have hpos : 0 < Nat.choose (v + 1 + D - 3) (D - 3) :=
              Nat.choose_pos (by omega)
            rw [hvch, hD2, Macaulay.low_split hpos (by omega)]
            have hz : Macaulay.low (D - 3) 0 = 0 := by cases D - 3 <;> simp [Macaulay.low]
            rw [hz, add_zero, N_binom_eq_choose (by omega)]
            congr 1; omega
      rw [hleft, hright]
  have hpas_i : N_binom D i = N_binom D (i - 1) + N_binom (D - 1) i := by
    have h := N_binom_pascal (j := D - 1) (n := i) (by omega) (by omega)
    have hD1 : D - 1 + 1 = D := by omega
    rwa [hD1] at h
  have hpas_u : N_binom (D - 1) u = N_binom (D - 1) (u - 1) + N_binom (D - 2) u := by
    cases u with
    | zero => simp
    | succ u =>
      have h := N_binom_pascal (j := D - 2) (n := u + 1) (by omega) (by omega)
      have hD1 : D - 2 + 1 = D - 1 := by omega
      rwa [hD1, Nat.add_sub_cancel] at h
  have hpas_v : N_binom (D - 2) v =
      N_binom (D - 2) (v - 1) + (if v = 0 then 0 else N_binom (D - 3) v) := by
    cases v with
    | zero => simp
    | succ v =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hD3' : D = 3
      · subst hD3'
        simp [N_binom_one_left, N_binom_zero_left]
      · have h := N_binom_pascal (j := D - 3) (n := v + 1) (by omega) (by omega)
        have hD2 : D - 3 + 1 = D - 2 := by omega
        rwa [hD2, Nat.add_sub_cancel] at h
  have hlow_le :
      N_binom (D - 2) u + (if v = 0 then 0 else N_binom (D - 3) v) ≤ N_binom (D - 1) i := by
    have h1 : N_binom (D - 2) u ≤ N_binom (D - 1) u := by omega
    have h2 : (if v = 0 then 0 else N_binom (D - 3) v) ≤ N_binom (D - 2) v := by omega
    omega
  unfold P_peel Lmax
  rw [hlmax, hlow]
  dsimp [twoTermTarget]
  omega

theorem twoTermTarget_peel_iter {D i u v : ℕ} (hD3 : 3 ≤ D) (hui : u + 1 ≤ i) (hvu : v ≤ u) :
    ∀ r ≤ i,
      (P_peel D)^[r] (twoTermTarget D i u v) = twoTermTarget D (i - r) (u - r) (v - r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hri
    rw [Function.iterate_succ_apply', ih (by omega),
      twoTermCan_peel hD3 (by omega) (by omega)]
    rw [show i - r - 1 = i - (r + 1) by omega, show u - r - 1 = u - (r + 1) by omega,
      show v - r - 1 = v - (r + 1) by omega]

theorem twoTermTarget_sum {D i u v : ℕ} (hD3 : 3 ≤ D) (hui : u + 1 ≤ i) (hvu : v ≤ u) :
    ∑ r ∈ Finset.range i, twoTermTarget D (i - r) (u - r) (v - r) =
      twoTermTarget (D + 1) i u v := by
  induction i generalizing u v with
  | zero => omega
  | succ i ih =>
    rw [Finset.sum_range_succ']
    have hstep :
        ∑ r ∈ Finset.range i, twoTermTarget D (i + 1 - (r + 1)) (u - (r + 1)) (v - (r + 1)) =
          twoTermTarget (D + 1) i (u - 1) (v - 1) := by
      have hcongr :
          ∑ r ∈ Finset.range i, twoTermTarget D (i + 1 - (r + 1)) (u - (r + 1)) (v - (r + 1)) =
            ∑ r ∈ Finset.range i, twoTermTarget D (i - r) (u - 1 - r) (v - 1 - r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1 <;> omega
      rw [hcongr]
      cases i with
      | zero => simp [twoTermTarget]
      | succ i => exact ih (by omega) (by omega)
    rw [hstep, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
    have hpas_i : N_binom (D + 1) (i + 1) = N_binom (D + 1) i + N_binom D (i + 1) := by
      have h := N_binom_pascal (j := D) (n := i + 1) (by omega) (by omega)
      rwa [Nat.add_sub_cancel] at h
    have hpas_u : N_binom D u = N_binom D (u - 1) + N_binom (D - 1) u := by
      cases u with
      | zero => simp
      | succ u =>
        have h := N_binom_pascal (j := D - 1) (n := u + 1) (by omega) (by omega)
        have hD1 : D - 1 + 1 = D := by omega
        rwa [hD1, Nat.add_sub_cancel] at h
    have hpas_v : N_binom (D - 1) v = N_binom (D - 1) (v - 1) + N_binom (D - 2) v := by
      cases v with
      | zero => simp
      | succ v =>
        have h := N_binom_pascal (j := D - 2) (n := v + 1) (by omega) (by omega)
        have hD1 : D - 2 + 1 = D - 1 := by omega
        rwa [hD1, Nat.add_sub_cancel] at h
    have hle1 : N_binom (D - 1) u + N_binom (D - 2) v ≤ N_binom D (i + 1) := by
      have hrem := twoTerm_rem_lt hD3 hui hvu
      have hmon : N_binom (D - 1) (i + 1) ≤ N_binom D (i + 1) := by
        have h := N_binom_pascal (j := D - 1) (n := i + 1) (by omega) (by omega)
        have hD1 : D - 1 + 1 = D := by omega
        rw [hD1] at h
        omega
      omega
    have hle2 : N_binom D (u - 1) + N_binom (D - 1) (v - 1) ≤ N_binom (D + 1) i := by
      cases i with
      | zero =>
        have hu0 : u = 0 := by omega
        have hv0 : v = 0 := by omega
        simp [hu0, hv0]
      | succ i =>
        have hrem := twoTerm_rem_lt (D := D + 1) (i := i + 1) (u := u - 1) (v := v - 1)
          (by omega) (by omega) (by omega)
        have hD2 : D + 1 - 2 = D - 1 := by omega
        rw [Nat.add_sub_cancel, hD2] at hrem
        have hmon : N_binom D (i + 1) ≤ N_binom (D + 1) (i + 1) := by
          have h := N_binom_pascal (j := D) (n := i + 1) (by omega) (by omega)
          omega
        omega
    dsimp [twoTermTarget]
    rw [show D + 1 - 2 = D - 1 by omega]
    omega

private theorem P_peel_take_iter {D : ℕ} (hD2 : 2 ≤ D) {w : EntryWord} (hw : ValidWord D w)
    {r : ℕ} (hr : r ≤ w.length) :
    (P_peel D)^[r] (hD D w) ≤ hD D (w.take (w.length - r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 := ih (by omega)
    have h2 : P_peel D ((P_peel D)^[r] (hD D w)) ≤ P_peel D (hD D (w.take (w.length - r))) :=
      P_peel_mono hD2 h1
    have h1t : 1 ≤ w.length - r := by omega
    have hlen_t : (w.take (w.length - r)).length = w.length - r :=
      List.length_take_of_le (by omega)
    have h3 := P_peel_take_le hD2 (validWord_take hw h1t)
      (t := (w.take (w.length - r)).length) (by omega) le_rfl
    rw [List.take_length, hlen_t, List.take_take, Nat.min_eq_left (by omega)] at h3
    exact le_trans h2 h3

theorem aligned_twoTerm_excess_le {D n u₀ v₀ : ℕ} (hD3 : 3 ≤ D) (hun : u₀ + 1 ≤ n)
    (hvu : v₀ ≤ u₀) {w : EntryWord} (hw : ValidWord D w)
    (hx : hD D w = twoTermTarget D n u₀ v₀) :
    n ≤ w.length ∧
      (∀ r ≤ n, twoTermTarget D (n - r) (u₀ - r) (v₀ - r) ≤ evalFun (w.take (w.length - r)) D) ∧
      ((w.length - n) +
        ∑ r ∈ Finset.range n,
          (evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (u₀ - r) (v₀ - r)) ≤
        wordDeficit D w) := by
  have hband := twoTermTarget_band hD3 hun hvu
  have hle_m : hD D w ≤ N_binom D w.length := by
    rw [hD_eq_evalFun (by omega)]
    exact evalFun_le_N_binom w (by omega)
  have hn_lt_m : n - 1 < w.length := by
    by_contra hcon
    push_neg at hcon
    have hmon := N_binom_mono D hcon
    omega
  have hnm : n ≤ w.length := by omega
  have hpeel : ∀ r ≤ n,
      twoTermTarget D (n - r) (u₀ - r) (v₀ - r) ≤ evalFun (w.take (w.length - r)) D := by
    intro r hr
    rw [← twoTermTarget_peel_iter hD3 hun hvu r hr, ← hx, ← hD_eq_evalFun (by omega)]
    exact P_peel_take_iter (by omega) hw (le_trans hr hnm)
  refine ⟨hnm, hpeel, ?_⟩
  have hD1_sum : hD1 D w = ∑ t ∈ Finset.Icc 1 w.length, evalFun (w.take t) D := by
    have h := hD1_eq_sum_take (D := D) (by omega) w
    exact h.trans (Finset.sum_congr rfl fun t _ => hD_eq_evalFun (by omega) (w.take t))
  have hsplit : ∑ t ∈ Finset.Icc 1 w.length, evalFun (w.take t) D =
      ∑ t ∈ Finset.Icc 1 (w.length - n), evalFun (w.take t) D +
        ∑ r ∈ Finset.range n, evalFun (w.take (w.length - r)) D := by
    have hIcc : ∑ t ∈ Finset.Icc 1 w.length, evalFun (w.take t) D =
        ∑ t ∈ Finset.Icc 1 (w.length - n), evalFun (w.take t) D +
          ∑ t ∈ Finset.Icc (w.length - n + 1) w.length, evalFun (w.take t) D := by
      have hu : Finset.Icc 1 w.length =
          Finset.Icc 1 (w.length - n) ∪ Finset.Icc (w.length - n + 1) w.length := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (w.length - n))
          (Finset.Icc (w.length - n + 1) w.length) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_Icc] at ht1 ht2
        omega
      rw [hu, Finset.sum_union hdisj]
    rw [hIcc]
    congr 1
    refine Finset.sum_bij (fun t _ => w.length - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      simp only [Finset.mem_range]
      omega
    · intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨w.length - r, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro t ht
      dsimp only
      simp only [Finset.mem_Icc] at ht
      rw [show w.length - (w.length - t) = t by omega]
  have hpos_head : w.length - n ≤ ∑ t ∈ Finset.Icc 1 (w.length - n), evalFun (w.take t) D := by
    calc
      w.length - n = ∑ _t ∈ Finset.Icc 1 (w.length - n), 1 := by simp
      _ ≤ ∑ t ∈ Finset.Icc 1 (w.length - n), evalFun (w.take t) D := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [Finset.mem_Icc] at ht
        have htk := validWord_take hw ht.1
        have hhead : 0 < evalFun (w.take t) D := by
          rw [← hD_eq_evalFun (by omega)]
          exact hD_pos_of_valid htk
        omega
  have hphi_sum :
      Macaulay.Phi D (hD D w) +
        ∑ r ∈ Finset.range n,
          (evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (u₀ - r) (v₀ - r)) =
        ∑ r ∈ Finset.range n, evalFun (w.take (w.length - r)) D := by
    rw [hx, twoTermCan_Phi hD3 hun hvu, ← twoTermTarget_sum hD3 hun hvu, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle := hpeel r (le_of_lt (Finset.mem_range.mp hr))
    omega
  have hPhi_le : Macaulay.Phi D (hD D w) ≤ hD1 D w := Phi_hD_le_hD1 (by omega) hw
  dsimp [wordDeficit]
  rw [hD1_sum, hsplit] at hPhi_le ⊢
  omega

private theorem descFactorial_mul_N_binom_ge (k u : ℕ) (hu : 1 ≤ u) :
    u ^ k ≤ Nat.factorial k * N_binom k u := by
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  induction k with
  | zero => simp [N_binom_zero_left]
  | succ k ih =>
    have hchoose : (k + 1) * Nat.choose (u + k + 1) (k + 1) =
        (u + k + 1) * Nat.choose (u + k) k := by
      have h := Nat.add_one_mul_choose_eq (u + k) k
      linarith
    have hN1 : N_binom (k + 1) (u + 1) = Nat.choose (u + k + 1) (k + 1) := by
      rw [N_binom_eq_choose (by omega)]
      congr 1; omega
    have hN0 : N_binom k (u + 1) = Nat.choose (u + k) k := by
      cases k with
      | zero => simp [N_binom_zero_left]
      | succ k =>
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
    rw [hN1, Nat.factorial_succ]
    calc
      (u + 1) ^ (k + 1) = (u + 1) * (u + 1) ^ k := by ring
      _ ≤ (u + k + 1) * (Nat.factorial k * N_binom k (u + 1)) := by
        gcongr
        omega
      _ = Nat.factorial k * ((u + k + 1) * N_binom k (u + 1)) := by ring
      _ = Nat.factorial k * ((u + k + 1) * Nat.choose (u + k) k) := by rw [hN0]
      _ = Nat.factorial k * ((k + 1) * Nat.choose (u + k + 1) (k + 1)) := by rw [← hchoose]
      _ = (k + 1) * Nat.factorial k * Nat.choose (u + k + 1) (k + 1) := by ring

theorem downward_stability_int {D i u e₁ : ℕ} (hD : 3 ≤ D) (hu : 1 ≤ u) (hui : u ≤ i)
    {P : EntryWord} (hP : ValidWord D P)
    (htop : evalFun P D ≤ X_buf_nat i u D + e₁)
    (hguard : Nat.factorial (D - 1) * e₁ < u ^ (D - 1)) :
    evalFun P 1 ≤ i - 1 ∧
      ∀ j, 2 ≤ j → j ≤ D →
        u ^ (D - j) * Nat.factorial (j - 1) * (evalFun P j - X_buf_nat i u j) ≤
          Nat.factorial (D - 1) * e₁ := by
  have hstep_rev : ∀ k, k ≤ D - 2 →
      u ^ k * Nat.factorial (D - k - 1) * (evalFun P (D - k) - X_buf_nat i u (D - k)) ≤
        Nat.factorial (D - 1) * e₁ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, one_mul, Nat.sub_zero]
      exact Nat.mul_le_mul_left _ (by omega)
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set j := D - (k + 1) with hj_def
      have hj2 : 2 ≤ j := by omega
      have hj1 : j + 1 = D - k := by omega
      have hDj : D - k - 1 = j := by omega
      rw [hDj, ← hj1] at ih'
      set d_next := evalFun P (j + 1) - X_buf_nat i u (j + 1)
      set d_cur := evalFun P j - X_buf_nat i u j
      have h_next_le : evalFun P (j + 1) ≤ X_buf_nat i u (j + 1) + d_next := by omega
      have hN_le : u ^ (j - 1) ≤ Nat.factorial (j - 1) * N_binom (j - 1) u :=
        descFactorial_mul_N_binom_ge (j - 1) u hu
      have hjfac : j * Nat.factorial (j - 1) = Nat.factorial j := by
        rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ, show (j - 1) + 1 = j by omega]
      have h_d_le : d_cur ≤ N_binom (j - 1) u := by
        by_contra hcon
        push_neg at hcon
        have hmon : X_buf_nat i u j + N_binom (j - 1) u ≤ evalFun P j := by omega
        have hphi1 : Macaulay.Phi j (X_buf_nat i u j + N_binom (j - 1) u) ≤ evalFun P (j + 1) :=
          le_trans (Macaulay.Phi_strictMono (by omega) |>.monotone hmon)
            (Phi_evalFun_le_succ (D := D) (by omega) (by omega) hP)
        have hsec := Phi_secant_lower (j := j + 1) (i := i) (u := u) (d := N_binom (j - 1) u)
          (by omega) hu hui (le_refl _)
        rw [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega,
          show u + (j + 1) - 2 = u + j - 1 by omega] at hsec
        have hX1 : N_binom (j + 1) i - N_binom j u = X_buf_nat i u (j + 1) := rfl
        have hX0 : N_binom j i - N_binom (j - 1) u = X_buf_nat i u j := rfl
        rw [hX1, hX0] at hsec
        have hmul := Nat.mul_le_mul_left j (le_trans hphi1 h_next_le)
        rw [mul_add] at hmul
        have hcomb := le_trans hsec hmul
        have hcancel : (u + j - 1) * N_binom (j - 1) u ≤ j * d_next := by omega
        have hu_mul : u * N_binom (j - 1) u ≤ j * d_next := by
          have h1 : u ≤ u + j - 1 := by omega
          exact le_trans (Nat.mul_le_mul_right _ h1) hcancel
        have hpow_le : u ^ (D - 1) ≤ Nat.factorial (D - 1) * e₁ := by
          calc
            u ^ (D - 1) = u ^ k * (u * u ^ (j - 1)) := by
              have hexp : D - 1 = k + (1 + (j - 1)) := by omega
              rw [hexp, pow_add, pow_add, pow_one]
            _ ≤ u ^ k * (u * (Nat.factorial (j - 1) * N_binom (j - 1) u)) := by gcongr
            _ = u ^ k * Nat.factorial (j - 1) * (u * N_binom (j - 1) u) := by ring
            _ ≤ u ^ k * Nat.factorial (j - 1) * (j * d_next) := by gcongr
            _ = u ^ k * (j * Nat.factorial (j - 1)) * d_next := by ring
            _ = u ^ k * Nat.factorial j * d_next := by rw [hjfac]
            _ ≤ Nat.factorial (D - 1) * e₁ := ih'
        omega
      by_cases hle : evalFun P j ≤ X_buf_nat i u j
      · have hd0 : d_cur = 0 := by dsimp [d_cur]; omega
        simp [hd0]
      · have hphi2 : Macaulay.Phi j (X_buf_nat i u j + d_cur) ≤ evalFun P (j + 1) := by
          have heq : X_buf_nat i u j + d_cur = evalFun P j := by dsimp [d_cur]; omega
          rw [heq]
          exact Phi_evalFun_le_succ (D := D) (by omega) (by omega) hP
        have hsec := Phi_secant_lower (j := j + 1) (i := i) (u := u) (d := d_cur)
          (by omega) hu hui h_d_le
        rw [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega,
          show u + (j + 1) - 2 = u + j - 1 by omega] at hsec
        have hX1 : N_binom (j + 1) i - N_binom j u = X_buf_nat i u (j + 1) := rfl
        have hX0 : N_binom j i - N_binom (j - 1) u = X_buf_nat i u j := rfl
        rw [hX1, hX0] at hsec
        have hmul := Nat.mul_le_mul_left j (le_trans hphi2 h_next_le)
        rw [mul_add] at hmul
        have hcomb := le_trans hsec hmul
        have hcancel : (u + j - 1) * d_cur ≤ j * d_next := by omega
        have hu_mul : u * d_cur ≤ j * d_next :=
          le_trans (Nat.mul_le_mul_right _ (by omega : u ≤ u + j - 1)) hcancel
        have hD_sub : D - (k + 1) - 1 = j - 1 := by omega
        rw [hD_sub]
        calc
          u ^ (k + 1) * Nat.factorial (j - 1) * d_cur =
              u ^ k * Nat.factorial (j - 1) * (u * d_cur) := by rw [pow_succ]; ring
          _ ≤ u ^ k * Nat.factorial (j - 1) * (j * d_next) := by gcongr
          _ = u ^ k * (j * Nat.factorial (j - 1)) * d_next := by ring
          _ = u ^ k * Nat.factorial j * d_next := by rw [hjfac]
          _ ≤ Nat.factorial (D - 1) * e₁ := ih'
  have h_all : ∀ j, 2 ≤ j → j ≤ D →
      u ^ (D - j) * Nat.factorial (j - 1) * (evalFun P j - X_buf_nat i u j) ≤
        Nat.factorial (D - 1) * e₁ := by
    intro j hj2 hjD
    have h := hstep_rev (D - j) (by omega)
    have hDj : D - (D - j) = j := by omega
    rwa [hDj] at h
  refine ⟨?_, h_all⟩
  have h2 := h_all 2 (le_refl 2) (by omega)
  have h21 : 2 - 1 = 1 := rfl
  rw [h21, Nat.factorial_one, mul_one] at h2
  have hd2_lt : evalFun P 2 - X_buf_nat i u 2 < u := by
    have hpow : u ^ (D - 1) = u ^ (D - 2) * u := by
      have h : D - 1 = D - 2 + 1 := by omega
      rw [h, pow_succ]
    have hp : u ^ (D - 2) * (evalFun P 2 - X_buf_nat i u 2) < u ^ (D - 2) * u := by
      calc
        u ^ (D - 2) * (evalFun P 2 - X_buf_nat i u 2) ≤ Nat.factorial (D - 1) * e₁ := h2
        _ < u ^ (D - 1) := hguard
        _ = u ^ (D - 2) * u := hpow
    exact Nat.lt_of_mul_lt_mul_left hp
  by_contra hcon
  push_neg at hcon
  have hi1 : i ≤ evalFun P 1 := by omega
  have hphi : Macaulay.Phi 1 i ≤ evalFun P 2 :=
    le_trans (Macaulay.Phi_strictMono (by omega) |>.monotone hi1)
      (Phi_evalFun_le_succ (D := D) (by omega) (by omega) hP)
  have hphi_eq : Macaulay.Phi 1 i = N_binom 2 i := by
    simp only [Macaulay.Phi]
    rw [N_binom_eq_choose (by omega), show i + 2 - 1 = i + 1 by omega]
  have hX2 : X_buf_nat i u 2 = N_binom 2 i - u := by
    simp [X_buf_nat, N_binom_one_left]
  have hu_le_N2 : u ≤ N_binom 2 i := by
    have hmul2 := asymp_N_binom_two_mul i
    have h1 : 2 * u ≤ i * (i + 1) := by nlinarith [hu, hui]
    omega
  rw [hphi_eq] at hphi
  omega

private theorem factorial_split_choose {D k : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D) :
    Nat.factorial (k - 1) * Nat.factorial (D - k) * Nat.choose (D - 1) (k - 1) =
      Nat.factorial (D - 1) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ D - 1)
  have hsub : D - 1 - (k - 1) = D - k := by omega
  rw [hsub] at h
  linarith

theorem neg_Q_tail_upper {D i u e₁ s M : ℕ} (hD : 3 ≤ D) (hu : 1 ≤ u) (hui : u ≤ i)
    {P : EntryWord} (hP : ValidWord D P)
    (htop : evalFun P D ≤ X_buf_nat i u D + e₁)
    (hguard : Nat.factorial (D - 1) * e₁ < u ^ (D - 1))
    (hsM : s + D ≤ M * u) :
    - Q_asymp D P i u s ≤ ((M + 1) ^ (D - 1) : ℤ) * (e₁ : ℤ) := by
  obtain ⟨h1, h2⟩ := downward_stability_int hD hu hui hP htop hguard
  rw [neg_Q_poly_eq]
  have hIcc : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : 1 ∉ Finset.Icc 2 D := by simp
  rw [hIcc, Finset.sum_insert hnot1]
  have hterm1 : asymp_d P i u 1 * K_binom_int (D - 1) s ≤ 0 := by
    have hd1 : asymp_d P i u 1 ≤ 0 := by
      dsimp [asymp_d]
      rw [← X_buf_nat_cast_eq (by omega) hu hui]
      have hX1 : X_buf_nat i u 1 = i - 1 := by
        simp [X_buf_nat, N_binom_zero_left hu, N_binom_one_left]
      omega
    exact mul_nonpos_of_nonpos_of_nonneg hd1 (K_binom_int_nonneg _ _)
  have hrest :
      ∑ k ∈ Finset.Icc 2 D, asymp_d P i u k * K_binom_int (D - k) s ≤
        ∑ k ∈ Finset.Icc 2 D,
          ((Nat.choose (D - 1) (k - 1) * M ^ (D - k) * e₁ : ℕ) : ℤ) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hdk_nat : (evalFun P k : ℤ) - X_buf_int i u k ≤
        ((evalFun P k - X_buf_nat i u k : ℕ) : ℤ) := by
      rw [← X_buf_nat_cast_eq (by omega) hu hui]
      omega
    have hbound_nat : (evalFun P k - X_buf_nat i u k) *
        (match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s) ≤
        Nat.choose (D - 1) (k - 1) * M ^ (D - k) * e₁ := by
      have hu_pos : 0 < u ^ (D - k) := pow_pos hu _
      have hfac1 : 0 < Nat.factorial (k - 1) := Nat.factorial_pos _
      have hfac2 : 0 < Nat.factorial (D - k) := Nat.factorial_pos _
      have hprod_pos : 0 < u ^ (D - k) * Nat.factorial (k - 1) * Nat.factorial (D - k) := by
        positivity
      refine Nat.le_of_mul_le_mul_left ?_ hprod_pos
      have hk_stab := h2 k hk.1 hk.2
      have hK_le : (match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s) *
          Nat.factorial (D - k) ≤ (M * u) ^ (D - k) := by
        cases hDk : D - k with
        | zero => simp
        | succ m =>
          have hch : N_binom (m + 1) s * Nat.factorial (m + 1) ≤ (s + m) ^ (m + 1) := by
            rw [N_binom_eq_choose (by omega)]
            calc
              Nat.choose (s + m) (m + 1) * Nat.factorial (m + 1)
                  = Nat.factorial (m + 1) * Nat.choose (s + m) (m + 1) := mul_comm _ _
              _ = Nat.descFactorial (s + m) (m + 1) :=
                    (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
              _ ≤ (s + m) ^ (m + 1) := Nat.descFactorial_le_pow _ _
          exact le_trans hch (Nat.pow_le_pow_left (by omega) _)
      have hfac_eq := factorial_split_choose (D := D) (k := k) (by omega) hk.2
      calc
        u ^ (D - k) * Nat.factorial (k - 1) * Nat.factorial (D - k) *
            ((evalFun P k - X_buf_nat i u k) *
              (match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s))
            = (u ^ (D - k) * Nat.factorial (k - 1) * (evalFun P k - X_buf_nat i u k)) *
                ((match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s) *
                  Nat.factorial (D - k)) := by ring
        _ ≤ (Nat.factorial (D - 1) * e₁) * (M * u) ^ (D - k) :=
            Nat.mul_le_mul hk_stab hK_le
        _ = u ^ (D - k) * (Nat.factorial (k - 1) * Nat.factorial (D - k) *
              Nat.choose (D - 1) (k - 1)) * M ^ (D - k) * e₁ := by
            rw [hfac_eq, mul_pow]
            ring
        _ = u ^ (D - k) * Nat.factorial (k - 1) * Nat.factorial (D - k) *
              (Nat.choose (D - 1) (k - 1) * M ^ (D - k) * e₁) := by ring
    have hK_eq : K_binom_int (D - k) s =
        ((match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s : ℕ) : ℤ) := by
      cases D - k with
      | zero => simp [K_binom_int]
      | succ m => simp [K_binom_int]
    rw [hK_eq]
    calc
      asymp_d P i u k * ((match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s : ℕ) : ℤ)
          ≤ ((evalFun P k - X_buf_nat i u k : ℕ) : ℤ) *
              ((match D - k with | 0 => 1 | m + 1 => N_binom (m + 1) s : ℕ) : ℤ) := by
            gcongr
            exact hdk_nat
      _ ≤ ((Nat.choose (D - 1) (k - 1) * M ^ (D - k) * e₁ : ℕ) : ℤ) := by
            exact_mod_cast hbound_nat
  have hbinom_sum :
      ∑ k ∈ Finset.Icc 2 D, Nat.choose (D - 1) (k - 1) * M ^ (D - k) ≤ (M + 1) ^ (D - 1) := by
    have h1 :
        ∑ k ∈ Finset.Icc 2 D, Nat.choose (D - 1) (k - 1) * M ^ (D - k) =
          ∑ j ∈ Finset.Icc 1 (D - 1), Nat.choose (D - 1) j * M ^ (D - 1 - j) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; refine ⟨j + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro k hk
        dsimp only
        simp only [Finset.mem_Icc] at hk
        rw [show D - k = D - 1 - (k - 1) by omega]
    rw [h1]
    have hfull : (M + 1) ^ (D - 1) =
        ∑ j ∈ Finset.range (D - 1 + 1), 1 ^ j * M ^ (D - 1 - j) * Nat.choose (D - 1) j := by
      rw [add_comm M 1]
      simpa using add_pow (1 : ℕ) M (D - 1)
    have hsub : Finset.Icc 1 (D - 1) ⊆ Finset.range (D - 1 + 1) := by
      intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    calc
      ∑ j ∈ Finset.Icc 1 (D - 1), Nat.choose (D - 1) j * M ^ (D - 1 - j)
          = ∑ j ∈ Finset.Icc 1 (D - 1), 1 ^ j * M ^ (D - 1 - j) * Nat.choose (D - 1) j := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (D - 1 + 1), 1 ^ j * M ^ (D - 1 - j) * Nat.choose (D - 1) j :=
            Finset.sum_le_sum_of_subset hsub
      _ = (M + 1) ^ (D - 1) := hfull.symm
  have hsum_cast :
      (∑ k ∈ Finset.Icc 2 D, ((Nat.choose (D - 1) (k - 1) * M ^ (D - k) * e₁ : ℕ) : ℤ)) ≤
        ((M + 1) ^ (D - 1) : ℤ) * (e₁ : ℤ) := by
    have hnat :
        ∑ k ∈ Finset.Icc 2 D, Nat.choose (D - 1) (k - 1) * M ^ (D - k) * e₁ ≤
          (M + 1) ^ (D - 1) * e₁ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right e₁ hbinom_sum
    exact_mod_cast hnat
  linarith

/-! #### `{1, 2}` Linearity and Entry Replacement Bounds -/

theorem evalFun_append_le_of_le {A B : EntryWord} (hle : ∀ j, evalFun A j ≤ evalFun B j) :
    ∀ v : EntryWord, ∀ j, evalFun (A ++ v) j ≤ evalFun (B ++ v) j := by
  intro v
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v g ih =>
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [← List.append_assoc, ← List.append_assoc, evalFun_succ, evalFun_succ]
      split_ifs
      · exact ih (j + 1)
      · rw [List.append_assoc, List.append_assoc]
        exact Nat.add_le_add (ih (j + 1)) ihj

theorem evalFun_append_one_ge_of_ge_one (A : EntryWord) {g : ℕ} (_hg : 1 ≤ g) :
    ∀ j, evalFun (A ++ [g]) j ≤ evalFun (A ++ [1]) j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [evalFun_succ, asymp_evalFun_append_one_succ]
    split_ifs
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left ih _

private theorem evalFun_append_one_pos (A : EntryWord) (k : ℕ) :
    1 ≤ evalFun (A ++ [1]) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [asymp_evalFun_append_one_succ]
    omega

theorem evalFun_append_two_drop_one (A : EntryWord) {g : ℕ} (hg : 2 ≤ g) :
    ∀ j, 1 ≤ j → evalFun (A ++ [g]) j + 1 ≤ evalFun (A ++ [1]) j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rw [evalFun_succ, asymp_evalFun_append_one_succ]
    cases j with
    | zero =>
      have hlt : 1 < g := by omega
      simp only [hlt, ↓reduceIte, evalFun_zero]
      omega
    | succ j =>
      have ih' := ih (by omega)
      split_ifs
      · have hpos := evalFun_append_one_pos A (j + 1)
        omega
      · omega

theorem evalFun_append_ones_le_of_all_ge_one {P : EntryWord} (Q : EntryWord)
    (hQ : ∀ g ∈ Q, 1 ≤ g) :
    ∀ j, evalFun (P ++ Q) j ≤ evalFun (P ++ List.replicate Q.length 1) j := by
  induction Q using List.reverseRecOn with
  | nil => simp
  | append_singleton Q g ih =>
    have hQ' : ∀ x ∈ Q, 1 ≤ x := fun x hx => hQ x (List.mem_append_left [g] hx)
    have hg : 1 ≤ g := hQ g (List.mem_append_right Q (List.mem_singleton_self g))
    intro j
    rw [List.length_append, List.length_singleton, asymp_replicate_append_one,
      ← List.append_assoc, ← List.append_assoc]
    exact le_trans (evalFun_append_le_of_le (ih hQ') [g] j)
      (evalFun_append_one_ge_of_ge_one _ hg j)

theorem evalFun_append_ones_diff_ge {P₁ P₂ : EntryWord}
    (hdiff : ∀ j, 1 ≤ j → evalFun P₂ j + 1 ≤ evalFun P₁ j) (ℓ : ℕ) :
    ∀ D, 1 ≤ D →
      evalFun (P₂ ++ List.replicate ℓ 1) D + N_binom (D - 1) (ℓ + 1) ≤
        evalFun (P₁ ++ List.replicate ℓ 1) D := by
  intro D hD
  have hint :
      ((evalFun (P₂ ++ List.replicate ℓ 1) D + N_binom (D - 1) (ℓ + 1) : ℕ) : ℤ) ≤
        (evalFun (P₁ ++ List.replicate ℓ 1) D : ℤ) := by
    rw [Nat.cast_add, asymp_evalFun_append_ones_int, asymp_evalFun_append_ones_int,
      ← K_binom_int_sum_range hD ℓ]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < D + 1),
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < D + 1)]
    have hk0_1 : (evalFun P₁ 0 : ℤ) * K_binom_int (D - 0) ℓ = K_binom_int D ℓ := by simp
    have hk0_2 : (evalFun P₂ 0 : ℤ) * K_binom_int (D - 0) ℓ = K_binom_int D ℓ := by simp
    have hIco : Finset.Ico 1 (D + 1) = Finset.Icc 1 D := by
      ext x; simp
    rw [hk0_1, hk0_2, hIco]
    have hbij :
        ∑ m ∈ Finset.range D, K_binom_int m ℓ =
          ∑ k ∈ Finset.Icc 1 D, K_binom_int (D - k) ℓ := by
      refine Finset.sum_bij (fun m _ => D - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; refine ⟨D - k, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_range]; omega
      · intro m hm; dsimp only; simp only [Finset.mem_range] at hm; congr 1; omega
    rw [hbij]
    have hsub :
        K_binom_int D ℓ + ∑ k ∈ Finset.Icc 1 D, (evalFun P₂ k : ℤ) * K_binom_int (D - k) ℓ +
          ∑ k ∈ Finset.Icc 1 D, K_binom_int (D - k) ℓ =
        K_binom_int D ℓ +
          ∑ k ∈ Finset.Icc 1 D, ((evalFun P₂ k : ℤ) + 1) * K_binom_int (D - k) ℓ := by
      have hr :
          ∑ k ∈ Finset.Icc 1 D, ((evalFun P₂ k : ℤ) + 1) * K_binom_int (D - k) ℓ =
            ∑ k ∈ Finset.Icc 1 D, (evalFun P₂ k : ℤ) * K_binom_int (D - k) ℓ +
              ∑ k ∈ Finset.Icc 1 D, K_binom_int (D - k) ℓ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hsub]
    gcongr with k hk
    · exact K_binom_int_nonneg _ _
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact_mod_cast hdiff k hk1
  exact_mod_cast hint

theorem evalFun_one_two_linear {P₁ P₂ : EntryWord}
    (hdiff : ∀ j, 1 ≤ j → evalFun P₁ j = evalFun P₂ j + 1)
    (Q : EntryWord) (hQ : ∀ g ∈ Q, g = 1 ∨ g = 2) :
    ∀ j, 1 ≤ j → evalFun (P₁ ++ Q) j = evalFun (P₂ ++ Q) j + N_binom (j - 1) (Q.length + 1) := by
  induction Q using List.reverseRecOn with
  | nil =>
    intro j hj
    simp only [List.append_nil, List.length_nil, zero_add]
    have hN1 : N_binom (j - 1) 1 = 1 := by
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => exact N_binom_zero_left (by omega)
        | succ j => exact N_binom_one_right (j + 1)
    rw [hN1]
    exact hdiff j hj
  | append_singleton Q g ih =>
    have hQ' : ∀ x ∈ Q, x = 1 ∨ x = 2 := fun x hx => hQ x (List.mem_append_left [g] hx)
    have hg12 : g = 1 ∨ g = 2 := hQ g (List.mem_append_right Q (List.mem_singleton_self g))
    have ih' := ih hQ'
    intro j hj
    induction j with
    | zero => omega
    | succ j ihj =>
      rw [← List.append_assoc, ← List.append_assoc, evalFun_succ, evalFun_succ]
      cases j with
      | zero =>
        have h1 := ih' 1 (le_refl 1)
        simp only [Nat.sub_self, N_binom_zero_left (by omega : 1 ≤ Q.length + 1)] at h1
        rcases hg12 with rfl | rfl
        · have hlt : ¬ (0 + 1 < 1) := by omega
          simp only [hlt, ↓reduceIte, evalFun_zero, List.length_append,
            List.length_singleton, N_binom_zero_left (by omega : 1 ≤ Q.length + 1 + 1),
            show (0 + 1 : ℕ) = 1 by rfl]
          omega
        · have hlt : 0 + 1 < 2 := by omega
          simp only [hlt, ↓reduceIte, List.length_append,
            List.length_singleton, N_binom_zero_left (by omega : 1 ≤ Q.length + 1 + 1),
            show (0 + 1 : ℕ) = 1 by rfl]
          exact h1
      | succ j =>
        have ihj' := ihj (by omega)
        simp only [← List.append_assoc] at ihj'
        rw [List.length_append, List.length_singleton, show j + 1 - 1 = j by omega] at ihj'
        have hcur := ih' (j + 2) (by omega)
        rw [show j + 2 - 1 = j + 1 by omega] at hcur
        have hnotlt : ¬ (j + 1 + 1 < g) := by omega
        simp only [hnotlt, ↓reduceIte, List.length_append, List.length_singleton,
          show j + 1 + 1 - 1 = j + 1 by omega]
        have hpas : N_binom (j + 1) (Q.length + 1 + 1) =
            N_binom (j + 1) (Q.length + 1) + N_binom j (Q.length + 1 + 1) := by
          cases j with
          | zero =>
            simp only [show (0 + 1 : ℕ) = 1 by rfl, N_binom_one_left,
              N_binom_zero_left (by omega : 1 ≤ Q.length + 1 + 1)]
          | succ j =>
            have h := N_binom_pascal (j := j + 1) (n := Q.length + 2) (by omega) (by omega)
            simpa [Nat.add_sub_cancel] using h
        rw [show j + 1 + 1 = j + 2 by omega, hcur, ihj', hpas]
        ring

theorem suffix_non_one_lower {D n k₀ t₀ i₁ C₁ ℓ : ℕ} (hD3 : 3 ≤ D)
    {w : EntryWord} (hw : ValidWord D w)
    (hx : hD D w = twoTermTarget D n k₀ t₀)
    (hnm : n ≤ w.length) (hi₁n : i₁ ≤ n) (_h₁ : 1 ≤ w.length - n + i₁)
    (hupper :
      evalFun (w.take (w.length - n + i₁) ++ List.replicate (n - i₁) 1) D ≤
        N_binom D n - N_binom (D - 1) k₀ + C₁)
    (_hℓ_pos : 1 ≤ ℓ)
    (hℓ_big : N_binom (D - 2) t₀ + C₁ < N_binom (D - 1) ℓ) :
    ∀ k, k < w.length → w.length - n + i₁ ≤ k → ℓ ≤ w.length - k → w[k]! = 1 := by
  intro k hkm hkl hl_le
  set p₁ := w.length - n + i₁ with hp₁_def
  have hQ_len : (w.drop p₁).length = n - i₁ := by
    rw [List.length_drop]
    omega
  set idx := k - p₁ with hidx_def
  have hidx_lt : idx < (w.drop p₁).length := by omega
  have hg_mem : w[k]! ∈ w := by
    rw [getElem!_pos w k hkm]
    exact List.getElem_mem hkm
  have hg_bounds := hw.2 w[k]! hg_mem
  rcases Nat.lt_or_ge w[k]! 2 with hg1 | hg2
  · omega
  · exfalso
    set A := (w.drop p₁).take idx
    set B := (w.drop p₁).drop (idx + 1)
    have hsplit_drop : w.drop p₁ = A ++ [w[k]!] ++ B := by
      have h1 : w.drop p₁ = A ++ (w.drop p₁).drop idx :=
        (List.take_append_drop idx (w.drop p₁)).symm
      have h2 : (w.drop p₁).drop idx = (w.drop p₁)[idx] :: (w.drop p₁).drop (idx + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      have hget : (w.drop p₁)[idx] = w[k]! := by
        rw [List.getElem_drop, getElem!_pos w k hkm]
        congr 1; omega
      rw [h1, h2, hget]
      simp [B]
    have hA_len : A.length = idx := List.length_take_of_le (le_of_lt hidx_lt)
    have hB_len : B.length = w.length - k - 1 := by
      rw [List.length_drop, List.length_drop]
      omega
    have hw_split : w = w.take p₁ ++ A ++ [w[k]!] ++ B := by
      calc
        w = w.take p₁ ++ w.drop p₁ := (List.take_append_drop p₁ w).symm
        _ = w.take p₁ ++ (A ++ [w[k]!] ++ B) := by rw [hsplit_drop]
        _ = w.take p₁ ++ A ++ [w[k]!] ++ B := by simp [List.append_assoc]
    have hA_all1 : ∀ x ∈ A, 1 ≤ x := fun x hxA =>
      (hw.2 x (by rw [hw_split]; simp [hxA])).1
    have hB_all1 : ∀ x ∈ B, 1 ≤ x := fun x hxB =>
      (hw.2 x (by rw [hw_split]; simp [hxB])).1
    have h1 : evalFun w D ≤
        evalFun (w.take p₁ ++ List.replicate idx 1 ++ [w[k]!] ++ B) D := by
      conv_lhs => rw [hw_split]
      have h_inner := evalFun_append_ones_le_of_all_ge_one A hA_all1 (P := w.take p₁)
      rw [hA_len] at h_inner
      simpa [List.append_assoc] using evalFun_append_le_of_le h_inner ([w[k]!] ++ B) D
    have h2 : evalFun (w.take p₁ ++ List.replicate idx 1 ++ [w[k]!] ++ B) D ≤
        evalFun (w.take p₁ ++ List.replicate idx 1 ++ [w[k]!] ++ List.replicate B.length 1) D := by
      have h := evalFun_append_ones_le_of_all_ge_one B hB_all1
        (P := w.take p₁ ++ List.replicate idx 1 ++ [w[k]!]) D
      simpa [List.append_assoc] using h
    have h3 :
        evalFun (w.take p₁ ++ List.replicate idx 1 ++ [w[k]!] ++ List.replicate B.length 1) D +
            N_binom (D - 1) (B.length + 1) ≤
          evalFun (w.take p₁ ++ List.replicate idx 1 ++ [1] ++ List.replicate B.length 1) D := by
      refine evalFun_append_ones_diff_ge (fun j hj => ?_) B.length D (by omega)
      exact evalFun_append_two_drop_one _ hg2 j hj
    have hrep : w.take p₁ ++ List.replicate idx 1 ++ [1] ++ List.replicate B.length 1 =
        w.take p₁ ++ List.replicate (n - i₁) 1 := by
      have hsum : idx + 1 + B.length = n - i₁ := by omega
      calc
        w.take p₁ ++ List.replicate idx 1 ++ [1] ++ List.replicate B.length 1
            = w.take p₁ ++ (List.replicate idx 1 ++ [1] ++ List.replicate B.length 1) := by
              simp [List.append_assoc]
        _ = w.take p₁ ++ (List.replicate (idx + 1) 1 ++ List.replicate B.length 1) := by
              rw [asymp_replicate_append_one]
        _ = w.take p₁ ++ List.replicate (idx + 1 + B.length) 1 := by
              rw [← List.replicate_add]
        _ = w.take p₁ ++ List.replicate (n - i₁) 1 := by rw [hsum]
    have hN_ℓ : N_binom (D - 1) ℓ ≤ N_binom (D - 1) (B.length + 1) :=
      N_binom_mono (D - 1) (by omega)
    have hev_w : evalFun w D = N_binom D n - N_binom (D - 1) k₀ - N_binom (D - 2) t₀ := by
      rw [← hD_eq_evalFun (by omega), hx]
      rfl
    have hw_pos : 0 < evalFun w D := by
      rw [← hD_eq_evalFun (by omega)]
      exact hD_pos_of_valid hw
    have hfinal : evalFun w D + N_binom (D - 1) (B.length + 1) ≤
        evalFun (w.take p₁ ++ List.replicate (n - i₁) 1) D := by
      rw [← hrep]
      linarith [h1, h2, h3]
    omega

/-! ### Section 3: Constructive Upper Witness `W_upper` and Theorem A (`Θ_D(n^{D-1})`) -/

private theorem asymp_factorial_pred (n : ℕ) (hn : 1 ≤ n) :
    Nat.factorial n = n * Nat.factorial (n - 1) := by
  cases n with
  | zero => omega
  | succ k => simp [Nat.factorial_succ]

private theorem N_binom_D1_le_D {D m : ℕ} (hD2 : 2 ≤ D) (hDm : D ≤ m) :
    N_binom (D - 1) (m + 1) ≤ N_binom D m := by
  rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega)]
  have hN : m + 1 + (D - 1) - 1 = m + D - 1 := by omega
  rw [hN]
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : D ≤ m + D - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : D - 1 ≤ m + D - 1)
  rw [show m + D - 1 - D = m - 1 by omega] at h1
  rw [show m + D - 1 - (D - 1) = m by omega] at h2
  have hfacD : Nat.factorial D = D * Nat.factorial (D - 1) := asymp_factorial_pred D (by omega)
  have hfacm : Nat.factorial m = m * Nat.factorial (m - 1) := asymp_factorial_pred m (by omega)
  rw [hfacD] at h1
  rw [hfacm] at h2
  have hpos : 0 < Nat.factorial (D - 1) * Nat.factorial (m - 1) := by positivity
  have heq :
      Nat.choose (m + D - 1) D * D * (Nat.factorial (D - 1) * Nat.factorial (m - 1)) =
        Nat.choose (m + D - 1) (D - 1) * m * (Nat.factorial (D - 1) * Nat.factorial (m - 1)) := by
    nlinarith [h1, h2]
  have hmul : Nat.choose (m + D - 1) D * D = Nat.choose (m + D - 1) (D - 1) * m :=
    Nat.eq_of_mul_eq_mul_right hpos heq
  have hle : Nat.choose (m + D - 1) (D - 1) * D ≤ Nat.choose (m + D - 1) (D - 1) * m :=
    Nat.mul_le_mul_left _ hDm
  rw [← hmul] at hle
  exact Nat.le_of_mul_le_mul_right hle (by omega)

private theorem N_binom_D2_lt_D1 {D m : ℕ} (hD3 : 3 ≤ D) (hDm : D ≤ m) :
    N_binom (D - 2) m < N_binom (D - 1) m := by
  rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega)]
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : D - 1 ≤ m + (D - 1) - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : D - 2 ≤ m + (D - 2) - 1)
  have hN1 : m + (D - 1) - 1 - (D - 1) = m - 1 := by omega
  have hN2 : m + (D - 2) - 1 - (D - 2) = m - 1 := by omega
  have hN_rel : m + (D - 1) - 1 = (m + (D - 2) - 1) + 1 := by omega
  rw [hN1] at h1
  rw [hN2] at h2
  have hfacN : Nat.factorial (m + (D - 1) - 1) =
      (m + D - 2) * Nat.factorial (m + (D - 2) - 1) := by
    rw [hN_rel, Nat.factorial_succ]
    congr 1; omega
  have hfacD : Nat.factorial (D - 1) = (D - 1) * Nat.factorial (D - 2) :=
    asymp_factorial_pred (D - 1) (by omega)
  rw [hfacN, hfacD] at h1
  have hpos : 0 < Nat.factorial (D - 2) * Nat.factorial (m - 1) := by positivity
  have hprod :
      Nat.choose (m + (D - 1) - 1) (D - 1) * (D - 1) *
          (Nat.factorial (D - 2) * Nat.factorial (m - 1)) =
        (m + D - 2) * Nat.choose (m + (D - 2) - 1) (D - 2) *
          (Nat.factorial (D - 2) * Nat.factorial (m - 1)) := by
    nlinarith [h1, h2]
  have hmul : Nat.choose (m + (D - 1) - 1) (D - 1) * (D - 1) =
      (m + D - 2) * Nat.choose (m + (D - 2) - 1) (D - 2) :=
    Nat.eq_of_mul_eq_mul_right hpos hprod
  have hpos2 : 0 < Nat.choose (m + (D - 2) - 1) (D - 2) := Nat.choose_pos (by omega)
  have hlt : Nat.choose (m + (D - 2) - 1) (D - 2) * (D - 1) <
      Nat.choose (m + (D - 2) - 1) (D - 2) * (m + D - 2) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos2
  have hlt' : Nat.choose (m + (D - 2) - 1) (D - 2) * (D - 1) <
      Nat.choose (m + (D - 1) - 1) (D - 1) * (D - 1) := by
    linarith [hmul, hlt]
  exact Nat.lt_of_mul_lt_mul_right hlt'

private theorem N_binom_D2_succ_le_D {D k : ℕ} (hD3 : 3 ≤ D) (hDk : D ≤ k) :
    N_binom (D - 2) (k + 1) ≤ N_binom D (k - 1) := by
  have hN : k + 1 + (D - 2) - 1 = k - 1 + D - 1 := by omega
  rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega), hN]
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : D ≤ k - 1 + D - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : D - 2 ≤ k - 1 + D - 1)
  rw [show k - 1 + D - 1 - D = k - 2 by omega] at h1
  rw [show k - 1 + D - 1 - (D - 2) = k by omega] at h2
  have hDsub : D - 1 - 1 = D - 2 := by omega
  have hksub : k - 1 - 1 = k - 2 := by omega
  have hfacD : Nat.factorial D = D * (D - 1) * Nat.factorial (D - 2) := by
    rw [asymp_factorial_pred D (by omega), asymp_factorial_pred (D - 1) (by omega),
      hDsub, ← mul_assoc]
  have hfack : Nat.factorial k = k * (k - 1) * Nat.factorial (k - 2) := by
    rw [asymp_factorial_pred k (by omega), asymp_factorial_pred (k - 1) (by omega),
      hksub, ← mul_assoc]
  rw [hfacD] at h1
  rw [hfack] at h2
  have hpos : 0 < Nat.factorial (D - 2) * Nat.factorial (k - 2) := by positivity
  have hprod :
      Nat.choose (k - 1 + D - 1) D * (D * (D - 1)) *
          (Nat.factorial (D - 2) * Nat.factorial (k - 2)) =
        Nat.choose (k - 1 + D - 1) (D - 2) * (k * (k - 1)) *
          (Nat.factorial (D - 2) * Nat.factorial (k - 2)) := by
    nlinarith [h1, h2]
  have hmul : Nat.choose (k - 1 + D - 1) D * (D * (D - 1)) =
      Nat.choose (k - 1 + D - 1) (D - 2) * (k * (k - 1)) :=
    Nat.eq_of_mul_eq_mul_right hpos hprod
  have hk_ge : D * (D - 1) ≤ k * (k - 1) := Nat.mul_le_mul hDk (by omega)
  have hle : Nat.choose (k - 1 + D - 1) (D - 2) * (D * (D - 1)) ≤
      Nat.choose (k - 1 + D - 1) (D - 2) * (k * (k - 1)) :=
    Nat.mul_le_mul_left _ hk_ge
  rw [← hmul] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (by omega) (by omega))

/-- Greedy cover with slight upward overshoot `b ≤ N_{D-1}(D)`:
given `rem < N_binom D M`, `greedyUp D M rem` returns `(S, b)` with `S ⊆ Icc 1 M`,
`∑ ℓ ∈ S, N_{D-1}(ℓ) = rem + b`, and `b ≤ N_{D-1}(D)`. -/
def greedyUp (D : ℕ) : ℕ → ℕ → Finset ℕ × ℕ
  | 0, rem => (∅, rem)
  | m + 1, rem =>
    if rem = 0 then (∅, 0)
    else if rem < N_binom (D - 1) (m + 1) then
      if N_binom D m ≤ rem then ({m + 1}, N_binom (D - 1) (m + 1) - rem)
      else greedyUp D m rem
    else
      let res := greedyUp D m (rem - N_binom (D - 1) (m + 1))
      (insert (m + 1) res.1, res.2)

theorem greedyUp_spec {D M rem : ℕ} (hD3 : 3 ≤ D) (hrem : rem < N_binom D M) :
    (greedyUp D M rem).1 ⊆ Finset.Icc 1 M ∧
      ∑ ℓ ∈ (greedyUp D M rem).1, N_binom (D - 1) ℓ = rem + (greedyUp D M rem).2 ∧
      (greedyUp D M rem).2 ≤ N_binom (D - 1) D := by
  induction M generalizing rem with
  | zero =>
    simp at hrem
  | succ m ih =>
    dsimp only [greedyUp]
    split_ifs with h0 hlt hle <;> try dsimp only
    · refine ⟨Finset.empty_subset _, ?_, Nat.zero_le _⟩
      simp [h0]
    · have hm_lt_D : m + 1 ≤ D := by
        by_contra hcon
        push_neg at hcon
        have hbad := N_binom_D1_le_D (D := D) (m := m) (by omega) (by omega)
        omega
      have hsub : ({m + 1} : Finset ℕ) ⊆ Finset.Icc 1 (m + 1) := by
        simp only [Finset.singleton_subset_iff, Finset.mem_Icc]
        omega
      have hmon : N_binom (D - 1) (m + 1) ≤ N_binom (D - 1) D :=
        N_binom_mono (D - 1) hm_lt_D
      refine ⟨hsub, ?_, by omega⟩
      rw [Finset.sum_singleton]
      omega
    · have hlt' : rem < N_binom D m := by omega
      obtain ⟨hsub, hsum, hb⟩ := ih hlt'
      have hsub' : (greedyUp D m rem).1 ⊆ Finset.Icc 1 (m + 1) := fun x hx => by
        have h := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
      exact ⟨hsub', hsum, hb⟩
    · have hpas := N_binom_pascal (j := D - 1) (n := m + 1) (by omega) (by omega)
      have hD1 : D - 1 + 1 = D := by omega
      rw [hD1, Nat.add_sub_cancel] at hpas
      have hrem' : rem - N_binom (D - 1) (m + 1) < N_binom D m := by omega
      obtain ⟨hsub, hsum, hb⟩ := ih hrem'
      have hnot : m + 1 ∉ (greedyUp D m (rem - N_binom (D - 1) (m + 1))).1 := fun hmem => by
        have h := Finset.mem_Icc.mp (hsub hmem)
        omega
      have hsub' : insert (m + 1) (greedyUp D m (rem - N_binom (D - 1) (m + 1))).1 ⊆
          Finset.Icc 1 (m + 1) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have h := Finset.mem_Icc.mp (hsub hx')
          exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
      refine ⟨hsub', ?_, hb⟩
      rw [Finset.sum_insert hnot, hsum]
      omega

/-- Tail word of length `n - 1` placing `2` at distances `ℓ ∈ S` from the end and `1` elsewhere. -/
def asymp_tailWord (n : ℕ) (S : Finset ℕ) : EntryWord :=
  (List.range (n - 1)).map fun t => if n - 1 - t ∈ S then 2 else 1

/-- Constructive upper witness word `[1] ++ [D]^b ++ asymp_tailWord n S`. -/
def W_upper_word (D n b : ℕ) (S : Finset ℕ) : EntryWord :=
  [1] ++ List.replicate b D ++ asymp_tailWord n S

private theorem asymp_tailWord_len (n : ℕ) (S : Finset ℕ) :
    (asymp_tailWord n S).length = n - 1 := by
  simp [asymp_tailWord]

private theorem asymp_tailWord_mem12 {n : ℕ} {S : Finset ℕ} {g : ℕ}
    (hg : g ∈ asymp_tailWord n S) : g = 1 ∨ g = 2 := by
  simp only [asymp_tailWord, List.mem_map, List.mem_range] at hg
  obtain ⟨t, _, rfl⟩ := hg
  split_ifs <;> simp

private theorem evalFun_append_one_two_eq (A : EntryWord) :
    ∀ j, 1 ≤ j → evalFun (A ++ [1]) j = evalFun (A ++ [2]) j + 1 := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rw [asymp_evalFun_append_one_succ, evalFun_succ]
    cases j with
    | zero =>
      simp [evalFun_zero]
    | succ j =>
      have ih' := ih (by omega)
      have hnotlt : ¬ (j + 1 + 1 < 2) := by omega
      simp only [hnotlt, ↓reduceIte]
      omega

private theorem evalFun_tailWord_exact {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    ∀ j, 1 ≤ j →
      evalFun ([1] ++ asymp_tailWord n S) j + ∑ ℓ ∈ S, N_binom (j - 1) ℓ = N_binom j n := by
  induction S using Finset.induction_on with
  | empty =>
    intro j hj
    have hrep : asymp_tailWord n ∅ = List.replicate (n - 1) 1 := by
      refine List.ext_getElem (by simp [asymp_tailWord]) fun i hi _ => ?_
      simp [asymp_tailWord]
    have hall : [1] ++ asymp_tailWord n ∅ = List.replicate n 1 := by
      rw [hrep]
      have h1 : ([1] : EntryWord) = List.replicate 1 1 := rfl
      rw [h1, ← List.replicate_add, show 1 + (n - 1) = n by omega]
    rw [hall, evalFun_replicate_one n j hj]
    simp
  | @insert ℓ S hℓ_not ih =>
    have hS' : S ⊆ Finset.Icc 1 (n - 1) := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hℓ_mem := Finset.mem_Icc.mp (hS (Finset.mem_insert_self ℓ S))
    have ih' := ih hS'
    set split := n - 1 - ℓ with hsplit_def
    have hsplit_lt : split < n - 1 := by omega
    set t0 := asymp_tailWord n S
    set t1 := asymp_tailWord n (insert ℓ S)
    set P := [1] ++ t0.take split
    set Q := t0.drop (split + 1)
    have ht0_take : t0.take split = t1.take split := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [t0, t1, asymp_tailWord]
      · dsimp only [t0] at hi1
        rw [List.length_take, asymp_tailWord_len] at hi1
        have hi_lt : i < split := by omega
        simp only [List.getElem_take, t0, t1, asymp_tailWord, List.getElem_map,
          List.getElem_range]
        have hne : n - 1 - i ≠ ℓ := by omega
        simp [Finset.mem_insert, hne]
    have ht0_drop : t0.drop (split + 1) = t1.drop (split + 1) := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [t0, t1, asymp_tailWord]
      · dsimp only [t0] at hi1
        rw [List.length_drop, asymp_tailWord_len] at hi1
        simp only [List.getElem_drop, t0, t1, asymp_tailWord, List.getElem_map,
          List.getElem_range]
        have hne : n - 1 - (split + 1 + i) ≠ ℓ := by omega
        simp [Finset.mem_insert, hne]
    have ht0_get : t0[split]'(by simp only [t0, asymp_tailWord_len]; exact hsplit_lt) = 1 := by
      simp [t0, asymp_tailWord, show n - 1 - split = ℓ by omega, hℓ_not]
    have ht1_get : t1[split]'(by simp only [t1, asymp_tailWord_len]; exact hsplit_lt) = 2 := by
      simp [t1, asymp_tailWord, show n - 1 - split = ℓ by omega]
    have hsplit0 : [1] ++ t0 = (P ++ [1]) ++ Q := by
      have h : t0 = t0.take split ++ [1] ++ Q := by
        have ha := (List.take_append_drop split t0).symm
        have hb := List.drop_eq_getElem_cons (show split < t0.length by
          simp only [t0, asymp_tailWord_len]; exact hsplit_lt)
        rw [ht0_get] at hb
        have hb' : t0.drop split = [1] ++ Q := by
          rw [hb]
          rfl
        rw [hb'] at ha
        simpa [List.append_assoc] using ha
      calc
        [1] ++ t0 = [1] ++ (t0.take split ++ [1] ++ Q) := by conv_lhs => rw [h]
        _ = (P ++ [1]) ++ Q := by simp [P, List.append_assoc]
    have hsplit1 : [1] ++ t1 = (P ++ [2]) ++ Q := by
      have h : t1 = t1.take split ++ [2] ++ t1.drop (split + 1) := by
        have ha := (List.take_append_drop split t1).symm
        have hb := List.drop_eq_getElem_cons (show split < t1.length by
          simp only [t1, asymp_tailWord_len]; exact hsplit_lt)
        rw [ht1_get] at hb
        have hb' : t1.drop split = [2] ++ t1.drop (split + 1) := by
          rw [hb]
          rfl
        rw [hb'] at ha
        simpa [List.append_assoc] using ha
      rw [← ht0_take, ← ht0_drop] at h
      calc
        [1] ++ t1 = [1] ++ (t0.take split ++ [2] ++ Q) := by conv_lhs => rw [h]
        _ = (P ++ [2]) ++ Q := by simp [P, List.append_assoc]
    have hQ_len : Q.length + 1 = ℓ := by
      simp [Q, List.length_drop, t0, asymp_tailWord_len]
      omega
    have hQ_mem : ∀ g ∈ Q, g = 1 ∨ g = 2 := fun g hg =>
      asymp_tailWord_mem12 (List.mem_of_mem_drop hg)
    have hlin := evalFun_one_two_linear (evalFun_append_one_two_eq P) Q hQ_mem
    intro j hj
    have hj_lin := hlin j hj
    rw [← hsplit0, ← hsplit1, hQ_len] at hj_lin
    have hih := ih' j hj
    rw [Finset.sum_insert hℓ_not]
    omega

theorem W_upper_word_eval {D n b : ℕ} (hD3 : 3 ≤ D) (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    ValidWord D (W_upper_word D n b S) ∧
      hD D (W_upper_word D n b S) + ∑ ℓ ∈ S, N_binom (D - 1) ℓ = N_binom D n + b ∧
      hD1 D (W_upper_word D n b S) + ∑ ℓ ∈ S, N_binom D ℓ =
        N_binom (D + 1) n + (N_binom 2 (b + 1) - 1) + b * (n - 1) := by
  have hval : ValidWord D (W_upper_word D n b S) := by
    refine ⟨?_, fun g hg => ?_⟩
    · simp [W_upper_word]
    · simp only [W_upper_word, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
      rcases hg with (rfl | ⟨_, rfl⟩) | hg
      · omega
      · omega
      · rcases asymp_tailWord_mem12 hg with rfl | rfl <;> omega
  have hinit := evalFun_init_D_rep D b (by omega)
  have hshift := evalFun_shift_append (D := D) (by omega)
    (p := [1] ++ List.replicate b D) (q := [1]) b (N_binom 2 (b + 1) - 1)
    hinit.1
    (by rw [hinit.2.1, evalFun_singleton])
    (by
      have hpos : 1 ≤ N_binom 2 (b + 1) := N_binom_pos (by omega)
      rw [hinit.2.2, evalFun_singleton]
      omega)
    (asymp_tailWord n S)
    (fun g hg => by rcases asymp_tailWord_mem12 hg with rfl | rfl <;> omega)
  have htail_D := evalFun_tailWord_exact hn S hS D (by omega)
  have htail_D1 := evalFun_tailWord_exact hn S hS (D + 1) (by omega)
  simp only [Nat.add_sub_cancel] at htail_D1
  have hD_w : hD D (W_upper_word D n b S) = evalFun (W_upper_word D n b S) D :=
    hD_eq_evalFun (by omega) _
  have hD1_w : hD1 D (W_upper_word D n b S) = evalFun (W_upper_word D n b S) (D + 1) :=
    hD1_eq_evalFun (by omega) (fun g hg => (hval.2 g hg).2)
  have hlen_t : (asymp_tailWord n S).length = n - 1 := asymp_tailWord_len n S
  dsimp only [W_upper_word] at hD_w hD1_w ⊢
  rw [hD_w, hD1_w, hshift.2.1, hshift.2.2, hlen_t]
  refine ⟨hval, by omega, by omega⟩

theorem W_twoTerm_upper {D n k₀ t₀ : ℕ} (hD3 : 3 ≤ D) (hn : D + 2 ≤ n)
    (hkD : D + 1 ≤ k₀) (htk : t₀ + 1 ≤ k₀) (hkn : k₀ ≤ n - 1) :
    ∃ w : EntryWord, ValidWord D w ∧ hD D w = twoTermTarget D n k₀ t₀ ∧
      hD1 D w ≤ Macaulay.Phi D (twoTermTarget D n k₀ t₀) + N_binom (D - 1) t₀ +
        N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n := by
  have hrem_lt : N_binom (D - 2) t₀ < N_binom D (k₀ - 1) := by
    have h1 : N_binom (D - 2) t₀ ≤ N_binom (D - 2) (k₀ - 1) :=
      N_binom_mono (D - 2) (by omega)
    have h2 : N_binom (D - 2) (k₀ - 1) < N_binom (D - 1) (k₀ - 1) :=
      N_binom_D2_lt_D1 hD3 (by omega)
    have h3 : N_binom (D - 1) (k₀ - 1) ≤ N_binom D (k₀ - 1) := by
      have hp := N_binom_pascal (j := D - 1) (n := k₀ - 1) (by omega) (by omega)
      have hD1 : D - 1 + 1 = D := by omega
      rw [hD1] at hp
      omega
    omega
  obtain ⟨hsub, hsum, hb⟩ := greedyUp_spec hD3 hrem_lt
  set res := greedyUp D (k₀ - 1) (N_binom (D - 2) t₀)
  have hnot : k₀ ∉ res.1 := fun hmem => by
    have h := Finset.mem_Icc.mp (hsub hmem)
    omega
  set S := insert k₀ res.1
  have hS : S ⊆ Finset.Icc 1 (n - 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_Icc.mpr ⟨by omega, hkn⟩
    · have h := Finset.mem_Icc.mp (hsub hx')
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  obtain ⟨hval, hDw, hD1w⟩ := W_upper_word_eval hD3 (by omega : 1 ≤ n) S hS (b := res.2)
  have hsum_S : ∑ ℓ ∈ S, N_binom (D - 1) ℓ =
      N_binom (D - 1) k₀ + N_binom (D - 2) t₀ + res.2 := by
    rw [Finset.sum_insert hnot, hsum]
    ring
  have hsum_SD : ∑ ℓ ∈ S, N_binom D ℓ = N_binom D k₀ + ∑ ℓ ∈ res.1, N_binom D ℓ :=
    Finset.sum_insert hnot
  have hphi := twoTermCan_Phi hD3 (by omega : k₀ + 1 ≤ n) (by omega : t₀ ≤ k₀)
  have hD_eq : hD D (W_upper_word D n res.2 S) = twoTermTarget D n k₀ t₀ := by
    dsimp [twoTermTarget]
    omega
  have hN2_mono : N_binom 2 (res.2 + 1) ≤ N_binom 2 (N_binom (D - 1) D + 1) :=
    N_binom_mono 2 (by omega)
  have hbmul : res.2 * (n - 1) ≤ N_binom (D - 1) D * n :=
    Nat.mul_le_mul hb (by omega)
  have hrem_lt_phi : N_binom D k₀ + N_binom (D - 1) t₀ < N_binom D n := by
    have h := twoTerm_rem_lt (D := D + 1) (i := n) (u := k₀) (v := t₀)
      (by omega) (by omega) (by omega)
    rw [show D + 1 - 1 = D by omega, show D + 1 - 2 = D - 1 by omega] at h
    exact h
  have hphi_le : N_binom D k₀ + N_binom (D - 1) t₀ ≤ N_binom (D + 1) n := by
    have hp := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
    omega
  have hphi' : Macaulay.Phi D (twoTermTarget D n k₀ t₀) =
      N_binom (D + 1) n - N_binom D k₀ - N_binom (D - 1) t₀ := by
    rw [hphi]
    dsimp only [twoTermTarget]
    rw [Nat.add_sub_cancel, show D + 1 - 2 = D - 1 by omega]
  refine ⟨W_upper_word D n res.2 S, hval, hD_eq, ?_⟩
  rw [hphi']
  rw [hsum_SD] at hD1w
  omega

theorem W_band_upper {D n x : ℕ} (hD3 : 3 ≤ D) (hn : D + 1 ≤ n)
    (hx1 : N_binom D (n - 1) < x) (hx2 : x ≤ N_binom D n) :
    ∃ w : EntryWord, ValidWord D w ∧ hD D w = x ∧
      hD1 D w ≤ Macaulay.Phi D x + N_binom (D - 1) n +
        Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) +
        N_binom (D - 1) D * n := by
  set c := N_binom D n - x with hc_def
  have hpas := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  have hD1 : D - 1 + 1 = D := by omega
  rw [hD1] at hpas
  have hc_lt : c < N_binom (D - 1) n := by omega
  have hphi := asymp_Phi_N_sub_le (D := D) (n := n) (c := c) (by omega) (by omega) hc_lt
  have hnx : N_binom D n - c = x := by omega
  rw [hnx] at hphi
  by_cases hc_small : c < N_binom D D
  · obtain ⟨hsub, hsum, hb⟩ := greedyUp_spec hD3 hc_small
    set res := greedyUp D D c
    have hS : res.1 ⊆ Finset.Icc 1 (n - 1) := fun y hy => by
      have h := Finset.mem_Icc.mp (hsub hy)
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    obtain ⟨hval, hDw, hD1w⟩ := W_upper_word_eval hD3 (by omega : 1 ≤ n) res.1 hS (b := res.2)
    have hup_le : Macaulay.up (D - 1) c ≤ Macaulay.up (D - 1) (N_binom D D) :=
      Macaulay.up_mono (D - 1) (le_of_lt hc_small)
    have hN2_mono : N_binom 2 (res.2 + 1) ≤ N_binom 2 (N_binom (D - 1) D + 1) :=
      N_binom_mono 2 (by omega)
    have hbmul : res.2 * (n - 1) ≤ N_binom (D - 1) D * n := Nat.mul_le_mul hb (by omega)
    refine ⟨W_upper_word D n res.2 res.1, hval, by omega, ?_⟩
    omega
  · push_neg at hc_small
    have hN_DD : N_binom (D - 1) (D + 1) = N_binom D D := by
      rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega)]
      have hN : D + 1 + (D - 1) - 1 = D + D - 1 := by omega
      rw [hN, ← Nat.choose_symm (by omega : D ≤ D + D - 1)]
      congr 1; omega
    have hn2 : D + 2 ≤ n := by
      by_contra hcon
      have hn_eq : n = D + 1 := by omega
      rw [hn_eq, hN_DD] at hc_lt
      omega
    set k := Nat.findGreatest (fun j => N_binom (D - 1) j ≤ c) (n - 1) with hk_def
    have hk_le : k ≤ n - 1 := Nat.findGreatest_le _
    have hD1_le_k : D + 1 ≤ k := by
      refine Nat.le_findGreatest (by omega) ?_
      rw [hN_DD]
      exact hc_small
    have hk_cond : N_binom (D - 1) k ≤ c :=
      Nat.findGreatest_spec (P := fun j => N_binom (D - 1) j ≤ c)
        (by omega : 0 ≤ n - 1) (by simp)
    have hk_max : c < N_binom (D - 1) (k + 1) := by
      by_cases hkn : k = n - 1
      · have hk1 : k + 1 = n := by omega
        rwa [hk1]
      · by_contra hcon
        push_neg at hcon
        have hle := Nat.le_findGreatest (P := fun j => N_binom (D - 1) j ≤ c)
          (by omega : k + 1 ≤ n - 1) hcon
        omega
    set r := c - N_binom (D - 1) k
    have hpas_k := N_binom_pascal (j := D - 2) (n := k + 1) (by omega) (by omega)
    have hD21 : D - 2 + 1 = D - 1 := by omega
    rw [hD21, Nat.add_sub_cancel] at hpas_k
    have hr_lt_D2 : r < N_binom (D - 2) (k + 1) := by omega
    have hr_lt : r < N_binom D (k - 1) :=
      lt_of_lt_of_le hr_lt_D2 (N_binom_D2_succ_le_D hD3 (by omega))
    obtain ⟨hsub, hsum, hb⟩ := greedyUp_spec hD3 hr_lt
    set res := greedyUp D (k - 1) r
    have hnot : k ∉ res.1 := fun hmem => by
      have h := Finset.mem_Icc.mp (hsub hmem)
      omega
    set S := insert k res.1
    have hS : S ⊆ Finset.Icc 1 (n - 1) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
      · have h := Finset.mem_Icc.mp (hsub hy')
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    obtain ⟨hval, hDw, hD1w⟩ := W_upper_word_eval hD3 (by omega : 1 ≤ n) S hS (b := res.2)
    have hsum_S : ∑ ℓ ∈ S, N_binom (D - 1) ℓ = c + res.2 := by
      rw [Finset.sum_insert hnot, hsum]
      omega
    have hsum_SD : ∑ ℓ ∈ S, N_binom D ℓ = N_binom D k + ∑ ℓ ∈ res.1, N_binom D ℓ :=
      Finset.sum_insert hnot
    have hup_c : Macaulay.up (D - 1) c = N_binom D k + Macaulay.up (D - 2) r := by
      have hc_eq : c = Nat.choose (k + D - 2) (D - 1) + r := by
        have hNk : N_binom (D - 1) k = Nat.choose (k + D - 2) (D - 1) := by
          rw [N_binom_eq_choose (by omega)]
          congr 1; omega
        omega
      have hD1s : D - 1 = (D - 2) + 1 := by omega
      have hr_ch : r < Nat.choose (k + D - 2) (D - 2) := by
        have hNk2 : N_binom (D - 2) (k + 1) = Nat.choose (k + D - 2) (D - 2) := by
          rw [N_binom_eq_choose (by omega)]
          congr 1; omega
        omega
      rw [hc_eq, hD1s, Macaulay.up_split hr_ch, N_binom_eq_choose (by omega)]
      congr 2 <;> omega
    have hup_r : Macaulay.up (D - 2) r ≤ N_binom (D - 1) n := by
      have h1 : Macaulay.up (D - 2) r ≤ Macaulay.up (D - 2) (N_binom (D - 2) (k + 1)) :=
        Macaulay.up_mono (D - 2) (le_of_lt hr_lt_D2)
      have h2 : Macaulay.up (D - 2) (N_binom (D - 2) (k + 1)) = N_binom (D - 1) (k + 1) := by
        rw [N_binom_eq_choose (by omega), Macaulay.up_choose (by omega),
          N_binom_eq_choose (by omega)]
        congr 1; omega
      have h3 : N_binom (D - 1) (k + 1) ≤ N_binom (D - 1) n := N_binom_mono (D - 1) (by omega)
      omega
    have hN2_mono : N_binom 2 (res.2 + 1) ≤ N_binom 2 (N_binom (D - 1) D + 1) :=
      N_binom_mono 2 (by omega)
    have hbmul : res.2 * (n - 1) ≤ N_binom (D - 1) D * n := Nat.mul_le_mul hb (by omega)
    refine ⟨W_upper_word D n res.2 S, hval, by omega, ?_⟩
    rw [hsum_SD] at hD1w
    rw [hup_c] at hphi
    omega

private theorem N_binom_le_pow_add (j n : ℕ) : N_binom j n ≤ (n + j) ^ j := by
  cases j with
  | zero =>
    cases n <;> simp [N_binom_zero_left]
  | succ j =>
    rw [N_binom_eq_choose (by omega)]
    have h1 : Nat.choose (n + (j + 1) - 1) (j + 1) ≤
        Nat.factorial (j + 1) * Nat.choose (n + (j + 1) - 1) (j + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    have h2 : Nat.factorial (j + 1) * Nat.choose (n + (j + 1) - 1) (j + 1) =
        Nat.descFactorial (n + (j + 1) - 1) (j + 1) :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have h3 : Nat.descFactorial (n + (j + 1) - 1) (j + 1) ≤ (n + (j + 1) - 1) ^ (j + 1) :=
      Nat.descFactorial_le_pow _ _
    have h4 : n + (j + 1) - 1 ≤ n + (j + 1) := by omega
    exact le_trans (le_trans h1 (h2 ▸ h3)) (Nat.pow_le_pow_left h4 _)

/-- **Theorem A (Upper Bound):** For every `D ≥ 3`, `delta_nest D x ≤ C_D * n^{D-1}` uniformly
for all `n ≥ D + 1` and all `x` in the Macaulay band `(N_D(n - 1), N_D(n)]`. -/
theorem theorem_A_upper (D : ℕ) (hD3 : 3 ≤ D) :
    ∃ C : ℚ, 0 < C ∧ ∀ n x, D + 1 ≤ n → N_binom D (n - 1) < x → x ≤ N_binom D n →
      (delta_nest D x : ℚ) ≤ C * (n : ℚ) ^ (D - 1) := by
  let K : ℕ := 2 ^ (D - 1) + Macaulay.up (D - 1) (N_binom D D) +
    N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D + 1
  refine ⟨(K : ℚ), by positivity, fun n x hn hx1 hx2 => ?_⟩
  obtain ⟨w, hval, hDw, hD1w⟩ := W_band_upper hD3 hn hx1 hx2
  have hdel : delta_nest D x ≤ N_binom (D - 1) n + Macaulay.up (D - 1) (N_binom D D) +
      N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n := by
    have hD1w' : hD1 D w ≤ Macaulay.Phi D x +
        (N_binom (D - 1) n + Macaulay.up (D - 1) (N_binom D D) +
          N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n) := by omega
    exact delta_nest_le_of_word hval hDw hD1w'
  have hn1 : 1 ≤ n := by omega
  have hN_le : N_binom (D - 1) n ≤ 2 ^ (D - 1) * n ^ (D - 1) := by
    have h1 := N_binom_le_pow_add (D - 1) n
    have h2 : n + (D - 1) ≤ 2 * n := by omega
    have h3 : (n + (D - 1)) ^ (D - 1) ≤ (2 * n) ^ (D - 1) := Nat.pow_le_pow_left h2 _
    rw [mul_pow] at h3
    exact le_trans h1 h3
  have hn_pow : n ≤ n ^ (D - 1) := by
    calc
      n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (D - 1) := Nat.pow_le_pow_right hn1 (by omega)
  have h1_pow : 1 ≤ n ^ (D - 1) := Nat.one_le_pow _ _ hn1
  have hnat : delta_nest D x ≤ K * n ^ (D - 1) := by
    calc
      delta_nest D x ≤ 2 ^ (D - 1) * n ^ (D - 1) +
          Macaulay.up (D - 1) (N_binom D D) * n ^ (D - 1) +
          N_binom 2 (N_binom (D - 1) D + 1) * n ^ (D - 1) +
          N_binom (D - 1) D * n ^ (D - 1) := by
        have hm1 : Macaulay.up (D - 1) (N_binom D D) ≤
            Macaulay.up (D - 1) (N_binom D D) * n ^ (D - 1) :=
          Nat.le_mul_of_pos_right _ h1_pow
        have hm2 : N_binom 2 (N_binom (D - 1) D + 1) ≤
            N_binom 2 (N_binom (D - 1) D + 1) * n ^ (D - 1) :=
          Nat.le_mul_of_pos_right _ h1_pow
        have hm3 : N_binom (D - 1) D * n ≤ N_binom (D - 1) D * n ^ (D - 1) :=
          Nat.mul_le_mul_left _ hn_pow
        omega
      _ ≤ K * n ^ (D - 1) := by
        dsimp [K]
        nlinarith [h1_pow]
  exact_mod_cast hnat

/-! #### Polynomial Lagrange Interpolation and `theorem_A_lower` -/

private noncomputable def K_binom_numPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => K_binom_numPoly m * (Polynomial.X + Polynomial.C (m : ℚ))

private noncomputable def K_binom_poly (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial m : ℚ)⁻¹) * K_binom_numPoly m

private theorem K_binom_numPoly_natDegree_le (m : ℕ) : (K_binom_numPoly m).natDegree ≤ m := by
  induction m with
  | zero => simp [K_binom_numPoly]
  | succ m ih =>
    unfold K_binom_numPoly
    exact Polynomial.natDegree_mul_le_of_le ih (Polynomial.natDegree_X_add_C (m : ℚ)).le

private theorem K_binom_poly_natDegree_le (m : ℕ) : (K_binom_poly m).natDegree ≤ m := by
  unfold K_binom_poly
  have hC : (Polynomial.C ((Nat.factorial m : ℚ)⁻¹)).natDegree = 0 := Polynomial.natDegree_C _
  calc
    (Polynomial.C ((Nat.factorial m : ℚ)⁻¹) * K_binom_numPoly m).natDegree
        ≤ 0 + m := Polynomial.natDegree_mul_le_of_le hC.le (K_binom_numPoly_natDegree_le m)
    _ = m := zero_add m

private theorem K_binom_numPoly_eval (m s : ℕ) :
    (K_binom_numPoly m).eval (s : ℚ) = (Nat.factorial m : ℚ) * (K_binom_int m s : ℚ) := by
  induction m with
  | zero => simp [K_binom_numPoly]
  | succ m ih =>
    unfold K_binom_numPoly
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ih]
    cases s with
    | zero =>
      cases m with
      | zero => simp [K_binom_int]
      | succ m => simp [K_binom_int]
    | succ s =>
      have hfac : (Nat.factorial (m + 1) : ℚ) = (m + 1 : ℚ) * (Nat.factorial m : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      cases m with
      | zero => simp [K_binom_int, N_binom_one_left]
      | succ m =>
        simp only [K_binom_int_succ]
        rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega)]
        have hi1 : s + 1 + (m + 1) - 1 = s + m + 1 := by omega
        have hi2 : s + 1 + (m + 1 + 1) - 1 = s + m + 2 := by omega
        rw [hi1, hi2]
        have hch := Nat.add_one_mul_choose_eq (s + m + 1) (m + 1)
        have hchq : ((s + m + 2 : ℕ) : ℚ) * (Nat.choose (s + m + 1) (m + 1) : ℚ) =
            (Nat.choose (s + m + 2) (m + 2) : ℚ) * ((m + 2 : ℕ) : ℚ) := by
          exact_mod_cast hch
        have hfac2 : (Nat.factorial (m + 1 + 1) : ℚ) =
            ((m + 2 : ℕ) : ℚ) * (Nat.factorial (m + 1) : ℚ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        calc
          (Nat.factorial (m + 1) : ℚ) * (Nat.choose (s + m + 1) (m + 1) : ℚ) *
              (((s + 1 : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ))
              = (Nat.factorial (m + 1) : ℚ) *
                  (((s + m + 2 : ℕ) : ℚ) * (Nat.choose (s + m + 1) (m + 1) : ℚ)) := by
                push_cast; ring
          _ = (Nat.factorial (m + 1) : ℚ) *
                (((m + 2 : ℕ) : ℚ) * (Nat.choose (s + m + 2) (m + 2) : ℚ)) := by
              rw [hchq, mul_comm ((Nat.choose (s + m + 2) (m + 2) : ℚ))]
          _ = (Nat.factorial (m + 1 + 1) : ℚ) * (Nat.choose (s + m + 2) (m + 2) : ℚ) := by
              rw [hfac2]; ring

private theorem K_binom_poly_eval (m s : ℕ) :
    (K_binom_poly m).eval (s : ℚ) = (K_binom_int m s : ℚ) := by
  unfold K_binom_poly
  rw [Polynomial.eval_mul, Polynomial.eval_C, K_binom_numPoly_eval]
  have hne : (Nat.factorial m : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hne]

private noncomputable def lagrangeBasis (D : ℕ) (y : Fin D → ℚ) (r : Fin D) : Polynomial ℚ :=
  ∏ j ∈ Finset.univ.erase r,
    Polynomial.C ((y r - y j)⁻¹) * (Polynomial.X - Polynomial.C (y j))

private theorem lagrangeBasis_natDegree_le {D : ℕ} (_hD : 1 ≤ D) (y : Fin D → ℚ) (r : Fin D) :
    (lagrangeBasis D y r).natDegree ≤ D - 1 := by
  unfold lagrangeBasis
  have hgen : ∀ S : Finset (Fin D),
      (∏ j ∈ S, Polynomial.C ((y r - y j)⁻¹) * (Polynomial.X - Polynomial.C (y j))).natDegree ≤
        S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hdeg1 :
          (Polynomial.C ((y r - y a)⁻¹) * (Polynomial.X - Polynomial.C (y a))).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_C _).le
          (Polynomial.natDegree_X_sub_C _).le).trans (by simp)
      exact (Polynomial.natDegree_mul_le_of_le hdeg1 ih).trans (by omega)
  have hcard : (Finset.univ.erase r : Finset (Fin D)).card = D - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  exact (hgen _).trans_eq hcard

private theorem lagrangeBasis_eval_self {D : ℕ} (y : Fin D → ℚ)
    (hinj : Function.Injective y) (r : Fin D) :
    (lagrangeBasis D y r).eval (y r) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hne : j ≠ r := (Finset.mem_erase.mp hj).1
  have hyne : y r - y j ≠ 0 := sub_ne_zero.mpr fun h => hne (hinj h.symm)
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    inv_mul_cancel₀ hyne]

private theorem lagrangeBasis_eval_ne {D : ℕ} (y : Fin D → ℚ) {r k : Fin D} (hkr : k ≠ r) :
    (lagrangeBasis D y r).eval (y k) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩) ?_
  simp

private noncomputable def Q_rat (D : ℕ) (c : ℕ → ℤ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 D, Polynomial.C (c k : ℚ) * K_binom_poly (D - k)

private theorem Q_rat_eval {D : ℕ} (c : ℕ → ℤ) (s : ℕ) :
    (Q_rat D c).eval (s : ℚ) =
      ((∑ k ∈ Finset.Icc 1 D, c k * K_binom_int (D - k) s : ℤ) : ℚ) := by
  unfold Q_rat
  rw [Polynomial.eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, K_binom_poly_eval]

private theorem poly_sum_natDegree_le {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℚ) (d : ℕ)
    (hf : ∀ i ∈ S, (f i).natDegree ≤ d) : (∑ i ∈ S, f i).natDegree ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le_of_le (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).trans_eq (max_self d)

private theorem Q_rat_natDegree_le {D : ℕ} (hD : 1 ≤ D) (c : ℕ → ℤ) :
    (Q_rat D c).natDegree ≤ D - 1 := by
  unfold Q_rat
  refine poly_sum_natDegree_le _ _ (D - 1) fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hdeg : (K_binom_poly (D - k)).natDegree ≤ D - 1 :=
    (K_binom_poly_natDegree_le (D - k)).trans (by omega)
  exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_C _).le hdeg).trans (by simp)

private theorem Q_rat_eq_lagrange {D : ℕ} (hD : 1 ≤ D) (c : ℕ → ℤ) (yq : Fin D → ℚ)
    (hinj : Function.Injective yq) :
    Q_rat D c = ∑ r : Fin D, Polynomial.C ((Q_rat D c).eval (yq r)) * lagrangeBasis D yq r := by
  let Lpoly : Polynomial ℚ :=
    ∑ r : Fin D, Polynomial.C ((Q_rat D c).eval (yq r)) * lagrangeBasis D yq r
  have hL_deg : Lpoly.natDegree ≤ D - 1 := by
    refine poly_sum_natDegree_le _ _ (D - 1) fun r _ => ?_
    exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_C _).le
      (lagrangeBasis_natDegree_le hD yq r)).trans (by simp)
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq (Q_rat D c) Lpoly hinj (fun k => ?_) ?_
  · rw [Polynomial.eval_finset_sum]
    symm
    calc
      ∑ r : Fin D, (Polynomial.C ((Q_rat D c).eval (yq r)) * lagrangeBasis D yq r).eval (yq k)
          = ∑ r : Fin D, (if r = k then (Q_rat D c).eval (yq k) else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Polynomial.eval_mul, Polynomial.eval_C]
            split_ifs with h
            · subst h; rw [lagrangeBasis_eval_self yq hinj r, mul_one]
            · rw [lagrangeBasis_eval_ne yq (Ne.symm h), mul_zero]
      _ = (Q_rat D c).eval (yq k) := by rw [Finset.sum_ite_eq' Finset.univ k]; simp
  · have hq := Q_rat_natDegree_le hD c
    have hmax : max (Q_rat D c).natDegree Lpoly.natDegree ≤ D - 1 := max_le hq hL_deg
    have hlt : max (Q_rat D c).natDegree Lpoly.natDegree < D :=
      Nat.lt_of_le_of_lt hmax (Nat.sub_lt hD zero_lt_one)
    exact hlt.trans_eq (Fintype.card_fin D).symm

private theorem lagrangeBasis_factor_abs_le (step : ℕ) (hstep : 1 ≤ step) (a b x Mbound : ℚ)
    (hsepj : (step : ℚ) ≤ |a - b|) (hnumj : |x - b| ≤ Mbound * (step : ℚ))
    (hM_nonneg : 0 ≤ Mbound) :
    |(Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b)).eval x| ≤ Mbound := by
  have hstep_pos : (0 : ℚ) < (step : ℚ) := by exact_mod_cast hstep
  have hden_pos : 0 < |a - b| := lt_of_lt_of_le hstep_pos hsepj
  have h1 : |x - b| ≤ Mbound * |a - b| :=
    le_trans hnumj (mul_le_mul_of_nonneg_left hsepj hM_nonneg)
  have hev :
      |(Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b)).eval x| =
        |a - b|⁻¹ * |x - b| := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, abs_mul, abs_inv]
  rw [hev]
  have h2 : |a - b|⁻¹ * |x - b| ≤ |a - b|⁻¹ * (|a - b| * Mbound) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
    rwa [mul_comm]
  exact h2.trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul])

private theorem lagrangeBasis_eval_abs_le {D : ℕ} (yq : Fin D → ℚ) (step : ℕ) (hstep : 1 ≤ step)
    (hsep : ∀ r j : Fin D, r ≠ j → (step : ℚ) ≤ |yq r - yq j|)
    (x Mbound : ℚ) (hx : ∀ j : Fin D, |x - yq j| ≤ Mbound * (step : ℚ))
    (hM_nonneg : 0 ≤ Mbound) (r : Fin D) :
    |(lagrangeBasis D yq r).eval x| ≤ Mbound ^ (D - 1) := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod, Finset.abs_prod]
  have hcard : (Finset.univ.erase r : Finset (Fin D)).card = D - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  have hle_prod :
      ∏ j ∈ Finset.univ.erase r,
          |(Polynomial.C ((yq r - yq j)⁻¹) * (Polynomial.X - Polynomial.C (yq j))).eval x| ≤
        ∏ _j ∈ Finset.univ.erase r, Mbound := by
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => ?_
    have hne : j ≠ r := (Finset.mem_erase.mp hj).1
    exact lagrangeBasis_factor_abs_le step hstep (yq r) (yq j) x Mbound
      (hsep r j (Ne.symm hne)) (hx j) hM_nonneg
  have hconst : (∏ _j ∈ Finset.univ.erase r, Mbound) = Mbound ^ (D - 1) := by
    rw [Finset.prod_const, hcard]
  exact hle_prod.trans_eq hconst

private theorem lagrange_poly_eval_bound {D : ℕ} (hD : 1 ≤ D) (c : ℕ → ℤ)
    (y : Fin D → ℕ) (step : ℕ) (hstep : 1 ≤ step)
    (hsep : ∀ r j : Fin D, r ≠ j → (step : ℚ) ≤ |((y r : ℚ) - (y j : ℚ))|)
    (B : ℚ) (hB : ∀ r : Fin D, |(Q_rat D c).eval (y r : ℚ)| ≤ B)
    (x Mbound : ℚ) (hx : ∀ j : Fin D, |x - (y j : ℚ)| ≤ Mbound * (step : ℚ))
    (hM_nonneg : 0 ≤ Mbound) :
    |(Q_rat D c).eval x| ≤ (D : ℚ) * Mbound ^ (D - 1) * B := by
  let yq : Fin D → ℚ := fun r => (y r : ℚ)
  have hinj : Function.Injective yq := by
    intro r j heq
    by_contra hne
    have h1 := hsep r j hne
    have h0 : |yq r - yq j| = 0 := by rw [heq, sub_self, abs_zero]
    have hpos : (0 : ℚ) < (step : ℚ) := by exact_mod_cast hstep
    linarith
  have heq_poly := Q_rat_eq_lagrange hD c yq hinj
  rw [heq_poly, Polynomial.eval_finset_sum]
  have hterm : ∀ r : Fin D,
      |(Polynomial.C ((Q_rat D c).eval (yq r)) * lagrangeBasis D yq r).eval x| ≤
        Mbound ^ (D - 1) * B := by
    intro r
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    have hbasis := lagrangeBasis_eval_abs_le yq step hstep hsep x Mbound hx hM_nonneg r
    have hBr : |(Q_rat D c).eval (yq r)| ≤ B := hB r
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hBr
    calc
      |(Q_rat D c).eval (yq r)| * |(lagrangeBasis D yq r).eval x|
          ≤ B * Mbound ^ (D - 1) := mul_le_mul hBr hbasis (abs_nonneg _) hB_nn
      _ = Mbound ^ (D - 1) * B := mul_comm B _
  calc
    |∑ r : Fin D, (Polynomial.C ((Q_rat D c).eval (yq r)) * lagrangeBasis D yq r).eval x|
        ≤ ∑ r : Fin D, |(Polynomial.C ((Q_rat D c).eval (yq r)) * lagrangeBasis D yq r).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin D, Mbound ^ (D - 1) * B := Finset.sum_le_sum fun r _ => hterm r
    _ = (D : ℚ) * Mbound ^ (D - 1) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem exists_le_of_sum_le_Ico {a b : ℕ} (hab : a < b) (f : ℕ → ℕ) (M : ℕ)
    (hsum : ∑ s ∈ Finset.Ico a b, f s ≤ M) :
    ∃ y ∈ Finset.Ico a b, (b - a) * f y ≤ M := by
  by_contra hcon
  push_neg at hcon
  have hgt : ∑ _s ∈ Finset.Ico a b, M < ∑ s ∈ Finset.Ico a b, (b - a) * f s := by
    refine Finset.sum_lt_sum (fun s hs => le_of_lt (hcon s hs)) ?_
    exact ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, hcon a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)⟩
  have hcard : (Finset.Ico a b).card = b - a := Nat.card_Ico a b
  rw [Finset.sum_const, hcard, smul_eq_mul] at hgt
  have hfact : ∑ s ∈ Finset.Ico a b, (b - a) * f s = (b - a) * ∑ s ∈ Finset.Ico a b, f s := by
    rw [Finset.mul_sum]
  rw [hfact] at hgt
  have hpos : 0 < b - a := by omega
  have hlt : M < ∑ s ∈ Finset.Ico a b, f s := by nlinarith
  omega

private theorem exists_le_of_sum_le_Icc {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) (M : ℕ)
    (hsum : ∑ s ∈ Finset.Icc a b, f s ≤ M) :
    ∃ y ∈ Finset.Icc a b, (b - a + 1) * f y ≤ M := by
  have hIco : Finset.Ico a (b + 1) = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h := exists_le_of_sum_le_Ico (a := a) (b := b + 1) (by omega) f M
    (by rwa [hIco])
  obtain ⟨y, hy, hle⟩ := h
  rw [hIco] at hy
  exact ⟨y, hy, by rwa [show b + 1 - a = b - a + 1 by omega] at hle⟩

/-- Explicit denominator `theoremA_denom D` for Theorem A lower bound. -/
def theoremA_denom (D : ℕ) : ℕ :=
  max (9 ^ D * Nat.factorial D)
    ((1 + 3 * D ^ 2 * (6 * D) ^ (D - 1)) * 6 ^ (D - 1) * Nat.factorial D)

/-- Explicit threshold `n₁(D)` for Theorem A lower bound. -/
def theoremA_n1 (D : ℕ) : ℕ :=
  64 * D + 2 * (5 ^ (D - 1) * Nat.factorial (D - 1)) * (2 ^ (D - 2) + 17 ^ (D - 1))

private theorem take_eq_append_replicate_of_all_one {w : EntryWord} {p s : ℕ}
    (hps : p + s ≤ w.length) (hones : ∀ k, p ≤ k → k < p + s → w[k]! = 1) :
    w.take (p + s) = w.take p ++ List.replicate s 1 := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp [hps, show p ≤ w.length by omega]
  · simp only [List.length_take, min_eq_left hps] at hi1
    rw [List.getElem_take]
    by_cases hip : i < p
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, min_eq_left (by omega : p ≤ w.length), List.getElem_replicate]
      have hkm : i < w.length := by omega
      rw [← getElem!_pos w i hkm]
      exact hones i (by omega) hi1

private theorem theoremA_n1_ge_2000 (D : ℕ) (hD3 : 3 ≤ D) {n : ℕ}
    (hn : theoremA_n1 D ≤ n) : 2000 ≤ n := by
  have h5 : 25 ≤ 5 ^ (D - 1) := by
    calc
      25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfac : 2 ≤ Nat.factorial (D - 1) := by
    calc
      2 = Nat.factorial 2 := by norm_num
      _ ≤ Nat.factorial (D - 1) := Nat.factorial_le (by omega)
  have h2pow : 2 ≤ 2 ^ (D - 2) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h17 : 289 ≤ 17 ^ (D - 1) := by
    calc
      289 = 17 ^ 2 := by norm_num
      _ ≤ 17 ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod1 : 50 ≤ 5 ^ (D - 1) * Nat.factorial (D - 1) := Nat.mul_le_mul h5 hfac
  have hprod2 : 291 ≤ 2 ^ (D - 2) + 17 ^ (D - 1) := by omega
  have hprod3 : 2 * 50 * 291 ≤
      2 * (5 ^ (D - 1) * Nat.factorial (D - 1)) * (2 ^ (D - 2) + 17 ^ (D - 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hprod1) hprod2
  dsimp [theoremA_n1] at hn
  omega

private theorem lower_l_big {D n t₀ e₁ : ℕ} (hD3 : 3 ≤ D) (hn : theoremA_n1 D ≤ n)
    (ht₀ : t₀ ≤ n) (he₁_pow : e₁ ≤ n ^ (D - 2)) (hℓ_pos : 1 ≤ n / 4) :
    N_binom (D - 2) t₀ + 17 ^ (D - 1) * e₁ < N_binom (D - 1) (n / 4) := by
  set ℓ := n / 4
  have h2n : t₀ + (D - 2) ≤ 2 * n := by
    have h64 : 64 * D ≤ n := le_trans (Nat.le_add_right _ _) hn
    omega
  have h5n : n ≤ 5 * ℓ := by
    have h64 : 64 * D ≤ n := le_trans (Nat.le_add_right _ _) hn
    omega
  have hN2_ub : N_binom (D - 2) t₀ ≤ 2 ^ (D - 2) * n ^ (D - 2) := by
    have h1 := N_binom_le_pow_add (D - 2) t₀
    have h3 := Nat.pow_le_pow_left h2n (D - 2)
    rw [mul_pow] at h3
    exact le_trans h1 h3
  have hC1_ub : 17 ^ (D - 1) * e₁ ≤ 17 ^ (D - 1) * n ^ (D - 2) :=
    Nat.mul_le_mul_left _ he₁_pow
  have hN1_lb : n ^ (D - 1) ≤ 5 ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) ℓ := by
    have hd := descFactorial_mul_N_binom_ge (D - 1) ℓ hℓ_pos
    have hp := Nat.pow_le_pow_left h5n (D - 1)
    rw [mul_pow] at hp
    calc
      n ^ (D - 1) ≤ 5 ^ (D - 1) * ℓ ^ (D - 1) := hp
      _ ≤ 5 ^ (D - 1) * (Nat.factorial (D - 1) * N_binom (D - 1) ℓ) :=
          Nat.mul_le_mul_left _ hd
      _ = 5 ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) ℓ := by ring
  let K_big : ℕ := (5 ^ (D - 1) * Nat.factorial (D - 1)) * (2 ^ (D - 2) + 17 ^ (D - 1))
  have hthresh : 2 * K_big ≤ n := by
    calc
      2 * K_big =
          2 * (5 ^ (D - 1) * Nat.factorial (D - 1)) * (2 ^ (D - 2) + 17 ^ (D - 1)) := by
        dsimp [K_big]
        ring
      _ ≤ 64 * D + 2 * (5 ^ (D - 1) * Nat.factorial (D - 1)) * (2 ^ (D - 2) + 17 ^ (D - 1)) :=
        Nat.le_add_left _ _
      _ = theoremA_n1 D := rfl
      _ ≤ n := hn
  have hK_pos : 0 < K_big := by positivity
  have hpow_pos : 0 < n ^ (D - 2) := pow_pos (by omega) _
  have hstrict : K_big * n ^ (D - 2) < n ^ (D - 1) := by
    have hnp : n ^ (D - 1) = n * n ^ (D - 2) := by
      rw [show D - 1 = (D - 2) + 1 by omega, pow_succ']
    rw [hnp]
    exact Nat.mul_lt_mul_of_pos_right (by omega : K_big < n) hpow_pos
  have hsum_ub : N_binom (D - 2) t₀ + 17 ^ (D - 1) * e₁ ≤
      (2 ^ (D - 2) + 17 ^ (D - 1)) * n ^ (D - 2) := by
    calc
      N_binom (D - 2) t₀ + 17 ^ (D - 1) * e₁
          ≤ 2 ^ (D - 2) * n ^ (D - 2) + 17 ^ (D - 1) * n ^ (D - 2) :=
            Nat.add_le_add hN2_ub hC1_ub
      _ = (2 ^ (D - 2) + 17 ^ (D - 1)) * n ^ (D - 2) := by ring
  have hcomb : (5 ^ (D - 1) * Nat.factorial (D - 1)) *
      (N_binom (D - 2) t₀ + 17 ^ (D - 1) * e₁) <
      (5 ^ (D - 1) * Nat.factorial (D - 1)) * N_binom (D - 1) ℓ := by
    calc
      (5 ^ (D - 1) * Nat.factorial (D - 1)) * (N_binom (D - 2) t₀ + 17 ^ (D - 1) * e₁)
          ≤ (5 ^ (D - 1) * Nat.factorial (D - 1)) *
              ((2 ^ (D - 2) + 17 ^ (D - 1)) * n ^ (D - 2)) :=
            Nat.mul_le_mul_left _ hsum_ub
      _ = K_big * n ^ (D - 2) := by dsimp [K_big]; ring
      _ < n ^ (D - 1) := hstrict
      _ ≤ 5 ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) ℓ := hN1_lb
  exact Nat.lt_of_mul_lt_mul_left hcomb

private theorem lower_suffix_ones {D n : ℕ} (hD3 : 3 ≤ D) (hn : theoremA_n1 D ≤ n)
    {w : EntryWord} (hw : ValidWord D w)
    (hx : hD D w = twoTermTarget D n (n - 1) ((n - 1) / 2))
    (h_small : theoremA_denom D * wordDeficit D w < n ^ (D - 1)) :
    ∃ i₁ e₁ : ℕ, n / 8 + 1 ≤ i₁ ∧ i₁ ≤ n / 4 ∧
      (n / 8) * e₁ ≤ wordDeficit D w ∧
      ∀ s, s ≤ n - i₁ - n / 4 →
        w.take (((w.length - n) + i₁) + s) =
          w.take ((w.length - n) + i₁) ++ List.replicate s 1 := by
  have hn_big : 2000 ≤ n := theoremA_n1_ge_2000 D hD3 hn
  have h64 : 64 * D ≤ n := by dsimp [theoremA_n1] at hn; omega
  set t₀ := (n - 1) / 2
  set u₀ := n - 1
  obtain ⟨hnm, hpeel, hex_sum⟩ :=
    aligned_twoTerm_excess_le hD3 (by omega : u₀ + 1 ≤ n) (Nat.div_le_self _ _) hw hx
  let f_ex : ℕ → ℕ := fun r =>
    evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (u₀ - r) (t₀ - r)
  have hwin_sum : ∑ r ∈ Finset.Icc (n - n / 4) (n - (n / 8 + 1)), f_ex r ≤ wordDeficit D w := by
    have hsub_rng : Finset.Icc (n - n / 4) (n - (n / 8 + 1)) ⊆ Finset.range n := fun r hr => by
      simp only [Finset.mem_Icc] at hr
      exact Finset.mem_range.mpr (by omega)
    have h1 := Finset.sum_le_sum_of_subset (f := f_ex) hsub_rng
    exact le_trans h1 (le_trans (Nat.le_add_left _ (w.length - n)) hex_sum)
  obtain ⟨r₁, hr₁_mem, hr₁_le⟩ :=
    exists_le_of_sum_le_Icc (by omega : n - n / 4 ≤ n - (n / 8 + 1)) f_ex (wordDeficit D w)
      hwin_sum
  simp only [Finset.mem_Icc] at hr₁_mem
  set i₁ := n - r₁
  set u₁ := u₀ - r₁
  set e₁ := f_ex r₁
  set p₁ := (w.length - n) + i₁
  set P₁ := w.take p₁
  have hwin_len : n / 8 ≤ (n - (n / 8 + 1)) - (n - n / 4) + 1 := by omega
  have he₁_mul : (n / 8) * e₁ ≤ wordDeficit D w :=
    le_trans (Nat.mul_le_mul_right e₁ hwin_len) hr₁_le
  have hP₁_val : ValidWord D P₁ := validWord_take hw (by omega)
  have hP₁_top : evalFun P₁ D ≤ X_buf_nat i₁ u₁ D + e₁ := by
    have hp₁_sub : w.length - r₁ = p₁ := by omega
    have ht₀_sub : t₀ - r₁ = 0 := by omega
    have htarg : twoTermTarget D (n - r₁) (u₀ - r₁) (t₀ - r₁) = X_buf_nat i₁ u₁ D := by
      simp [twoTermTarget, X_buf_nat, ht₀_sub, i₁, u₁]
    have hpeel1 := hpeel r₁ (by omega)
    have he₁_eq : e₁ = evalFun P₁ D - X_buf_nat i₁ u₁ D := by
      dsimp [e₁, f_ex]
      rw [hp₁_sub, htarg]
    rw [hp₁_sub, htarg] at hpeel1
    omega
  have hguard : Nat.factorial (D - 1) * e₁ < u₁ ^ (D - 1) := by
    have hden1 : 9 ^ D * Nat.factorial D ≤ theoremA_denom D := le_max_left _ _
    have hpow_9u : n ^ (D - 1) ≤ 9 ^ (D - 1) * u₁ ^ (D - 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega : n ≤ 9 * u₁) _
    have hlt_9u : 9 ^ D * Nat.factorial D * wordDeficit D w < 9 ^ (D - 1) * u₁ ^ (D - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hden1) (lt_of_lt_of_le h_small hpow_9u)
    have h9pow : 9 ^ D = 9 ^ (D - 1) * 9 := by
      have h : D = (D - 1) + 1 := by omega
      calc
        9 ^ D = 9 ^ ((D - 1) + 1) := by conv_lhs => rw [h]
        _ = 9 ^ (D - 1) * 9 := pow_succ 9 (D - 1)
    have h9D : 9 ^ D * Nat.factorial D = 9 ^ (D - 1) * (9 * Nat.factorial D) := by
      rw [h9pow]
      ring
    rw [h9D, mul_assoc] at hlt_9u
    have hlt2 : 9 * Nat.factorial D * wordDeficit D w < u₁ ^ (D - 1) :=
      Nat.lt_of_mul_lt_mul_left hlt_9u
    have he₁_le_wd : e₁ ≤ wordDeficit D w :=
      le_trans (Nat.le_mul_of_pos_left e₁ (by omega : 1 ≤ n / 8)) he₁_mul
    have hfac_le : Nat.factorial (D - 1) ≤ 9 * Nat.factorial D := by
      have h := Nat.factorial_le (by omega : D - 1 ≤ D)
      exact le_trans h (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ 9))
    exact lt_of_le_of_lt (Nat.mul_le_mul hfac_le he₁_le_wd) hlt2
  have hnegQ := neg_Q_tail_upper hD3 (by omega : 1 ≤ u₁) (by omega : u₁ ≤ i₁) hP₁_val hP₁_top
    hguard (by omega : (n - i₁) + D ≤ 16 * u₁)
  have hP₁_upper : evalFun (P₁ ++ List.replicate (n - i₁) 1) D ≤
      N_binom D n - N_binom (D - 1) u₀ + 17 ^ (D - 1) * e₁ := by
    have hi_sum : i₁ + (n - i₁) = n := by omega
    have hu_sum : u₁ + (n - i₁) = u₀ := by omega
    have hX_eq : (X_buf_nat n u₀ D : ℤ) = X_buf_int (i₁ + (n - i₁)) (u₁ + (n - i₁)) D := by
      rw [hi_sum, hu_sum]
      exact X_buf_nat_cast_eq (by omega) (by omega) (by omega)
    dsimp [Q_asymp] at hnegQ
    have hX_nat : X_buf_nat n u₀ D = N_binom D n - N_binom (D - 1) u₀ := rfl
    rw [← hX_eq, hX_nat] at hnegQ
    have hle_z : (evalFun (P₁ ++ List.replicate (n - i₁) 1) D : ℤ) ≤
        ((N_binom D n - N_binom (D - 1) u₀ : ℕ) : ℤ) + (17 : ℤ) ^ (D - 1) * (e₁ : ℤ) := by
      linarith
    have hle_z' : (evalFun (P₁ ++ List.replicate (n - i₁) 1) D : ℤ) ≤
        ((N_binom D n - N_binom (D - 1) u₀ + 17 ^ (D - 1) * e₁ : ℕ) : ℤ) := by
      push_cast
      exact hle_z
    exact_mod_cast hle_z'
  have he₁_pow : e₁ ≤ n ^ (D - 2) := by
    have hden1 : 9 ^ D * Nat.factorial D ≤ theoremA_denom D := le_max_left _ _
    have h9_le : 9 ≤ theoremA_denom D := by
      have h1 : 9 ≤ 9 ^ D := Nat.le_self_pow (by omega) 9
      have h2 : 1 ≤ Nat.factorial D := Nat.factorial_pos D
      have hmul : 9 * 1 ≤ 9 ^ D * Nat.factorial D := Nat.mul_le_mul h1 h2
      omega
    have hwd_lt : 9 * wordDeficit D w < n ^ (D - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h9_le) h_small
    have hne₁ : n * e₁ < n ^ (D - 1) := by
      calc
        n * e₁ ≤ 9 * (n / 8) * e₁ := Nat.mul_le_mul_right e₁ (by omega : n ≤ 9 * (n / 8))
        _ = 9 * ((n / 8) * e₁) := by ring
        _ ≤ 9 * wordDeficit D w := Nat.mul_le_mul_left 9 he₁_mul
        _ < n ^ (D - 1) := hwd_lt
    have hnp : n ^ (D - 1) = n * n ^ (D - 2) := by
      rw [show D - 1 = (D - 2) + 1 by omega, pow_succ']
    rw [hnp] at hne₁
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hne₁)
  set ℓ := n / 4
  have hℓ_big : N_binom (D - 2) t₀ + 17 ^ (D - 1) * e₁ < N_binom (D - 1) ℓ :=
    lower_l_big hD3 hn (by omega : t₀ ≤ n) he₁_pow (by omega : 1 ≤ n / 4)
  have hsuf := suffix_non_one_lower hD3 hw hx hnm (by omega : i₁ ≤ n) (by omega : 1 ≤ p₁)
    hP₁_upper (by omega : 1 ≤ ℓ) hℓ_big
  refine ⟨i₁, e₁, by omega, by omega, he₁_mul, fun s hs_le => ?_⟩
  exact take_eq_append_replicate_of_all_one (by omega) fun k hk1 hk2 =>
    hsuf k (by omega) (by omega) (by omega)

private theorem lower_tail_term_eq {D i₁ u₁ s t : ℕ} (hD3 : 3 ≤ D)
    (hu₁ : 1 ≤ u₁) (_hui : u₁ ≤ i₁) (ht_le_u : t ≤ u₁ + s)
    (ht_lt_i : u₁ + s + 1 ≤ i₁ + s) (P₁ : EntryWord)
    (hpeel : twoTermTarget D (i₁ + s) (u₁ + s) t ≤
      evalFun (P₁ ++ List.replicate s 1) D) :
    (N_binom (D - 2) t : ℚ) - (Q_asymp D P₁ i₁ u₁ s : ℚ) =
      ((evalFun (P₁ ++ List.replicate s 1) D -
        twoTermTarget D (i₁ + s) (u₁ + s) t : ℕ) : ℚ) := by
  have hX_eq : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) = X_buf_int (i₁ + s) (u₁ + s) D :=
    X_buf_nat_cast_eq (by omega) (by omega) (by omega)
  have hT_eq : twoTermTarget D (i₁ + s) (u₁ + s) t =
      X_buf_nat (i₁ + s) (u₁ + s) D - N_binom (D - 2) t := rfl
  have hX_sub : N_binom (D - 2) t ≤ X_buf_nat (i₁ + s) (u₁ + s) D := by
    have hrem := twoTerm_rem_lt (D := D) (i := i₁ + s) (u := u₁ + s) (v := t)
      hD3 ht_lt_i ht_le_u
    have hp := N_binom_pascal (j := D - 1) (n := i₁ + s) (by omega) (by omega)
    have hD1 : D - 1 + 1 = D := by omega
    rw [hD1] at hp
    dsimp [X_buf_nat]
    omega
  have hle_diff : X_buf_nat (i₁ + s) (u₁ + s) D - N_binom (D - 2) t ≤
      evalFun (P₁ ++ List.replicate s 1) D := by
    rwa [← hT_eq]
  have hcast :
      ((evalFun (P₁ ++ List.replicate s 1) D -
          (X_buf_nat (i₁ + s) (u₁ + s) D - N_binom (D - 2) t) : ℕ) : ℤ) =
        (N_binom (D - 2) t : ℤ) -
          ((X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) -
            (evalFun (P₁ ++ List.replicate s 1) D : ℤ)) := by
    rw [Int.ofNat_sub hle_diff, Int.ofNat_sub hX_sub]
    ring
  dsimp [Q_asymp]
  rw [hT_eq, ← hX_eq]
  exact_mod_cast hcast.symm

private theorem lower_Q_sum_bnd {D n i₁ : ℕ} (hD3 : 3 ≤ D) (hn_big : 2000 ≤ n)
    (h64 : 64 * D ≤ n) (hi₁_lo : n / 8 + 1 ≤ i₁) (hi₁_hi : i₁ ≤ n / 4)
    {w : EntryWord} (hnm : n ≤ w.length)
    (hpeel : ∀ r ≤ n, twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r) ≤
      evalFun (w.take (w.length - r)) D)
    (hex_sum : ∑ r ∈ Finset.range n,
      (evalFun (w.take (w.length - r)) D -
        twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r)) ≤ wordDeficit D w)
    (htake_all : ∀ s, s ≤ n - i₁ - n / 4 →
      w.take (((w.length - n) + i₁) + s) =
        w.take ((w.length - n) + i₁) ++ List.replicate s 1) :
    ∑ t ∈ Finset.Icc 1 (n / 5),
        (Q_asymp D (w.take ((w.length - n) + i₁)) i₁ (i₁ - 1)
          ((n - (n - 1) / 2 - i₁) + t) : ℚ) ≤
      (3 * (D : ℚ) ^ 2 * (6 * (D : ℚ)) ^ (D - 1)) * (wordDeficit D w : ℚ) := by
  set t₀ := (n - 1) / 2
  set u₀ := n - 1
  set u₁ := i₁ - 1
  set p₁ := (w.length - n) + i₁
  set P₁ := w.take p₁
  set q := n - t₀
  set s_q := q - i₁
  set L := n / 5
  have hsq_ge : n / 4 ≤ s_q := by omega
  have hL_le : s_q + L ≤ n - i₁ - n / 4 := by omega
  set step := s_q / (2 * D)
  have hstep_ge : 8 ≤ step :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * D)).mpr (by omega : 8 * (2 * D) ≤ s_q)
  have hstep_pos : 1 ≤ step := by omega
  have h2D_step : 2 * D * step ≤ s_q := Nat.mul_div_le s_q (2 * D)
  have hlt_div : s_q < 2 * D * (step + 1) := by
    have h := Nat.lt_mul_div_succ s_q (by omega : 0 < 2 * D)
    change s_q < 2 * D * (step + 1) at h
    exact h
  have hsq_le_step : s_q ≤ 3 * D * step := by
    have h45 : 4 * (step + 1) ≤ 5 * step := by omega
    have hmul := Nat.mul_le_mul_left (2 * D) h45
    have h2 : 4 * (2 * D * (step + 1)) ≤ 10 * (D * step) := by
      calc
        4 * (2 * D * (step + 1)) = 2 * D * (4 * (step + 1)) := by ring
        _ ≤ 2 * D * (5 * step) := hmul
        _ = 10 * (D * step) := by ring
    have h3 : 4 * s_q < 10 * (D * step) := by omega
    have h4 : s_q ≤ 3 * (D * step) := by omega
    calc
      s_q ≤ 3 * (D * step) := h4
      _ = 3 * D * step := (mul_assoc 3 D step).symm
  have hn_le_step : n ≤ 12 * D * step := by
    have h89 : 8 * (step + 1) ≤ 9 * step := by omega
    have h5sq : n ≤ 5 * s_q := by omega
    have hmul := Nat.mul_le_mul_left (2 * D) h89
    have h2 : 8 * (2 * D * (step + 1)) ≤ 18 * (D * step) := by
      calc
        8 * (2 * D * (step + 1)) = 2 * D * (8 * (step + 1)) := by ring
        _ ≤ 2 * D * (9 * step) := hmul
        _ = 18 * (D * step) := by ring
    have h3 : 8 * s_q < 18 * (D * step) := by omega
    have h4 : 8 * n ≤ 90 * (D * step) := by omega
    have h5 : n ≤ 12 * (D * step) := by omega
    calc
      n ≤ 12 * (D * step) := h5
      _ = 12 * D * step := (mul_assoc 12 D step).symm
  have hL_le_step : L ≤ 3 * D * step := by
    have h5L : 5 * L ≤ n := by omega
    have h12 : n ≤ 12 * (D * step) := by
      calc
        n ≤ 12 * D * step := hn_le_step
        _ = 12 * (D * step) := mul_assoc 12 D step
    have h3 : 5 * L ≤ 15 * (D * step) := by omega
    have h1 : L ≤ 3 * (D * step) := by omega
    calc
      L ≤ 3 * (D * step) := h1
      _ = 3 * D * step := (mul_assoc 3 D step).symm
  have hsq_ub : s_q + L ≤ 6 * D * step := by
    calc
      s_q + L ≤ 3 * D * step + 3 * D * step := Nat.add_le_add hsq_le_step hL_le_step
      _ = 6 * D * step := by ring
  let f_ex : ℕ → ℕ := fun r =>
    evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (u₀ - r) (t₀ - r)
  have hQ_nonneg_sq : ∀ s, s < s_q → 0 ≤ - Q_asymp D P₁ i₁ u₁ s := by
    intro s hs
    have htake_s := htake_all s (by omega)
    have hr_peel := hpeel (n - (i₁ + s)) (by omega)
    have hm_sub : w.length - (n - (i₁ + s)) = p₁ + s := by omega
    have htv : t₀ - (n - (i₁ + s)) = 0 := by omega
    have huv : u₀ - (n - (i₁ + s)) = u₁ + s := by omega
    have hiv : n - (n - (i₁ + s)) = i₁ + s := by omega
    rw [hm_sub, htake_s, htv, huv, hiv] at hr_peel
    have hX_eq : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) = X_buf_int (i₁ + s) (u₁ + s) D :=
      X_buf_nat_cast_eq (by omega) (by omega) (by omega)
    have hX_nat : X_buf_nat (i₁ + s) (u₁ + s) D = twoTermTarget D (i₁ + s) (u₁ + s) 0 := by
      simp [X_buf_nat, twoTermTarget]
    rw [← hX_nat] at hr_peel
    dsimp [Q_asymp]
    rw [← hX_eq]
    have hle_z : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) ≤
        (evalFun (P₁ ++ List.replicate s 1) D : ℤ) := by exact_mod_cast hr_peel
    linarith
  have hQ_sum_sq : ∀ r : Fin D,
      ∑ s ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
        (- Q_asymp D P₁ i₁ u₁ s).toNat ≤ wordDeficit D w := by
    intro r
    have hr_bound : (2 * r.1 + 1) * step ≤ 2 * D * step :=
      Nat.mul_le_mul_right step (by have hrD : r.1 + 1 ≤ D := r.2; omega)
    have hsub_rng2 :
        (Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step)).image (fun s => n - (i₁ + s)) ⊆
          Finset.range n := fun x hx => by
      simp only [Finset.mem_image, Finset.mem_Ico] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have hs_sq : s < s_q := by omega
      exact Finset.mem_range.mpr (by omega)
    have hinj : ∀ a ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
        ∀ b ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
        n - (i₁ + a) = n - (i₁ + b) → a = b := by
      intro a ha b hb hab
      simp only [Finset.mem_Ico] at ha hb
      have ha_sq : a < s_q := by omega
      have hb_sq : b < s_q := by omega
      omega
    have heq_f : ∀ s ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
        (- Q_asymp D P₁ i₁ u₁ s).toNat = f_ex (n - (i₁ + s)) := by
      intro s hs
      simp only [Finset.mem_Ico] at hs
      have hs_sq : s < s_q := by omega
      have htake_s := htake_all s (by omega)
      have hnn := hQ_nonneg_sq s hs_sq
      have hm_sub : w.length - (n - (i₁ + s)) = p₁ + s := by omega
      have htv : t₀ - (n - (i₁ + s)) = 0 := by omega
      have huv : u₀ - (n - (i₁ + s)) = u₁ + s := by omega
      have hiv : n - (n - (i₁ + s)) = i₁ + s := by omega
      have hX_eq : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) = X_buf_int (i₁ + s) (u₁ + s) D :=
        X_buf_nat_cast_eq (by omega) (by omega) (by omega)
      have hX_nat : X_buf_nat (i₁ + s) (u₁ + s) D = twoTermTarget D (i₁ + s) (u₁ + s) 0 := by
        simp [X_buf_nat, twoTermTarget]
      dsimp [f_ex, Q_asymp]
      rw [hm_sub, htake_s, htv, huv, hiv, ← hX_nat, ← hX_eq]
      omega
    calc
      ∑ s ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
          (- Q_asymp D P₁ i₁ u₁ s).toNat
          = ∑ s ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
              f_ex (n - (i₁ + s)) := Finset.sum_congr rfl heq_f
      _ = ∑ x ∈ (Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step)).image
            (fun s => n - (i₁ + s)), f_ex x :=
          (Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)).symm
      _ ≤ ∑ x ∈ Finset.range n, f_ex x := Finset.sum_le_sum_of_subset hsub_rng2
      _ ≤ wordDeficit D w := hex_sum
  have hnodes : ∃ y : Fin D → ℕ,
      (∀ r : Fin D, 2 * r.1 * step ≤ y r ∧ y r < (2 * r.1 + 1) * step) ∧
      (∀ r : Fin D, step * (- Q_asymp D P₁ i₁ u₁ (y r)).toNat ≤ wordDeficit D w) ∧
      (∀ r : Fin D, 0 ≤ - Q_asymp D P₁ i₁ u₁ (y r)) := by
    have hex : ∀ r : Fin D, ∃ yr ∈ Finset.Ico (2 * r.1 * step) ((2 * r.1 + 1) * step),
        step * (- Q_asymp D P₁ i₁ u₁ yr).toNat ≤ wordDeficit D w := by
      intro r
      have hlt_step : 2 * r.1 * step < (2 * r.1 + 1) * step :=
        Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
      obtain ⟨yr, hyr, hle⟩ := exists_le_of_sum_le_Ico hlt_step
        (fun s => (- Q_asymp D P₁ i₁ u₁ s).toNat) (wordDeficit D w) (hQ_sum_sq r)
      have hdiff : (2 * r.1 + 1) * step - 2 * r.1 * step = step :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hdiff] at hle
      exact ⟨yr, hyr, hle⟩
    choose y hy_mem hy_le using hex
    refine ⟨y, fun r => Finset.mem_Ico.mp (hy_mem r), hy_le, fun r => ?_⟩
    have hrD : r.1 + 1 ≤ D := r.2
    have hrmul : (2 * r.1 + 1) * step ≤ 2 * D * step := Nat.mul_le_mul_right step (by omega)
    have hlt_yr : y r < s_q := by
      have h := (Finset.mem_Ico.mp (hy_mem r)).2
      omega
    exact hQ_nonneg_sq (y r) hlt_yr
  obtain ⟨y, hy_bnd, hy_le, hy_nonneg⟩ := hnodes
  let c : ℕ → ℤ := fun k => - asymp_d P₁ i₁ u₁ k
  have hQ_eval : ∀ s : ℕ, (Q_rat D c).eval (s : ℚ) = (Q_asymp D P₁ i₁ u₁ s : ℚ) := fun s => by
    rw [Q_rat_eval]
    exact_mod_cast (Q_poly_eq D P₁ i₁ u₁ s).symm
  have hsep : ∀ r j : Fin D, r ≠ j → (step : ℚ) ≤ |((y r : ℚ) - (y j : ℚ))| := by
    intro r j hne
    have hne_val : r.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have h1 := hy_bnd r
    have h2 := hy_bnd j
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · have hmul : (2 * r.1 + 1 + 1) * step ≤ 2 * j.1 * step :=
        Nat.mul_le_mul_right step (by omega)
      have hstep_add : (2 * r.1 + 1) * step + step = (2 * r.1 + 1 + 1) * step := by ring
      have hnat : y r + step ≤ y j := by omega
      have hnat_q : (y r : ℚ) + (step : ℚ) ≤ (y j : ℚ) := by exact_mod_cast hnat
      have hq : (step : ℚ) ≤ (y j : ℚ) - (y r : ℚ) := by linarith
      rwa [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ (y j : ℚ) - (y r : ℚ))]
    · have hmul : (2 * j.1 + 1 + 1) * step ≤ 2 * r.1 * step :=
        Nat.mul_le_mul_right step (by omega)
      have hstep_add : (2 * j.1 + 1) * step + step = (2 * j.1 + 1 + 1) * step := by ring
      have hnat : y j + step ≤ y r := by omega
      have hnat_q : (y j : ℚ) + (step : ℚ) ≤ (y r : ℚ) := by exact_mod_cast hnat
      have hq : (step : ℚ) ≤ (y r : ℚ) - (y j : ℚ) := by linarith
      rwa [abs_of_nonneg (by linarith : 0 ≤ (y r : ℚ) - (y j : ℚ))]
  let B : ℚ := (wordDeficit D w : ℚ) / (step : ℚ)
  have hB : ∀ r : Fin D, |(Q_rat D c).eval (y r : ℚ)| ≤ B := by
    intro r
    rw [hQ_eval]
    have hnn_q : (0 : ℚ) ≤ - (Q_asymp D P₁ i₁ u₁ (y r) : ℚ) := by exact_mod_cast hy_nonneg r
    have hle_z : - Q_asymp D P₁ i₁ u₁ (y r) = ((- Q_asymp D P₁ i₁ u₁ (y r)).toNat : ℤ) :=
      (Int.toNat_of_nonneg (hy_nonneg r)).symm
    have hstep_pos_q : (0 : ℚ) < (step : ℚ) := by exact_mod_cast hstep_pos
    have h1 : (step : ℚ) * ((- Q_asymp D P₁ i₁ u₁ (y r)).toNat : ℚ) ≤ (wordDeficit D w : ℚ) := by
      exact_mod_cast hy_le r
    have h2 : ((- Q_asymp D P₁ i₁ u₁ (y r)).toNat : ℚ) = - (Q_asymp D P₁ i₁ u₁ (y r) : ℚ) := by
      exact_mod_cast hle_z.symm
    rw [h2] at h1
    rw [mul_comm] at h1
    rw [abs_of_nonpos (by linarith : (Q_asymp D P₁ i₁ u₁ (y r) : ℚ) ≤ 0)]
    exact (le_div_iff₀ hstep_pos_q).mpr h1
  have hQ_tail_bnd : ∀ t, t ≤ L →
      (Q_asymp D P₁ i₁ u₁ (s_q + t) : ℚ) ≤ (D : ℚ) * ((6 * D : ℚ)) ^ (D - 1) * B := by
    intro t ht
    have hx_dist : ∀ j : Fin D, |((s_q + t : ℕ) : ℚ) - (y j : ℚ)| ≤ (6 * D : ℚ) * (step : ℚ) := by
      intro j
      have hj := hy_bnd j
      have hrD : j.1 + 1 ≤ D := j.2
      have hj_mul : (2 * j.1 + 1) * step ≤ 6 * D * step := Nat.mul_le_mul_right step (by omega)
      have hj_ub : y j ≤ 6 * D * step := by omega
      have hxt_ub : s_q + t ≤ 6 * D * step := le_trans (by omega) hsq_ub
      rw [abs_le]
      constructor
      · have : (0 : ℚ) ≤ (s_q + t : ℕ) := by positivity
        have : (y j : ℚ) ≤ (6 * D : ℚ) * (step : ℚ) := by exact_mod_cast hj_ub
        linarith
      · have : (0 : ℚ) ≤ (y j : ℚ) := by positivity
        have : ((s_q + t : ℕ) : ℚ) ≤ (6 * D : ℚ) * (step : ℚ) := by exact_mod_cast hxt_ub
        linarith
    have hlag := lagrange_poly_eval_bound (by omega : 1 ≤ D) c y step hstep_pos hsep B hB
      ((s_q + t : ℕ) : ℚ) (6 * D : ℚ) hx_dist (by positivity)
    rw [hQ_eval] at hlag
    exact le_trans (le_abs_self _) hlag
  have h1 : ∑ t ∈ Finset.Icc 1 L, (Q_asymp D P₁ i₁ u₁ (s_q + t) : ℚ) ≤
      ∑ _t ∈ Finset.Icc 1 L, (D : ℚ) * (6 * (D : ℚ)) ^ (D - 1) * B :=
    Finset.sum_le_sum fun t ht => hQ_tail_bnd t (Finset.mem_Icc.mp ht).2
  have hcard : (Finset.Icc 1 L).card = L := Nat.card_Icc 1 L
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
  have hstep_pos_q : (0 : ℚ) < (step : ℚ) := by exact_mod_cast hstep_pos
  have hL_q : (L : ℚ) ≤ 3 * (D : ℚ) * (step : ℚ) := by exact_mod_cast hL_le_step
  calc
    ∑ t ∈ Finset.Icc 1 L, (Q_asymp D P₁ i₁ u₁ (s_q + t) : ℚ)
        ≤ (L : ℚ) * ((D : ℚ) * (6 * (D : ℚ)) ^ (D - 1) *
            ((wordDeficit D w : ℚ) / (step : ℚ))) := h1
    _ ≤ (3 * (D : ℚ) * (step : ℚ)) *
          ((D : ℚ) * (6 * (D : ℚ)) ^ (D - 1) * ((wordDeficit D w : ℚ) / (step : ℚ))) := by
          gcongr
    _ = (3 * (D : ℚ) ^ 2 * (6 * (D : ℚ)) ^ (D - 1)) * (wordDeficit D w : ℚ) := by
          field_simp [hstep_pos_q.ne']

private theorem lower_idx_identities (n w_len i₁ t : ℕ) (hn_big : 2000 ≤ n) (hnm : n ≤ w_len)
    (hi₁_lo : n / 8 + 1 ≤ i₁) (hi₁_hi : i₁ ≤ n / 4) (ht1 : 1 ≤ t) (htL : t ≤ n / 5) :
    (n - (n - 1) / 2 - i₁) + t ≤ n - i₁ - n / 4 ∧
      n - ((n - (n - 1) / 2) + t) ≤ n ∧
      w_len - (n - ((n - (n - 1) / 2) + t)) =
        ((w_len - n) + i₁) + ((n - (n - 1) / 2 - i₁) + t) ∧
      n - (n - ((n - (n - 1) / 2) + t)) = i₁ + ((n - (n - 1) / 2 - i₁) + t) ∧
      (n - 1) - (n - ((n - (n - 1) / 2) + t)) = (i₁ - 1) + ((n - (n - 1) / 2 - i₁) + t) ∧
      (n - 1) / 2 - (n - ((n - (n - 1) / 2) + t)) = t ∧
      1 ≤ i₁ - 1 ∧
      i₁ - 1 ≤ i₁ ∧
      t ≤ (i₁ - 1) + ((n - (n - 1) / 2 - i₁) + t) ∧
      (i₁ - 1) + ((n - (n - 1) / 2 - i₁) + t) + 1 ≤ i₁ + ((n - (n - 1) / 2 - i₁) + t) := by
  omega

private theorem lower_sum_diff_identity {D n i₁ : ℕ} (hD3 : 3 ≤ D) (hn_big : 2000 ≤ n)
    (hi₁_lo : n / 8 + 1 ≤ i₁) (hi₁_hi : i₁ ≤ n / 4)
    {w : EntryWord} (hnm : n ≤ w.length)
    (hpeel : ∀ r ≤ n, twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r) ≤
      evalFun (w.take (w.length - r)) D)
    (hex_sum : ∑ r ∈ Finset.range n,
      (evalFun (w.take (w.length - r)) D -
        twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r)) ≤ wordDeficit D w)
    (htake_all : ∀ s, s ≤ n - i₁ - n / 4 →
      w.take (((w.length - n) + i₁) + s) =
        w.take ((w.length - n) + i₁) ++ List.replicate s 1) :
    (N_binom (D - 1) (n / 5) : ℚ) -
        ∑ t ∈ Finset.Icc 1 (n / 5),
          (Q_asymp D (w.take ((w.length - n) + i₁)) i₁ (i₁ - 1)
            ((n - (n - 1) / 2 - i₁) + t) : ℚ) ≤
      (wordDeficit D w : ℚ) := by
  let q := n - (n - 1) / 2
  let s_q := n - (n - 1) / 2 - i₁
  let p₁ := (w.length - n) + i₁
  let P₁ := w.take p₁
  let f_ex : ℕ → ℕ := fun r =>
    evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r)
  have hsum_L_ex : ∑ t ∈ Finset.Icc 1 (n / 5), f_ex (n - (q + t)) ≤ wordDeficit D w := by
    have hsub_L : (Finset.Icc 1 (n / 5)).image (fun t => n - (q + t)) ⊆ Finset.range n := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_Icc] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact Finset.mem_range.mpr (by dsimp [q]; omega)
    have hinj_L : Set.InjOn (fun t => n - (q + t)) (Finset.Icc 1 (n / 5)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp [q] at hab
      omega
    calc
      ∑ t ∈ Finset.Icc 1 (n / 5), f_ex (n - (q + t))
          = ∑ x ∈ (Finset.Icc 1 (n / 5)).image (fun t => n - (q + t)), f_ex x :=
            (Finset.sum_image hinj_L).symm
      _ ≤ ∑ x ∈ Finset.range n, f_ex x := Finset.sum_le_sum_of_subset hsub_L
      _ ≤ wordDeficit D w := hex_sum
  have hterm_eq : ∀ t ∈ Finset.Icc 1 (n / 5),
      (N_binom (D - 2) t : ℚ) - (Q_asymp D P₁ i₁ (i₁ - 1) (s_q + t) : ℚ) =
        (f_ex (n - (q + t)) : ℚ) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      lower_idx_identities n w.length i₁ t hn_big hnm hi₁_lo hi₁_hi ht.1 ht.2
    have htake_t := htake_all (s_q + t) h1
    have hpeel_t := hpeel (n - (q + t)) h2
    change w.length - (n - (q + t)) = p₁ + (s_q + t) at h3
    change n - (n - (q + t)) = i₁ + (s_q + t) at h4
    change (n - 1) - (n - (q + t)) = (i₁ - 1) + (s_q + t) at h5
    change (n - 1) / 2 - (n - (q + t)) = t at h6
    rw [h3, htake_t, h4, h5, h6] at hpeel_t
    have hres := lower_tail_term_eq hD3 h7 h8 h9 h10 P₁ hpeel_t
    dsimp [f_ex]
    rw [h3, htake_t, h4, h5, h6]
    exact hres
  have hsum_N : ∑ t ∈ Finset.Icc 1 (n / 5), (N_binom (D - 2) t : ℚ) =
      (N_binom (D - 1) (n / 5) : ℚ) := by
    have h := asymp_sum_N_binom_Icc (D := D - 2) (by omega) (n / 5)
    rw [show D - 2 + 1 = D - 1 by omega] at h
    exact_mod_cast h
  have hsum_ex_q :
      ∑ t ∈ Finset.Icc 1 (n / 5), (f_ex (n - (q + t)) : ℚ) ≤ (wordDeficit D w : ℚ) := by
    exact_mod_cast hsum_L_ex
  have hsub_all : ∑ t ∈ Finset.Icc 1 (n / 5),
      ((N_binom (D - 2) t : ℚ) - (Q_asymp D P₁ i₁ (i₁ - 1) (s_q + t) : ℚ)) =
      ∑ t ∈ Finset.Icc 1 (n / 5), (f_ex (n - (q + t)) : ℚ) :=
    Finset.sum_congr rfl hterm_eq
  rw [Finset.sum_sub_distrib, hsum_N] at hsub_all
  linarith

private theorem lower_final_mul {D n wd : ℕ} (hD3 : 3 ≤ D) (hn_big : 2000 ≤ n)
    (hsum_L_q : (N_binom (D - 1) (n / 5) : ℚ) ≤
      ((1 + 3 * D ^ 2 * (6 * D) ^ (D - 1) : ℕ) : ℚ) * (wd : ℚ)) :
    n ^ (D - 1) ≤ theoremA_denom D * wd := by
  have hsum_L_nat : N_binom (D - 1) (n / 5) ≤
      (1 + 3 * D ^ 2 * (6 * D) ^ (D - 1)) * wd := by
    exact_mod_cast hsum_L_q
  have hn_lb_L : n ^ (D - 1) ≤ 6 ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) (n / 5) := by
    have hd := descFactorial_mul_N_binom_ge (D - 1) (n / 5) (by omega)
    have hp := Nat.pow_le_pow_left (by omega : n ≤ 6 * (n / 5)) (D - 1)
    rw [mul_pow] at hp
    calc
      n ^ (D - 1) ≤ 6 ^ (D - 1) * (n / 5) ^ (D - 1) := hp
      _ ≤ 6 ^ (D - 1) * (Nat.factorial (D - 1) * N_binom (D - 1) (n / 5)) :=
          Nat.mul_le_mul_left _ hd
      _ = 6 ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) (n / 5) := by ring
  have hden2 : (1 + 3 * D ^ 2 * (6 * D) ^ (D - 1)) * 6 ^ (D - 1) * Nat.factorial D ≤
      theoremA_denom D := le_max_right _ _
  have hfac_le : Nat.factorial (D - 1) ≤ Nat.factorial D := Nat.factorial_le (by omega)
  calc
    n ^ (D - 1) ≤ 6 ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) (n / 5) := hn_lb_L
    _ ≤ 6 ^ (D - 1) * Nat.factorial D * ((1 + 3 * D ^ 2 * (6 * D) ^ (D - 1)) * wd) := by
        gcongr
    _ = ((1 + 3 * D ^ 2 * (6 * D) ^ (D - 1)) * 6 ^ (D - 1) * Nat.factorial D) * wd := by ring
    _ ≤ theoremA_denom D * wd := Nat.mul_le_mul_right _ hden2

private theorem lower_lagrange_tail {D n i₁ : ℕ} (hD3 : 3 ≤ D) (hn_big : 2000 ≤ n)
    (h64 : 64 * D ≤ n) (hi₁_lo : n / 8 + 1 ≤ i₁) (hi₁_hi : i₁ ≤ n / 4)
    {w : EntryWord} (hnm : n ≤ w.length)
    (hpeel : ∀ r ≤ n, twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r) ≤
      evalFun (w.take (w.length - r)) D)
    (hex_sum : ∑ r ∈ Finset.range n,
      (evalFun (w.take (w.length - r)) D -
        twoTermTarget D (n - r) (n - 1 - r) ((n - 1) / 2 - r)) ≤ wordDeficit D w)
    (htake_all : ∀ s, s ≤ n - i₁ - n / 4 →
      w.take (((w.length - n) + i₁) + s) =
        w.take ((w.length - n) + i₁) ++ List.replicate s 1) :
    n ^ (D - 1) ≤ theoremA_denom D * wordDeficit D w := by
  have hsum_Q := lower_Q_sum_bnd hD3 hn_big h64 hi₁_lo hi₁_hi hnm hpeel hex_sum htake_all
  have hsum_diff := lower_sum_diff_identity hD3 hn_big hi₁_lo hi₁_hi hnm hpeel hex_sum htake_all
  have hsum_L_q :
      (N_binom (D - 1) (n / 5) : ℚ) ≤
        ((1 + 3 * D ^ 2 * (6 * D) ^ (D - 1) : ℕ) : ℚ) * (wordDeficit D w : ℚ) := by
    push_cast
    linarith
  exact lower_final_mul hD3 hn_big hsum_L_q

theorem theorem_A_lower_word (D : ℕ) (hD3 : 3 ≤ D) :
    ∀ n, theoremA_n1 D ≤ n →
      ∀ w : EntryWord, ValidWord D w →
        hD D w = twoTermTarget D n (n - 1) ((n - 1) / 2) →
          ((n ^ (D - 1) / theoremA_denom D : ℕ) : ℚ) ≤ (wordDeficit D w : ℚ) ∧
            ((1 : ℚ) / (theoremA_denom D : ℚ)) * (n : ℚ) ^ (D - 1) ≤ (wordDeficit D w : ℚ) := by
  intro n hn w hw hx
  have hden_pos : 0 < theoremA_denom D := by
    dsimp [theoremA_denom]
    have h1 : 0 < 9 ^ D * Nat.factorial D :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  suffices hmain : n ^ (D - 1) ≤ theoremA_denom D * wordDeficit D w by
    have hq1 : ((n ^ (D - 1) / theoremA_denom D : ℕ) : ℚ) ≤ (wordDeficit D w : ℚ) := by
      have hdiv : n ^ (D - 1) / theoremA_denom D ≤ wordDeficit D w := by
        by_contra hcon
        push_neg at hcon
        have hmul := Nat.mul_le_mul_left (theoremA_denom D)
          (by omega : wordDeficit D w + 1 ≤ n ^ (D - 1) / theoremA_denom D)
        have hdm := Nat.mul_div_le (n ^ (D - 1)) (theoremA_denom D)
        have hadd : theoremA_denom D * wordDeficit D w + theoremA_denom D ≤ n ^ (D - 1) := by
          calc
            theoremA_denom D * wordDeficit D w + theoremA_denom D
                = theoremA_denom D * (wordDeficit D w + 1) := by ring
            _ ≤ theoremA_denom D * (n ^ (D - 1) / theoremA_denom D) := hmul
            _ ≤ n ^ (D - 1) := hdm
        omega
      exact_mod_cast hdiv
    have hq2 : ((1 : ℚ) / (theoremA_denom D : ℚ)) * (n : ℚ) ^ (D - 1) ≤ (wordDeficit D w : ℚ) := by
      have hden_q : (0 : ℚ) < (theoremA_denom D : ℚ) := by exact_mod_cast hden_pos
      have hmain_q : (n : ℚ) ^ (D - 1) ≤ (theoremA_denom D : ℚ) * (wordDeficit D w : ℚ) := by
        exact_mod_cast hmain
      rw [one_div, inv_mul_le_iff₀ hden_q]
      exact hmain_q
    exact ⟨hq1, hq2⟩
  by_contra h_small
  push_neg at h_small
  have hn_big : 2000 ≤ n := theoremA_n1_ge_2000 D hD3 hn
  have h64 : 64 * D ≤ n := by dsimp [theoremA_n1] at hn; omega
  obtain ⟨hnm, hpeel, hex_sum⟩ :=
    aligned_twoTerm_excess_le hD3 (by omega : n - 1 + 1 ≤ n) (Nat.div_le_self _ _) hw hx
  obtain ⟨i₁, _e₁, hi₁_lo, hi₁_hi, _, htake_all⟩ := lower_suffix_ones hD3 hn hw hx h_small
  have hcontr := lower_lagrange_tail hD3 hn_big h64 hi₁_lo hi₁_hi hnm hpeel
    (le_trans (Nat.le_add_left _ (w.length - n)) hex_sum) htake_all
  omega

theorem theorem_A_lower (D : ℕ) (hD3 : 3 ≤ D) :
    ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ x : ℕ, N_binom D (n - 1) < x ∧ x ≤ N_binom D n ∧
        c * (n : ℚ) ^ (D - 1) ≤ (delta_nest D x : ℚ) := by
  have hden_pos : (0 : ℚ) < (theoremA_denom D : ℚ) := by
    dsimp [theoremA_denom]
    have h1 : 0 < 9 ^ D * Nat.factorial D :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)
    exact_mod_cast lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨1 / (theoremA_denom D : ℚ), div_pos one_pos hden_pos, max (theoremA_n1 D) (D + 2),
    fun n hn => ?_⟩
  have hn1 : theoremA_n1 D ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : D + 2 ≤ n := le_trans (le_max_right _ _) hn
  set x := twoTermTarget D n (n - 1) ((n - 1) / 2)
  have hband := twoTermTarget_band hD3 (by omega : n - 1 + 1 ≤ n)
    (Nat.div_le_self _ _ : (n - 1) / 2 ≤ n - 1)
  have hne : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x := by
    have hn_big : 2000 ≤ n := theoremA_n1_ge_2000 D hD3 hn1
    obtain ⟨w, hw, hx, _⟩ := W_twoTerm_upper hD3 hn2 (by omega : D + 1 ≤ n - 1)
      (by omega : (n - 1) / 2 + 1 ≤ n - 1) le_rfl
    exact ⟨w, hw, hx⟩
  let Lceil : ℕ := (n ^ (D - 1) + theoremA_denom D - 1) / theoremA_denom D
  have hden_nat_pos : 0 < theoremA_denom D := by
    dsimp [theoremA_denom]
    have h1 : 0 < 9 ^ D * Nat.factorial D :=
      Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hL_del : Lceil ≤ delta_nest D x := by
    refine le_delta_nest_of_forall hne fun w hw hx => ?_
    have hword := (theorem_A_lower_word D hD3 n hn1 w hw hx).2
    have hmul_q : (n : ℚ) ^ (D - 1) ≤ (theoremA_denom D : ℚ) * (wordDeficit D w : ℚ) := by
      rwa [one_div, inv_mul_le_iff₀ hden_pos] at hword
    have hmul : n ^ (D - 1) ≤ theoremA_denom D * wordDeficit D w := by exact_mod_cast hmul_q
    have hdiv : Lceil ≤ wordDeficit D w := by
      dsimp [Lceil]
      have hlt_mul : n ^ (D - 1) + theoremA_denom D - 1 <
          theoremA_denom D * (wordDeficit D w + 1) := by
        rw [mul_add, mul_one]
        omega
      have hlt_div : (n ^ (D - 1) + theoremA_denom D - 1) / theoremA_denom D <
          wordDeficit D w + 1 := Nat.div_lt_of_lt_mul hlt_mul
      omega
    have hphi : Macaulay.Phi D x ≤ hD1 D w := hx ▸ Phi_hD_le_hD1 (by omega) hw
    dsimp [wordDeficit] at hdiv
    rw [hx] at hdiv
    omega
  have hdel : n ^ (D - 1) ≤ theoremA_denom D * delta_nest D x := by
    have h1 : n ^ (D - 1) ≤ theoremA_denom D * Lceil := by
      dsimp [Lceil]
      have hdiv := Nat.lt_mul_div_succ (n ^ (D - 1) + theoremA_denom D - 1) hden_nat_pos
      have h2 : theoremA_denom D * ((n ^ (D - 1) + theoremA_denom D - 1) / theoremA_denom D + 1) =
          theoremA_denom D * ((n ^ (D - 1) + theoremA_denom D - 1) / theoremA_denom D) +
            theoremA_denom D := by ring
      omega
    exact le_trans h1 (Nat.mul_le_mul_left _ hL_del)
  have hL_q : (1 : ℚ) / (theoremA_denom D : ℚ) * (n : ℚ) ^ (D - 1) ≤ (delta_nest D x : ℚ) := by
    have hmain_q : (n : ℚ) ^ (D - 1) ≤ (theoremA_denom D : ℚ) * (delta_nest D x : ℚ) := by
      exact_mod_cast hdel
    rw [one_div, inv_mul_le_iff₀ hden_pos]
    exact hmain_q
  exact ⟨x, hband.1, hband.2, hL_q⟩

theorem theorem_A_band_asymptotic (D : ℕ) (hD3 : 3 ≤ D) :
    ∃ c C : ℚ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (∀ x, N_binom D (n - 1) < x → x ≤ N_binom D n →
        (delta_nest D x : ℚ) ≤ C * (n : ℚ) ^ (D - 1)) ∧
      (∃ x, N_binom D (n - 1) < x ∧ x ≤ N_binom D n ∧
        c * (n : ℚ) ^ (D - 1) ≤ (delta_nest D x : ℚ)) := by
  obtain ⟨C, hC, hup⟩ := theorem_A_upper D hD3
  obtain ⟨c, hc, N0, hlo⟩ := theorem_A_lower D hD3
  refine ⟨c, max C c, hc, le_max_right _ _, max N0 (D + 1), fun n hn => ⟨?_, ?_⟩⟩
  · intro x hx1 hx2
    have h := hup n x (le_trans (le_max_right _ _) hn) hx1 hx2
    have hn_nonneg : 0 ≤ (n : ℚ) ^ (D - 1) := by positivity
    exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_nonneg)
  · exact hlo n (le_trans (le_max_left _ _) hn)

/-! ### Section 4: Symmetric Cancellation and Exact Leading Constants (`1/32`, `1/384`, `1/48`) -/

private theorem symm_K_binom_0 (s₀ x : ℕ) :
    K_binom_int 0 (s₀ + x) + K_binom_int 0 (s₀ - x) = 2 * K_binom_int 0 s₀ := by
  simp

private theorem symm_K_binom_1 {s₀ x : ℕ} (hx : x ≤ s₀) :
    K_binom_int 1 (s₀ + x) + K_binom_int 1 (s₀ - x) = 2 * K_binom_int 1 s₀ := by
  simp only [K_binom_int_one_left]
  omega

private theorem symm_K_binom_2 {s₀ x : ℕ} (hx : x ≤ s₀) :
    K_binom_int 2 (s₀ + x) + K_binom_int 2 (s₀ - x) =
      2 * K_binom_int 2 s₀ + (x : ℤ) ^ 2 := by
  simp only [K_binom_int_succ]
  have h2a : 2 * (N_binom 2 (s₀ + x) : ℤ) = ((s₀ : ℤ) + x) * ((s₀ : ℤ) + x + 1) := by
    exact_mod_cast asymp_N_binom_two_mul (s₀ + x)
  have h2b : 2 * (N_binom 2 (s₀ - x) : ℤ) = ((s₀ : ℤ) - x) * ((s₀ : ℤ) - x + 1) := by
    have h0 : 2 * (N_binom 2 (s₀ - x) : ℤ) =
        ((s₀ - x : ℕ) : ℤ) * (((s₀ - x : ℕ) : ℤ) + 1) := by
      exact_mod_cast asymp_N_binom_two_mul (s₀ - x)
    rwa [Int.ofNat_sub hx] at h0
  have h2c : 2 * (N_binom 2 s₀ : ℤ) = (s₀ : ℤ) * ((s₀ : ℤ) + 1) := by
    exact_mod_cast asymp_N_binom_two_mul s₀
  have hid : ((s₀ : ℤ) + x) * ((s₀ : ℤ) + x + 1) + ((s₀ : ℤ) - x) * ((s₀ : ℤ) - x + 1) =
      2 * ((s₀ : ℤ) * ((s₀ : ℤ) + 1)) + 2 * (x : ℤ) ^ 2 := by
    ring
  linarith

private theorem symm_K_binom_3 {s₀ x : ℕ} (hx : x ≤ s₀) :
    K_binom_int 3 (s₀ + x) + K_binom_int 3 (s₀ - x) =
      2 * K_binom_int 3 s₀ + ((s₀ : ℤ) + 1) * (x : ℤ) ^ 2 := by
  simp only [K_binom_int_succ]
  have h3a : 6 * (N_binom 3 (s₀ + x) : ℤ) =
      ((s₀ : ℤ) + x) * ((s₀ : ℤ) + x + 1) * ((s₀ : ℤ) + x + 2) := by
    exact_mod_cast asymp_N_binom_three_mul (s₀ + x)
  have h3b : 6 * (N_binom 3 (s₀ - x) : ℤ) =
      ((s₀ : ℤ) - x) * ((s₀ : ℤ) - x + 1) * ((s₀ : ℤ) - x + 2) := by
    have h0 : 6 * (N_binom 3 (s₀ - x) : ℤ) =
        ((s₀ - x : ℕ) : ℤ) * (((s₀ - x : ℕ) : ℤ) + 1) * (((s₀ - x : ℕ) : ℤ) + 2) := by
      exact_mod_cast asymp_N_binom_three_mul (s₀ - x)
    rwa [Int.ofNat_sub hx] at h0
  have h3c : 6 * (N_binom 3 s₀ : ℤ) = (s₀ : ℤ) * ((s₀ : ℤ) + 1) * ((s₀ : ℤ) + 2) := by
    exact_mod_cast asymp_N_binom_three_mul s₀
  have hid : ((s₀ : ℤ) + x) * ((s₀ : ℤ) + x + 1) * ((s₀ : ℤ) + x + 2) +
      ((s₀ : ℤ) - x) * ((s₀ : ℤ) - x + 1) * ((s₀ : ℤ) - x + 2) =
      2 * ((s₀ : ℤ) * ((s₀ : ℤ) + 1) * ((s₀ : ℤ) + 2)) + 6 * ((s₀ : ℤ) + 1) * (x : ℤ) ^ 2 := by
    ring
  linarith

private theorem asymp_Icc_insert_right {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private theorem asymp_Icc_insert_left {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    Finset.Icc (a - 1) b = insert (a - 1) (Finset.Icc a b) := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private theorem sum_Icc_symm_eq (f : ℕ → ℤ) (s₀ L : ℕ) (hL : L ≤ s₀) :
    ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), f s =
      f s₀ + ∑ x ∈ Finset.Icc 1 L, (f (s₀ + x) + f (s₀ - x)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hL' : L ≤ s₀ := by omega
    have hsub : s₀ - (L + 1) = (s₀ - L) - 1 := by omega
    have h1 : Finset.Icc (s₀ - (L + 1)) (s₀ + (L + 1)) =
        insert (s₀ + (L + 1)) (Finset.Icc (s₀ - (L + 1)) (s₀ + L)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : Finset.Icc (s₀ - (L + 1)) (s₀ + L) =
        insert (s₀ - (L + 1)) (Finset.Icc (s₀ - L) (s₀ + L)) := by
      rw [hsub]
      exact asymp_Icc_insert_left (by omega) (by omega)
    have hnot1 : s₀ + (L + 1) ∉ Finset.Icc (s₀ - (L + 1)) (s₀ + L) := by
      simp only [Finset.mem_Icc]
      omega
    have hnot2 : s₀ - (L + 1) ∉ Finset.Icc (s₀ - L) (s₀ + L) := by
      simp only [Finset.mem_Icc]
      omega
    have h3 : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) :=
      asymp_Icc_insert_right (by omega)
    have hnot3 : L + 1 ∉ Finset.Icc 1 L := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnot2, ih hL',
      h3, Finset.sum_insert hnot3]
    ring

private theorem sum_Icc_zero_add_split (f : ℕ → ℤ) (a b : ℕ) :
    ∑ s ∈ Finset.Icc 0 (a + b), f s =
      (∑ s ∈ Finset.Icc 0 a, f s) + ∑ t ∈ Finset.Icc 1 b, f (a + t) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : Finset.Icc 0 (a + (b + 1)) = insert (a + (b + 1)) (Finset.Icc 0 (a + b)) := by
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      exact asymp_Icc_insert_right (by omega)
    have hnot1 : a + (b + 1) ∉ Finset.Icc 0 (a + b) := by
      simp only [Finset.mem_Icc]
      omega
    have h2 : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) :=
      asymp_Icc_insert_right (by omega)
    have hnot2 : b + 1 ∉ Finset.Icc 1 b := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert hnot1, ih, h2, Finset.sum_insert hnot2]
    ring

private theorem sum_sq_Icc (L : ℕ) :
    6 * ∑ x ∈ Finset.Icc 1 L, (x : ℤ) ^ 2 = (L : ℤ) * (L + 1) * (2 * L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) :=
      asymp_Icc_insert_right (by omega)
    have hnot : L + 1 ∉ Finset.Icc 1 L := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private theorem sum_Icc_three (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  have h : Finset.Icc 1 3 = insert 1 (insert 2 {3}) := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_Icc_four (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  have h : Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 {4})) := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem symm_Q_pair_D3 (P : EntryWord) (i u : ℕ) {s₀ x : ℕ} (hx : x ≤ s₀) :
    Q_asymp 3 P i u (s₀ + x) + Q_asymp 3 P i u (s₀ - x) =
      2 * Q_asymp 3 P i u s₀ + (- asymp_d P i u 1) * (x : ℤ) ^ 2 := by
  rw [Q_poly_eq, Q_poly_eq, Q_poly_eq]
  simp only [sum_Icc_three, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, show 3 - 3 = 0 by rfl]
  have hk0 := symm_K_binom_0 s₀ x
  have hk1 := symm_K_binom_1 hx
  have hk2 := symm_K_binom_2 hx
  linear_combination (- asymp_d P i u 1) * hk2 + (- asymp_d P i u 2) * hk1 +
    (- asymp_d P i u 3) * hk0

private theorem symm_Q_pair_D4 (P : EntryWord) (i u : ℕ) {s₀ x : ℕ} (hx : x ≤ s₀) :
    Q_asymp 4 P i u (s₀ + x) + Q_asymp 4 P i u (s₀ - x) =
      2 * Q_asymp 4 P i u s₀ +
        ((- asymp_d P i u 1) * ((s₀ : ℤ) + 1) + (- asymp_d P i u 2)) * (x : ℤ) ^ 2 := by
  rw [Q_poly_eq, Q_poly_eq, Q_poly_eq]
  simp only [sum_Icc_four, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    show 4 - 4 = 0 by rfl]
  have hk0 := symm_K_binom_0 s₀ x
  have hk1 := symm_K_binom_1 hx
  have hk2 := symm_K_binom_2 hx
  have hk3 := symm_K_binom_3 hx
  linear_combination (- asymp_d P i u 1) * hk3 + (- asymp_d P i u 2) * hk2 +
    (- asymp_d P i u 3) * hk1 + (- asymp_d P i u 4) * hk0

theorem symm_quad_D3_sum_le_zero (P : EntryWord) (i u s₀ L : ℕ)
    (hL_le : L ≤ s₀) (hL2 : 2 ≤ L)
    (hQ0 : Q_asymp 3 P i u s₀ ≤ 0)
    (hQlo : Q_asymp 3 P i u (s₀ - L) ≤ 0)
    (hQhi : Q_asymp 3 P i u (s₀ + L) ≤ (N_binom 1 L : ℤ)) :
    ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), Q_asymp 3 P i u s ≤ 0 := by
  let c₁ : ℤ := - asymp_d P i u 1
  have hsum_eq :
      6 * ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), Q_asymp 3 P i u s =
        (2 * (L : ℤ) + 1) * (6 * Q_asymp 3 P i u s₀ + c₁ * (L : ℤ) * ((L : ℤ) + 1)) := by
    rw [sum_Icc_symm_eq (Q_asymp 3 P i u) s₀ L hL_le]
    have hcongr : ∑ x ∈ Finset.Icc 1 L, (Q_asymp 3 P i u (s₀ + x) + Q_asymp 3 P i u (s₀ - x)) =
        ∑ x ∈ Finset.Icc 1 L, (2 * Q_asymp 3 P i u s₀ + c₁ * (x : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_le : x ≤ s₀ := le_trans (Finset.mem_Icc.mp hx).2 hL_le
      exact symm_Q_pair_D3 P i u hx_le
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show L + 1 - 1 = L by omega, nsmul_eq_mul, ← Finset.mul_sum]
    have hsq := sum_sq_Icc L
    calc
      6 * (Q_asymp 3 P i u s₀ +
          ((L : ℤ) * (2 * Q_asymp 3 P i u s₀) + c₁ * ∑ x ∈ Finset.Icc 1 L, (x : ℤ) ^ 2))
          = 6 * Q_asymp 3 P i u s₀ + 6 * ((L : ℤ) * (2 * Q_asymp 3 P i u s₀)) +
              c₁ * (6 * ∑ x ∈ Finset.Icc 1 L, (x : ℤ) ^ 2) := by ring
      _ = 6 * Q_asymp 3 P i u s₀ + 6 * ((L : ℤ) * (2 * Q_asymp 3 P i u s₀)) +
              c₁ * ((L : ℤ) * ((L : ℤ) + 1) * (2 * (L : ℤ) + 1)) := by rw [hsq]
      _ = (2 * (L : ℤ) + 1) * (6 * Q_asymp 3 P i u s₀ + c₁ * (L : ℤ) * ((L : ℤ) + 1)) := by
          ring
  have hcore : 6 * Q_asymp 3 P i u s₀ + c₁ * (L : ℤ) * ((L : ℤ) + 1) ≤ 0 := by
    by_cases hc : c₁ ≤ 0
    · have hnn : (0 : ℤ) ≤ (L : ℤ) * ((L : ℤ) + 1) := by positivity
      have hc_mul : c₁ * ((L : ℤ) * ((L : ℤ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hnn
      linarith
    · push_neg at hc
      have hhc : 1 ≤ c₁ := by omega
      have hpair := symm_Q_pair_D3 P i u hL_le
      have hN1 : (N_binom 1 L : ℤ) = (L : ℤ) := by simp [N_binom_one_left]
      rw [hN1] at hQhi
      have h2Q : 2 * Q_asymp 3 P i u s₀ + c₁ * (L : ℤ) ^ 2 ≤ (L : ℤ) := by linarith
      have hL_ge : (2 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL2
      have h2L2 : 0 ≤ 2 * (L : ℤ) ^ 2 - (L : ℤ) := by nlinarith
      have hc_mul : 2 * (L : ℤ) ^ 2 - (L : ℤ) ≤ c₁ * (2 * (L : ℤ) ^ 2 - (L : ℤ)) :=
        le_mul_of_one_le_left h2L2 (by omega)
      nlinarith
  have h2L1 : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  have hprod : 6 * ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), Q_asymp 3 P i u s ≤ 0 := by
    rw [hsum_eq]
    exact mul_nonpos_of_nonneg_of_nonpos h2L1.le hcore
  omega

theorem symm_cubic_D4_sum_le_zero (P : EntryWord) (i u s₀ L : ℕ)
    (hL_le : L ≤ s₀) (hL5 : 5 ≤ L)
    (hQ0 : Q_asymp 4 P i u s₀ ≤ 0)
    (hQlo : Q_asymp 4 P i u (s₀ - L) ≤ 0)
    (hQhi : Q_asymp 4 P i u (s₀ + L) ≤ (N_binom 2 L : ℤ)) :
    ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), Q_asymp 4 P i u s ≤ 0 := by
  let A : ℤ := (- asymp_d P i u 1) * ((s₀ : ℤ) + 1) + (- asymp_d P i u 2)
  have hsum_eq :
      12 * ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), Q_asymp 4 P i u s =
        (2 * (L : ℤ) + 1) * (12 * Q_asymp 4 P i u s₀ + 2 * A * (L : ℤ) * ((L : ℤ) + 1)) := by
    rw [sum_Icc_symm_eq (Q_asymp 4 P i u) s₀ L hL_le]
    have hcongr : ∑ x ∈ Finset.Icc 1 L, (Q_asymp 4 P i u (s₀ + x) + Q_asymp 4 P i u (s₀ - x)) =
        ∑ x ∈ Finset.Icc 1 L, (2 * Q_asymp 4 P i u s₀ + A * (x : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_le : x ≤ s₀ := le_trans (Finset.mem_Icc.mp hx).2 hL_le
      exact symm_Q_pair_D4 P i u hx_le
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show L + 1 - 1 = L by omega, nsmul_eq_mul, ← Finset.mul_sum]
    have hsq := sum_sq_Icc L
    have h12 : (12 : ℤ) = 2 * 6 := by norm_num
    calc
      12 * (Q_asymp 4 P i u s₀ +
          ((L : ℤ) * (2 * Q_asymp 4 P i u s₀) + A * ∑ x ∈ Finset.Icc 1 L, (x : ℤ) ^ 2))
          = 2 * (6 * Q_asymp 4 P i u s₀ + 6 * ((L : ℤ) * (2 * Q_asymp 4 P i u s₀)) +
              A * (6 * ∑ x ∈ Finset.Icc 1 L, (x : ℤ) ^ 2)) := by ring
      _ = 2 * (6 * Q_asymp 4 P i u s₀ + 6 * ((L : ℤ) * (2 * Q_asymp 4 P i u s₀)) +
              A * ((L : ℤ) * ((L : ℤ) + 1) * (2 * (L : ℤ) + 1))) := by rw [hsq]
      _ = (2 * (L : ℤ) + 1) * (12 * Q_asymp 4 P i u s₀ + 2 * A * (L : ℤ) * ((L : ℤ) + 1)) := by
          ring
  have hcore : 12 * Q_asymp 4 P i u s₀ + 2 * A * (L : ℤ) * ((L : ℤ) + 1) ≤ 0 := by
    by_cases hA : A ≤ 0
    · have hnn : (0 : ℤ) ≤ (L : ℤ) * ((L : ℤ) + 1) := by positivity
      have hA_mul : A * ((L : ℤ) * ((L : ℤ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hA hnn
      linarith
    · push_neg at hA
      have hpair := symm_Q_pair_D4 P i u hL_le
      have hN2 : 2 * (N_binom 2 L : ℤ) = (L : ℤ) * ((L : ℤ) + 1) := by
        exact_mod_cast asymp_N_binom_two_mul L
      have h4Q : 4 * Q_asymp 4 P i u s₀ + 2 * A * (L : ℤ) ^ 2 ≤ (L : ℤ) * ((L : ℤ) + 1) := by
        linarith
      have hL_ge : (5 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL5
      have h2L1 : 0 ≤ (L : ℤ) * (2 * (L : ℤ) - 1) := by nlinarith
      have hA_mul : 2 * (L : ℤ) * (2 * (L : ℤ) - 1) ≤
          2 * A * (L : ℤ) * (2 * (L : ℤ) - 1) := by
        have h1 : (L : ℤ) * (2 * (L : ℤ) - 1) ≤ A * ((L : ℤ) * (2 * (L : ℤ) - 1)) :=
          le_mul_of_one_le_left h2L1 (by omega)
        linarith
      nlinarith
  have h2L1 : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  have hprod : 12 * ∑ s ∈ Finset.Icc (s₀ - L) (s₀ + L), Q_asymp 4 P i u s ≤ 0 := by
    rw [hsum_eq]
    exact mul_nonpos_of_nonneg_of_nonpos h2L1.le hcore
  omega

/-- Threshold on `t₀` for the symmetric cancellation regime. -/
def symm_n_thresh (D K : ℕ) : ℕ :=
  16 * K + (3 * K) ^ D * 2 ^ (D - 1) * Nat.factorial (D - 1) +
    (5 * K) ^ (D - 1) * Nat.factorial (D - 1) *
      (2 ^ (D - 2) + 3 * K * 2 ^ (D - 1) * (14 * K + 1) ^ (D - 1)) + 1

private theorem symm_e1_bound {D K t₀ wd e₁ : ℕ} (hD3 : 3 ≤ D) (hD4 : D ≤ 4) (hK : 16 ≤ K)
    (h16 : 16 * K ≤ t₀) (hq_mul : (t₀ / (2 * K)) * e₁ ≤ wd) (hwd_lt : wd < N_binom (D - 1) t₀) :
    e₁ < 3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2) := by
  set q_lo := t₀ / (2 * K)
  have hq_ge : 8 ≤ q_lo :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr (by omega : 8 * (2 * K) ≤ t₀)
  have ht_lt_div : t₀ < 2 * K * (q_lo + 1) := by
    have h := Nat.lt_mul_div_succ t₀ (by omega : 0 < 2 * K)
    change t₀ < 2 * K * (q_lo + 1) at h
    exact h
  have ht_le_3K : t₀ ≤ 3 * K * q_lo := by
    have h23 : 2 * (q_lo + 1) ≤ 3 * q_lo := by omega
    have hmul := Nat.mul_le_mul_left K h23
    calc
      t₀ ≤ 2 * K * (q_lo + 1) := ht_lt_div.le
      _ = K * (2 * (q_lo + 1)) := by ring
      _ ≤ K * (3 * q_lo) := hmul
      _ = 3 * K * q_lo := by ring
  have hN_ub : N_binom (D - 1) t₀ ≤ 2 ^ (D - 1) * t₀ ^ (D - 1) := by
    have h1 := N_binom_le_pow_add (D - 1) t₀
    have h2 : t₀ + (D - 1) ≤ 2 * t₀ := by omega
    have h3 := Nat.pow_le_pow_left h2 (D - 1)
    rw [mul_pow] at h3
    exact le_trans h1 h3
  have ht_pos : 0 < t₀ := by omega
  have hpow_eq : 3 * K * (2 ^ (D - 1) * t₀ ^ (D - 1)) =
      (3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) * t₀ := by
    have hp : t₀ ^ (D - 1) = t₀ ^ (D - 2) * t₀ := by
      rw [show D - 1 = (D - 2) + 1 by omega, pow_succ]
    rw [hp]
    ring
  have hlt : e₁ * t₀ < (3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) * t₀ := by
    calc
      e₁ * t₀ ≤ e₁ * (3 * K * q_lo) := Nat.mul_le_mul_left e₁ ht_le_3K
      _ = 3 * K * (q_lo * e₁) := by ring
      _ ≤ 3 * K * wd := Nat.mul_le_mul_left _ hq_mul
      _ < 3 * K * N_binom (D - 1) t₀ := Nat.mul_lt_mul_of_pos_left hwd_lt (by omega)
      _ ≤ 3 * K * (2 ^ (D - 1) * t₀ ^ (D - 1)) := Nat.mul_le_mul_left _ hN_ub
      _ = (3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) * t₀ := hpow_eq
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem symm_guard_and_tail {D K t₀ u₁ e₁ : ℕ} (hD3 : 3 ≤ D) (hD4 : D ≤ 4) (hK : 16 ≤ K)
    (ht_thresh : symm_n_thresh D K ≤ t₀) (hu₁ : t₀ / (2 * K) ≤ u₁)
    (he₁ : e₁ < 3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) :
    Nat.factorial (D - 1) * e₁ < u₁ ^ (D - 1) ∧
      N_binom (D - 2) t₀ + (14 * K + 1) ^ (D - 1) * e₁ < N_binom (D - 1) (t₀ / (4 * K)) := by
  have h16 : 16 * K ≤ t₀ := le_trans (by dsimp [symm_n_thresh]; omega) ht_thresh
  have h3K_le : (3 * K) ^ D * 2 ^ (D - 1) * Nat.factorial (D - 1) ≤ t₀ :=
    le_trans (by dsimp [symm_n_thresh]; omega) ht_thresh
  have hCtail_lt :
      (5 * K) ^ (D - 1) * Nat.factorial (D - 1) *
        (2 ^ (D - 2) + 3 * K * 2 ^ (D - 1) * (14 * K + 1) ^ (D - 1)) < t₀ := by
    dsimp [symm_n_thresh] at ht_thresh
    omega
  set q_lo := t₀ / (2 * K)
  have hq_ge : 8 ≤ q_lo :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr (by omega : 8 * (2 * K) ≤ t₀)
  have ht_le_3K : t₀ ≤ 3 * K * u₁ := by
    have ht_lt_div : t₀ < 2 * K * (q_lo + 1) := by
      have h := Nat.lt_mul_div_succ t₀ (by omega : 0 < 2 * K)
      change t₀ < 2 * K * (q_lo + 1) at h
      exact h
    have h23 : 2 * (q_lo + 1) ≤ 3 * q_lo := by omega
    have hmul := Nat.mul_le_mul_left K h23
    have h3q : t₀ ≤ 3 * K * q_lo := by
      calc
        t₀ ≤ 2 * K * (q_lo + 1) := ht_lt_div.le
        _ = K * (2 * (q_lo + 1)) := by ring
        _ ≤ K * (3 * q_lo) := hmul
        _ = 3 * K * q_lo := by ring
    exact le_trans h3q (Nat.mul_le_mul_left (3 * K) hu₁)
  have h3K_pos : 0 < (3 * K) ^ (D - 1) := pow_pos (by omega) _
  have hguard : Nat.factorial (D - 1) * e₁ < u₁ ^ (D - 1) := by
    have hpow_u : t₀ ^ (D - 1) ≤ (3 * K) ^ (D - 1) * u₁ ^ (D - 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left ht_le_3K _
    have hpow_3K : (3 * K) ^ (D - 1) * (3 * K) = (3 * K) ^ D := by
      have hD_eq : D = (D - 1) + 1 := by omega
      calc
        (3 * K) ^ (D - 1) * (3 * K) = (3 * K) ^ ((D - 1) + 1) := (pow_succ _ _).symm
        _ = (3 * K) ^ D := by rw [← hD_eq]
    have ht_eq : t₀ * t₀ ^ (D - 2) = t₀ ^ (D - 1) := by
      have hD_eq : D - 1 = (D - 2) + 1 := by omega
      calc
        t₀ * t₀ ^ (D - 2) = t₀ ^ ((D - 2) + 1) := (pow_succ' _ _).symm
        _ = t₀ ^ (D - 1) := by rw [← hD_eq]
    have hfac_pos : 0 < (3 * K) ^ (D - 1) * Nat.factorial (D - 1) :=
      Nat.mul_pos h3K_pos (Nat.factorial_pos _)
    have hlt_pow : (3 * K) ^ (D - 1) * (Nat.factorial (D - 1) * e₁) <
        (3 * K) ^ (D - 1) * u₁ ^ (D - 1) := by
      calc
        (3 * K) ^ (D - 1) * (Nat.factorial (D - 1) * e₁)
            = ((3 * K) ^ (D - 1) * Nat.factorial (D - 1)) * e₁ := by ring
        _ < ((3 * K) ^ (D - 1) * Nat.factorial (D - 1)) *
              (3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) :=
            Nat.mul_lt_mul_of_pos_left he₁ hfac_pos
        _ = ((3 * K) ^ (D - 1) * (3 * K) * 2 ^ (D - 1) * Nat.factorial (D - 1)) *
              t₀ ^ (D - 2) := by
            ring
        _ = ((3 * K) ^ D * 2 ^ (D - 1) * Nat.factorial (D - 1)) * t₀ ^ (D - 2) := by rw [hpow_3K]
        _ ≤ t₀ * t₀ ^ (D - 2) := Nat.mul_le_mul_right _ h3K_le
        _ = t₀ ^ (D - 1) := ht_eq
        _ ≤ (3 * K) ^ (D - 1) * u₁ ^ (D - 1) := hpow_u
    exact Nat.lt_of_mul_lt_mul_left hlt_pow
  set ℓ := t₀ / (4 * K)
  have hℓ_ge : 4 ≤ ℓ :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * K)).mpr (by omega : 4 * (4 * K) ≤ t₀)
  have h5K_le : t₀ ≤ 5 * K * ℓ := by
    have ht_lt_div : t₀ < 4 * K * (ℓ + 1) := by
      have h := Nat.lt_mul_div_succ t₀ (by omega : 0 < 4 * K)
      change t₀ < 4 * K * (ℓ + 1) at h
      exact h
    have h45 : 4 * (ℓ + 1) ≤ 5 * ℓ := by omega
    have hmul := Nat.mul_le_mul_left K h45
    calc
      t₀ ≤ 4 * K * (ℓ + 1) := ht_lt_div.le
      _ = K * (4 * (ℓ + 1)) := by ring
      _ ≤ K * (5 * ℓ) := hmul
      _ = 5 * K * ℓ := by ring
  have hN2_ub : N_binom (D - 2) t₀ ≤ 2 ^ (D - 2) * t₀ ^ (D - 2) := by
    have h1 := N_binom_le_pow_add (D - 2) t₀
    have h2 : t₀ + (D - 2) ≤ 2 * t₀ := by omega
    have h3 := Nat.pow_le_pow_left h2 (D - 2)
    rw [mul_pow] at h3
    exact le_trans h1 h3
  have hN1_lb : t₀ ^ (D - 1) ≤ (5 * K) ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) ℓ := by
    have hd := descFactorial_mul_N_binom_ge (D - 1) ℓ (by omega)
    have hp := Nat.pow_le_pow_left h5K_le (D - 1)
    rw [mul_pow] at hp
    calc
      t₀ ^ (D - 1) ≤ (5 * K) ^ (D - 1) * ℓ ^ (D - 1) := hp
      _ ≤ (5 * K) ^ (D - 1) * (Nat.factorial (D - 1) * N_binom (D - 1) ℓ) :=
          Nat.mul_le_mul_left _ hd
      _ = (5 * K) ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) ℓ := by ring
  have htail : N_binom (D - 2) t₀ + (14 * K + 1) ^ (D - 1) * e₁ < N_binom (D - 1) ℓ := by
    have hsum_ub : N_binom (D - 2) t₀ + (14 * K + 1) ^ (D - 1) * e₁ ≤
        (2 ^ (D - 2) + 3 * K * 2 ^ (D - 1) * (14 * K + 1) ^ (D - 1)) * t₀ ^ (D - 2) := by
      have he2 : (14 * K + 1) ^ (D - 1) * e₁ ≤
          (14 * K + 1) ^ (D - 1) * (3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) :=
        Nat.mul_le_mul_left _ he₁.le
      calc
        N_binom (D - 2) t₀ + (14 * K + 1) ^ (D - 1) * e₁
            ≤ 2 ^ (D - 2) * t₀ ^ (D - 2) +
                (14 * K + 1) ^ (D - 1) * (3 * K * 2 ^ (D - 1) * t₀ ^ (D - 2)) :=
              Nat.add_le_add hN2_ub he2
        _ = (2 ^ (D - 2) + 3 * K * 2 ^ (D - 1) * (14 * K + 1) ^ (D - 1)) * t₀ ^ (D - 2) := by
            ring
    have hpow_pos : 0 < t₀ ^ (D - 2) := pow_pos (by omega) _
    have ht_eq : t₀ * t₀ ^ (D - 2) = t₀ ^ (D - 1) := by
      rw [show D - 1 = (D - 2) + 1 by omega, pow_succ']
    have hcomb : ((5 * K) ^ (D - 1) * Nat.factorial (D - 1)) *
        (N_binom (D - 2) t₀ + (14 * K + 1) ^ (D - 1) * e₁) <
        ((5 * K) ^ (D - 1) * Nat.factorial (D - 1)) * N_binom (D - 1) ℓ := by
      calc
        ((5 * K) ^ (D - 1) * Nat.factorial (D - 1)) *
            (N_binom (D - 2) t₀ + (14 * K + 1) ^ (D - 1) * e₁)
            ≤ ((5 * K) ^ (D - 1) * Nat.factorial (D - 1)) *
                ((2 ^ (D - 2) + 3 * K * 2 ^ (D - 1) * (14 * K + 1) ^ (D - 1)) *
                  t₀ ^ (D - 2)) := Nat.mul_le_mul_left _ hsum_ub
        _ = ((5 * K) ^ (D - 1) * Nat.factorial (D - 1) *
              (2 ^ (D - 2) + 3 * K * 2 ^ (D - 1) * (14 * K + 1) ^ (D - 1))) *
              t₀ ^ (D - 2) := by ring
        _ < t₀ * t₀ ^ (D - 2) := Nat.mul_lt_mul_of_pos_right hCtail_lt hpow_pos
        _ = t₀ ^ (D - 1) := ht_eq
        _ ≤ (5 * K) ^ (D - 1) * Nat.factorial (D - 1) * N_binom (D - 1) ℓ := hN1_lb
    exact Nat.lt_of_mul_lt_mul_left hcomb
  exact ⟨hguard, htail⟩

private theorem symm_window_suffix_ones {D K n k₀ t₀ : ℕ} (hD3 : 3 ≤ D) (hD4 : D ≤ 4)
    (hK : 16 ≤ K) (hk_le : k₀ ≤ n - 1) (ht_le_k : t₀ ≤ k₀ - t₀) (hk_sub_le : k₀ - t₀ ≤ t₀ + 1)
    (hn_le_5t : n ≤ 5 * t₀) (ht_thresh : symm_n_thresh D K ≤ t₀)
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = twoTermTarget D n k₀ t₀)
    (hwd_lt : wordDeficit D w < N_binom (D - 1) t₀) :
    ∃ i₁ : ℕ, (n - k₀) + t₀ / (2 * K) ≤ i₁ ∧ i₁ ≤ (n - k₀) + t₀ / K ∧
      ∀ s, s ≤ n - i₁ - t₀ / (4 * K) →
        w.take (((w.length - n) + i₁) + s) =
          w.take ((w.length - n) + i₁) ++ List.replicate s 1 := by
  have h16 : 16 * K ≤ t₀ := le_trans (by dsimp [symm_n_thresh]; omega) ht_thresh
  have hq_lo_ge : 8 ≤ t₀ / (2 * K) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr (by omega)
  have h2q : 2 * (t₀ / (2 * K)) ≤ t₀ / K := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr ?_
    have h := Nat.mul_div_le t₀ (2 * K)
    linarith
  have hk_ge_2t : 2 * t₀ ≤ k₀ := by omega
  have hdiv_le_t : t₀ / K ≤ t₀ := Nat.div_le_self t₀ K
  have hdiv_le_k : t₀ / K ≤ k₀ := by omega
  set i_lo := (n - k₀) + t₀ / (2 * K)
  set i_hi := (n - k₀) + t₀ / K
  obtain ⟨hnm, hpeel, hex_sum⟩ :=
    aligned_twoTerm_excess_le hD3 (by omega : k₀ + 1 ≤ n) (by omega : t₀ ≤ k₀) hw hx
  let f_ex : ℕ → ℕ := fun r =>
    evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (k₀ - r) (t₀ - r)
  have hwin_sum : ∑ r ∈ Finset.Icc (n - i_hi) (n - i_lo), f_ex r ≤ wordDeficit D w := by
    have hsub : Finset.Icc (n - i_hi) (n - i_lo) ⊆ Finset.range n := fun r hr => by
      simp only [Finset.mem_Icc] at hr
      exact Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.sum_le_sum_of_subset hsub)
      (le_trans (Nat.le_add_left _ (w.length - n)) hex_sum)
  obtain ⟨r₁, hr₁_mem, hr₁_le⟩ :=
    exists_le_of_sum_le_Icc (by omega : n - i_hi ≤ n - i_lo) f_ex (wordDeficit D w) hwin_sum
  simp only [Finset.mem_Icc] at hr₁_mem
  set i₁ := n - r₁
  set u₁ := k₀ - r₁
  set e₁ := f_ex r₁
  set p₁ := (w.length - n) + i₁
  set P₁ := w.take p₁
  have hwin_len : t₀ / (2 * K) ≤ (n - i_lo) - (n - i_hi) + 1 := by omega
  have he₁_mul : (t₀ / (2 * K)) * e₁ ≤ wordDeficit D w :=
    le_trans (Nat.mul_le_mul_right e₁ hwin_len) hr₁_le
  have hu₁_eq : u₁ = i₁ - (n - k₀) := by omega
  have hu₁_ge : t₀ / (2 * K) ≤ u₁ := by omega
  have hp₁_pos : 1 ≤ p₁ := by dsimp only [p₁, i₁]; omega
  have hp₁_sub : w.length - r₁ = p₁ := by dsimp only [p₁, i₁]; omega
  have ht₀_sub : t₀ - r₁ = 0 := by dsimp only [i_hi] at hr₁_mem; omega
  have he₁_bnd := symm_e1_bound hD3 hD4 hK h16 he₁_mul hwd_lt
  obtain ⟨hguard, htail⟩ := symm_guard_and_tail hD3 hD4 hK ht_thresh hu₁_ge he₁_bnd
  have hM : (n - i₁) + D ≤ (14 * K) * u₁ := by
    have hlt_div : t₀ < 2 * K * (t₀ / (2 * K) + 1) := Nat.lt_mul_div_succ t₀ (by omega : 0 < 2 * K)
    have h89 : 8 * (t₀ / (2 * K) + 1) ≤ 9 * (t₀ / (2 * K)) := by omega
    have hmul := Nat.mul_le_mul_left K h89
    have h4t : 4 * t₀ ≤ 9 * K * (t₀ / (2 * K)) := by
      calc
        4 * t₀ ≤ 4 * (2 * K * (t₀ / (2 * K) + 1)) := Nat.mul_le_mul_left 4 hlt_div.le
        _ = K * (8 * (t₀ / (2 * K) + 1)) := by ring
        _ ≤ K * (9 * (t₀ / (2 * K))) := hmul
        _ = 9 * K * (t₀ / (2 * K)) := by ring
    have h9u : 4 * t₀ ≤ 9 * K * u₁ := le_trans h4t (Nat.mul_le_mul_left (9 * K) hu₁_ge)
    have h4u : 4 * ((n - i₁) + D) ≤ 4 * (14 * K * u₁) := by
      calc
        4 * ((n - i₁) + D) ≤ 4 * (5 * t₀ + t₀) := by omega
        _ = 6 * (4 * t₀) := by ring
        _ ≤ 6 * (9 * K * u₁) := Nat.mul_le_mul_left 6 h9u
        _ = 54 * K * u₁ := by ring
        _ ≤ 56 * K * u₁ := Nat.mul_le_mul_right u₁ (Nat.mul_le_mul_right K (by omega))
        _ = 4 * (14 * K * u₁) := by ring
    omega
  have hP₁_val : ValidWord D P₁ := validWord_take hw hp₁_pos
  have hP₁_top : evalFun P₁ D ≤ X_buf_nat i₁ u₁ D + e₁ := by
    have htarg : twoTermTarget D (n - r₁) (k₀ - r₁) (t₀ - r₁) = X_buf_nat i₁ u₁ D := by
      simp [twoTermTarget, X_buf_nat, ht₀_sub, i₁, u₁]
    have hpeel1 := hpeel r₁ (by omega)
    have he₁_eq : e₁ = evalFun P₁ D - X_buf_nat i₁ u₁ D := by
      dsimp [e₁, f_ex]
      rw [hp₁_sub, htarg]
    rw [hp₁_sub, htarg] at hpeel1
    omega
  have hnegQ := neg_Q_tail_upper hD3 (by omega : 1 ≤ u₁) (by omega : u₁ ≤ i₁)
    hP₁_val hP₁_top hguard hM
  have hP₁_upper : evalFun (P₁ ++ List.replicate (n - i₁) 1) D ≤
      N_binom D n - N_binom (D - 1) k₀ + (14 * K + 1) ^ (D - 1) * e₁ := by
    have hi_sum : i₁ + (n - i₁) = n := by omega
    have hu_sum : u₁ + (n - i₁) = k₀ := by omega
    have hX_eq : (X_buf_nat n k₀ D : ℤ) = X_buf_int (i₁ + (n - i₁)) (u₁ + (n - i₁)) D := by
      rw [hi_sum, hu_sum]
      exact X_buf_nat_cast_eq (by omega) (by omega) (by omega)
    dsimp [Q_asymp] at hnegQ
    have hX_nat : X_buf_nat n k₀ D = N_binom D n - N_binom (D - 1) k₀ := rfl
    rw [← hX_eq, hX_nat] at hnegQ
    have hle_z' : (evalFun (P₁ ++ List.replicate (n - i₁) 1) D : ℤ) ≤
        ((N_binom D n - N_binom (D - 1) k₀ + (14 * K + 1) ^ (D - 1) * e₁ : ℕ) : ℤ) := by
      push_cast at hnegQ ⊢
      linarith
    exact_mod_cast hle_z'
  have hℓ_pos : 1 ≤ t₀ / (4 * K) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * K)).mpr (by omega)
  have hsuf := suffix_non_one_lower hD3 hw hx hnm (by omega : i₁ ≤ n)
    hp₁_pos hP₁_upper hℓ_pos htail
  refine ⟨i₁, by omega, by omega, fun s hs_le => ?_⟩
  exact take_eq_append_replicate_of_all_one (by omega) fun k hk1 hk2 =>
    hsuf k (by omega) (by omega) (by omega)

private theorem symm_idx_identities (n w_len k₀ t₀ i₁ K s : ℕ) (hK : 16 ≤ K)
    (h16 : 16 * K ≤ t₀) (hk_le : k₀ ≤ n - 1) (ht_le_k : t₀ ≤ k₀ - t₀)
    (hk_sub_le : k₀ - t₀ ≤ t₀ + 1) (hnm : n ≤ w_len)
    (hi₁_lo : (n - k₀) + t₀ / (2 * K) ≤ i₁) (hi₁_hi : i₁ ≤ (n - k₀) + t₀ / K)
    (hs_le : s ≤ 2 * (n - t₀ - i₁)) :
    s ≤ n - i₁ - t₀ / (4 * K) ∧
      5 ≤ n - t₀ - i₁ ∧
      t₀ - t₀ / K ≤ n - t₀ - i₁ ∧
      n - (i₁ + s) < n ∧
      i₁ + s ≤ n ∧
      i₁ + t₀ ≤ n ∧
      w_len - (n - (i₁ + s)) = ((w_len - n) + i₁) + s ∧
      n - (n - (i₁ + s)) = i₁ + s ∧
      k₀ - (n - (i₁ + s)) = (i₁ - (n - k₀)) + s ∧
      1 ≤ i₁ - (n - k₀) ∧
      (i₁ - (n - k₀)) + 1 ≤ i₁ ∧
      (s ≤ n - t₀ - i₁ → t₀ - (n - (i₁ + s)) = 0) ∧
      (n - t₀ - i₁ < s →
        t₀ - (n - (i₁ + s)) = s - (n - t₀ - i₁) ∧
          s - (n - t₀ - i₁) ≤ (i₁ - (n - k₀)) + s ∧
          (i₁ - (n - k₀)) + s + 1 ≤ i₁ + s) := by
  have hdiv_le_t : t₀ / K ≤ t₀ := Nat.div_le_self t₀ K
  have h1 : t₀ / (4 * K) ≤ t₀ / (2 * K) := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr ?_
    have hmul : (t₀ / (4 * K)) * (2 * K) ≤ (4 * K) * (t₀ / (4 * K)) := by
      rw [Nat.mul_comm (t₀ / (4 * K)) (2 * K)]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans hmul (Nat.mul_div_le t₀ (4 * K))
  have h2 : 2 * (t₀ / (4 * K)) ≤ t₀ / (2 * K) := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr ?_
    have hmul : 2 * (t₀ / (4 * K)) * (2 * K) = (4 * K) * (t₀ / (4 * K)) := by ring
    rw [hmul]
    exact Nat.mul_div_le t₀ (4 * K)
  have h3 : t₀ / K ≤ t₀ / 2 := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
    have hmul : (t₀ / K) * 2 ≤ K * (t₀ / K) := by
      rw [Nat.mul_comm (t₀ / K) 2]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans hmul (Nat.mul_div_le t₀ K)
  have hℓ4 : 4 ≤ t₀ / (4 * K) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * K)).mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem symm_nonpos_prefix {D n k₀ t₀ i₁ s : ℕ} (hD3 : 3 ≤ D)
    {w : EntryWord} (hnm : n ≤ w.length) (hui : i₁ - (n - k₀) + 1 ≤ i₁)
    (hu₁ : 1 ≤ i₁ - (n - k₀)) (hs : s ≤ n - t₀ - i₁) (hi_le : i₁ + s ≤ n)
    (hi₁_q : i₁ + t₀ ≤ n)
    (htake : w.take (((w.length - n) + i₁) + s) =
      w.take ((w.length - n) + i₁) ++ List.replicate s 1)
    (hpeel : twoTermTarget D (n - (n - (i₁ + s))) (k₀ - (n - (i₁ + s)))
      (t₀ - (n - (i₁ + s))) ≤ evalFun (w.take (w.length - (n - (i₁ + s)))) D) :
    Q_asymp D (w.take ((w.length - n) + i₁)) i₁ (i₁ - (n - k₀)) s ≤ 0 := by
  set u₁ := i₁ - (n - k₀)
  set P₁ := w.take ((w.length - n) + i₁)
  have hm_sub : w.length - (n - (i₁ + s)) = ((w.length - n) + i₁) + s := by omega
  have hiv : n - (n - (i₁ + s)) = i₁ + s := by omega
  have huv : k₀ - (n - (i₁ + s)) = u₁ + s := by omega
  have htv : t₀ - (n - (i₁ + s)) = 0 := by omega
  rw [hm_sub, htake, hiv, huv, htv] at hpeel
  have hX_nat : X_buf_nat (i₁ + s) (u₁ + s) D = twoTermTarget D (i₁ + s) (u₁ + s) 0 := by
    simp [X_buf_nat, twoTermTarget]
  rw [← hX_nat] at hpeel
  have hX_eq : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) = X_buf_int (i₁ + s) (u₁ + s) D :=
    X_buf_nat_cast_eq (by omega) (by omega) (by omega)
  dsimp [Q_asymp]
  rw [← hX_eq]
  have hle_z : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) ≤
      (evalFun (P₁ ++ List.replicate s 1) D : ℤ) := by
    exact_mod_cast hpeel
  linarith

private theorem symm_sum_decomp {D K n k₀ t₀ i₁ : ℕ} (hD3 : 3 ≤ D) (hK : 16 ≤ K)
    (hk_le : k₀ ≤ n - 1) (ht_le_k : t₀ ≤ k₀ - t₀) (hk_sub_le : k₀ - t₀ ≤ t₀ + 1)
    (h16 : 16 * K ≤ t₀) (hi₁_lo : (n - k₀) + t₀ / (2 * K) ≤ i₁)
    (hi₁_hi : i₁ ≤ (n - k₀) + t₀ / K) {w : EntryWord} (hnm : n ≤ w.length)
    (hpeel : ∀ r ≤ n, twoTermTarget D (n - r) (k₀ - r) (t₀ - r) ≤
      evalFun (w.take (w.length - r)) D)
    (hex_sum : ∑ r ∈ Finset.range n,
      (evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (k₀ - r) (t₀ - r)) ≤
        wordDeficit D w)
    (htake_all : ∀ s, s ≤ n - i₁ - t₀ / (4 * K) →
      w.take (((w.length - n) + i₁) + s) =
        w.take ((w.length - n) + i₁) ++ List.replicate s 1) :
    (N_binom (D - 1) (n - t₀ - i₁) : ℤ) -
        ∑ s ∈ Finset.Icc 0 (2 * (n - t₀ - i₁)),
          Q_asymp D (w.take ((w.length - n) + i₁)) i₁ (i₁ - (n - k₀)) s ≤
      (wordDeficit D w : ℤ) := by
  set s₀ := n - t₀ - i₁
  set u₁ := i₁ - (n - k₀)
  set P₁ := w.take ((w.length - n) + i₁)
  obtain ⟨_, _, _, _, _, _, _, _, _, hu1_pos, hui1, _⟩ :=
    symm_idx_identities n w.length k₀ t₀ i₁ K 0 hK h16 hk_le ht_le_k hk_sub_le hnm
      hi₁_lo hi₁_hi (by omega)
  let f_ex : ℕ → ℕ := fun r =>
    evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (k₀ - r) (t₀ - r)
  have hsum_f : ∑ s ∈ Finset.Icc 0 (2 * s₀), f_ex (n - (i₁ + s)) ≤ wordDeficit D w := by
    have hsub : (Finset.Icc 0 (2 * s₀)).image (fun s => n - (i₁ + s)) ⊆ Finset.range n := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_Icc] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨_, _, _, hlt, _⟩ := symm_idx_identities n w.length k₀ t₀ i₁ K s hK h16 hk_le
        ht_le_k hk_sub_le hnm hi₁_lo hi₁_hi hs.2
      exact Finset.mem_range.mpr hlt
    have hinj : Set.InjOn (fun s => n - (i₁ + s)) (Finset.Icc 0 (2 * s₀)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      obtain ⟨_, _, _, _, ha_le, _⟩ := symm_idx_identities n w.length k₀ t₀ i₁ K a hK h16 hk_le
        ht_le_k hk_sub_le hnm hi₁_lo hi₁_hi ha.2
      obtain ⟨_, _, _, _, hb_le, _⟩ := symm_idx_identities n w.length k₀ t₀ i₁ K b hK h16 hk_le
        ht_le_k hk_sub_le hnm hi₁_lo hi₁_hi hb.2
      have hab' : n - (i₁ + a) = n - (i₁ + b) := hab
      have heq : i₁ + a = i₁ + b := by
        calc
          i₁ + a = n - (n - (i₁ + a)) := (Nat.sub_sub_self ha_le).symm
          _ = n - (n - (i₁ + b)) := by rw [hab']
          _ = i₁ + b := Nat.sub_sub_self hb_le
      exact Nat.add_left_cancel heq
    calc
      ∑ s ∈ Finset.Icc 0 (2 * s₀), f_ex (n - (i₁ + s))
          = ∑ x ∈ (Finset.Icc 0 (2 * s₀)).image (fun s => n - (i₁ + s)), f_ex x :=
            (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ Finset.range n, f_ex x := Finset.sum_le_sum_of_subset hsub
      _ ≤ wordDeficit D w := hex_sum
  have h1_part : ∑ s ∈ Finset.Icc 0 s₀, (f_ex (n - (i₁ + s)) : ℤ) =
      ∑ s ∈ Finset.Icc 0 s₀, (- Q_asymp D P₁ i₁ u₁ s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_Icc] at hs
    obtain ⟨hs_len, _, _, _, hi_le, _, hm_s, hi_s, hu_s, _, _, ht_s, _⟩ :=
      symm_idx_identities n w.length k₀ t₀ i₁ K s hK h16 hk_le ht_le_k hk_sub_le hnm
        hi₁_lo hi₁_hi (by omega)
    have htake_s := htake_all s hs_len
    have hpeel_s := hpeel (n - (i₁ + s)) (by omega)
    have ht0_s := ht_s hs.2
    have hX_eq : (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) = X_buf_int (i₁ + s) (u₁ + s) D :=
      X_buf_nat_cast_eq (by omega) (by omega) (by omega)
    have hX_nat : X_buf_nat (i₁ + s) (u₁ + s) D = twoTermTarget D (i₁ + s) (u₁ + s) 0 := by
      simp [X_buf_nat, twoTermTarget]
    dsimp [f_ex, Q_asymp]
    rw [hm_s, htake_s, hi_s, hu_s, ht0_s] at hpeel_s ⊢
    rw [← hX_nat, ← hX_eq]
    rw [← hX_nat] at hpeel_s
    have hsub : ((evalFun (P₁ ++ List.replicate s 1) D - X_buf_nat (i₁ + s) (u₁ + s) D : ℕ) : ℤ) =
        (evalFun (P₁ ++ List.replicate s 1) D : ℤ) - (X_buf_nat (i₁ + s) (u₁ + s) D : ℤ) :=
      Int.ofNat_sub hpeel_s
    linarith
  have h2_part : ∑ t ∈ Finset.Icc 1 s₀, (f_ex (n - (i₁ + (s₀ + t))) : ℤ) =
      ∑ t ∈ Finset.Icc 1 s₀, ((N_binom (D - 2) t : ℤ) - Q_asymp D P₁ i₁ u₁ (s₀ + t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Icc] at ht
    obtain ⟨hs_len, _, _, _, hi_le, _, hm_s, hi_s, hu_s, _, _, _, hgt⟩ :=
      symm_idx_identities n w.length k₀ t₀ i₁ K (s₀ + t) hK h16 hk_le ht_le_k hk_sub_le hnm
        hi₁_lo hi₁_hi (by omega)
    obtain ⟨ht_eq, _, _⟩ := hgt (by omega : s₀ < s₀ + t)
    have ht_eq' : t₀ - (n - (i₁ + (s₀ + t))) = t := by
      have hsub : s₀ + t - s₀ = t := by omega
      exact ht_eq.trans hsub
    have ht_le_u' : t ≤ u₁ + (s₀ + t) := by omega
    have ht_lt_i' : u₁ + (s₀ + t) + 1 ≤ i₁ + (s₀ + t) := by omega
    have htake_s := htake_all (s₀ + t) hs_len
    have hpeel_s := hpeel (n - (i₁ + (s₀ + t))) (by omega)
    rw [hm_s, htake_s, hi_s, hu_s, ht_eq'] at hpeel_s
    have htail_q := lower_tail_term_eq hD3 hu1_pos (by omega : u₁ ≤ i₁) ht_le_u' ht_lt_i' P₁
      hpeel_s
    have htail_z : (N_binom (D - 2) t : ℤ) - Q_asymp D P₁ i₁ u₁ (s₀ + t) =
        ((evalFun (P₁ ++ List.replicate (s₀ + t) 1) D -
          twoTermTarget D (i₁ + (s₀ + t)) (u₁ + (s₀ + t)) t : ℕ) : ℤ) := by
      exact_mod_cast htail_q
    dsimp [f_ex]
    rw [hm_s, htake_s, hi_s, hu_s, ht_eq']
    exact htail_z.symm
  have hsum_split : ∑ s ∈ Finset.Icc 0 (2 * s₀), (f_ex (n - (i₁ + s)) : ℤ) =
      (N_binom (D - 1) s₀ : ℤ) - ∑ s ∈ Finset.Icc 0 (2 * s₀), Q_asymp D P₁ i₁ u₁ s := by
    have h1 := sum_Icc_zero_add_split (fun s => (f_ex (n - (i₁ + s)) : ℤ)) s₀ s₀
    have h2 := sum_Icc_zero_add_split (Q_asymp D P₁ i₁ u₁) s₀ s₀
    have hN : ∑ t ∈ Finset.Icc 1 s₀, (N_binom (D - 2) t : ℤ) = (N_binom (D - 1) s₀ : ℤ) := by
      have h := asymp_sum_N_binom_Icc (D := D - 2) (by omega) s₀
      rw [show D - 2 + 1 = D - 1 by omega] at h
      exact_mod_cast h
    rw [show s₀ + s₀ = 2 * s₀ by omega] at h1 h2
    rw [h1, h2, h1_part, h2_part, Finset.sum_sub_distrib, hN, Finset.sum_neg_distrib]
    ring
  have hsum_fz :
      ∑ s ∈ Finset.Icc 0 (2 * s₀), (f_ex (n - (i₁ + s)) : ℤ) ≤ (wordDeficit D w : ℤ) := by
    exact_mod_cast hsum_f
  linarith

private theorem symm_core_lower {D K n k₀ t₀ i₁ : ℕ} (hD34 : D = 3 ∨ D = 4) (hK : 16 ≤ K)
    (hk_le : k₀ ≤ n - 1) (ht_le_k : t₀ ≤ k₀ - t₀) (hk_sub_le : k₀ - t₀ ≤ t₀ + 1)
    (h16 : 16 * K ≤ t₀) (hi₁_lo : (n - k₀) + t₀ / (2 * K) ≤ i₁)
    (hi₁_hi : i₁ ≤ (n - k₀) + t₀ / K)
    {w : EntryWord} (hnm : n ≤ w.length)
    (hpeel : ∀ r ≤ n, twoTermTarget D (n - r) (k₀ - r) (t₀ - r) ≤
      evalFun (w.take (w.length - r)) D)
    (hex_sum : ∑ r ∈ Finset.range n,
      (evalFun (w.take (w.length - r)) D - twoTermTarget D (n - r) (k₀ - r) (t₀ - r)) ≤
        wordDeficit D w)
    (htake_all : ∀ s, s ≤ n - i₁ - t₀ / (4 * K) →
      w.take (((w.length - n) + i₁) + s) =
        w.take ((w.length - n) + i₁) ++ List.replicate s 1) :
    N_binom (D - 1) (t₀ - t₀ / K) ≤ wordDeficit D w := by
  have hD3 : 3 ≤ D := by omega
  set s₀ := n - t₀ - i₁
  set u₁ := i₁ - (n - k₀)
  set P₁ := w.take ((w.length - n) + i₁)
  obtain ⟨hs_len0, hs5, ht_s₀, _, _, hi_t0, _, _, _, hu1_pos, hui1, _, _⟩ :=
    symm_idx_identities n w.length k₀ t₀ i₁ K 0 hK h16 hk_le ht_le_k hk_sub_le hnm
      hi₁_lo hi₁_hi (by omega)
  obtain ⟨hs_len_m, _, _, _, hi_le_m, _, _, _, _, _, _, _, _⟩ :=
    symm_idx_identities n w.length k₀ t₀ i₁ K s₀ hK h16 hk_le ht_le_k hk_sub_le hnm
      hi₁_lo hi₁_hi (by omega : s₀ ≤ 2 * s₀)
  obtain ⟨hs_len_hi, _, _, _, _, _, hm_hi, hi_hi, hu_hi, _, _, _, hgt_hi⟩ :=
    symm_idx_identities n w.length k₀ t₀ i₁ K (s₀ + s₀) hK h16 hk_le ht_le_k hk_sub_le hnm
      hi₁_lo hi₁_hi (by omega)
  have hQ0 : Q_asymp D P₁ i₁ u₁ s₀ ≤ 0 :=
    symm_nonpos_prefix hD3 hnm hui1 hu1_pos le_rfl hi_le_m hi_t0 (htake_all s₀ hs_len_m)
      (hpeel (n - (i₁ + s₀)) (by omega))
  have hQlo : Q_asymp D P₁ i₁ u₁ (s₀ - s₀) ≤ 0 := by
    rw [Nat.sub_self]
    exact symm_nonpos_prefix hD3 hnm hui1 hu1_pos (Nat.zero_le _) (by omega) hi_t0
      (htake_all 0 hs_len0) (hpeel (n - (i₁ + 0)) (by omega))
  have hQhi : Q_asymp D P₁ i₁ u₁ (s₀ + s₀) ≤ (N_binom (D - 2) s₀ : ℤ) := by
    obtain ⟨ht_eq, _, _⟩ := hgt_hi (by omega : s₀ < s₀ + s₀)
    have ht_eq' : t₀ - (n - (i₁ + (s₀ + s₀))) = s₀ := by
      have hsub : (s₀ + s₀) - s₀ = s₀ := by omega
      exact ht_eq.trans hsub
    have htake_hi := htake_all (s₀ + s₀) hs_len_hi
    have hpeel_hi := hpeel (n - (i₁ + (s₀ + s₀))) (by omega)
    rw [hm_hi, htake_hi, hi_hi, hu_hi, ht_eq'] at hpeel_hi
    have htail_eq := lower_tail_term_eq hD3 hu1_pos (by omega : u₁ ≤ i₁) (by omega) (by omega) P₁
      hpeel_hi
    have hdiff_nn : (0 : ℚ) ≤ (N_binom (D - 2) s₀ : ℚ) - (Q_asymp D P₁ i₁ u₁ (s₀ + s₀) : ℚ) := by
      rw [htail_eq]
      positivity
    have hq_le : (Q_asymp D P₁ i₁ u₁ (s₀ + s₀) : ℚ) ≤ (N_binom (D - 2) s₀ : ℚ) := by linarith
    exact_mod_cast hq_le
  have hsumQ_nonpos : ∑ s ∈ Finset.Icc (s₀ - s₀) (s₀ + s₀), Q_asymp D P₁ i₁ u₁ s ≤ 0 := by
    rcases hD34 with rfl | rfl
    · exact symm_quad_D3_sum_le_zero P₁ i₁ u₁ s₀ s₀ le_rfl (by omega) hQ0 hQlo hQhi
    · exact symm_cubic_D4_sum_le_zero P₁ i₁ u₁ s₀ s₀ le_rfl hs5 hQ0 hQlo hQhi
  rw [Nat.sub_self, show s₀ + s₀ = 2 * s₀ by omega] at hsumQ_nonpos
  have hdecomp := symm_sum_decomp hD3 hK hk_le ht_le_k hk_sub_le h16 hi₁_lo hi₁_hi hnm hpeel
    hex_sum htake_all
  have hsumQ' : ∑ s ∈ Finset.Icc 0 (2 * (n - t₀ - i₁)),
      Q_asymp D (w.take ((w.length - n) + i₁)) i₁ (i₁ - (n - k₀)) s ≤ 0 := hsumQ_nonpos
  have hNs₀_le : N_binom (D - 1) s₀ ≤ wordDeficit D w := by
    have hns_z : (N_binom (D - 1) (n - t₀ - i₁) : ℤ) ≤ (wordDeficit D w : ℤ) := by
      linarith only [hsumQ', hdecomp]
    exact_mod_cast hns_z
  exact le_trans (N_binom_mono (D - 1) ht_s₀) hNs₀_le

theorem twoTerm_symm_lower {D K n k₀ t₀ : ℕ} (hD34 : D = 3 ∨ D = 4) (hK : 16 ≤ K)
    (hk_le : k₀ ≤ n - 1) (ht_le_k : t₀ ≤ k₀ - t₀) (hk_sub_le : k₀ - t₀ ≤ t₀ + 1)
    (hn_le_5t : n ≤ 5 * t₀) (ht_thresh : symm_n_thresh D K ≤ t₀)
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = twoTermTarget D n k₀ t₀) :
    N_binom (D - 1) (t₀ - t₀ / K) ≤ wordDeficit D w := by
  by_cases hwd : wordDeficit D w < N_binom (D - 1) t₀
  · have hD3 : 3 ≤ D := by omega
    have hD4 : D ≤ 4 := by omega
    have h16 : 16 * K ≤ t₀ := le_trans (by dsimp [symm_n_thresh]; omega) ht_thresh
    obtain ⟨hnm, hpeel, hex_sum⟩ :=
      aligned_twoTerm_excess_le hD3 (by omega : k₀ + 1 ≤ n) (by omega : t₀ ≤ k₀) hw hx
    obtain ⟨i₁, hi₁_lo, hi₁_hi, htake_all⟩ :=
      symm_window_suffix_ones hD3 hD4 hK hk_le ht_le_k hk_sub_le hn_le_5t ht_thresh hw hx hwd
    exact symm_core_lower hD34 hK hk_le ht_le_k hk_sub_le h16 hi₁_lo hi₁_hi hnm hpeel
      (le_trans (Nat.le_add_left _ (w.length - n)) hex_sum) htake_all
  · push_neg at hwd
    exact le_trans (N_binom_mono (D - 1) (Nat.sub_le t₀ _)) hwd

theorem twoTerm_symm_delta_bounds {D K n k₀ t₀ : ℕ} (hD34 : D = 3 ∨ D = 4) (hK : 16 ≤ K)
    (hkD : D + 1 ≤ k₀) (hk_le : k₀ ≤ n - 1) (ht_le_k : t₀ ≤ k₀ - t₀)
    (hk_sub_le : k₀ - t₀ ≤ t₀ + 1) (hn_le_5t : n ≤ 5 * t₀) (ht_thresh : symm_n_thresh D K ≤ t₀) :
    N_binom (D - 1) (t₀ - t₀ / K) ≤ delta_nest D (twoTermTarget D n k₀ t₀) ∧
      delta_nest D (twoTermTarget D n k₀ t₀) ≤
        N_binom (D - 1) t₀ + N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n := by
  have hD3 : 3 ≤ D := by omega
  have h16 : 16 * K ≤ t₀ := le_trans (by dsimp [symm_n_thresh]; omega) ht_thresh
  have hn : D + 2 ≤ n := by omega
  have htk : t₀ + 1 ≤ k₀ := by omega
  obtain ⟨w0, hw0, hx0, hD1_w0⟩ := W_twoTerm_upper hD3 hn hkD htk hk_le
  have hup : delta_nest D (twoTermTarget D n k₀ t₀) ≤
      N_binom (D - 1) t₀ + N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n := by
    have hD1' : hD1 D w0 ≤ Macaulay.Phi D (twoTermTarget D n k₀ t₀) +
        (N_binom (D - 1) t₀ + N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n) := by
      omega
    exact delta_nest_le_of_word hw0 hx0 hD1'
  have hlo : N_binom (D - 1) (t₀ - t₀ / K) ≤ delta_nest D (twoTermTarget D n k₀ t₀) := by
    refine le_delta_nest_of_forall ⟨w0, hw0, hx0⟩ fun w hw hx => ?_
    have hwd := twoTerm_symm_lower hD34 hK hk_le ht_le_k hk_sub_le hn_le_5t ht_thresh hw hx
    have hphi := hx ▸ Phi_hD_le_hD1 (by omega) hw
    dsimp [wordDeficit] at hwd
    rw [hx] at hwd
    omega
  exact ⟨hlo, hup⟩

/-- `z_n` at `D = 3`: `N_3(n) - N_2(n/2) - N_1(n/4)`. -/
def z3_seq (n : ℕ) : ℕ := twoTermTarget 3 n (n / 2) (n / 4)

/-- `z_n` at `D = 4`: `N_4(n) - N_3(n/2) - N_2(n/4)`. -/
def z4_seq (n : ℕ) : ℕ := twoTermTarget 4 n (n / 2) (n / 4)

/-- `\tilde{z}_n` at `D = 4`: `N_4(n) - N_3(n - 1) - N_2((n - 1) / 2)`. -/
def tilde_z4_seq (n : ℕ) : ℕ := twoTermTarget 4 n (n - 1) ((n - 1) / 2)

private theorem nat_choose_one_ge (ε : ℚ) (hε : 0 < ε) (N0 : ℕ) :
    ∃ N : ℕ, N0 ≤ N ∧ 1 ≤ (N : ℚ) * ε := by
  obtain ⟨N', hN'⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N0 N', le_max_left _ _, ?_⟩
  have hN_gt : 1 / ε < ((max N0 N' : ℕ) : ℚ) :=
    lt_of_lt_of_le hN' (by exact_mod_cast le_max_right N0 N')
  have h_mul : 1 < ((max N0 N' : ℕ) : ℚ) * ε := (div_lt_iff₀ hε).mp hN_gt
  linarith

private theorem limit_D3_N2_lower (K n : ℕ) (hK : 1 ≤ K) (hn4 : 4 ≤ n) :
    ((K - 1 : ℕ) : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 / (32 * (K : ℚ) ^ 2) ≤
      (N_binom 2 (n / 4 - n / 4 / K) : ℚ) / (n : ℚ) ^ 2 := by
  set t := n / 4
  set L := t - t / K
  have hKL : (K - 1) * t ≤ K * L := by
    have hdiv := Nat.mul_div_le t K
    have hK_mul : K * L = K * t - K * (t / K) := by
      dsimp [L]
      rw [Nat.mul_sub_left_distrib]
    have hKm1 : (K - 1) * t = K * t - t := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hn_t : n - 3 ≤ 4 * t := by omega
  have h4KL : (K - 1) * (n - 3) ≤ 4 * K * L := by
    calc
      (K - 1) * (n - 3) ≤ (K - 1) * (4 * t) := Nat.mul_le_mul_left _ hn_t
      _ = 4 * ((K - 1) * t) := by ring
      _ ≤ 4 * (K * L) := Nat.mul_le_mul_left 4 hKL
      _ = 4 * K * L := by ring
  have hN2 : L ^ 2 ≤ 2 * N_binom 2 L := by
    have h := asymp_N_binom_two_mul L
    nlinarith
  have hpow : (K - 1) ^ 2 * (n - 3) ^ 2 ≤ 32 * K ^ 2 * N_binom 2 L := by
    have h1 := Nat.pow_le_pow_left h4KL 2
    rw [mul_pow, mul_pow] at h1
    calc
      (K - 1) ^ 2 * (n - 3) ^ 2 ≤ 16 * K ^ 2 * L ^ 2 := by linarith
      _ ≤ 16 * K ^ 2 * (2 * N_binom 2 L) := Nat.mul_le_mul_left _ hN2
      _ = 32 * K ^ 2 * N_binom 2 L := by ring
  have hpow_q : ((K - 1 : ℕ) : ℚ) ^ 2 * ((n - 3 : ℕ) : ℚ) ^ 2 ≤
      32 * (K : ℚ) ^ 2 * (N_binom 2 L : ℚ) := by
    exact_mod_cast hpow
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hsub_n : (n : ℚ) * (1 - 4 / (n : ℚ)) ≤ ((n - 3 : ℕ) : ℚ) := by
    have hsub_q : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
      exact_mod_cast Int.ofNat_sub (by omega : 3 ≤ n)
    rw [hsub_q, mul_sub, mul_one, mul_div_cancel₀ _ hn_pos.ne']
    linarith
  have h1m_nn : 0 ≤ 1 - 4 / (n : ℚ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hn4
  have hsq_n : (n : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 ≤ ((n - 3 : ℕ) : ℚ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hn_pos.le h1m_nn) hsub_n 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    ((K - 1 : ℕ) : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 * (n : ℚ) ^ 2
        = ((K - 1 : ℕ) : ℚ) ^ 2 * ((n : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2) := by ring
    _ ≤ ((K - 1 : ℕ) : ℚ) ^ 2 * ((n - 3 : ℕ) : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_n (by positivity)
    _ ≤ 32 * (K : ℚ) ^ 2 * (N_binom 2 L : ℚ) := hpow_q
    _ = (N_binom 2 L : ℚ) * (32 * (K : ℚ) ^ 2) := by ring

private theorem limit_D3_N2_upper (n C_up : ℕ) (h1 : 1 ≤ n) :
    ((N_binom 2 (n / 4) + C_up * n : ℕ) : ℚ) / (n : ℚ) ^ 2 ≤
      1 / 32 + ((4 + 32 * C_up : ℕ) : ℚ) / (32 * (n : ℚ)) := by
  have h2N : 2 * N_binom 2 (n / 4) = (n / 4) * (n / 4 + 1) := asymp_N_binom_two_mul _
  have h4div : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  have h32 : 32 * N_binom 2 (n / 4) ≤ n * (n + 4) := by
    calc
      32 * N_binom 2 (n / 4) = 16 * (2 * N_binom 2 (n / 4)) := by ring
      _ = (4 * (n / 4)) * (4 * (n / 4) + 4) := by rw [h2N]; ring
      _ ≤ n * (n + 4) := Nat.mul_le_mul h4div (by omega)
  have hall : 32 * (N_binom 2 (n / 4) + C_up * n) ≤ n ^ 2 + (4 + 32 * C_up) * n := by
    nlinarith
  have hall_q : 32 * ((N_binom 2 (n / 4) + C_up * n : ℕ) : ℚ) ≤
      (n : ℚ) ^ 2 + ((4 + 32 * C_up : ℕ) : ℚ) * (n : ℚ) := by
    exact_mod_cast hall
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast h1
  rw [div_add_div _ _ (by norm_num) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem limit_D4_N3_lower (a K n : ℕ) (ha : 1 ≤ a) (hK : 1 ≤ K) (hna : a ≤ n)
    (t : ℕ) (ht_lb : n - a ≤ a * t) :
    ((K - 1 : ℕ) : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 / (6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3) ≤
      (N_binom 3 (t - t / K) : ℚ) / (n : ℚ) ^ 3 := by
  set L := t - t / K
  have hKL : (K - 1) * t ≤ K * L := by
    have hdiv := Nat.mul_div_le t K
    have hK_mul : K * L = K * t - K * (t / K) := by
      dsimp [L]
      rw [Nat.mul_sub_left_distrib]
    have hKm1 : (K - 1) * t = K * t - t := by
      rw [Nat.sub_mul, one_mul]
    omega
  have haKL : (K - 1) * (n - a) ≤ a * K * L := by
    calc
      (K - 1) * (n - a) ≤ (K - 1) * (a * t) := Nat.mul_le_mul_left _ ht_lb
      _ = a * ((K - 1) * t) := by ring
      _ ≤ a * (K * L) := Nat.mul_le_mul_left a hKL
      _ = a * K * L := by ring
  have hN3 : L ^ 3 ≤ 6 * N_binom 3 L := by
    have h := asymp_N_binom_three_mul L
    nlinarith
  have hpow : (K - 1) ^ 3 * (n - a) ^ 3 ≤ 6 * a ^ 3 * K ^ 3 * N_binom 3 L := by
    have h1 := Nat.pow_le_pow_left haKL 3
    rw [mul_pow, mul_pow] at h1
    calc
      (K - 1) ^ 3 * (n - a) ^ 3 ≤ a ^ 3 * K ^ 3 * L ^ 3 := by linarith
      _ ≤ a ^ 3 * K ^ 3 * (6 * N_binom 3 L) := Nat.mul_le_mul_left _ hN3
      _ = 6 * a ^ 3 * K ^ 3 * N_binom 3 L := by ring
  have hpow_q : ((K - 1 : ℕ) : ℚ) ^ 3 * ((n - a : ℕ) : ℚ) ^ 3 ≤
      6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3 * (N_binom 3 L : ℚ) := by
    exact_mod_cast hpow
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast lt_of_lt_of_le ha hna
  have hsub_n : (n : ℚ) * (1 - (a : ℚ) / (n : ℚ)) = ((n - a : ℕ) : ℚ) := by
    have hsub_q : ((n - a : ℕ) : ℚ) = (n : ℚ) - (a : ℚ) := by exact_mod_cast Int.ofNat_sub hna
    rw [hsub_q, mul_sub, mul_one, mul_div_cancel₀ _ hn_pos.ne']
  have h1m_nn : 0 ≤ 1 - (a : ℚ) / (n : ℚ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hna
  have hsq_n : (n : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 = ((n - a : ℕ) : ℚ) ^ 3 := by
    rw [← mul_pow, hsub_n]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    ((K - 1 : ℕ) : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 * (n : ℚ) ^ 3
        = ((K - 1 : ℕ) : ℚ) ^ 3 * ((n : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3) := by ring
    _ = ((K - 1 : ℕ) : ℚ) ^ 3 * ((n - a : ℕ) : ℚ) ^ 3 := by rw [hsq_n]
    _ ≤ 6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3 * (N_binom 3 L : ℚ) := hpow_q
    _ = (N_binom 3 L : ℚ) * (6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3) := by ring

private theorem limit_D4_N3_upper (a t n C_up : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (hat : a * t ≤ n) :
    ((N_binom 3 t + C_up * n : ℕ) : ℚ) / (n : ℚ) ^ 3 ≤
      1 / (6 * (a : ℚ) ^ 3) +
        ((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) / (6 * (a : ℚ) ^ 3 * (n : ℚ)) := by
  have h3N : 6 * N_binom 3 t = t * (t + 1) * (t + 2) := asymp_N_binom_three_mul t
  have h6a : 6 * a ^ 3 * N_binom 3 t ≤ n * (n + a) * (n + 2 * a) := by
    calc
      6 * a ^ 3 * N_binom 3 t = a ^ 3 * (6 * N_binom 3 t) := by ring
      _ = (a * t) * (a * t + a) * (a * t + 2 * a) := by rw [h3N]; ring
      _ ≤ n * (n + a) * (n + 2 * a) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul hat (by omega)) (by omega)
  have hn_sq : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
  have hall : 6 * a ^ 3 * (N_binom 3 t + C_up * n) ≤
      n ^ 3 + (3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up) * n ^ 2 := by
    have hmul : n * (n + a) * (n + 2 * a) = n ^ 3 + 3 * a * n ^ 2 + 2 * a ^ 2 * n := by ring
    have h2 : 2 * a ^ 2 * n ≤ 2 * a ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ hn_sq
    have h3 : 6 * a ^ 3 * C_up * n ≤ 6 * a ^ 3 * C_up * n ^ 2 := Nat.mul_le_mul_left _ hn_sq
    linarith
  have hall_q : 6 * (a : ℚ) ^ 3 * ((N_binom 3 t + C_up * n : ℕ) : ℚ) ≤
      (n : ℚ) ^ 3 + ((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) * (n : ℚ) ^ 2 := by
    exact_mod_cast hall
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hgoal_mul : ((N_binom 3 t + C_up * n : ℕ) : ℚ) ≤
      ((n : ℚ) ^ 3 + ((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) * (n : ℚ) ^ 2) /
        (6 * (a : ℚ) ^ 3) := by
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < 6 * (a : ℚ) ^ 3)]
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < (n : ℚ) ^ 3)]
  have hnz : (n : ℚ) / (n : ℚ) = 1 := div_self hn_pos.ne'
  calc
    ((N_binom 3 t + C_up * n : ℕ) : ℚ)
        ≤ ((n : ℚ) ^ 3 + ((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) * (n : ℚ) ^ 2) /
            (6 * (a : ℚ) ^ 3) := hgoal_mul
    _ = (1 / (6 * (a : ℚ) ^ 3)) * (n : ℚ) ^ 3 +
          (((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) / (6 * (a : ℚ) ^ 3)) *
            (n : ℚ) ^ 2 * 1 := by ring
    _ = (1 / (6 * (a : ℚ) ^ 3)) * (n : ℚ) ^ 3 +
          (((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) / (6 * (a : ℚ) ^ 3)) *
            (n : ℚ) ^ 2 * ((n : ℚ) / (n : ℚ)) := by rw [hnz]
    _ = (1 / (6 * (a : ℚ) ^ 3) +
          ((3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up : ℕ) : ℚ) / (6 * (a : ℚ) ^ 3 * (n : ℚ))) *
          (n : ℚ) ^ 3 := by ring

private theorem limit_D3_eps_bounds (K n C_up : ℕ) (ε : ℚ) (hK : 16 ≤ K) (hn : 200 ≤ n)
    (hε : 0 < ε) (hKε : 1 ≤ (K : ℚ) * (ε / 2)) (hn1ε : 1 ≤ (n : ℚ) * (ε / 2))
    (hn2ε : 1 ≤ (n : ℚ) * (ε / ((4 + 32 * C_up : ℕ) : ℚ))) :
    1 / 32 - ε ≤ ((K - 1 : ℕ) : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 / (32 * (K : ℚ) ^ 2) ∧
      ((4 + 32 * C_up : ℕ) : ℚ) / (32 * (n : ℚ)) ≤ ε := by
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hK_q : 1 - 2 / (K : ℚ) ≤ ((K - 1 : ℕ) : ℚ) ^ 2 / (K : ℚ) ^ 2 := by
    have hsub : ((K - 1 : ℕ) : ℚ) = (K : ℚ) - 1 := by
      exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ K)
    rw [hsub, le_div_iff₀ (by positivity)]
    have hid : (1 - 2 / (K : ℚ)) * (K : ℚ) ^ 2 = (K : ℚ) ^ 2 - 2 * (K : ℚ) := by
      field_simp [hK_pos.ne']
    have hexp : ((K : ℚ) - 1) ^ 2 = (K : ℚ) ^ 2 - 2 * (K : ℚ) + 1 := by ring
    linarith
  have hn_q : 1 - 8 / (n : ℚ) ≤ (1 - 4 / (n : ℚ)) ^ 2 := by
    have hsq : (1 - 4 / (n : ℚ)) ^ 2 = 1 - 8 / (n : ℚ) + (4 / (n : ℚ)) ^ 2 := by ring
    have h16_q : 0 ≤ (4 / (n : ℚ)) ^ 2 := by positivity
    linarith
  have hK_16 : 1 / (16 * (K : ℚ)) ≤ ε / 2 := by
    have h2K : 1 / (K : ℚ) ≤ ε / 2 := by
      rw [div_le_iff₀ hK_pos, mul_comm]
      exact hKε
    have h16_eq : 1 / (16 * (K : ℚ)) = (1 / 16 : ℚ) * (1 / (K : ℚ)) := by ring
    have hpos : 0 ≤ 1 / (K : ℚ) := by positivity
    linarith
  have hn_4 : 1 / (4 * (n : ℚ)) ≤ ε / 2 := by
    have h2n : 1 / (n : ℚ) ≤ ε / 2 := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact hn1ε
    have h4_eq : 1 / (4 * (n : ℚ)) = (1 / 4 : ℚ) * (1 / (n : ℚ)) := by ring
    have hpos : 0 ≤ 1 / (n : ℚ) := by positivity
    linarith
  have hprod_ge : 1 - 2 / (K : ℚ) - 8 / (n : ℚ) ≤
      ((K - 1 : ℕ) : ℚ) ^ 2 / (K : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 := by
    have h1 : 0 ≤ 2 / (K : ℚ) := by positivity
    have h2 : 0 ≤ 8 / (n : ℚ) := by positivity
    have hK_le1 : 2 / (K : ℚ) ≤ 1 := by
      rw [div_le_one hK_pos]
      exact_mod_cast (by omega : 2 ≤ K)
    have hn_le1 : 8 / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (by omega : 8 ≤ n)
    have hmul : (1 - 2 / (K : ℚ)) * (1 - 8 / (n : ℚ)) ≤
        ((K - 1 : ℕ) : ℚ) ^ 2 / (K : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 :=
      mul_le_mul hK_q hn_q (by linarith) (by positivity)
    have h_id : 1 - 2 / (K : ℚ) - 8 / (n : ℚ) ≤ (1 - 2 / (K : ℚ)) * (1 - 8 / (n : ℚ)) := by
      nlinarith [mul_nonneg h1 h2]
    exact le_trans h_id hmul
  have hdiv32 : (1 - 2 / (K : ℚ) - 8 / (n : ℚ)) / 32 ≤
      ((K - 1 : ℕ) : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 / (32 * (K : ℚ) ^ 2) := by
    calc
      (1 - 2 / (K : ℚ) - 8 / (n : ℚ)) / 32
          ≤ (((K - 1 : ℕ) : ℚ) ^ 2 / (K : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2) / 32 := by linarith
      _ = ((K - 1 : ℕ) : ℚ) ^ 2 * (1 - 4 / (n : ℚ)) ^ 2 / (32 * (K : ℚ) ^ 2) := by ring
  have hsplit32 : (1 - 2 / (K : ℚ) - 8 / (n : ℚ)) / 32 =
      1 / 32 - 1 / (16 * (K : ℚ)) - 1 / (4 * (n : ℚ)) := by
    ring
  have herr : ((4 + 32 * C_up : ℕ) : ℚ) / (32 * (n : ℚ)) ≤ ε := by
    have hC_pos : (0 : ℚ) < ((4 + 32 * C_up : ℕ) : ℚ) := by positivity
    have h1 : 1 ≤ ((n : ℚ) * ε) / ((4 + 32 * C_up : ℕ) : ℚ) := by
      simpa [mul_div_assoc] using hn2ε
    have h2 : ((4 + 32 * C_up : ℕ) : ℚ) ≤ (n : ℚ) * ε := (one_le_div hC_pos).mp h1
    have h3 : ((4 + 32 * C_up : ℕ) : ℚ) / (n : ℚ) ≤ ε := by
      rw [div_le_iff₀ hn_pos, mul_comm ε]
      exact h2
    have h32_eq : ((4 + 32 * C_up : ℕ) : ℚ) / (32 * (n : ℚ)) =
        (1 / 32 : ℚ) * (((4 + 32 * C_up : ℕ) : ℚ) / (n : ℚ)) := by
      ring
    have hpos : 0 ≤ ((4 + 32 * C_up : ℕ) : ℚ) / (n : ℚ) := by positivity
    linarith
  exact ⟨by linarith, herr⟩

/-- **Exact Limit (`D = 3`, `1 / 32`):**
`delta_3(z_n) / n^2 → 1 / 32` for `z_n = N_3(n) - N_2(n/2) - N_1(n/4)`,
together with the universal word-level lower bound. -/
theorem delta3_z_limit_1_32 :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      |(delta_nest 3 (z3_seq n) : ℚ) / (n : ℚ) ^ 2 - 1 / 32| ≤ ε ∧
      (∀ w : EntryWord, ValidWord 3 w → hD 3 w = z3_seq n →
        1 / 32 - ε ≤ (wordDeficit 3 w : ℚ) / (n : ℚ) ^ 2) := by
  intro ε hε
  let C_up : ℕ := N_binom 2 (N_binom 2 3 + 1) + N_binom 2 3
  obtain ⟨K, hK16, hKε⟩ := nat_choose_one_ge (ε / 2) (by linarith) 16
  obtain ⟨N₁, _hN1_ge, hN1ε⟩ := nat_choose_one_ge (ε / 2) (by linarith) 16
  obtain ⟨N₂, _hN2_ge, hN2ε⟩ := nat_choose_one_ge (ε / ((4 + 32 * C_up : ℕ) : ℚ))
    (div_pos hε (by positivity)) 16
  let N₀ := max (max (4 * symm_n_thresh 3 K + 4) (max N₁ N₂)) 200
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_thresh : 4 * symm_n_thresh 3 K + 4 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : N₁ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hn2 : N₂ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hlo, hup⟩ := twoTerm_symm_delta_bounds (D := 3) (K := K) (n := n) (k₀ := n / 2)
    (t₀ := n / 4) (Or.inl rfl) hK16 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hn1_mul : 1 ≤ (n : ℚ) * (ε / 2) := le_trans hN1ε
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) (by linarith))
  have hn2_mul : 1 ≤ (n : ℚ) * (ε / ((4 + 32 * C_up : ℕ) : ℚ)) := le_trans hN2ε
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn2) (by positivity))
  obtain ⟨heps_lo, heps_hi⟩ := limit_D3_eps_bounds K n C_up ε hK16 hn200 hε hKε hn1_mul hn2_mul
  have hlo_q : 1 / 32 - ε ≤ (N_binom 2 (n / 4 - n / 4 / K) : ℚ) / (n : ℚ) ^ 2 :=
    le_trans heps_lo (limit_D3_N2_lower K n (by omega) (by omega))
  have hup_q : (delta_nest 3 (z3_seq n) : ℚ) / (n : ℚ) ^ 2 ≤ 1 / 32 + ε := by
    have hup' : delta_nest 3 (z3_seq n) ≤ N_binom 2 (n / 4) + C_up * n := by
      have h1 : N_binom 2 (N_binom 2 3 + 1) ≤ N_binom 2 (N_binom 2 3 + 1) * n :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h32 : (3 : ℕ) - 1 = 2 := rfl
      rw [h32] at hup
      dsimp [C_up, z3_seq]
      rw [Nat.add_mul]
      omega
    have hup_div : (delta_nest 3 (z3_seq n) : ℚ) / (n : ℚ) ^ 2 ≤
        ((N_binom 2 (n / 4) + C_up * n : ℕ) : ℚ) / (n : ℚ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hup') (by positivity)
    have hlu := limit_D3_N2_upper n C_up (by omega)
    linarith
  have hdel_lo : 1 / 32 - ε ≤ (delta_nest 3 (z3_seq n) : ℚ) / (n : ℚ) ^ 2 := by
    have h1 : (N_binom 2 (n / 4 - n / 4 / K) : ℚ) / (n : ℚ) ^ 2 ≤
        (delta_nest 3 (z3_seq n) : ℚ) / (n : ℚ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
    linarith
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun w hw hx => ?_⟩
  have hwd := twoTerm_symm_lower (D := 3) (K := K) (n := n) (k₀ := n / 2) (t₀ := n / 4)
    (Or.inl rfl) hK16 (by omega) (by omega) (by omega) (by omega) (by omega) hw hx
  have h1 : (N_binom 2 (n / 4 - n / 4 / K) : ℚ) / (n : ℚ) ^ 2 ≤
      (wordDeficit 3 w : ℚ) / (n : ℚ) ^ 2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hwd) (by positivity)
  linarith

private theorem limit_D4_eps_bounds (a K n C_num : ℕ) (ε : ℚ) (ha : 1 ≤ a) (ha4 : a ≤ 4)
    (hK : 16 ≤ K) (hn : 200 ≤ n) (hε : 0 < ε) (hC_pos : 0 < C_num)
    (hKε : 1 ≤ (K : ℚ) * (ε / 2)) (hn1ε : 1 ≤ (n : ℚ) * (ε / 2))
    (hn2ε : 1 ≤ (n : ℚ) * (ε / (C_num : ℚ))) :
    1 / (6 * (a : ℚ) ^ 3) - ε ≤
        ((K - 1 : ℕ) : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 /
          (6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3) ∧
      (C_num : ℚ) / (6 * (a : ℚ) ^ 3 * (n : ℚ)) ≤ ε := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have ha_ge1_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have ha2_ge1 : (1 : ℚ) ≤ (a : ℚ) ^ 2 := one_le_pow₀ ha_ge1_q
  have ha3_ge1 : (1 : ℚ) ≤ (a : ℚ) ^ 3 := one_le_pow₀ ha_ge1_q
  have hK_q : 1 - 3 / (K : ℚ) ≤ ((K - 1 : ℕ) : ℚ) ^ 3 / (K : ℚ) ^ 3 := by
    have hsub : ((K - 1 : ℕ) : ℚ) = (K : ℚ) - 1 := by
      exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ K)
    rw [hsub, le_div_iff₀ (by positivity)]
    have hid : (1 - 3 / (K : ℚ)) * (K : ℚ) ^ 3 = (K : ℚ) ^ 3 - 3 * (K : ℚ) ^ 2 := by
      field_simp [hK_pos.ne']
    have hexp : ((K : ℚ) - 1) ^ 3 = (K : ℚ) ^ 3 - 3 * (K : ℚ) ^ 2 + 3 * (K : ℚ) - 1 := by ring
    have hK1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : 1 ≤ K)
    linarith
  have hn_q : 1 - 3 * (a : ℚ) / (n : ℚ) ≤ (1 - (a : ℚ) / (n : ℚ)) ^ 3 := by
    have hu_le1 : (a : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (by omega : a ≤ n)
    have h3u_nn : 0 ≤ (3 - (a : ℚ) / (n : ℚ)) * ((a : ℚ) / (n : ℚ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hid : (1 - (a : ℚ) / (n : ℚ)) ^ 3 - (1 - 3 * (a : ℚ) / (n : ℚ)) =
        (3 - (a : ℚ) / (n : ℚ)) * ((a : ℚ) / (n : ℚ)) ^ 2 := by ring
    linarith
  have hprod_ge : 1 - 3 / (K : ℚ) - 3 * (a : ℚ) / (n : ℚ) ≤
      ((K - 1 : ℕ) : ℚ) ^ 3 / (K : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 := by
    have hK_le1 : 3 / (K : ℚ) ≤ 1 := by
      rw [div_le_one hK_pos]
      exact_mod_cast (by omega : 3 ≤ K)
    have hn_le1 : 3 * (a : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (by omega : 3 * a ≤ n)
    have hmul := mul_le_mul hK_q hn_q (by linarith) (by positivity)
    have h1 : 0 ≤ 3 / (K : ℚ) := by positivity
    have h2 : 0 ≤ 3 * (a : ℚ) / (n : ℚ) := by positivity
    nlinarith [mul_nonneg h1 h2]
  have hK_err : 3 / (K : ℚ) / (6 * (a : ℚ) ^ 3) ≤ ε / 2 := by
    have h2K : 1 / (K : ℚ) ≤ ε / 2 := by
      rw [div_le_iff₀ hK_pos, mul_comm]
      exact hKε
    have h2a : 3 / (K : ℚ) / (6 * (a : ℚ) ^ 3) ≤ 1 / (2 * (K : ℚ)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left ha3_ge1 (by positivity : (0 : ℚ) ≤ 6 * (K : ℚ))
      linarith
    have hhalfK : 1 / (2 * (K : ℚ)) = (1 / 2 : ℚ) * (1 / (K : ℚ)) := by ring
    have hpos : 0 ≤ 1 / (K : ℚ) := by positivity
    linarith
  have hn_err : 3 * (a : ℚ) / (n : ℚ) / (6 * (a : ℚ) ^ 3) ≤ ε / 2 := by
    have h2n : 1 / (n : ℚ) ≤ ε / 2 := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact hn1ε
    have ha_le_a3 : (a : ℚ) ≤ (a : ℚ) ^ 3 := by
      calc
        (a : ℚ) = (a : ℚ) * 1 := (mul_one _).symm
        _ ≤ (a : ℚ) * (a : ℚ) ^ 2 := mul_le_mul_of_nonneg_left ha2_ge1 ha_pos.le
        _ = (a : ℚ) ^ 3 := by ring
    have h2a : 3 * (a : ℚ) / (n : ℚ) / (6 * (a : ℚ) ^ 3) ≤ 1 / (2 * (n : ℚ)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left ha_le_a3 (by positivity : (0 : ℚ) ≤ 6 * (n : ℚ))
      linarith
    have hhalfn : 1 / (2 * (n : ℚ)) = (1 / 2 : ℚ) * (1 / (n : ℚ)) := by ring
    have hpos : 0 ≤ 1 / (n : ℚ) := by positivity
    linarith
  have hdiv_ge : (1 - 3 / (K : ℚ) - 3 * (a : ℚ) / (n : ℚ)) / (6 * (a : ℚ) ^ 3) ≤
      ((K - 1 : ℕ) : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 /
        (6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3) := by
    calc
      (1 - 3 / (K : ℚ) - 3 * (a : ℚ) / (n : ℚ)) / (6 * (a : ℚ) ^ 3)
          ≤ (((K - 1 : ℕ) : ℚ) ^ 3 / (K : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3) /
              (6 * (a : ℚ) ^ 3) :=
            div_le_div_of_nonneg_right hprod_ge (by positivity)
      _ = ((K - 1 : ℕ) : ℚ) ^ 3 * (1 - (a : ℚ) / (n : ℚ)) ^ 3 /
            (6 * (a : ℚ) ^ 3 * (K : ℚ) ^ 3) := by ring
  have hsplit : (1 - 3 / (K : ℚ) - 3 * (a : ℚ) / (n : ℚ)) / (6 * (a : ℚ) ^ 3) =
      1 / (6 * (a : ℚ) ^ 3) - 3 / (K : ℚ) / (6 * (a : ℚ) ^ 3) -
        3 * (a : ℚ) / (n : ℚ) / (6 * (a : ℚ) ^ 3) := by ring
  have herr : (C_num : ℚ) / (6 * (a : ℚ) ^ 3 * (n : ℚ)) ≤ ε := by
    have hC_pos_q : (0 : ℚ) < (C_num : ℚ) := by exact_mod_cast hC_pos
    have h1 : 1 ≤ ((n : ℚ) * ε) / (C_num : ℚ) := by
      simpa [mul_div_assoc] using hn2ε
    have h2 : (C_num : ℚ) ≤ (n : ℚ) * ε := (one_le_div hC_pos_q).mp h1
    have h3 : (C_num : ℚ) / (n : ℚ) ≤ ε := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact h2
    have h4 : (C_num : ℚ) / (6 * (a : ℚ) ^ 3 * (n : ℚ)) ≤ (C_num : ℚ) / (n : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [ha3_ge1] : (1 : ℚ) ≤ 6 * (a : ℚ) ^ 3)
        (by positivity : (0 : ℚ) ≤ (C_num : ℚ) * (n : ℚ))
      linarith
    exact le_trans h4 h3
  exact ⟨by linarith, herr⟩

private theorem limit_D4_sandwich (a : ℕ) (ha : 1 ≤ a) (ha4 : a ≤ 4)
    (k_fn t_fn : ℕ → ℕ)
    (hkD : ∀ n, 200 ≤ n → 5 ≤ k_fn n)
    (hk_le : ∀ n, 200 ≤ n → k_fn n ≤ n - 1)
    (ht_le_k : ∀ n, 200 ≤ n → t_fn n ≤ k_fn n - t_fn n)
    (hk_sub_le : ∀ n, 200 ≤ n → k_fn n - t_fn n ≤ t_fn n + 1)
    (hn_le_5t : ∀ n, 200 ≤ n → n ≤ 5 * t_fn n)
    (hat_ub : ∀ n, 200 ≤ n → a * t_fn n ≤ n)
    (hat_lb : ∀ n, 200 ≤ n → n - a ≤ a * t_fn n)
    (ht_ge_div4 : ∀ n, 200 ≤ n → n / 4 - 1 ≤ t_fn n) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      |(delta_nest 4 (twoTermTarget 4 n (k_fn n) (t_fn n)) : ℚ) / (n : ℚ) ^ 3 -
          1 / (6 * (a : ℚ) ^ 3)| ≤ ε ∧
      (∀ w : EntryWord, ValidWord 4 w → hD 4 w = twoTermTarget 4 n (k_fn n) (t_fn n) →
        1 / (6 * (a : ℚ) ^ 3) - ε ≤ (wordDeficit 4 w : ℚ) / (n : ℚ) ^ 3) := by
  intro ε hε
  let C_up : ℕ := N_binom 2 (N_binom 3 4 + 1) + N_binom 3 4
  let C_num : ℕ := 3 * a + 2 * a ^ 2 + 6 * a ^ 3 * C_up
  have hC_num_pos : 0 < C_num := by
    dsimp [C_num]
    have h3a : 3 ≤ 3 * a := by omega
    omega
  obtain ⟨K, hK16, hKε⟩ := nat_choose_one_ge (ε / 2) (by linarith) 16
  obtain ⟨N₁, _hN1_ge, hN1ε⟩ := nat_choose_one_ge (ε / 2) (by linarith) 16
  obtain ⟨N₂, _hN2_ge, hN2ε⟩ := nat_choose_one_ge (ε / (C_num : ℚ))
    (div_pos hε (by exact_mod_cast hC_num_pos)) 16
  let N₀ := max (max (4 * symm_n_thresh 4 K + 4) (max N₁ N₂)) 200
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_thresh : 4 * symm_n_thresh 4 K + 4 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : N₁ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hn2 : N₂ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
  have ht_thresh : symm_n_thresh 4 K ≤ t_fn n := by
    have h4 := ht_ge_div4 n hn200
    omega
  obtain ⟨hlo, hup⟩ := twoTerm_symm_delta_bounds (D := 4) (K := K) (n := n) (k₀ := k_fn n)
    (t₀ := t_fn n) (Or.inr rfl) hK16 (hkD n hn200) (hk_le n hn200) (ht_le_k n hn200)
    (hk_sub_le n hn200) (hn_le_5t n hn200) ht_thresh
  have hn1_mul : 1 ≤ (n : ℚ) * (ε / 2) := le_trans hN1ε
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) (by linarith))
  have hn2_mul : 1 ≤ (n : ℚ) * (ε / (C_num : ℚ)) := le_trans hN2ε
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn2) (by positivity))
  obtain ⟨heps_lo, heps_hi⟩ := limit_D4_eps_bounds a K n C_num ε ha ha4 hK16 hn200 hε
    hC_num_pos hKε hn1_mul hn2_mul
  have hlo_q : 1 / (6 * (a : ℚ) ^ 3) - ε ≤
      (N_binom 3 (t_fn n - t_fn n / K) : ℚ) / (n : ℚ) ^ 3 :=
    le_trans heps_lo
      (limit_D4_N3_lower a K n ha (by omega) (by omega) (t_fn n) (hat_lb n hn200))
  have hup_q : (delta_nest 4 (twoTermTarget 4 n (k_fn n) (t_fn n)) : ℚ) / (n : ℚ) ^ 3 ≤
      1 / (6 * (a : ℚ) ^ 3) + ε := by
    have hup' : delta_nest 4 (twoTermTarget 4 n (k_fn n) (t_fn n)) ≤
        N_binom 3 (t_fn n) + C_up * n := by
      have h1 : N_binom 2 (N_binom 3 4 + 1) ≤ N_binom 2 (N_binom 3 4 + 1) * n :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h43 : (4 : ℕ) - 1 = 3 := rfl
      rw [h43] at hup
      dsimp [C_up]
      rw [Nat.add_mul]
      omega
    have hup_div : (delta_nest 4 (twoTermTarget 4 n (k_fn n) (t_fn n)) : ℚ) / (n : ℚ) ^ 3 ≤
        ((N_binom 3 (t_fn n) + C_up * n : ℕ) : ℚ) / (n : ℚ) ^ 3 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hup') (by positivity)
    have hlu := limit_D4_N3_upper a (t_fn n) n C_up ha (by omega) (hat_ub n hn200)
    change ((N_binom 3 (t_fn n) + C_up * n : ℕ) : ℚ) / (n : ℚ) ^ 3 ≤
        1 / (6 * (a : ℚ) ^ 3) + (C_num : ℚ) / (6 * (a : ℚ) ^ 3 * (n : ℚ)) at hlu
    linarith
  have hdel_lo : 1 / (6 * (a : ℚ) ^ 3) - ε ≤
      (delta_nest 4 (twoTermTarget 4 n (k_fn n) (t_fn n)) : ℚ) / (n : ℚ) ^ 3 := by
    have h1 : (N_binom 3 (t_fn n - t_fn n / K) : ℚ) / (n : ℚ) ^ 3 ≤
        (delta_nest 4 (twoTermTarget 4 n (k_fn n) (t_fn n)) : ℚ) / (n : ℚ) ^ 3 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
    linarith
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun w hw hx => ?_⟩
  have hwd := twoTerm_symm_lower (D := 4) (K := K) (n := n) (k₀ := k_fn n) (t₀ := t_fn n)
    (Or.inr rfl) hK16 (hk_le n hn200) (ht_le_k n hn200) (hk_sub_le n hn200) (hn_le_5t n hn200)
    ht_thresh hw hx
  have h1 : (N_binom 3 (t_fn n - t_fn n / K) : ℚ) / (n : ℚ) ^ 3 ≤
      (wordDeficit 4 w : ℚ) / (n : ℚ) ^ 3 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hwd) (by positivity)
  linarith

/-- **Exact Limit (`D = 4`, `1 / 384`):**
`delta_4(z_n) / n^3 → 1 / 384` for `z_n = N_4(n) - N_3(n/2) - N_2(n/4)`,
together with the universal word-level lower bound. -/
theorem delta4_z_limit_1_384 :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      |(delta_nest 4 (z4_seq n) : ℚ) / (n : ℚ) ^ 3 - 1 / 384| ≤ ε ∧
      (∀ w : EntryWord, ValidWord 4 w → hD 4 w = z4_seq n →
        1 / 384 - ε ≤ (wordDeficit 4 w : ℚ) / (n : ℚ) ^ 3) := by
  have hlim := limit_D4_sandwich 4 (by omega) (by omega) (fun n => n / 2) (fun n => n / 4)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
  have hval : (6 : ℚ) * (4 : ℚ) ^ 3 = 384 := by norm_num
  simpa [z4_seq, hval] using hlim

/-- **Exact Limit (`D = 4`, `1 / 48`):**
`delta_4(\tilde{z}_n) / n^3 → 1 / 48` for `\tilde{z}_n = N_4(n) - N_3(n - 1) - N_2((n - 1) / 2)`,
together with the universal word-level lower bound. -/
theorem delta4_tilde_z_limit_1_48 :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      |(delta_nest 4 (tilde_z4_seq n) : ℚ) / (n : ℚ) ^ 3 - 1 / 48| ≤ ε ∧
      (∀ w : EntryWord, ValidWord 4 w → hD 4 w = tilde_z4_seq n →
        1 / 48 - ε ≤ (wordDeficit 4 w : ℚ) / (n : ℚ) ^ 3) := by
  have hlim := limit_D4_sandwich 2 (by omega) (by omega) (fun n => n - 1) (fun n => (n - 1) / 2)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
    (fun n hn => by dsimp only; omega) (fun n hn => by dsimp only; omega)
  have hval : (6 : ℚ) * (2 : ℚ) ^ 3 = 48 := by norm_num
  simpa [tilde_z4_seq, hval] using hlim

end OpenProb1Asymp
end CbsLean
