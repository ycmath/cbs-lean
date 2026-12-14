import CbsLean.OpenProb1

/-!
# CBS-O04 Shared Pascal Lemmas, Semantic Matching Bridge, and Higher-`D` `E_D` Band Laws

This module formalizes Parts 1 and 4 of the `CBS-O04` extension in `CbsLean.OpenProb1Bridge`:

* **Part 1 (Shared Pascal Lemmas):** `K_binom`, the unconditional all-ones append identity
  `evalFun_append_replicate_one`, and the exact two-degree deficit formulas `deficit_deg_D` and
  `deficit_deg_D_succ` via `wordDeficit`.
* **Part 4 (Semantic Bridge & Higher-`D` `E_D` Band Cardinalities):**
  - `matchDegrees` deficit preservation for both degree `D` and `D + 1`, strict lift increase at
    a full `(D - 1)`-th Macaulay representation, and the first-failure lemma on `ValidWord`.
  - `matchingRuleEval_iff_exact`: for all `D ≥ 2` and `ValidWord D w`,
    `matchingRuleEval D w = some (evalFun w D) ↔ evalFun w (D + 1) = Macaulay.Phi D (evalFun w D)`.
  - `exact_band_card_eq_suffixRuleParams`: for all `D ≥ 3` and `n ≥ D`, `suffixRuleParams D`
    gives the exact `Finset.card` of `exactBandSet D n`.
  - Concrete band-count theorems `E5_band_card`..`E10_band_card` and `E3`/`E4` consistency.
-/

open Finset
open scoped BigOperators

namespace CbsLean.OpenProb1Bridge

open CbsLean.OpenProb1
open CbsLean.Macaulay hiding Phi Lmax

/-! ### Part 1: Shared Pascal Lemmas & Two-Degree Deficit Formulas -/

/-- Extended multiset binomial coefficient with `K_binom 0 s = 1` even at `s = 0`. -/
def K_binom (a s : ℕ) : ℕ :=
  if a = 0 then 1 else N_binom a s

@[simp] theorem K_binom_zero_left (s : ℕ) : K_binom 0 s = 1 := by
  simp [K_binom]

theorem K_binom_eq_N_binom {a : ℕ} (ha : 1 ≤ a) (s : ℕ) : K_binom a s = N_binom a s := by
  simp [K_binom, Nat.ne_of_gt ha]

@[simp] theorem K_binom_zero_right (a : ℕ) :
    K_binom a 0 = if a = 0 then 1 else 0 := by
  cases a <;> simp [K_binom]

@[simp] theorem K_binom_one_right (a : ℕ) : K_binom a 1 = 1 := by
  cases a <;> simp [K_binom]

theorem K_binom_succ_right (a s : ℕ) :
    K_binom (a + 1) (s + 1) = K_binom (a + 1) s + K_binom a (s + 1) := by
  cases a with
  | zero =>
    simp [K_binom, N_binom_one_left]
  | succ a =>
    simp only [K_binom, Nat.succ_ne_zero, ↓reduceIte]
    exact N_binom_succ_n (by omega : 1 ≤ a + 1)

theorem K_binom_pascal {a s : ℕ} (hs : 1 ≤ s) :
    K_binom (a + 1) s = K_binom (a + 1) (s - 1) + K_binom a s := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simpa using K_binom_succ_right a s'

theorem sum_range_K_binom (d s : ℕ) :
    ∑ j ∈ Finset.range (d + 1), K_binom j s = K_binom d (s + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, K_binom_succ_right, Nat.add_comm]

theorem sum_Icc_K_binom {a d : ℕ} (had : a ≤ d) (s : ℕ) :
    ∑ k ∈ Finset.Icc a d, K_binom (d - k) s = K_binom (d - a) (s + 1) := by
  have hmap : Finset.Icc a d = (Finset.range (d - a + 1)).image (fun j => d - j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨hk1, hk2⟩
      exact ⟨d - k, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hmap, Finset.sum_image]
  · rw [← sum_range_K_binom (d - a) s]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show d - (d - j) = j by omega]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    dsimp only at hxy
    omega

theorem evalFun_append_one (w : EntryWord) (d : ℕ) :
    evalFun (w ++ [1]) d = ∑ a ∈ Finset.range (d + 1), evalFun w a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [evalFun_succ, if_neg (by omega), ih]
    conv_rhs => rw [Finset.sum_range_succ, Nat.add_comm]

/-- Unconditional all-ones append identity for `evalFun`. -/
theorem evalFun_append_replicate_one (w : EntryWord) (s d : ℕ) :
    evalFun (w ++ List.replicate s 1) d =
      ∑ a ∈ Finset.range (d + 1), evalFun w a * K_binom (d - a) s := by
  induction s generalizing d with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, K_binom_zero_right]
    have hsplit : Finset.range (d + 1) = insert d (Finset.range d) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self, Nat.sub_self, if_pos rfl,
      Nat.mul_one]
    have hzero : ∑ a ∈ Finset.range d, evalFun w a * (if d - a = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rw [if_neg (by omega), Nat.mul_zero]
    omega
  | succ s ih =>
    rw [List.replicate_succ', ← List.append_assoc, evalFun_append_one]
    simp_rw [ih]
    have h1 : ∀ k ∈ Finset.range (d + 1),
        ∑ a ∈ Finset.range (k + 1), evalFun w a * K_binom (k - a) s =
          ∑ a ∈ Finset.range (d + 1),
            if a ≤ k then evalFun w a * K_binom (k - a) s else 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hswap :
        ∑ k ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (k + 1), evalFun w a * K_binom (k - a) s =
          ∑ a ∈ Finset.range (d + 1),
            ∑ k ∈ Finset.Icc a d, evalFun w a * K_binom (k - a) s := by
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hswap]
    refine Finset.sum_congr rfl fun a ha => ?_
    have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← Finset.mul_sum]
    congr 1
    have hmap : Finset.Icc a d = (Finset.range (d - a + 1)).image (fun j => a + j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hk1, hk2⟩
        exact ⟨k - a, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hmap, Finset.sum_image]
    · simp_rw [Nat.add_sub_cancel_left]
      exact sum_range_K_binom (d - a) s
    · intro x _ y _ hxy
      dsimp only at hxy
      omega

theorem evalFun_replicate_one_eq_K_binom (n d : ℕ) :
    evalFun (List.replicate n 1) d = K_binom d n := by
  have h := evalFun_append_replicate_one [] n d
  simp only [List.nil_append] at h
  have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 d := by simp
  rw [h, hsplit, Finset.sum_insert hnot, evalFun_zero, Nat.one_mul, Nat.sub_zero]
  have hzero : ∑ a ∈ Finset.Icc 1 d, evalFun [] a * K_binom (d - a) n = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [evalFun_nil, if_neg (by omega), Nat.zero_mul]
  omega

theorem evalFun_append_letter_diff_one (u : EntryWord) {g : ℕ} (hg : 1 ≤ g) (k : ℕ) :
    evalFun (u ++ [g]) k + ∑ a ∈ Finset.Icc 1 (min k (g - 1)), evalFun u (a - 1) =
      evalFun (u ++ [1]) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hkg : k + 1 < g
    · have hmin1 : min (k + 1) (g - 1) = k + 1 := by omega
      have hmin0 : min k (g - 1) = k := by omega
      rw [hmin1]
      rw [hmin0] at ih
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel, evalFun_succ, if_pos hkg]
      have h1 : evalFun (u ++ [1]) (k + 1) = evalFun u (k + 1) + evalFun (u ++ [1]) k := by
        rw [evalFun_succ, if_neg (by omega)]
      suffices h_lt : ∀ m, m < g → evalFun (u ++ [g]) m = evalFun u m by
        rw [h_lt k (by omega)] at ih
        omega
      intro m hm
      induction m with
      | zero => simp
      | succ m _ => rw [evalFun_succ, if_pos hm]
    · have hmin1 : min (k + 1) (g - 1) = g - 1 := by omega
      have hmin0 : min k (g - 1) = g - 1 := by omega
      rw [hmin1]
      rw [hmin0] at ih
      rw [evalFun_succ, if_neg hkg]
      have h1 : evalFun (u ++ [1]) (k + 1) = evalFun u (k + 1) + evalFun (u ++ [1]) k := by
        rw [evalFun_succ, if_neg (by omega)]
      omega

theorem evalFun_append_letter_replicate_one (u : EntryWord) {g : ℕ} (hg : 1 ≤ g)
    (s : ℕ) {d : ℕ} (hgd : g ≤ d) :
    evalFun (u ++ [g] ++ List.replicate s 1) d +
        ∑ a ∈ Finset.Icc 1 (g - 1), evalFun u (a - 1) * K_binom (d - a) (s + 1) =
      evalFun (u ++ List.replicate (s + 1) 1) d := by
  have hrep : u ++ List.replicate (s + 1) 1 = (u ++ [1]) ++ List.replicate s 1 := by
    rw [List.replicate_succ, List.append_assoc, List.singleton_append]
  rw [hrep, evalFun_append_replicate_one, evalFun_append_replicate_one]
  have hsum_eq :
      ∑ k ∈ Finset.range (d + 1), evalFun (u ++ [1]) k * K_binom (d - k) s =
        ∑ k ∈ Finset.range (d + 1),
          (evalFun (u ++ [g]) k +
            ∑ a ∈ Finset.Icc 1 (min k (g - 1)), evalFun u (a - 1)) * K_binom (d - k) s := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalFun_append_letter_diff_one u hg k]
  rw [hsum_eq]
  simp_rw [Nat.add_mul, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  have h1 : ∀ k ∈ Finset.range (d + 1),
      ∑ a ∈ Finset.Icc 1 (min k (g - 1)), evalFun u (a - 1) * K_binom (d - k) s =
        ∑ a ∈ Finset.Icc 1 (g - 1),
          if a ≤ k then evalFun u (a - 1) * K_binom (d - k) s else 0 := by
    intro k _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hswap :
      ∑ k ∈ Finset.range (d + 1),
          ∑ a ∈ Finset.Icc 1 (min k (g - 1)), evalFun u (a - 1) * K_binom (d - k) s =
        ∑ a ∈ Finset.Icc 1 (g - 1),
          ∑ k ∈ Finset.Icc a d, evalFun u (a - 1) * K_binom (d - k) s := by
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_Icc.mp ha
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_Icc.mp ha
  rw [← Finset.mul_sum, sum_Icc_K_binom (by omega : a ≤ d) s]

/-- Exact binomial deficit sum over a word `w` at degree `d`. -/
def wordDeficit (w : EntryWord) (d : ℕ) : ℕ :=
  ∑ t ∈ Finset.range w.length,
    ∑ a ∈ Finset.Icc 1 (w[t]! - 1),
      evalFun (w.take t) (a - 1) * N_binom (d - a) (w.length - t)

/-- Alias clarifying `OpenProb1Bridge.wordDeficit` as the complement count. -/
abbrev wordComplement := wordDeficit

theorem evalFun_add_wordDeficit {D : ℕ} (hD : 1 ≤ D) {w : EntryWord}
    (hw : ∀ g ∈ w, 1 ≤ g ∧ g ≤ D) {d : ℕ} (hd : D ≤ d) :
    evalFun w d + wordDeficit w d = N_binom d w.length := by
  have hK : N_binom d w.length = evalFun (List.replicate w.length 1) d := by
    rw [evalFun_replicate_one_eq_K_binom, K_binom_eq_N_binom (by omega)]
  rw [hK]
  have hstep : ∀ t, t ≤ w.length →
      evalFun (w.take t ++ List.replicate (w.length - t) 1) d +
        ∑ i ∈ Finset.range t,
          ∑ a ∈ Finset.Icc 1 (w[i]! - 1),
            evalFun (w.take i) (a - 1) * N_binom (d - a) (w.length - i) =
        evalFun (List.replicate w.length 1) d := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt : t < w.length := by omega
      have htake : w.take (t + 1) = w.take t ++ [w[t]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      have hwt : 1 ≤ w[t] ∧ w[t] ≤ D := hw w[t] (List.getElem_mem hlt)
      have hdiff := evalFun_append_letter_replicate_one (w.take t) hwt.1
        (w.length - (t + 1)) (by omega : w[t] ≤ d)
      rw [show w.length - (t + 1) + 1 = w.length - t by omega, ← htake] at hdiff
      have hsum_eq :
          ∑ a ∈ Finset.Icc 1 (w[t] - 1),
              evalFun (w.take t) (a - 1) * K_binom (d - a) (w.length - t) =
            ∑ a ∈ Finset.Icc 1 (w[t]! - 1),
              evalFun (w.take t) (a - 1) * N_binom (d - a) (w.length - t) := by
        have hget : w[t]! = w[t] := by simp [hlt]
        rw [hget]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_Icc.mp ha
        rw [K_binom_eq_N_binom (by omega : 1 ≤ d - a)]
      rw [hsum_eq] at hdiff
      rw [Finset.sum_range_succ]
      have ih' := ih (by omega)
      omega
  have hfull := hstep w.length le_rfl
  rw [Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length] at hfull
  exact hfull

/-- Exact degree-`D` deficit formula for `ValidWord D w`. -/
theorem deficit_deg_D {D : ℕ} (hD : 1 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    N_binom D w.length - evalFun w D = wordDeficit w D := by
  have h := evalFun_add_wordDeficit hD hw.2 le_rfl
  omega

/-- Exact degree-`(D + 1)` deficit formula for `ValidWord D w`. -/
theorem deficit_deg_D_succ {D : ℕ} (hD : 1 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    N_binom (D + 1) w.length - evalFun w (D + 1) = wordDeficit w (D + 1) := by
  have h := evalFun_add_wordDeficit hD hw.2 (by omega : D ≤ D + 1)
  omega

/-! ### Part 4A: `matchDegrees` Deficit Preservation, Strict Lift Jump, First Failure -/

private theorem sum_map_insertDesc (f : ℕ → ℕ) (e : ℕ) (xs : List ℕ) :
    ((insertDesc e xs).map f).sum = f e + (xs.map f).sum := by
  induction xs with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    rw [insertDesc]
    split_ifs
    · simp
    · simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_map_sortDesc (f : ℕ → ℕ) (xs : List ℕ) :
    ((sortDesc xs).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, sum_map_insertDesc, ih]

private theorem mem_insertDesc {x e : ℕ} {xs : List ℕ} :
    x ∈ insertDesc e xs ↔ x = e ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    rw [insertDesc]
    split_ifs <;> simp [ih]
    tauto

private theorem mem_sortDesc {x : ℕ} {xs : List ℕ} :
    x ∈ sortDesc xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortDesc]
  | cons y ys ih => simp [sortDesc, mem_insertDesc, ih]

private theorem insertDesc_pairwise {e : ℕ} {xs : List ℕ} (hxs : xs.Pairwise (· ≥ ·)) :
    (insertDesc e xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    rw [insertDesc]
    by_cases hble : Nat.ble x e = true
    · rw [if_pos hble]
      rw [Nat.ble_eq] at hble
      rw [List.pairwise_cons] at hxs ⊢
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hxs⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hble
      · exact (hxs.1 y hy').trans hble
    · rw [if_neg hble]
      have hgt : e < x := by
        by_contra hle
        exact hble (Nat.ble_eq.mpr (by omega))
      rw [List.pairwise_cons] at hxs ⊢
      refine ⟨fun y hy => ?_, ih hxs.2⟩
      rcases mem_insertDesc.mp hy with rfl | hy'
      · exact hgt.le
      · exact hxs.1 y hy'

private theorem sortDesc_pairwise (xs : List ℕ) : (sortDesc xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise ih

private theorem mem_rangeUp {x b k : ℕ} :
    x ∈ rangeUp b k ↔ b + 1 ≤ x ∧ x ≤ b + k := by
  induction k generalizing b with
  | zero => simp [rangeUp]
  | succ m ih =>
    rw [rangeUp, List.mem_cons, ih]
    omega

theorem N_binom_succ_deg (b ℓ : ℕ) :
    N_binom (b + 1) ℓ = N_binom b ℓ + N_binom (b + 1) (ℓ - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [N_binom_zero_left hℓ, N_binom_one_left]
      omega
    · rw [N_binom_pascal hb hℓ, Nat.add_comm]

theorem N_binom_rangeUp_telescope (b e ℓ : ℕ) (hbe : b ≤ e) :
    N_binom e ℓ =
      N_binom b ℓ + ((rangeUp b (e - b)).map (fun a => N_binom a (ℓ - 1))).sum := by
  obtain ⟨k, rfl⟩ : ∃ k, e = b + k := ⟨e - b, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction k generalizing b with
  | zero => simp [rangeUp]
  | succ k ih =>
    have hih := ih (b + 1) (by omega)
    have hdeg := N_binom_succ_deg b ℓ
    rw [rangeUp, List.map_cons, List.sum_cons,
      show b + (k + 1) = b + 1 + k by omega]
    omega

theorem N_binom_succ_rangeUp_telescope (b e ℓ : ℕ) (hbe : b ≤ e) :
    N_binom (e + 1) ℓ =
      N_binom (b + 1) ℓ + ((rangeUp b (e - b)).map (fun a => N_binom (a + 1) (ℓ - 1))).sum := by
  obtain ⟨k, rfl⟩ : ∃ k, e = b + k := ⟨e - b, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction k generalizing b with
  | zero => simp [rangeUp]
  | succ k ih =>
    have hih := ih (b + 1) (by omega)
    have hdeg := N_binom_succ_deg (b + 1) ℓ
    rw [rangeUp, List.map_cons, List.sum_cons,
      show b + (k + 1) + 1 = b + 1 + k + 1 by omega]
    omega

private theorem initAvail_length (k : ℕ) : (initAvail k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [initAvail, ih]

private theorem initAvail_take_add (k m : ℕ) (hm : m ≤ k) :
    (initAvail k).take m ++ initAvail (k - m) = initAvail k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [initAvail, List.take_succ_cons, List.cons_append, Nat.succ_sub_succ_eq_sub]
    congr 1
    exact ih k' (by omega)

private theorem mem_initAvail_take {k m b : ℕ} (hm : m ≤ k)
    (hb : b ∈ (initAvail k).take m) : k - m + 1 ≤ b ∧ b ≤ k := by
  induction m generalizing k with
  | zero => simp at hb
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [initAvail, List.take_succ_cons, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · omega
    · have := ih (k := k') (by omega) hb'
      omega

/-- Exact specification of `matchDegrees`, including deficit preservation for `D` and `D + 1`. -/
theorem matchDegrees_preserves_deficits :
    ∀ (units avail nextPend avail' pend' : List ℕ),
      matchDegrees units avail nextPend = some (avail', pend') →
      units.length ≤ avail.length ∧
      avail = avail.take units.length ++ avail' ∧
      (∀ ℓ : ℕ,
        (units.map (fun e => N_binom e ℓ)).sum +
          (nextPend.map (fun p => N_binom p (ℓ - 1))).sum =
        ((avail.take units.length).map (fun b => N_binom b ℓ)).sum +
          (pend'.map (fun p => N_binom p (ℓ - 1))).sum) ∧
      (∀ ℓ : ℕ,
        (units.map (fun e => N_binom (e + 1) ℓ)).sum +
          (nextPend.map (fun p => N_binom (p + 1) (ℓ - 1))).sum =
        ((avail.take units.length).map (fun b => N_binom (b + 1) ℓ)).sum +
          (pend'.map (fun p => N_binom (p + 1) (ℓ - 1))).sum) ∧
      pend'.Pairwise (· ≥ ·) ∧
      (∀ p ∈ pend', p ∈ nextPend ∨
        ∃ b ∈ avail.take units.length, ∃ e ∈ units, b + 1 ≤ p ∧ p ≤ e)
  | [], avail, nextPend, avail', pend', h => by
    simp only [matchDegrees, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Nat.zero_le _, by simp, ?_, ?_, sortDesc_pairwise nextPend, ?_⟩
    · intro ℓ
      simp [sum_map_sortDesc]
    · intro ℓ
      simp [sum_map_sortDesc]
    · intro p hp
      left
      exact mem_sortDesc.mp hp
  | _ :: _, [], _, _, _, h => by
    simp [matchDegrees] at h
  | e :: es, b :: bs, nextPend, avail', pend', h => by
    rw [matchDegrees] at h
    by_cases hlt : Nat.blt e b = true
    · rw [if_pos hlt] at h
      simp at h
    · rw [if_neg hlt] at h
      have hbe : b ≤ e := by
        by_contra hgt
        exact hlt (Nat.ble_eq.mpr (by omega))
      by_cases heq : Nat.beq e b = true
      · rw [if_pos heq] at h
        have heb : e = b := Nat.beq_eq.mp heq
        subst heb
        obtain ⟨hlen, hsplit, hsum0, hsum1, hpair, hmem⟩ :=
          matchDegrees_preserves_deficits es bs nextPend avail' pend' h
        refine ⟨by simpa using Nat.succ_le_succ hlen, ?_, ?_, ?_, hpair, ?_⟩
        · simpa [List.take_succ_cons, List.cons_append] using congrArg (e :: ·) hsplit
        · intro ℓ
          simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
          have := hsum0 ℓ
          omega
        · intro ℓ
          simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
          have := hsum1 ℓ
          omega
        · intro p hp
          rcases hmem p hp with hp' | ⟨b', hb', e', he', h1, h2⟩
          · exact Or.inl hp'
          · exact Or.inr ⟨b', List.mem_cons_of_mem e hb', e', List.mem_cons_of_mem e he', h1, h2⟩
      · rw [if_neg heq] at h
        have hlt_b : b < e := by
          by_contra hle
          exact heq (Nat.beq_eq.mpr (by omega))
        obtain ⟨hlen, hsplit, hsum0, hsum1, hpair, hmem⟩ :=
          matchDegrees_preserves_deficits es bs (rangeUp b (e - b) ++ nextPend) avail' pend' h
        refine ⟨by simpa using Nat.succ_le_succ hlen, ?_, ?_, ?_, hpair, ?_⟩
        · simpa [List.take_succ_cons, List.cons_append] using congrArg (b :: ·) hsplit
        · intro ℓ
          have ih0 := hsum0 ℓ
          simp only [List.map_append, List.sum_append] at ih0
          have htel := N_binom_rangeUp_telescope b e ℓ hbe
          simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        · intro ℓ
          have ih1 := hsum1 ℓ
          simp only [List.map_append, List.sum_append] at ih1
          have htel := N_binom_succ_rangeUp_telescope b e ℓ hbe
          simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        · intro p hp
          rcases hmem p hp with hp' | ⟨b', hb', e', he', h1, h2⟩
          · rcases List.mem_append.mp hp' with hr | hn
            · rw [mem_rangeUp] at hr
              exact Or.inr ⟨b, List.mem_cons_self, e, List.mem_cons_self, hr.1, by omega⟩
            · exact Or.inl hn
          · exact Or.inr ⟨b', List.mem_cons_of_mem b hb', e', List.mem_cons_of_mem e he', h1, h2⟩

private theorem matchDegrees_initAvail_spec
    {units nextPend avail' pend' : List ℕ} {k ub : ℕ}
    (_hk : k ≤ ub)
    (hnext : ∀ x ∈ nextPend, k < x ∧ x ≤ ub)
    (hunits : ∀ e ∈ units, e ≤ ub)
    (h : matchDegrees units (initAvail k) nextPend = some (avail', pend')) :
    units.length ≤ k ∧
    avail' = initAvail (k - units.length) ∧
    (∀ p ∈ pend', k - units.length < p ∧ p ≤ ub) ∧
    pend'.Pairwise (· ≥ ·) := by
  obtain ⟨hlen, hsplit, _, _, hpair, hmem⟩ :=
    matchDegrees_preserves_deficits units (initAvail k) nextPend avail' pend' h
  rw [initAvail_length] at hlen
  have hdrop := initAvail_take_add k units.length hlen
  have hav' : avail' = initAvail (k - units.length) := by
    have this := congrArg (List.drop units.length) hsplit
    have htake_len : ((initAvail k).take units.length).length = units.length := by
      simp [initAvail_length, hlen]
    have hdrop2 := congrArg (List.drop units.length) hdrop
    simp only [List.drop_append, htake_len, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le htake_len.le, List.nil_append] at this hdrop2
    exact this.symm.trans hdrop2.symm
  refine ⟨hlen, hav', fun p hp => ?_, hpair⟩
  rcases hmem p hp with hp' | ⟨b, hb, e, he, h1, h2⟩
  · have := hnext p hp'
    omega
  · have hb' := mem_initAvail_take hlen hb
    have he' := hunits e he
    omega

/-- First-failure lemma on `initAvail k`: if `pending` exceeds `k` and `tailUnits` satisfies the
index-degree lower bound, `matchDegrees` cannot fail via `e < b`; any failure exhausts `avail`. -/
theorem matchDegrees_first_failure_exhausts :
    ∀ (k : ℕ) (pend tailUnits nextPend : List ℕ),
      (∀ p ∈ pend, k < p) →
      (∀ idx, idx < tailUnits.length → k - pend.length ≤ tailUnits[idx]! + idx) →
      (∀ p ∈ nextPend, 1 ≤ p) →
      matchDegrees (pend ++ tailUnits) (initAvail k) nextPend = none →
      k < (pend ++ tailUnits).length ∧
      ∃ pend', matchDegrees ((pend ++ tailUnits).take k) (initAvail k) nextPend =
        some ([], pend') ∧ ∀ p ∈ pend', 1 ≤ p
  | 0, pend, tailUnits, nextPend, _, _, hnext, hnone => by
    have hne : pend ++ tailUnits ≠ [] := by
      intro hnil
      rw [hnil] at hnone
      simp [matchDegrees] at hnone
    refine ⟨List.length_pos_of_ne_nil hne, sortDesc nextPend, ?_, ?_⟩
    · simp [matchDegrees, initAvail]
    · intro p hp
      exact hnext p (mem_sortDesc.mp hp)
  | k + 1, p :: ps, tailUnits, nextPend, hpend, htail, hnext, hnone => by
    have hp : k + 1 < p := hpend p List.mem_cons_self
    have hblt : Nat.blt p (k + 1) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    have hbeq : Nat.beq p (k + 1) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
    simp only [List.cons_append, initAvail, matchDegrees, hblt, hbeq] at hnone
    have hnext' : ∀ q ∈ rangeUp (k + 1) (p - (k + 1)) ++ nextPend, 1 ≤ q := by
      intro q hq
      rcases List.mem_append.mp hq with hqr | hqn
      · rw [mem_rangeUp] at hqr
        omega
      · exact hnext q hqn
    have htail' : ∀ idx, idx < tailUnits.length → k - ps.length ≤ tailUnits[idx]! + idx := by
      intro idx hidx
      have := htail idx hidx
      simp only [List.length_cons] at this
      omega
    obtain ⟨hlen, pend', hmatch, hp1⟩ :=
      matchDegrees_first_failure_exhausts k ps tailUnits
        (rangeUp (k + 1) (p - (k + 1)) ++ nextPend)
        (fun q hq => by have := hpend q (List.mem_cons_of_mem p hq); omega)
        htail' hnext' hnone
    refine ⟨by simpa using Nat.succ_lt_succ hlen, pend', ?_, hp1⟩
    simp only [List.cons_append, List.take_succ_cons, initAvail, matchDegrees, hblt, hbeq]
    exact hmatch
  | k + 1, [], [], nextPend, _, _, _, hnone => by
    simp [matchDegrees] at hnone
  | k + 1, [], e :: es, nextPend, _, htail, hnext, hnone => by
    have he : k + 1 ≤ e := by
      have h0 := htail 0 (by simp)
      simpa using h0
    have hblt : Nat.blt e (k + 1) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    simp only [List.nil_append, initAvail, matchDegrees, hblt] at hnone
    have htail' : ∀ idx, idx < es.length → k - ([] : List ℕ).length ≤ es[idx]! + idx := by
      intro idx hidx
      have := htail (idx + 1) (by simpa using Nat.succ_lt_succ hidx)
      simp only [List.length_nil, Nat.sub_zero, List.getElem!_cons_succ] at this
      simp only [List.length_nil, Nat.sub_zero]
      omega
    by_cases heq : Nat.beq e (k + 1) = true
    · rw [if_pos heq] at hnone
      obtain ⟨hlen, pend', hmatch, hp1⟩ :=
        matchDegrees_first_failure_exhausts k [] es nextPend
          (fun _ h => by simp at h) htail' hnext hnone
      refine ⟨by simpa using Nat.succ_lt_succ hlen, pend', ?_, hp1⟩
      simp only [List.nil_append, List.take_succ_cons, initAvail, matchDegrees, hblt, heq,
        ↓reduceIte]
      exact hmatch
    · rw [if_neg heq] at hnone
      have hnext' : ∀ q ∈ rangeUp (k + 1) (e - (k + 1)) ++ nextPend, 1 ≤ q := by
        intro q hq
        rcases List.mem_append.mp hq with hqr | hqn
        · rw [mem_rangeUp] at hqr
          omega
        · exact hnext q hqn
      obtain ⟨hlen, pend', hmatch, hp1⟩ :=
        matchDegrees_first_failure_exhausts k [] es (rangeUp (k + 1) (e - (k + 1)) ++ nextPend)
          (fun _ h => by simp at h) htail' hnext' hnone
      refine ⟨by simpa using Nat.succ_lt_succ hlen, pend', ?_, hp1⟩
      simp only [List.nil_append, List.take_succ_cons, initAvail, matchDegrees, hblt, heq]
      exact hmatch

/-! ### `repSum` / `repLift` and Strict Lift Increase at a Full Representation -/

/-- Degree-descending representation sum `∑ N_{d - j}(L_j + s)`. -/
def repSum (d : ℕ) (Ls : List ℕ) (s : ℕ) : ℕ :=
  match Ls with
  | [] => 0
  | L :: rest => N_binom d (L + s) + repSum (d - 1) rest s

/-- Lift representation sum `∑ N_{d + 1 - j}(L_j + s)`. -/
def repLift (d : ℕ) (Ls : List ℕ) (s : ℕ) : ℕ :=
  match Ls with
  | [] => 0
  | L :: rest => N_binom (d + 1) (L + s) + repLift (d - 1) rest s

private theorem repSum_succ_shift (d : ℕ) (Ls : List ℕ) (s : ℕ) :
    repSum d Ls (s + 1) = repSum d (Ls.map (· + 1)) s := by
  induction Ls generalizing d with
  | nil => rfl
  | cons L rest ih =>
    simp only [repSum, List.map_cons, show L + (s + 1) = (L + 1) + s by omega]
    congr 1
    exact ih (d - 1)

private theorem repLift_succ_shift (d : ℕ) (Ls : List ℕ) (s : ℕ) :
    repLift d Ls (s + 1) = repLift d (Ls.map (· + 1)) s := by
  induction Ls generalizing d with
  | nil => rfl
  | cons L rest ih =>
    simp only [repLift, List.map_cons, show L + (s + 1) = (L + 1) + s by omega]
    congr 1
    exact ih (d - 1)

private theorem repSum_append (d : ℕ) (Ls₁ Ls₂ : List ℕ) (s : ℕ) :
    repSum d (Ls₁ ++ Ls₂) s = repSum d Ls₁ s + repSum (d - Ls₁.length) Ls₂ s := by
  induction Ls₁ generalizing d with
  | nil => simp [repSum]
  | cons L rest ih =>
    simp only [List.cons_append, repSum, List.length_cons,
      show d - (rest.length + 1) = d - 1 - rest.length by omega]
    rw [ih (d - 1), Nat.add_assoc]

private theorem repLift_append (d : ℕ) (Ls₁ Ls₂ : List ℕ) (s : ℕ) :
    repLift d (Ls₁ ++ Ls₂) s = repLift d Ls₁ s + repLift (d - Ls₁.length) Ls₂ s := by
  induction Ls₁ generalizing d with
  | nil => simp [repLift]
  | cons L rest ih =>
    simp only [List.cons_append, repLift, List.length_cons,
      show d - (rest.length + 1) = d - 1 - rest.length by omega]
    rw [ih (d - 1), Nat.add_assoc]

private theorem repSum_replicate_one_eq_map (k m s : ℕ) (hm : m ≤ k) :
    repSum k (List.replicate m 1) s =
      (((initAvail k).take m).map (fun b => N_binom b (s + 1))).sum := by
  induction m generalizing k with
  | zero => simp [repSum]
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.replicate_succ, repSum, initAvail, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_sub_cancel, show 1 + s = s + 1 by omega]
    congr 1
    exact ih k' (by omega)

private theorem repLift_replicate_one_eq_map (k m s : ℕ) (hm : m ≤ k) :
    repLift k (List.replicate m 1) s =
      (((initAvail k).take m).map (fun b => N_binom (b + 1) (s + 1))).sum := by
  induction m generalizing k with
  | zero => simp [repLift]
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.replicate_succ, repLift, initAvail, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_sub_cancel, show 1 + s = s + 1 by omega]
    congr 1
    exact ih k' (by omega)

private theorem repSum_replicate_add_one (d m : ℕ) :
    repSum d (List.replicate d m) 0 + 1 = N_binom d (m + 1) := by
  induction d with
  | zero =>
    simp [repSum, N_binom_zero_left]
  | succ d ih =>
    simp only [List.replicate_succ, repSum, Nat.add_zero, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [repSum, N_binom_one_left]
    · have hp := N_binom_succ_n hd (n := m)
      omega

private theorem repSum_le_replicate {d m : ℕ} {Ls : List ℕ}
    (hlen : Ls.length ≤ d) (hL : ∀ L ∈ Ls, L ≤ m) :
    repSum d Ls 0 ≤ repSum d (List.replicate d m) 0 := by
  induction Ls generalizing d with
  | nil => exact Nat.zero_le _
  | cons L rest ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [List.replicate_succ, repSum, Nat.add_zero, Nat.add_sub_cancel] at *
    have h1 : N_binom (d' + 1) L ≤ N_binom (d' + 1) m :=
      N_binom_mono (d' + 1) (hL L List.mem_cons_self)
    have h2 : repSum d' rest 0 ≤ repSum d' (List.replicate d' m) 0 :=
      ih (by omega) (fun x hx => hL x (List.mem_cons_of_mem L hx))
    omega

private theorem repSum_lt_band {d L : ℕ} {rest : List ℕ}
    (hlen : rest.length ≤ d) (hpair : (L :: rest).Pairwise (· ≥ ·)) :
    repSum d rest 0 < N_binom d (L + 1) := by
  have hle : ∀ x ∈ rest, x ≤ L := fun x hx => (List.pairwise_cons.mp hpair).1 x hx
  have h1 := repSum_le_replicate hlen hle
  have h2 := repSum_replicate_add_one d L
  omega

private theorem up_repSum_eq_repLift :
    ∀ (d : ℕ) (Ls : List ℕ),
      Ls.length ≤ d → Ls.Pairwise (· ≥ ·) → (∀ L ∈ Ls, 1 ≤ L) →
      Macaulay.up d (repSum d Ls 0) = repLift d Ls 0
  | _, [], _, _, _ => by simp [repSum, repLift]
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | d + 1, L :: rest, hlen, hpair, hpos => by
    have hL : 1 ≤ L := hpos L List.mem_cons_self
    have hlt := repSum_lt_band (d := d) (L := L) (rest := rest) (by simpa using hlen) hpair
    have hch1 : N_binom (d + 1) L = Nat.choose (L + d) (d + 1) := by
      rw [N_binom_eq_choose (by omega)]
      congr 1
    have hch2 : N_binom d (L + 1) = Nat.choose (L + d) d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [N_binom_zero_left]
      · rw [N_binom_eq_choose hd]
        congr 1; omega
    have hch3 : N_binom (d + 2) L = Nat.choose (L + d + 1) (d + 2) := by
      rw [N_binom_eq_choose (by omega)]
      congr 1
    rw [hch2] at hlt
    simp only [repSum, repLift, Nat.add_zero, Nat.add_sub_cancel]
    rw [hch1, Macaulay.up_split hlt, hch3,
      up_repSum_eq_repLift d rest (by simpa using hlen)
        (List.pairwise_cons.mp hpair).2 (fun x hx => hpos x (List.mem_cons_of_mem L hx))]

private theorem up_choose_sub_one_local {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    Macaulay.up d (Nat.choose (k + d) d - 1) + (k + 1) = Nat.choose (k + d + 1) (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Nat.choose_one_right, Nat.add_sub_cancel, Macaulay.up_one,
      show k + 1 + 1 = k + 2 by omega, show (1 : ℕ) + 1 = 2 by rfl]
    have hpas := Nat.choose_succ_succ' (k + 1) 1
    rw [Nat.choose_one_right, show k + 1 + 1 = k + 2 by omega,
      show (1 : ℕ) + 1 = 2 by rfl] at hpas
    omega
  | succ d hd ih =>
    have hpos : 0 < Nat.choose (k + d) d := Nat.choose_pos (by omega)
    have hpas1 : Nat.choose (k + (d + 1)) (d + 1) =
        Nat.choose (k + d) d + Nat.choose (k + d) (d + 1) := by
      rw [show k + (d + 1) = (k + d) + 1 by omega]
      exact Nat.choose_succ_succ' (k + d) d
    have hsub : Nat.choose (k + (d + 1)) (d + 1) - 1 =
        Nat.choose (k + d) (d + 1) + (Nat.choose (k + d) d - 1) := by omega
    have hlt : Nat.choose (k + d) d - 1 < Nat.choose (k + d) d := by omega
    rw [hsub, Macaulay.up_split hlt]
    have hpas2 : Nat.choose (k + d + 2) (d + 2) =
        Nat.choose (k + d + 1) (d + 1) + Nat.choose (k + d + 1) (d + 2) := by
      rw [show k + d + 2 = (k + d + 1) + 1 by omega, show d + 2 = (d + 1) + 1 by rfl]
      exact Nat.choose_succ_succ' (k + d + 1) (d + 1)
    rw [show k + (d + 1) + 1 = k + d + 2 by omega, show d + 1 + 1 = d + 2 by rfl]
    omega

private theorem repSum_pos_of_ne_nil {d : ℕ} {Ls : List ℕ}
    (hne : Ls ≠ []) (hlen : Ls.length ≤ d) (hpos : ∀ L ∈ Ls, 1 ≤ L) :
    1 ≤ repSum d Ls 0 := by
  cases Ls with
  | nil => exact absurd rfl hne
  | cons L rest =>
    simp only [repSum, Nat.add_zero]
    have hd : 1 ≤ d := by simp at hlen; omega
    have hL : 1 ≤ L := hpos L List.mem_cons_self
    have := N_binom_pos (j := d) hL
    omega

private theorem up_add_le_up_add {d x m : ℕ} (hd : 1 ≤ d) :
    Macaulay.up d x + m ≤ Macaulay.up d (x + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : Macaulay.up d (x + m) < Macaulay.up d (x + m + 1) :=
      Macaulay.up_strictMono hd (Nat.lt_succ_self _)
    rw [show x + (m + 1) = x + m + 1 by omega]
    omega

/-- Single-step strict lift jump `U_d(c₀ + 1) ≥ U_d(c₀) + 2` at a full representation. -/
theorem fullRepLift_strict_step :
    ∀ (Ls : List ℕ),
      Ls ≠ [] → Ls.Pairwise (· ≥ ·) → (∀ L ∈ Ls, 1 ≤ L) →
      Macaulay.up Ls.length (repSum Ls.length Ls 0) + 2 ≤
        Macaulay.up Ls.length (repSum Ls.length Ls 0 + 1)
  | [], hne, _, _ => absurd rfl hne
  | [L], _, _, hpos => by
    have hL : 1 ≤ L := hpos L List.mem_cons_self
    simp only [List.length_singleton, repSum, Nat.add_zero, N_binom_one_left,
      Macaulay.up_one]
    have hpas := Nat.choose_succ_succ' (L + 1) 1
    rw [Nat.choose_one_right, show L + 1 + 1 = L + 2 by omega,
      show (1 : ℕ) + 1 = 2 by rfl] at hpas
    rw [show L + 1 + 1 = L + 2 by omega]
    omega
  | L :: L' :: rest, _, hpair, hpos => by
    set d := (L' :: rest).length
    have hd : 1 ≤ d := by simp [d]
    have hL : 1 ≤ L := hpos L List.mem_cons_self
    have hpair' : (L' :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
    have hpos' : ∀ x ∈ L' :: rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem L hx)
    have hlt := repSum_lt_band (d := d) (L := L) (rest := L' :: rest) le_rfl hpair
    have hch1 : N_binom (d + 1) L = Nat.choose (L + d) (d + 1) := by
      rw [N_binom_eq_choose (by omega)]; congr 1
    have hch2 : N_binom d (L + 1) = Nat.choose (L + d) d := by
      rw [N_binom_eq_choose hd]; congr 1; omega
    rw [hch2] at hlt
    have hsum_eq : repSum (d + 1) (L :: L' :: rest) 0 =
        Nat.choose (L + d) (d + 1) + repSum d (L' :: rest) 0 := by
      simp only [repSum, Nat.add_zero, Nat.add_sub_cancel, hch1]
    change Macaulay.up (d + 1) (repSum (d + 1) (L :: L' :: rest) 0) + 2 ≤
      Macaulay.up (d + 1) (repSum (d + 1) (L :: L' :: rest) 0 + 1)
    rw [hsum_eq, Macaulay.up_split hlt]
    rcases Nat.lt_or_ge (repSum d (L' :: rest) 0 + 1) (Nat.choose (L + d) d) with hlt1 | hge1
    · conv_rhs => rw [Nat.add_assoc]
      rw [Macaulay.up_split hlt1]
      have ih := fullRepLift_strict_step (L' :: rest) (by simp) hpair' hpos'
      change Macaulay.up d (repSum d (L' :: rest) 0) + 2 ≤
        Macaulay.up d (repSum d (L' :: rest) 0 + 1) at ih
      omega
    · have heq1 : repSum d (L' :: rest) 0 + 1 = Nat.choose (L + d) d := by omega
      have hsub1 : repSum d (L' :: rest) 0 = Nat.choose (L + d) d - 1 := by omega
      have hpas_add : Nat.choose (L + d) (d + 1) + repSum d (L' :: rest) 0 + 1 =
          Nat.choose (L + d + 1) (d + 1) := by
        rw [Nat.add_assoc, heq1, Nat.add_comm]
        exact (Nat.choose_succ_succ' (L + d) d).symm
      have hpas_top : Nat.choose (L + d + 2) (d + 2) =
          Nat.choose (L + d + 1) (d + 1) + Nat.choose (L + d + 1) (d + 2) :=
        Nat.choose_succ_succ' (L + d + 1) (d + 1)
      have hup_top : Macaulay.up (d + 1) (Nat.choose (L + d + 1) (d + 1)) =
          Nat.choose (L + d + 2) (d + 2) :=
        Macaulay.up_choose (by omega) (L + d + 1)
      have hup_sub := up_choose_sub_one_local hd hL
      rw [hpas_add, hup_top, hpas_top, hsub1]
      omega

/-- Strict lift increase `U_{D - 1}(c₀ + r) > U_{D - 1}(c₀) + r` at a full representation. -/
theorem fullRepLift_add_strict {Ls : List ℕ}
    (hne : Ls ≠ []) (hpair : Ls.Pairwise (· ≥ ·)) (hpos : ∀ L ∈ Ls, 1 ≤ L)
    {r : ℕ} (hr : 1 ≤ r) :
    Macaulay.up Ls.length (repSum Ls.length Ls 0) + r <
      Macaulay.up Ls.length (repSum Ls.length Ls 0 + r) := by
  have hd : 1 ≤ Ls.length := List.length_pos_of_ne_nil hne
  have h1 := fullRepLift_strict_step Ls hne hpair hpos
  have h2 := up_add_le_up_add (d := Ls.length) (x := repSum Ls.length Ls 0 + 1) (m := r - 1) hd
  rw [show repSum Ls.length Ls 0 + 1 + (r - 1) = repSum Ls.length Ls 0 + r by omega] at h2
  omega

/-! ### Part 4B: Semantic Bridge `matchingRuleEval_iff_exact` -/

private theorem evalWord_fst_singleton_one (D : ℕ) :
    (evalWord D [1]).1 = List.replicate D 1 := by
  refine List.ext_getElem (by rw [evalWord_fst_length, List.length_replicate]) fun i hi _ => ?_
  have hiD : i < D := by simpa [evalWord_fst_length] using hi
  rw [List.getElem_replicate]
  have h1 := evalWord_fst_getElem! D [1] hiD
  rw [evalFun_singleton] at h1
  simpa [hi] using h1

private theorem getElem!_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂)[i]! = l₁[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left hi]

private theorem getElem!_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂)[i]! = l₂[i - l₁.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right hi]

private theorem genUnits_go_spec (D : ℕ) (h : List ℕ) (u : EntryWord)
    (hu : u.head? = some 1) (hlen : h.length = D)
    (hspec : ∀ i, i < D → h[i]! = evalFun u (i + 1)) :
    ∀ k a : ℕ, 1 ≤ a → a + k ≤ D →
      (∀ e ∈ genUnits.go D h a k, 1 ≤ e ∧ e ≤ D - 1) ∧
      (∀ idx, idx < (genUnits.go D h a k).length →
        D - a ≤ (genUnits.go D h a k)[idx]! + idx) ∧
      (∀ f : ℕ → ℕ, ((genUnits.go D h a k).map f).sum =
        ∑ j ∈ Finset.Icc a (a + k - 1), evalFun u (j - 1) * f (D - j))
  | 0, a, ha, _ => by
    have he : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨fun _ he => by simp [genUnits.go] at he,
      fun _ hi => by simp [genUnits.go] at hi, fun f => ?_⟩
    rw [show a + 0 - 1 = a - 1 by omega, he]
    simp [genUnits.go]
  | m + 1, a, ha, hak => by
    let cnt := if Nat.beq a 1 then 1 else h.getD (a - 2) 0
    have hcnt_eq : cnt = evalFun u (a - 1) := by
      dsimp only [cnt]
      rcases eq_or_lt_of_le ha with rfl | ha2
      · simp
      · have hbeq : Nat.beq a 1 = false :=
          Bool.eq_false_iff.mpr fun hb => by rw [Nat.beq_eq] at hb; omega
        rw [if_neg (by simp [hbeq])]
        have ha2_lt : a - 2 < h.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha2_lt, Option.getD_some]
        have hs := hspec (a - 2) (by omega)
        rw [show a - 2 + 1 = a - 1 by omega] at hs
        simpa [ha2_lt] using hs
    have hcnt_pos : 1 ≤ cnt := by
      rw [hcnt_eq]
      exact evalFun_pos_of_head hu (a - 1)
    obtain ⟨ih_mem, ih_idx, ih_sum⟩ :=
      genUnits_go_spec D h u hu hlen hspec m (a + 1) (by omega) (by omega)
    have hunf : genUnits.go D h a (m + 1) =
        List.replicate cnt (D - a) ++ genUnits.go D h (a + 1) m := by
      rw [genUnits.go]
    rw [hunf]
    refine ⟨fun e he => ?_, fun idx hidx => ?_, fun f => ?_⟩
    · rcases List.mem_append.mp he with he1 | he2
      · rw [List.mem_replicate] at he1
        rw [he1.2]
        omega
      · exact ih_mem e he2
    · by_cases hlt : idx < cnt
      · have hlen_rep : (List.replicate cnt (D - a)).length = cnt := List.length_replicate
        rw [getElem!_append_left (by omega)]
        have hget : (List.replicate cnt (D - a))[idx]! = D - a := by
          simp [hlt]
        rw [hget]
        omega
      · have hlen_rep : (List.replicate cnt (D - a)).length = cnt := List.length_replicate
        rw [getElem!_append_right (by omega)]
        rw [List.length_append, hlen_rep] at hidx
        have hsub := ih_idx (idx - cnt) (by omega)
        rw [hlen_rep]
        omega
    · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        smul_eq_mul, ih_sum f, hcnt_eq]
      have hIcc : Finset.Icc a (a + (m + 1) - 1) =
          insert a (Finset.Icc (a + 1) (a + 1 + m - 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : a ∉ Finset.Icc (a + 1) (a + 1 + m - 1) := by
        simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnot]

private theorem genUnits_spec {D g : ℕ} (hg : 1 ≤ g ∧ g ≤ D)
    {h : List ℕ} {u : EntryWord} (hu : u.head? = some 1)
    (hlen : h.length = D) (hspec : ∀ i, i < D → h[i]! = evalFun u (i + 1)) :
    (∀ e ∈ genUnits D g h, 1 ≤ e ∧ e ≤ D - 1) ∧
    (∀ idx, idx < (genUnits D g h).length → D - 1 ≤ (genUnits D g h)[idx]! + idx) ∧
    (∀ f : ℕ → ℕ, ((genUnits D g h).map f).sum =
      ∑ a ∈ Finset.Icc 1 (g - 1), evalFun u (a - 1) * f (D - a)) := by
  rcases eq_or_lt_of_le hg.1 with rfl | hg2
  · simp [genUnits]
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
    rw [genUnits]
    simpa using genUnits_go_spec D h u hu hlen hspec (g' + 1) 1 le_rfl (by omega)

private structure LoopInv (D : ℕ) (u : EntryWord) (avail h pending : List ℕ) : Prop where
  avail_eq : avail = initAvail avail.length
  avail_le : avail.length ≤ D - 1
  h_eq : h = (evalWord D u).1
  pend_bound : ∀ p ∈ pending, avail.length < p ∧ p ≤ D - 1
  matched_ex : ∃ Ls : List ℕ,
    Ls.length = D - 1 - avail.length ∧
    Ls.Pairwise (· ≥ ·) ∧
    (∀ L ∈ Ls, 1 ≤ L ∧ L ≤ u.length - 1) ∧
    (∀ s : ℕ,
      evalFun (u ++ List.replicate s 1) D +
        repSum (D - 1) Ls s +
        (pending.map (fun p => N_binom p s)).sum =
        N_binom D (u.length + s)) ∧
    (∀ s : ℕ,
      evalFun (u ++ List.replicate s 1) (D + 1) +
        repLift (D - 1) Ls s +
        (pending.map (fun p => N_binom (p + 1) s)).sum =
        N_binom (D + 1) (u.length + s))

private theorem loopInv_init {D : ℕ} (hD : 2 ≤ D) :
    LoopInv D [1] (initAvail (D - 1)) (List.replicate D 1) [] := by
  refine ⟨by rw [initAvail_length], by rw [initAvail_length],
    (evalWord_fst_singleton_one D).symm, fun _ hp => by simp at hp,
    [], by rw [initAvail_length, List.length_nil, Nat.sub_self], List.Pairwise.nil,
    fun _ hL => by simp at hL, ?_, ?_⟩
  · intro s
    simp only [repSum, List.map_nil, List.sum_nil, Nat.add_zero, List.length_singleton]
    have hrep : [1] ++ List.replicate s 1 = List.replicate (1 + s) 1 := by
      rw [Nat.add_comm, List.replicate_succ, List.singleton_append]
    rw [hrep, evalFun_replicate_one (1 + s) D (by omega)]
  · intro s
    simp only [repLift, List.map_nil, List.sum_nil, Nat.add_zero, List.length_singleton]
    have hrep : [1] ++ List.replicate s 1 = List.replicate (1 + s) 1 := by
      rw [Nat.add_comm, List.replicate_succ, List.singleton_append]
    rw [hrep, evalFun_replicate_one (1 + s) (D + 1) (by omega)]

private theorem pairwise_append_replicate_one {Ls : List ℕ}
    (hpair : Ls.Pairwise (· ≥ ·)) (hpos : ∀ L ∈ Ls, 1 ≤ L) (m : ℕ) :
    (Ls.map (· + 1) ++ List.replicate m 1).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hpair.imp fun h => by omega
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · intro a ha b hb
    rw [List.mem_map] at ha
    obtain ⟨L, hL, rfl⟩ := ha
    rw [List.mem_replicate] at hb
    have := hpos L hL
    omega

private theorem loopInv_step {D g : ℕ} (hD : 2 ≤ D) (hg : 1 ≤ g ∧ g ≤ D)
    {u : EntryWord} (hu : ValidWord D u)
    {avail h pending avail' h' pending' : List ℕ}
    (hinv : LoopInv D u avail h pending)
    (hstep : matchingRuleStep D (avail, h, pending) g = some (avail', h', pending')) :
    LoopInv D (u ++ [g]) avail' h' pending' := by
  simp only [matchingRuleStep] at hstep
  cases hm : matchDegrees (pending ++ genUnits D g h) avail [] with
  | none => rw [hm] at hstep; simp at hstep
  | some p =>
    rcases p with ⟨av_res, pend_res⟩
    rw [hm] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hav_eq, hh_eq, hpend_eq⟩
    rw [hav_eq, hpend_eq] at hm
    have hlen_h : h.length = D := by rw [hinv.h_eq, evalWord_fst_length]
    have hspec_h : ∀ i, i < D → h[i]! = evalFun u (i + 1) := by
      intro i hi
      rw [hinv.h_eq, evalWord_fst_getElem! D u hi]
    obtain ⟨hgen_mem, _, hgen_sum⟩ := genUnits_spec hg hu.1 hlen_h hspec_h
    have hunits_bd : ∀ e ∈ pending ++ genUnits D g h, e ≤ D - 1 := by
      intro e he
      rcases List.mem_append.mp he with hep | heg
      · exact (hinv.pend_bound e hep).2
      · exact (hgen_mem e heg).2
    have hm_init := hm
    rw [hinv.avail_eq] at hm_init
    obtain ⟨hlen_u, hav', hpend', _⟩ :=
      matchDegrees_initAvail_spec hinv.avail_le (fun _ hx => by simp at hx) hunits_bd hm_init
    have hav_len : avail'.length = avail.length - (pending ++ genUnits D g h).length := by
      rw [hav', initAvail_length]
    have hcons_len : (pending ++ genUnits D g h).length = avail.length - avail'.length := by omega
    obtain ⟨_, _, hsum0, hsum1, _, _⟩ :=
      matchDegrees_preserves_deficits (pending ++ genUnits D g h) avail [] avail' pending' hm
    obtain ⟨Ls, hLs_len, hLs_pair, hLs_pos, hLs_D, hLs_D1⟩ := hinv.matched_ex
    have hav_le := hinv.avail_le
    have hlen_u' : (pending ++ genUnits D g h).length ≤ avail.length := hlen_u
    rw [← hh_eq]
    refine ⟨by rw [hav', initAvail_length], by omega, ?_, ?_, ?_⟩
    · rw [hinv.h_eq, (evalWord_append_singleton D u g).1]
    · intro p hp
      have := hpend' p hp
      omega
    · refine ⟨Ls.map (· + 1) ++ List.replicate (avail.length - avail'.length) 1,
        ?_, pairwise_append_replicate_one hLs_pair (fun L hL => (hLs_pos L hL).1) _,
        ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_map, List.length_replicate, hLs_len, hav_len]
        omega
      · intro L hL
        rcases List.mem_append.mp hL with hL1 | hL2
        · rw [List.mem_map] at hL1
          obtain ⟨L₀, hL₀, rfl⟩ := hL1
          have := hLs_pos L₀ hL₀
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [List.mem_replicate] at hL2
          obtain ⟨_, rfl⟩ := hL2
          have hu_ne : u ≠ [] := validWord_ne_nil hu
          have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
          simp only [List.length_append, List.length_singleton]
          omega
      · intro s
        have h0 := hsum0 (s + 1)
        simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel,
          List.map_append, List.sum_append] at h0
        have htake_eq : ((avail.take (pending ++ genUnits D g h).length).map
            (fun b => N_binom b (s + 1))).sum =
            repSum avail.length (List.replicate (avail.length - avail'.length) 1) s := by
          conv_lhs => rw [hinv.avail_eq, hcons_len]
          exact (repSum_replicate_one_eq_map avail.length (avail.length - avail'.length) s
            (Nat.sub_le _ _)).symm
        have hdiff := evalFun_append_letter_replicate_one u hg.1 s (by omega : g ≤ D)
        have hgen_D : ((genUnits D g h).map (fun e => N_binom e (s + 1))).sum =
            ∑ a ∈ Finset.Icc 1 (g - 1), evalFun u (a - 1) * K_binom (D - a) (s + 1) := by
          rw [hgen_sum (fun e => N_binom e (s + 1))]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_Icc.mp ha
          rw [K_binom_eq_N_binom (by omega : 1 ≤ D - a)]
        have hprev := hLs_D (s + 1)
        rw [repSum_succ_shift] at hprev
        rw [repSum_append, List.length_map, hLs_len,
          show D - 1 - (D - 1 - avail.length) = avail.length by omega,
          List.length_append, List.length_singleton,
          show (u.length + 1) + s = u.length + (s + 1) by omega,
          show u ++ [g] ++ List.replicate s 1 = (u ++ [g]) ++ List.replicate s 1 by simp]
        rw [← htake_eq]
        omega
      · intro s
        have h1 := hsum1 (s + 1)
        simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel,
          List.map_append, List.sum_append] at h1
        have htake_eq : ((avail.take (pending ++ genUnits D g h).length).map
            (fun b => N_binom (b + 1) (s + 1))).sum =
            repLift avail.length (List.replicate (avail.length - avail'.length) 1) s := by
          conv_lhs => rw [hinv.avail_eq, hcons_len]
          exact (repLift_replicate_one_eq_map avail.length (avail.length - avail'.length) s
            (Nat.sub_le _ _)).symm
        have hdiff := evalFun_append_letter_replicate_one u hg.1 s (by omega : g ≤ D + 1)
        have hgen_D1 : ((genUnits D g h).map (fun e => N_binom (e + 1) (s + 1))).sum =
            ∑ a ∈ Finset.Icc 1 (g - 1), evalFun u (a - 1) * K_binom (D + 1 - a) (s + 1) := by
          rw [hgen_sum (fun e => N_binom (e + 1) (s + 1))]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_Icc.mp ha
          rw [K_binom_eq_N_binom (by omega : 1 ≤ D + 1 - a),
            show D - a + 1 = D + 1 - a by omega]
        have hprev := hLs_D1 (s + 1)
        rw [repLift_succ_shift] at hprev
        rw [repLift_append, List.length_map, hLs_len,
          show D - 1 - (D - 1 - avail.length) = avail.length by omega,
          List.length_append, List.length_singleton,
          show (u.length + 1) + s = u.length + (s + 1) by omega,
          show u ++ [g] ++ List.replicate s 1 = (u ++ [g]) ++ List.replicate s 1 by simp]
        rw [← htake_eq]
        omega

private theorem loopInv_loop {D : ℕ} (hD : 2 ≤ D) :
    ∀ (suf : EntryWord) (u avail h pending avail' h' pending' : List ℕ),
      ValidWord D u → (∀ g ∈ suf, 1 ≤ g ∧ g ≤ D) →
      LoopInv D u avail h pending →
      matchingRuleLoop D (avail, h, pending) suf = some (avail', h', pending') →
      LoopInv D (u ++ suf) avail' h' pending'
  | [], u, avail, h, pending, avail', h', pending', _, _, hinv, hloop => by
    simp only [matchingRuleLoop, Option.some.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, rfl, rfl⟩
    simpa using hinv
  | g :: gs, u, avail, h, pending, avail', h', pending', hu, hsuf, hinv, hloop => by
    simp only [matchingRuleLoop] at hloop
    cases hs : matchingRuleStep D (avail, h, pending) g with
    | none => rw [hs] at hloop; simp at hloop
    | some st' =>
      rcases st' with ⟨av1, h1, pend1⟩
      rw [hs] at hloop
      have hg : 1 ≤ g ∧ g ≤ D := hsuf g List.mem_cons_self
      have hgs : ∀ x ∈ gs, 1 ≤ x ∧ x ≤ D := fun x hx => hsuf x (List.mem_cons_of_mem g hx)
      have hinv1 := loopInv_step hD hg hu hinv hs
      have hu1 : ValidWord D (u ++ [g]) := by
        cases u with
        | nil => simp [ValidWord] at hu
        | cons a rest =>
          refine ⟨by simpa using hu.1, fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hu.2 x hx'
          · rw [List.mem_singleton.mp hx']; exact hg
      simpa [List.append_assoc] using
        loopInv_loop hD gs (u ++ [g]) av1 h1 pend1 avail' h' pending' hu1 hgs hinv1 hloop

private theorem first_failure_excess {D g : ℕ} (hD : 2 ≤ D) (hg : 1 ≤ g ∧ g ≤ D)
    {u : EntryWord} (hu : ValidWord D u)
    {avail h pending : List ℕ} (hinv : LoopInv D u avail h pending)
    (hfail : matchingRuleStep D (avail, h, pending) g = none) :
    Macaulay.Phi D (evalFun (u ++ [g]) D) < evalFun (u ++ [g]) (D + 1) := by
  simp only [matchingRuleStep] at hfail
  cases hm : matchDegrees (pending ++ genUnits D g h) avail [] with
  | some p => rw [hm] at hfail; simp at hfail
  | none =>
    have hlen_h : h.length = D := by rw [hinv.h_eq, evalWord_fst_length]
    have hspec_h : ∀ i, i < D → h[i]! = evalFun u (i + 1) := by
      intro i hi
      rw [hinv.h_eq, evalWord_fst_getElem! D u hi]
    obtain ⟨_, hgen_idx, hgen_sum⟩ := genUnits_spec hg hu.1 hlen_h hspec_h
    have hm_init := hm
    rw [hinv.avail_eq] at hm_init
    have hpend_gt : ∀ p ∈ pending, avail.length < p :=
      fun p hp => (hinv.pend_bound p hp).1
    have htail_bd : ∀ idx, idx < (genUnits D g h).length →
        avail.length - pending.length ≤ (genUnits D g h)[idx]! + idx := by
      intro idx hidx
      have := hgen_idx idx hidx
      have := hinv.avail_le
      omega
    obtain ⟨hk_lt, pend_end, hmatch_k, _⟩ :=
      matchDegrees_first_failure_exhausts avail.length pending (genUnits D g h) []
        hpend_gt htail_bd (fun _ hx => by simp at hx) hm_init
    obtain ⟨_, _, hsum0, hsum1, _, _⟩ :=
      matchDegrees_preserves_deficits ((pending ++ genUnits D g h).take avail.length)
        (initAvail avail.length) [] [] pend_end hmatch_k
    have htake_len : ((pending ++ genUnits D g h).take avail.length).length = avail.length :=
      List.length_take_of_le hk_lt.le
    have htake_av : (initAvail avail.length).take avail.length = initAvail avail.length :=
      List.take_of_length_le (by rw [initAvail_length])
    rw [htake_len, htake_av] at hsum0 hsum1
    have h0 := hsum0 1
    have h1 := hsum1 1
    have hpend0 : (pend_end.map (fun p => N_binom p (1 - 1))).sum = 0 := by
      simp only [Nat.sub_self, N_binom_zero_right]
      exact List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; rfl)
    have hpend1 : (pend_end.map (fun p => N_binom (p + 1) (1 - 1))).sum = 0 := by
      simp only [Nat.sub_self, N_binom_zero_right]
      exact List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; rfl)
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h0 h1
    rw [hpend0, Nat.add_zero] at h0
    rw [hpend1, Nat.add_zero] at h1
    set rem := (pending ++ genUnits D g h).drop avail.length
    set r := rem.length
    have hr_pos : 1 ≤ r := by
      simp only [r, rem, List.length_drop]
      omega
    have hsplit_u : pending ++ genUnits D g h =
        (pending ++ genUnits D g h).take avail.length ++ rem := by
      simp [rem, List.take_append_drop]
    have hrem_sum0 : (rem.map (fun e => N_binom e 1)).sum = r := by
      have : rem.map (fun e => N_binom e 1) = List.replicate r 1 := by
        refine List.ext_getElem (by simp [r]) fun i hi _ => ?_
        simp
      rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_one]
    have hrem_sum1 : (rem.map (fun e => N_binom (e + 1) 1)).sum = r := by
      have : rem.map (fun e => N_binom (e + 1) 1) = List.replicate r 1 := by
        refine List.ext_getElem (by simp [r]) fun i hi _ => ?_
        simp
      rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_one]
    have hu_sum0 : ((pending ++ genUnits D g h).map (fun e => N_binom e 1)).sum =
        ((initAvail avail.length).map (fun b => N_binom b 1)).sum + r := by
      conv_lhs => rw [hsplit_u, List.map_append, List.sum_append, hrem_sum0]
      omega
    have hu_sum1 : ((pending ++ genUnits D g h).map (fun e => N_binom (e + 1) 1)).sum =
        ((initAvail avail.length).map (fun b => N_binom (b + 1) 1)).sum + r := by
      conv_lhs => rw [hsplit_u, List.map_append, List.sum_append, hrem_sum1]
      omega
    obtain ⟨Ls, hLs_len, hLs_pair, hLs_pos, hLs_D, hLs_D1⟩ := hinv.matched_ex
    set Ls_full := Ls.map (· + 1) ++ List.replicate avail.length 1
    have hLs_full_len : Ls_full.length = D - 1 := by
      have := hinv.avail_le
      simp [Ls_full, hLs_len]
      omega
    have hLs_full_ne : Ls_full ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hLs_full_len
      omega
    have hLs_full_pair : Ls_full.Pairwise (· ≥ ·) :=
      pairwise_append_replicate_one hLs_pair (fun L hL => (hLs_pos L hL).1) avail.length
    have hLs_full_pos : ∀ L ∈ Ls_full, 1 ≤ L := by
      intro L hL
      rcases List.mem_append.mp hL with h1' | h2'
      · rw [List.mem_map] at h1'
        obtain ⟨L₀, _, rfl⟩ := h1'
        omega
      · rw [List.mem_replicate] at h2'
        omega
    set c₀ := repSum (D - 1) Ls_full 0
    have hup_c0 : Macaulay.up (D - 1) c₀ = repLift (D - 1) Ls_full 0 :=
      up_repSum_eq_repLift (D - 1) Ls_full hLs_full_len.le hLs_full_pair hLs_full_pos
    have hstrict_up := fullRepLift_add_strict hLs_full_ne hLs_full_pair hLs_full_pos hr_pos
    rw [hLs_full_len] at hstrict_up
    have hdef_D : evalFun (u ++ [g]) D + (c₀ + r) = N_binom D (u.length + 1) := by
      have hdiff := evalFun_append_letter_replicate_one u hg.1 0 (by omega : g ≤ D)
      simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hdiff
      have hgen_D : ((genUnits D g h).map (fun e => N_binom e 1)).sum =
          ∑ a ∈ Finset.Icc 1 (g - 1), evalFun u (a - 1) * K_binom (D - a) 1 := by
        rw [hgen_sum (fun e => N_binom e 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_Icc.mp ha
        rw [K_binom_eq_N_binom (by omega : 1 ≤ D - a)]
      have hprev := hLs_D 1
      rw [repSum_succ_shift] at hprev
      have htake_rep : repSum avail.length (List.replicate avail.length 1) 0 =
          ((initAvail avail.length).map (fun b => N_binom b 1)).sum := by
        simpa [List.take_length, initAvail_length] using
          repSum_replicate_one_eq_map avail.length avail.length 0 le_rfl
      have hc₀_eq : c₀ = repSum (D - 1) (Ls.map (· + 1)) 0 +
          repSum avail.length (List.replicate avail.length 1) 0 := by
        have := hinv.avail_le
        dsimp only [c₀, Ls_full]
        rw [repSum_append, List.length_map, hLs_len,
          show D - 1 - (D - 1 - avail.length) = avail.length by omega]
      simp only [List.map_append, List.sum_append] at hu_sum0
      omega
    have hdef_D1 : evalFun (u ++ [g]) (D + 1) + (Macaulay.up (D - 1) c₀ + r) =
        N_binom (D + 1) (u.length + 1) := by
      have hdiff := evalFun_append_letter_replicate_one u hg.1 0 (by omega : g ≤ D + 1)
      simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hdiff
      have hgen_D1 : ((genUnits D g h).map (fun e => N_binom (e + 1) 1)).sum =
          ∑ a ∈ Finset.Icc 1 (g - 1), evalFun u (a - 1) * K_binom (D + 1 - a) 1 := by
        rw [hgen_sum (fun e => N_binom (e + 1) 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_Icc.mp ha
        rw [K_binom_eq_N_binom (by omega : 1 ≤ D + 1 - a),
          show D - a + 1 = D + 1 - a by omega]
      have hprev := hLs_D1 1
      rw [repLift_succ_shift] at hprev
      have htake_rep : repLift avail.length (List.replicate avail.length 1) 0 =
          ((initAvail avail.length).map (fun b => N_binom (b + 1) 1)).sum := by
        simpa [List.take_length, initAvail_length] using
          repLift_replicate_one_eq_map avail.length avail.length 0 le_rfl
      have hup_eq : Macaulay.up (D - 1) c₀ = repLift (D - 1) (Ls.map (· + 1)) 0 +
          repLift avail.length (List.replicate avail.length 1) 0 := by
        have := hinv.avail_le
        rw [hup_c0]
        dsimp only [Ls_full]
        rw [repLift_append, List.length_map, hLs_len,
          show D - 1 - (D - 1 - avail.length) = avail.length by omega]
      simp only [List.map_append, List.sum_append] at hu_sum1
      omega
    have hu_g : ValidWord D (u ++ [g]) := by
      cases u with
      | nil => simp [ValidWord] at hu
      | cons a rest =>
        refine ⟨by simpa using hu.1, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hu.2 x hx'
        · rw [List.mem_singleton.mp hx']; exact hg
    by_cases hband : N_binom D u.length < evalFun (u ++ [g]) D
    · have hch1 : Nat.choose ((u.length + 1 + D - 1) - 1) D < evalFun (u ++ [g]) D := by
        have h1' : Nat.choose (u.length + D - 1) D = N_binom D u.length := by
          rw [← N_binom_eq_choose (by omega)]
        rw [show u.length + 1 + D - 1 - 1 = u.length + D - 1 by omega, h1']
        exact hband
      have hch2 : evalFun (u ++ [g]) D ≤ Nat.choose (u.length + 1 + D - 1) D := by
        rw [← N_binom_eq_choose (by omega)]
        simpa using evalFun_le_N_binom (u ++ [g]) (i := D) (by omega)
      have hpb := Macaulay.Phi_band hD hch1 hch2
      have hND : Nat.choose (u.length + 1 + D - 1) D = N_binom D (u.length + 1) := by
        rw [← N_binom_eq_choose (by omega)]
      have hND1 : Nat.choose (u.length + 1 + D - 1 + 1) (D + 1) =
          N_binom (D + 1) (u.length + 1) := by
        rw [N_binom_eq_choose (by omega)]
        congr 1; omega
      rw [hND, hND1] at hpb
      have hcr : N_binom D (u.length + 1) - evalFun (u ++ [g]) D = c₀ + r := by omega
      rw [hcr] at hpb
      dsimp only [c₀] at hdef_D1 hpb
      omega
    · push_neg at hband
      have hle_phi : Macaulay.Phi D (evalFun (u ++ [g]) D) ≤ evalFun (u ++ [g]) (D + 1) := by
        have h1 := Phi_hD_le_hD1 (by omega : 1 ≤ D) hu_g
        rwa [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) (fun x hx => (hu_g.2 x hx).2)]
          at h1
      refine lt_of_le_of_ne hle_phi ?_
      intro heq
      have heq' : OpenProb1.hD1 D (u ++ [g]) = Macaulay.Phi D (OpenProb1.hD D (u ++ [g])) := by
        rw [hD_eq_evalFun (D := D) (by omega),
          hD1_eq_evalFun (D := D) (by omega) (fun x hx => (hu_g.2 x hx).2)]
        exact heq.symm
      have hlen_eq := ((evalWord_eq_Phi_iff_canonical hD hu_g).mp heq').1
      have hspec := band_spec (by omega : 1 ≤ D) (hD_pos_of_valid hu_g)
      rw [← hlen_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        hD_eq_evalFun (by omega)] at hspec
      omega

private theorem strict_excess_step {D g : ℕ} (hD : 2 ≤ D) (hg : 1 ≤ g ∧ g ≤ D)
    {u : EntryWord} (hu : ValidWord D u)
    (hex : Macaulay.Phi D (evalFun u D) < evalFun u (D + 1)) :
    Macaulay.Phi D (evalFun (u ++ [g]) D) < evalFun (u ++ [g]) (D + 1) := by
  have hu_g : ValidWord D (u ++ [g]) := by
    cases u with
    | nil => simp [ValidWord] at hu
    | cons a rest =>
      refine ⟨by simpa using hu.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hu.2 x hx'
      · rw [List.mem_singleton.mp hx']; exact hg
  have hpeel := P_peel_take_le hD hu_g (t := (u ++ [g]).length) (by simp) le_rfl
  rw [List.take_length, show (u ++ [g]).length - 1 = u.length by simp,
    List.take_left, hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)] at hpeel
  have hphi := Phi_eq_add_Phi_P_peel hD (evalFun (u ++ [g]) D)
  have hmono : Macaulay.Phi D (P_peel D (evalFun (u ++ [g]) D)) ≤
      Macaulay.Phi D (evalFun u D) :=
    (Macaulay.Phi_strictMono (by omega : 1 ≤ D)).monotone hpeel
  have hsucc : evalFun (u ++ [g]) (D + 1) = evalFun u (D + 1) + evalFun (u ++ [g]) D := by
    rw [evalFun_succ, if_neg (by omega)]
  omega

private theorem strict_excess_append {D : ℕ} (hD : 2 ≤ D) :
    ∀ (suf u : EntryWord),
      ValidWord D u → (∀ g ∈ suf, 1 ≤ g ∧ g ≤ D) →
      Macaulay.Phi D (evalFun u D) < evalFun u (D + 1) →
      Macaulay.Phi D (evalFun (u ++ suf) D) < evalFun (u ++ suf) (D + 1)
  | [], u, _, _, hex => by simpa using hex
  | g :: gs, u, hu, hsuf, hex => by
    have hg : 1 ≤ g ∧ g ≤ D := hsuf g List.mem_cons_self
    have hgs : ∀ x ∈ gs, 1 ≤ x ∧ x ≤ D := fun x hx => hsuf x (List.mem_cons_of_mem g hx)
    have hu_g : ValidWord D (u ++ [g]) := by
      cases u with
      | nil => simp [ValidWord] at hu
      | cons a rest =>
        refine ⟨by simpa using hu.1, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hu.2 x hx'
        · rw [List.mem_singleton.mp hx']; exact hg
    simpa [List.append_assoc] using
      strict_excess_append hD gs (u ++ [g]) hu_g hgs (strict_excess_step hD hg hu hex)

private theorem matchingRuleLoop_none_excess {D : ℕ} (hD : 2 ≤ D) :
    ∀ (suf u avail h pending : List ℕ),
      ValidWord D u → (∀ g ∈ suf, 1 ≤ g ∧ g ≤ D) →
      LoopInv D u avail h pending →
      matchingRuleLoop D (avail, h, pending) suf = none →
      Macaulay.Phi D (evalFun (u ++ suf) D) < evalFun (u ++ suf) (D + 1)
  | [], _, _, _, _, _, _, _, hloop => by simp [matchingRuleLoop] at hloop
  | g :: gs, u, avail, h, pending, hu, hsuf, hinv, hloop => by
    have hg : 1 ≤ g ∧ g ≤ D := hsuf g List.mem_cons_self
    have hgs : ∀ x ∈ gs, 1 ≤ x ∧ x ≤ D := fun x hx => hsuf x (List.mem_cons_of_mem g hx)
    have hu_g : ValidWord D (u ++ [g]) := by
      cases u with
      | nil => simp [ValidWord] at hu
      | cons a rest =>
        refine ⟨by simpa using hu.1, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hu.2 x hx'
        · rw [List.mem_singleton.mp hx']; exact hg
    simp only [matchingRuleLoop] at hloop
    cases hs : matchingRuleStep D (avail, h, pending) g with
    | none =>
      have hex := first_failure_excess hD hg hu hinv hs
      simpa [List.append_assoc] using strict_excess_append hD gs (u ++ [g]) hu_g hgs hex
    | some st' =>
      rcases st' with ⟨av1, h1, pend1⟩
      rw [hs] at hloop
      have hinv1 := loopInv_step hD hg hu hinv hs
      simpa [List.append_assoc] using
        matchingRuleLoop_none_excess hD gs (u ++ [g]) av1 h1 pend1 hu_g hgs hinv1 hloop

/-- **Semantic Bridge Theorem:**
For all `D ≥ 2` and `ValidWord D w`, the greedy degree-matching evaluator succeeds with
`some (evalFun w D)` if and only if `w` attains exact Macaulay equality
`evalFun w (D + 1) = Macaulay.Phi D (evalFun w D)`. -/
theorem matchingRuleEval_iff_exact {D : ℕ} (hD : 2 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    matchingRuleEval D w = some (evalFun w D) ↔
      evalFun w (D + 1) = Macaulay.Phi D (evalFun w D) := by
  cases w with
  | nil => simp [ValidWord] at hw
  | cons a tail =>
    have ha : a = 1 := by
      simpa [ValidWord] using hw.1
    subst ha
    have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun g hg => by
      rw [List.mem_singleton.mp hg]; exact ⟨le_rfl, by omega⟩⟩
    have htail : ∀ g ∈ tail, 1 ≤ g ∧ g ≤ D :=
      fun g hg => hw.2 g (List.mem_cons_of_mem 1 hg)
    have hinv0 := loopInv_init hD
    constructor
    · intro heval
      simp only [matchingRuleEval] at heval
      cases hl : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) tail with
      | none => rw [hl] at heval; simp at heval
      | some st =>
        rcases st with ⟨avail', h', pending'⟩
        have hinv := loopInv_loop hD tail [1] (initAvail (D - 1)) (List.replicate D 1) []
          avail' h' pending' hw1 htail hinv0 hl
        simp only [List.singleton_append] at hinv
        obtain ⟨Ls, hLs_len, hLs_pair, hLs_pos, hLs_D, hLs_D1⟩ := hinv.matched_ex
        have h0 := hLs_D 0
        have h1 := hLs_D1 0
        have hpend0 : (pending'.map (fun p => N_binom p 0)).sum = 0 := by
          simp only [N_binom_zero_right]
          exact List.sum_eq_zero (fun x hx => by
            rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; rfl)
        have hpend1 : (pending'.map (fun p => N_binom (p + 1) 0)).sum = 0 := by
          simp only [N_binom_zero_right]
          exact List.sum_eq_zero (fun x hx => by
            rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; rfl)
        simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at h0 h1
        rw [hpend0, Nat.add_zero] at h0
        rw [hpend1, Nat.add_zero] at h1
        set c := repSum (D - 1) Ls 0
        have hup : Macaulay.up (D - 1) c = repLift (D - 1) Ls 0 :=
          up_repSum_eq_repLift (D - 1) Ls (by omega) hLs_pair (fun L hL => (hLs_pos L hL).1)
        have hc_lt : c < N_binom (D - 1) (1 :: tail).length := by
          have hle_rep := repSum_le_replicate (d := D - 1) (m := (1 :: tail).length - 1)
            (Ls := Ls) (by omega) (fun L hL => (hLs_pos L hL).2)
          have hadd1 := repSum_replicate_add_one (D - 1) ((1 :: tail).length - 1)
          rw [show (1 :: tail).length - 1 + 1 = (1 :: tail).length by simp] at hadd1
          omega
        have hpas : N_binom D (1 :: tail).length =
            N_binom D ((1 :: tail).length - 1) + N_binom (D - 1) (1 :: tail).length := by
          have := N_binom_pascal (j := D - 1) (n := (1 :: tail).length) (by omega) (by simp)
          rwa [show D - 1 + 1 = D by omega] at this
        have hband1 : Nat.choose (((1 :: tail).length + D - 1) - 1) D < evalFun (1 :: tail) D := by
          rw [show (1 :: tail).length + D - 1 - 1 = ((1 :: tail).length - 1) + D - 1 by
            simp only [List.length_cons]; omega, ← N_binom_eq_choose (by omega)]
          omega
        have hband2 : evalFun (1 :: tail) D ≤ Nat.choose ((1 :: tail).length + D - 1) D := by
          rw [← N_binom_eq_choose (by omega)]
          exact evalFun_le_N_binom (1 :: tail) (by omega)
        have hpb := Macaulay.Phi_band hD hband1 hband2
        have hND : Nat.choose ((1 :: tail).length + D - 1) D = N_binom D (1 :: tail).length := by
          rw [← N_binom_eq_choose (by omega)]
        have hND1 : Nat.choose ((1 :: tail).length + D - 1 + 1) (D + 1) =
            N_binom (D + 1) (1 :: tail).length := by
          rw [N_binom_eq_choose (by omega)]
          congr 1; omega
        rw [hND, hND1] at hpb
        have hc_eq : N_binom D (1 :: tail).length - evalFun (1 :: tail) D = c := by omega
        rw [hc_eq, hup] at hpb
        omega
    · intro hexact
      simp only [matchingRuleEval]
      cases hl : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) tail with
      | none =>
        have hlt := matchingRuleLoop_none_excess hD tail [1]
          (initAvail (D - 1)) (List.replicate D 1) [] hw1 htail hinv0 hl
        simp only [List.singleton_append] at hlt
        omega
      | some st =>
        rcases st with ⟨avail', h', pending'⟩
        have hinv := loopInv_loop hD tail [1] (initAvail (D - 1)) (List.replicate D 1) []
          avail' h' pending' hw1 htail hinv0 hl
        simp only [List.singleton_append] at hinv
        have hh : h'.getLastD 0 = evalFun (1 :: tail) D := by
          have := hD_eq_evalFun (by omega : 1 ≤ D) (1 :: tail)
          unfold OpenProb1.hD at this
          rwa [← hinv.h_eq] at this
        dsimp only
        rw [hh]

/-- `hD` / `hD1` formulation of `matchingRuleEval_iff_exact`. -/
theorem matchingRuleEval_iff_hD {D : ℕ} (hD_ge : 2 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    matchingRuleEval D w = some (hD D w) ↔
      hD1 D w = Macaulay.Phi D (hD D w) := by
  rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) (fun g hg => (hw.2 g hg).2)]
  exact matchingRuleEval_iff_exact hD_ge hw

/-! ### Part 4C: Higher-`D` `E_D` Band-Cardinality Theorems -/

/-- Exact elements in band `n` for dimension `D`: `{x ∈ (N_D(n - 1), N_D(n)] : isExact D x}`. -/
noncomputable def exactBandSet (D n : ℕ) : Finset ℕ :=
  letI := Classical.decPred (isExact D)
  (Finset.Icc (N_binom D (n - 1) + 1) (N_binom D n)).filter (isExact D)

theorem exactBandSet_card_eq (D n : ℕ) [DecidablePred (isExact D)] :
    ((Finset.Icc (N_binom D (n - 1) + 1) (N_binom D n)).filter (isExact D)).card =
      (exactBandSet D n).card := by
  unfold exactBandSet
  congr 1
  ext x
  simp only [Finset.mem_filter]

/-- All entry words of length `m` over `1..D`. -/
def allWordsOfLen (D : ℕ) : ℕ → Finset EntryWord
  | 0 => {[]}
  | m + 1 => (Finset.Icc 1 D).biUnion fun g => (allWordsOfLen D m).image (g :: ·)

private theorem mem_allWordsOfLen {D m : ℕ} {w : EntryWord} :
    w ∈ allWordsOfLen D m ↔ w.length = m ∧ ∀ g ∈ w, 1 ≤ g ∧ g ≤ D := by
  induction m generalizing w with
  | zero =>
    simp only [allWordsOfLen, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _⟩; exact List.length_eq_zero_iff.mp hl
  | succ m ih =>
    simp only [allWordsOfLen, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, v, hv, rfl⟩
      obtain ⟨hvl, hvmem⟩ := ih.mp hv
      refine ⟨by simp [hvl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hg
      · exact hvmem x hx'
    · rintro ⟨hl, hw⟩
      cases w with
      | nil => simp at hl
      | cons g v =>
        refine ⟨g, hw g List.mem_cons_self, v, ih.mpr ⟨by simpa using hl, ?_⟩, rfl⟩
        intro x hx
        exact hw x (List.mem_cons_of_mem g hx)

/-- All normalized words `ValidWord D w` of length `n`. -/
def validWordsOfLen (D n : ℕ) : Finset EntryWord :=
  if n = 0 then ∅ else (allWordsOfLen D (n - 1)).image (1 :: ·)

private theorem mem_validWordsOfLen {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) {w : EntryWord} :
    w ∈ validWordsOfLen D n ↔ ValidWord D w ∧ w.length = n := by
  simp only [validWordsOfLen, if_neg (by omega : n ≠ 0), Finset.mem_image, mem_allWordsOfLen]
  constructor
  · rintro ⟨v, ⟨hvl, hvmem⟩, rfl⟩
    refine ⟨⟨rfl, fun x hx => ?_⟩, by simp [hvl]; omega⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨le_rfl, hD⟩
    · exact hvmem x hx'
  · rintro ⟨hw, hl⟩
    cases w with
    | nil => simp [ValidWord] at hw
    | cons a v =>
      have ha : a = 1 := by simpa [ValidWord] using hw.1
      subst ha
      refine ⟨v, ⟨by simp at hl; omega, fun x hx => hw.2 x (List.mem_cons_of_mem 1 hx)⟩, rfl⟩

/-- All normalized words of length `n` accepted by `matchingRuleEval D`. -/
def acceptedWords (D n : ℕ) : Finset EntryWord :=
  (validWordsOfLen D n).filter (fun w => (matchingRuleEval D w).isSome)

private theorem matchingRuleEval_eq_some_of_isSome {D : ℕ} (hD : 2 ≤ D) {w : EntryWord}
    (hw : ValidWord D w) (hs : (matchingRuleEval D w).isSome = true) :
    matchingRuleEval D w = some (evalFun w D) := by
  cases w with
  | nil => simp [ValidWord] at hw
  | cons a tail =>
    have ha : a = 1 := by simpa [ValidWord] using hw.1
    subst ha
    have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun g hg => by
      rw [List.mem_singleton.mp hg]; exact ⟨le_rfl, by omega⟩⟩
    have htail : ∀ g ∈ tail, 1 ≤ g ∧ g ≤ D :=
      fun g hg => hw.2 g (List.mem_cons_of_mem 1 hg)
    simp only [matchingRuleEval] at hs ⊢
    cases hl : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) tail with
    | none => rw [hl] at hs; simp at hs
    | some st =>
      rcases st with ⟨avail', h', pending'⟩
      have hinv := loopInv_loop hD tail [1] (initAvail (D - 1)) (List.replicate D 1) []
        avail' h' pending' hw1 htail (loopInv_init hD) hl
      simp only [List.singleton_append] at hinv
      have hh : h'.getLastD 0 = evalFun (1 :: tail) D := by
        have := hD_eq_evalFun (by omega : 1 ≤ D) (1 :: tail)
        unfold OpenProb1.hD at this
        rwa [← hinv.h_eq] at this
      dsimp only
      rw [hh]

private theorem exactBandSet_card_eq_acceptedWords {D n : ℕ} (hD : 2 ≤ D) (hn : 1 ≤ n) :
    (exactBandSet D n).card = (acceptedWords D n).card := by
  classical
  symm
  unfold exactBandSet
  refine Finset.card_bij (fun w _ => evalFun w D) ?_ ?_ ?_
  · intro w hw
    simp only [acceptedWords, Finset.mem_filter, mem_validWordsOfLen (by omega : 1 ≤ D) hn] at hw
    rcases hw with ⟨⟨hvw, hlen⟩, hsome⟩
    have hev := matchingRuleEval_eq_some_of_isSome hD hvw hsome
    have hexact := (matchingRuleEval_iff_exact hD hvw).mp hev
    have hD_eval : OpenProb1.hD D w = evalFun w D := hD_eq_evalFun (D := D) (by omega) w
    have hD1_eval : OpenProb1.hD1 D w = evalFun w (D + 1) :=
      hD1_eq_evalFun (D := D) (by omega) (fun g hg => (hvw.2 g hg).2)
    have hcan := ((evalWord_eq_Phi_iff_canonical hD hvw).mp
      (by rw [hD_eval, hD1_eval]; exact hexact)).1
    have hband := band_spec (by omega : 1 ≤ D) (hD_pos_of_valid hvw)
    rw [← hcan, hlen, hD_eval] at hband
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hband.2⟩, w, hvw, hD_eval, ?_⟩
    rw [hD1_eval, hexact]
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [acceptedWords, Finset.mem_filter, mem_validWordsOfLen (by omega : 1 ≤ D) hn]
      at hw₁ hw₂
    have hev₁ := matchingRuleEval_eq_some_of_isSome hD hw₁.1.1 hw₁.2
    have hev₂ := matchingRuleEval_eq_some_of_isSome hD hw₂.1.1 hw₂.2
    have hex₁ := (matchingRuleEval_iff_exact hD hw₁.1.1).mp hev₁
    have hex₂ := (matchingRuleEval_iff_exact hD hw₂.1.1).mp hev₂
    dsimp only at heq
    refine canonical_word_unique hD hw₁.1.1 hw₂.1.1 ?_ ?_ ?_
    · rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)]; exact heq
    · rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) (fun g hg => (hw₁.1.1.2 g hg).2)]
      exact hex₁
    · rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) (fun g hg => (hw₂.1.1.2 g hg).2)]
      exact hex₂
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hx1, hx2⟩, w, hvw, hx_eq, hphi_eq⟩
    have hband : band D x = n := band_eq_of (by omega : 1 ≤ D) (by omega) hx2
    have hlen : w.length = n := by
      have hcan := ((evalWord_eq_Phi_iff_canonical hD hvw).mp (by rw [hx_eq]; exact hphi_eq)).1
      rw [hx_eq, hband] at hcan
      exact hcan
    have hex_eval : evalFun w (D + 1) = Macaulay.Phi D (evalFun w D) := by
      rw [← hD_eq_evalFun (D := D) (by omega) w,
        ← hD1_eq_evalFun (D := D) (by omega) (fun g hg => (hvw.2 g hg).2), hx_eq]
      exact hphi_eq
    have hev := (matchingRuleEval_iff_exact hD hvw).mpr hex_eval
    refine ⟨w, ?_, ?_⟩
    · simp only [acceptedWords, Finset.mem_filter, mem_validWordsOfLen (by omega : 1 ≤ D) hn]
      exact ⟨⟨hvw, hlen⟩, by rw [hev]; rfl⟩
    · dsimp only
      rw [← hD_eq_evalFun (D := D) (by omega) w]
      exact hx_eq

/-- All binary words of length `rem` over `{1, 2}`. -/
def binWords : ℕ → Finset EntryWord
  | 0 => {[]}
  | rem + 1 => (binWords rem).image (1 :: ·) ∪ (binWords rem).image (2 :: ·)

private theorem mem_binWords {rem : ℕ} {v : EntryWord} :
    v ∈ binWords rem ↔ v.length = rem ∧ ∀ g ∈ v, g = 1 ∨ g = 2 := by
  induction rem generalizing v with
  | zero =>
    simp only [binWords, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _⟩; exact List.length_eq_zero_iff.mp hl
  | succ rem ih =>
    simp only [binWords, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · obtain ⟨hul, hum⟩ := ih.mp hu
        refine ⟨by simp [hul], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · left; rfl
        · exact hum x hx'
      · obtain ⟨hul, hum⟩ := ih.mp hu
        refine ⟨by simp [hul], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · right; rfl
        · exact hum x hx'
    · rintro ⟨hl, hv⟩
      cases v with
      | nil => simp at hl
      | cons g u =>
        have hgu : u ∈ binWords rem := ih.mpr ⟨by simpa using hl, fun x hx =>
          hv x (List.mem_cons_of_mem g hx)⟩
        rcases hv g List.mem_cons_self with rfl | rfl
        · left; exact ⟨u, hgu, rfl⟩
        · right; exact ⟨u, hgu, rfl⟩

/-- Boolean acceptance predicate matching `dfsSuffix`. -/
def acceptsBin (D : ℕ) (avail pending : List ℕ) : EntryWord → Bool
  | [] => true
  | 1 :: vs =>
      match matchDegrees pending avail [] with
      | none => false
      | some (av1, pend1) => acceptsBin D av1 pend1 vs
  | 2 :: vs =>
      match matchDegrees (pending ++ [D - 1]) avail [] with
      | none => false
      | some (av2, pend2) => acceptsBin D av2 pend2 vs
  | _ :: _ => false

/-- Distance from the right end to the leftmost `2` in a binary suffix (`0` if all `1`s). -/
def firstTwoDist : EntryWord → ℕ
  | [] => 0
  | 1 :: vs => firstTwoDist vs
  | 2 :: vs => vs.length + 1
  | _ :: vs => firstTwoDist vs

/-- Accepted binary words of length `rem` from `(avail, pending)`. -/
def binAcceptSet (D : ℕ) (avail pending : List ℕ) (rem : ℕ) : Finset EntryWord :=
  (binWords rem).filter (fun v => acceptsBin D avail pending v)

private theorem dfsSuffix_eq_binWords (D : ℕ) (avail pending : List ℕ) (rem : ℕ) :
    (dfsSuffix D avail pending rem).1 = (binAcceptSet D avail pending rem).card ∧
    (dfsSuffix D avail pending rem).2 =
      ∑ v ∈ binAcceptSet D avail pending rem, firstTwoDist v := by
  induction rem generalizing avail pending with
  | zero =>
    have hf : binAcceptSet D avail pending 0 = {[]} := by
      ext v
      simp only [binAcceptSet, Finset.mem_filter, binWords, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by subst h; rfl⟩⟩
    simp [dfsSuffix, hf, firstTwoDist]
  | succ rem ih =>
    have hdisj : Disjoint ((binWords rem).image (1 :: ·)) ((binWords rem).image (2 :: ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨u, _, rfl⟩ := hx1
      obtain ⟨v, _, hv⟩ := hx2
      simp at hv
    have hfilter : binAcceptSet D avail pending (rem + 1) =
        ((binWords rem).image (1 :: ·)).filter (fun v => acceptsBin D avail pending v) ∪
        ((binWords rem).image (2 :: ·)).filter (fun v => acceptsBin D avail pending v) := by
      simp [binAcceptSet, binWords, Finset.filter_union]
    have hdisj_f : Disjoint
        (((binWords rem).image (1 :: ·)).filter (fun v => acceptsBin D avail pending v))
        (((binWords rem).image (2 :: ·)).filter (fun v => acceptsBin D avail pending v)) :=
      Finset.disjoint_filter_filter hdisj
    have hbranch1 :
        ((binWords rem).image (1 :: ·)).filter (fun v => acceptsBin D avail pending v) =
          match matchDegrees pending avail [] with
          | none => ∅
          | some (av1, pend1) => (binAcceptSet D av1 pend1 rem).image (1 :: ·) := by
      cases hm : matchDegrees pending avail [] with
      | none =>
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨u, _, rfl⟩ hacc
        simp [acceptsBin, hm] at hacc
      | some p =>
        rcases p with ⟨av1, pend1⟩
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, binAcceptSet]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hacc⟩
          simp only [acceptsBin, hm] at hacc
          exact ⟨u, ⟨hu, hacc⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hacc⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, by simp [acceptsBin, hm, hacc]⟩
    have hbranch2 :
        ((binWords rem).image (2 :: ·)).filter (fun v => acceptsBin D avail pending v) =
          match matchDegrees (pending ++ [D - 1]) avail [] with
          | none => ∅
          | some (av2, pend2) => (binAcceptSet D av2 pend2 rem).image (2 :: ·) := by
      cases hm : matchDegrees (pending ++ [D - 1]) avail [] with
      | none =>
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨u, _, rfl⟩ hacc
        simp [acceptsBin, hm] at hacc
      | some p =>
        rcases p with ⟨av2, pend2⟩
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, binAcceptSet]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hacc⟩
          simp only [acceptsBin, hm] at hacc
          exact ⟨u, ⟨hu, hacc⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hacc⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, by simp [acceptsBin, hm, hacc]⟩
    have hinj1 : Function.Injective (fun u : EntryWord => (1 :: u)) :=
      fun _ _ h => (List.cons.inj h).2
    have hinj2 : Function.Injective (fun u : EntryWord => (2 :: u)) :=
      fun _ _ h => (List.cons.inj h).2
    have hr1 :
        ((match matchDegrees pending avail [] with
          | none => (0, 0)
          | some (av1, pend1) => dfsSuffix D av1 pend1 rem).1) =
          (((binWords rem).image (1 :: ·)).filter (fun v => acceptsBin D avail pending v)).card ∧
        ((match matchDegrees pending avail [] with
          | none => (0, 0)
          | some (av1, pend1) => dfsSuffix D av1 pend1 rem).2) =
          ∑ v ∈ ((binWords rem).image (1 :: ·)).filter (fun v => acceptsBin D avail pending v),
            firstTwoDist v := by
      rw [hbranch1]
      cases hm : matchDegrees pending avail [] with
      | none => simp
      | some p =>
        rcases p with ⟨av1, pend1⟩
        obtain ⟨ih1, ih2⟩ := ih av1 pend1
        rw [Finset.card_image_of_injective _ hinj1, Finset.sum_image (fun _ _ _ _ h => hinj1 h)]
        refine ⟨ih1, ?_⟩
        rw [ih2]
        refine Finset.sum_congr rfl fun u _ => rfl
    have hr2 :
        ((match matchDegrees (pending ++ [D - 1]) avail [] with
          | none => (0, 0)
          | some (av2, pend2) =>
              let sub := dfsSuffix D av2 pend2 rem
              (sub.1, sub.1 * (rem + 1))).1) =
          (((binWords rem).image (2 :: ·)).filter (fun v => acceptsBin D avail pending v)).card ∧
        ((match matchDegrees (pending ++ [D - 1]) avail [] with
          | none => (0, 0)
          | some (av2, pend2) =>
              let sub := dfsSuffix D av2 pend2 rem
              (sub.1, sub.1 * (rem + 1))).2) =
          ∑ v ∈ ((binWords rem).image (2 :: ·)).filter (fun v => acceptsBin D avail pending v),
            firstTwoDist v := by
      rw [hbranch2]
      cases hm : matchDegrees (pending ++ [D - 1]) avail [] with
      | none => simp
      | some p =>
        rcases p with ⟨av2, pend2⟩
        obtain ⟨ih1, _⟩ := ih av2 pend2
        rw [Finset.card_image_of_injective _ hinj2, Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
        refine ⟨ih1, ?_⟩
        dsimp only
        rw [ih1]
        have hsum : ∑ u ∈ binAcceptSet D av2 pend2 rem, firstTwoDist (2 :: u) =
            ∑ _ ∈ binAcceptSet D av2 pend2 rem, (rem + 1) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_len : u.length = rem := (mem_binWords.mp (Finset.mem_filter.mp hu).1).1
          simp [firstTwoDist, hu_len]
        rw [hsum, Finset.sum_const, smul_eq_mul]
    rw [dfsSuffix]
    dsimp only
    rw [hfilter, Finset.card_union_of_disjoint hdisj_f, Finset.sum_union hdisj_f]
    exact ⟨congrArg₂ (· + ·) hr1.1 hr2.1, congrArg₂ (· + ·) hr1.2 hr2.2⟩

private theorem genUnits_one (D : ℕ) (h : List ℕ) : genUnits D 1 h = [] := rfl

private theorem genUnits_two (D : ℕ) (h : List ℕ) : genUnits D 2 h = [D - 1] := by
  simp [genUnits, genUnits.go]

private theorem matchingRuleLoop_append (D : ℕ) :
    ∀ (u v : EntryWord) (st : List ℕ × List ℕ × List ℕ),
      matchingRuleLoop D st (u ++ v) =
        match matchingRuleLoop D st u with
        | none => none
        | some st' => matchingRuleLoop D st' v
  | [], v, st => by simp [matchingRuleLoop]
  | g :: u, v, st => by
    simp only [List.cons_append, matchingRuleLoop]
    cases hs : matchingRuleStep D st g with
    | none => simp
    | some st' => exact matchingRuleLoop_append D u v st'

private theorem matchingRuleLoop_bin_iff (D : ℕ) :
    ∀ (v : EntryWord) (avail h pending : List ℕ),
      (∀ g ∈ v, g = 1 ∨ g = 2) →
      ((matchingRuleLoop D (avail, h, pending) v).isSome = true ↔
        acceptsBin D avail pending v = true)
  | [], avail, h, pending, _ => by simp [matchingRuleLoop, acceptsBin]
  | g :: vs, avail, h, pending, hv => by
    have hvs : ∀ x ∈ vs, x = 1 ∨ x = 2 := fun x hx => hv x (List.mem_cons_of_mem g hx)
    rcases hv g List.mem_cons_self with rfl | rfl
    · simp only [matchingRuleLoop, matchingRuleStep, genUnits_one, List.append_nil, acceptsBin]
      cases hm : matchDegrees pending avail [] with
      | none => simp
      | some p =>
        rcases p with ⟨av1, pend1⟩
        exact matchingRuleLoop_bin_iff D vs av1 (extendState h 1) pend1 hvs
    · simp only [matchingRuleLoop, matchingRuleStep, genUnits_two, acceptsBin]
      cases hm : matchDegrees (pending ++ [D - 1]) avail [] with
      | none => simp
      | some p =>
        rcases p with ⟨av2, pend2⟩
        exact matchingRuleLoop_bin_iff D vs av2 (extendState h 2) pend2 hvs

private theorem matchingRuleLoop_replicate_one_nil (D : ℕ) :
    ∀ (m : ℕ) (avail h : List ℕ),
      ∃ h', matchingRuleLoop D (avail, h, []) (List.replicate m 1) = some (avail, h', [])
  | 0, avail, h => ⟨h, rfl⟩
  | m + 1, avail, h => by
    simp only [List.replicate_succ, matchingRuleLoop, matchingRuleStep, genUnits_one,
      List.append_nil, matchDegrees, sortDesc]
    exact matchingRuleLoop_replicate_one_nil D m avail (extendState h 1)

private theorem acceptsBin_replicate_one_nil (D : ℕ) :
    ∀ (m : ℕ) (avail : List ℕ) (v : EntryWord),
      acceptsBin D avail [] (List.replicate m 1 ++ v) = acceptsBin D avail [] v
  | 0, avail, v => rfl
  | m + 1, avail, v => by
    simp only [List.replicate_succ, List.cons_append, acceptsBin, matchDegrees, sortDesc]
    exact acceptsBin_replicate_one_nil D m avail v

private theorem firstTwoDist_replicate_one_append :
    ∀ (m : ℕ) (v : EntryWord), firstTwoDist (List.replicate m 1 ++ v) = firstTwoDist v
  | 0, _ => rfl
  | m + 1, v => by
    simp only [List.replicate_succ, List.cons_append, firstTwoDist]
    exact firstTwoDist_replicate_one_append m v

private theorem firstTwoDist_split :
    ∀ {rem : ℕ} {v : EntryWord}, v ∈ binWords rem →
      firstTwoDist v ≤ rem ∧
      v = List.replicate (rem - firstTwoDist v) 1 ++ v.drop (rem - firstTwoDist v) ∧
      (firstTwoDist v = 0 →
        v = List.replicate rem 1 ∧ v.drop (rem - firstTwoDist v) = []) ∧
      (1 ≤ firstTwoDist v →
        (v.drop (rem - firstTwoDist v)).length = firstTwoDist v ∧
        (v.drop (rem - firstTwoDist v)).head? = some 2 ∧
        ∀ g ∈ v.drop (rem - firstTwoDist v), g = 1 ∨ g = 2)
  | 0, v, hv => by
    rw [binWords, Finset.mem_singleton] at hv
    subst hv
    simp [firstTwoDist]
  | rem + 1, v, hv => by
    obtain ⟨hv_len, hv_mem⟩ := mem_binWords.mp hv
    cases v with
    | nil => simp at hv_len
    | cons g vs =>
      have hvs : vs ∈ binWords rem := mem_binWords.mpr
        ⟨by simpa using hv_len, fun x hx => hv_mem x (List.mem_cons_of_mem g hx)⟩
      rcases hv_mem g List.mem_cons_self with rfl | rfl
      · obtain ⟨hm_le, hsplit, h0, h1⟩ := firstTwoDist_split hvs
        simp only [firstTwoDist]
        have hsub : rem + 1 - firstTwoDist vs = (rem - firstTwoDist vs) + 1 := by omega
        rw [hsub, List.replicate_succ, List.drop_succ_cons, List.cons_append]
        refine ⟨by omega, congrArg (1 :: ·) hsplit, ?_, ?_⟩
        · intro hz
          obtain ⟨hvs_eq, hdrop_eq⟩ := h0 hz
          exact ⟨by rw [hvs_eq, ← List.replicate_succ], hdrop_eq⟩
        · intro hpos
          exact h1 hpos
      · simp only [firstTwoDist]
        have hvs_len : vs.length = rem := by simpa using hv_len
        rw [hvs_len, Nat.sub_self, List.replicate_zero, List.drop_zero, List.nil_append]
        refine ⟨le_rfl, rfl, fun hz => by omega, fun _ => ?_⟩
        refine ⟨by simp [hvs_len], rfl, hv_mem⟩

private theorem matchDegrees_pend_nonempty :
    ∀ (units avail nextPend avail' pend' : List ℕ) (k : ℕ),
      avail = initAvail k →
      ((∃ e ∈ units, k < e) ∨ nextPend ≠ []) →
      matchDegrees units avail nextPend = some (avail', pend') →
      pend' ≠ []
  | [], avail, nextPend, avail', pend', _, _, hcond, hm => by
    simp only [matchDegrees, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩
    rcases hcond with ⟨e, he, _⟩ | hne
    · simp at he
    · intro hnil
      rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hxs⟩
      have hx : x ∈ sortDesc nextPend := mem_sortDesc.mpr (by rw [hxs]; exact List.mem_cons_self)
      rw [hnil] at hx
      simp at hx
  | _ :: _, [], _, _, _, _, _, _, hm => by
    simp [matchDegrees] at hm
  | e :: es, b :: bs, nextPend, avail', pend', k, hav, hcond, hm => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero => simp [initAvail] at hav
      | succ k' => exact ⟨k', rfl⟩
    simp only [initAvail, List.cons.injEq] at hav
    rcases hav with ⟨rfl, rfl⟩
    rw [matchDegrees] at hm
    by_cases hlt : Nat.blt e (k' + 1) = true
    · rw [if_pos hlt] at hm; simp at hm
    · rw [if_neg hlt] at hm
      by_cases heq : Nat.beq e (k' + 1) = true
      · rw [if_pos heq] at hm
        have heb : e = k' + 1 := Nat.beq_eq.mp heq
        subst heb
        have hcond' : (∃ e' ∈ es, k' < e') ∨ nextPend ≠ [] := by
          rcases hcond with ⟨e', he', hk'⟩ | hne
          · rcases List.mem_cons.mp he' with rfl | he''
            · omega
            · exact Or.inl ⟨e', he'', by omega⟩
          · exact Or.inr hne
        exact matchDegrees_pend_nonempty es (initAvail k') nextPend avail' pend' k' rfl hcond' hm
      · rw [if_neg heq] at hm
        have hbe : k' + 1 < e := by
          by_contra hle
          have h1 : e ≤ k' + 1 := by omega
          rcases eq_or_lt_of_le h1 with rfl | hlt'
          · exact heq (Nat.beq_eq.mpr rfl)
          · exact hlt (Nat.blt_eq.mpr hlt')
        have hne : rangeUp (k' + 1) (e - (k' + 1)) ++ nextPend ≠ [] := by
          obtain ⟨m, hm_eq⟩ : ∃ m, e - (k' + 1) = m + 1 := ⟨e - (k' + 1) - 1, by omega⟩
          rw [hm_eq, rangeUp]
          simp
        exact matchDegrees_pend_nonempty es (initAvail k')
          (rangeUp (k' + 1) (e - (k' + 1)) ++ nextPend) avail' pend' k' rfl (Or.inr hne) hm

private theorem matchingRuleLoop_pending_bound (D : ℕ) (hD : 2 ≤ D) :
    ∀ (suf : EntryWord) (u avail h pending : List ℕ),
      ValidWord D u → (∀ g ∈ suf, 1 ≤ g ∧ g ≤ D) →
      LoopInv D u avail h pending →
      pending ≠ [] →
      (matchingRuleLoop D (avail, h, pending) suf).isSome = true →
      suf.length ≤ avail.length
  | [], _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | g :: gs, u, avail, h, pending, hu, hsuf, hinv, hpend_ne, hloop => by
    simp only [matchingRuleLoop] at hloop
    cases hs : matchingRuleStep D (avail, h, pending) g with
    | none => rw [hs] at hloop; simp at hloop
    | some st' =>
      rcases st' with ⟨av1, h1, pend1⟩
      rw [hs] at hloop
      have hg : 1 ≤ g ∧ g ≤ D := hsuf g List.mem_cons_self
      have hgs : ∀ x ∈ gs, 1 ≤ x ∧ x ≤ D := fun x hx => hsuf x (List.mem_cons_of_mem g hx)
      have hu1 : ValidWord D (u ++ [g]) := by
        cases u with
        | nil => simp [ValidWord] at hu
        | cons a rest =>
          refine ⟨by simpa using hu.1, fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hu.2 x hx'
          · rw [List.mem_singleton.mp hx']; exact hg
      have hinv1 := loopInv_step hD hg hu hinv hs
      simp only [matchingRuleStep] at hs
      cases hm : matchDegrees (pending ++ genUnits D g h) avail [] with
      | none => rw [hm] at hs; simp at hs
      | some p =>
        rcases p with ⟨av_res, pend_res⟩
        rw [hm] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨hav_eq, hh_eq, hpend_eq⟩
        rw [hav_eq, hpend_eq] at hm
        dsimp only at hloop
        subst hh_eq
        obtain ⟨hlen_m, _, _, _, _, _⟩ :=
          matchDegrees_preserves_deficits (pending ++ genUnits D g h) avail [] av1 pend1 hm
        have hlen_av : avail.length = (pending ++ genUnits D g h).length + av1.length := by
          have hsub : avail = avail.take (pending ++ genUnits D g h).length ++ av1 :=
            (matchDegrees_preserves_deficits (pending ++ genUnits D g h) avail [] av1 pend1 hm).2.1
          have htl : (avail.take (pending ++ genUnits D g h).length).length =
              (pending ++ genUnits D g h).length := List.length_take_of_le hlen_m
          have hlen_c := congrArg List.length hsub
          rwa [List.length_append, htl] at hlen_c
        have hav_len : av1.length = avail.length - (pending ++ genUnits D g h).length := by omega
        have hpend_ex : ∃ p ∈ pending ++ genUnits D g h, avail.length < p := by
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil pending hpend_ne
          exact ⟨p, List.mem_append_left _ hp, (hinv.pend_bound p hp).1⟩
        have hpend1_ne : pend1 ≠ [] :=
          matchDegrees_pend_nonempty (pending ++ genUnits D g h) avail [] av1 pend1 avail.length
            hinv.avail_eq (Or.inl hpend_ex) hm
        have hpos_len : 1 ≤ (pending ++ genUnits D g h).length := by
          rw [List.length_append]
          exact Nat.le_add_right_of_le (List.length_pos_of_ne_nil hpend_ne)
        have hgs_le := matchingRuleLoop_pending_bound D hD gs (u ++ [g]) av1
          (extendState h g) pend1 hu1 hgs hinv1 hpend1_ne hloop
        simp only [List.length_cons]
        omega

private def nonOneCount (w : EntryWord) : ℕ :=
  (w.filter (· ≥ 2)).length

private theorem nonOneCount_append (u v : EntryWord) :
    nonOneCount (u ++ v) = nonOneCount u + nonOneCount v := by
  simp [nonOneCount, List.filter_append]

private theorem nonOneCount_add_count_one (w : EntryWord) (hw : ∀ g ∈ w, 1 ≤ g) :
    nonOneCount w + w.count 1 = w.length := by
  induction w with
  | nil => simp [nonOneCount]
  | cons g gs ih =>
    have hgs : ∀ x ∈ gs, 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem g hx)
    have hg : 1 ≤ g := hw g List.mem_cons_self
    rcases eq_or_lt_of_le hg with rfl | hg2
    · have h1 : decide (1 ≥ 2) = false := rfl
      have ih' := ih hgs
      simp only [nonOneCount] at ih'
      simp only [nonOneCount, List.filter_cons, h1, Bool.false_eq_true, ↓reduceIte,
        List.count_cons_self, List.length_cons]
      omega
    · have h2g : decide (g ≥ 2) = true := decide_eq_true (by omega)
      have hne1 : (g == 1) = false := by simp [Nat.ne_of_gt hg2]
      have ih' := ih hgs
      simp only [nonOneCount] at ih'
      simp only [nonOneCount, List.filter_cons, h2g, ↓reduceIte, List.length_cons,
        List.count_cons, hne1, Bool.false_eq_true]
      omega

private theorem evalFun_one_eq_count_one (w : EntryWord) (hw : ∀ g ∈ w, 1 ≤ g) :
    evalFun w 1 = w.count 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w g ih =>
    have hw' : ∀ x ∈ w, 1 ≤ x := fun x hx => hw x (List.mem_append_left [g] hx)
    have hg : 1 ≤ g := hw g (List.mem_append_right w List.mem_cons_self)
    rw [List.count_append, evalFun_succ, evalFun_zero]
    rcases eq_or_lt_of_le hg with rfl | hg2
    · simp [ih hw']
    · have hc : ([g] : EntryWord).count 1 = 0 := List.count_eq_zero.mpr (by simp; omega)
      rw [if_pos (by omega), Nat.add_zero, hc, Nat.add_zero, ih hw']

private theorem loop_avail_nonOne {D : ℕ} (hD : 2 ≤ D) :
    ∀ (suf u avail h pending avail' h' pending' : List ℕ),
      ValidWord D u → (∀ g ∈ suf, 1 ≤ g ∧ g ≤ D) →
      LoopInv D u avail h pending →
      avail.length + nonOneCount u ≤ D - 1 →
      matchingRuleLoop D (avail, h, pending) suf = some (avail', h', pending') →
      avail'.length + nonOneCount (u ++ suf) ≤ D - 1
  | [], u, avail, h, pending, avail', h', pending', _, _, _, hle, hloop => by
    simp only [matchingRuleLoop, Option.some.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, rfl, rfl⟩
    simpa using hle
  | g :: gs, u, avail, h, pending, avail', h', pending', hu, hsuf, hinv, hle, hloop => by
    simp only [matchingRuleLoop] at hloop
    cases hs : matchingRuleStep D (avail, h, pending) g with
    | none => rw [hs] at hloop; simp at hloop
    | some st' =>
      rcases st' with ⟨av1, h1, pend1⟩
      rw [hs] at hloop
      have hg : 1 ≤ g ∧ g ≤ D := hsuf g List.mem_cons_self
      have hgs : ∀ x ∈ gs, 1 ≤ x ∧ x ≤ D := fun x hx => hsuf x (List.mem_cons_of_mem g hx)
      have hu1 : ValidWord D (u ++ [g]) := by
        cases u with
        | nil => simp [ValidWord] at hu
        | cons a rest =>
          refine ⟨by simpa using hu.1, fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hu.2 x hx'
          · rw [List.mem_singleton.mp hx']; exact hg
      have hinv1 := loopInv_step hD hg hu hinv hs
      simp only [matchingRuleStep] at hs
      cases hm : matchDegrees (pending ++ genUnits D g h) avail [] with
      | none => rw [hm] at hs; simp at hs
      | some p =>
        rcases p with ⟨av_res, pend_res⟩
        rw [hm] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨hav_eq, hh_eq, hpend_eq⟩
        rw [hav_eq, hpend_eq] at hm
        dsimp only at hloop
        subst hh_eq
        obtain ⟨hlen_m, hsplit, _, _, _, _⟩ :=
          matchDegrees_preserves_deficits (pending ++ genUnits D g h) avail [] av1 pend1 hm
        have hlen_av := congrArg List.length hsplit
        rw [List.length_append, List.length_take_of_le hlen_m] at hlen_av
        have hle1 : av1.length + nonOneCount (u ++ [g]) ≤ D - 1 := by
          rw [nonOneCount_append]
          rcases eq_or_lt_of_le hg.1 with rfl | hg2
          · have hnoc1 : nonOneCount [1] = 0 := by simp [nonOneCount]
            rw [hnoc1, Nat.add_zero]
            omega
          · have hgen_len : 1 ≤ (genUnits D g h).length := by
              obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
              rw [genUnits, genUnits.go]
              simp
            have h2g : decide (g ≥ 2) = true := decide_eq_true (by omega)
            have hnoc : nonOneCount [g] = 1 := by simp [nonOneCount, h2g]
            rw [hnoc]
            rw [List.length_append] at hlen_av
            omega
        simpa [List.append_assoc] using
          loop_avail_nonOne hD gs (u ++ [g]) av1 (extendState h g) pend1 avail' h' pending'
            hu1 hgs hinv1 hle1 hloop

private theorem split_first_non_one :
    ∀ (l : EntryWord),
      (∀ x ∈ l, x = 1) ∨
      ∃ a g suf, l = List.replicate a 1 ++ [g] ++ suf ∧ g ≠ 1
  | [] => Or.inl (fun _ hx => by simp at hx)
  | x :: xs => by
    by_cases hx1 : x = 1
    · subst hx1
      rcases split_first_non_one xs with hall | ⟨a, g, suf, hxs, hg⟩
      · left
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact hall y hy'
      · right
        refine ⟨a + 1, g, suf, ?_, hg⟩
        rw [hxs, List.replicate_succ, List.append_assoc, List.cons_append]
        simp
    · exact Or.inr ⟨0, x, xs, by simp, hx1⟩

private theorem genUnits_replicate_one_go (D : ℕ) :
    ∀ k a : ℕ, 1 ≤ a → a + k ≤ D →
      genUnits.go D (List.replicate D 1) a k = (initAvail (D - a)).take k
  | 0, a, _, _ => by simp [genUnits.go]
  | m + 1, a, ha, hak => by
    have hcnt : (if Nat.beq a 1 then 1 else (List.replicate D 1).getD (a - 2) 0) = 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha2
      · simp
      · have hbeq : Nat.beq a 1 = false :=
          Bool.eq_false_iff.mpr fun hb => by rw [Nat.beq_eq] at hb; omega
        rw [if_neg (by simp [hbeq]), List.getD_eq_getElem?_getD,
          List.getElem?_replicate, if_pos (by omega)]
        rfl
    have ih := genUnits_replicate_one_go D m (a + 1) (by omega) (by omega)
    rw [genUnits.go, hcnt, List.replicate_one, List.singleton_append, ih,
      show D - a = (D - (a + 1)) + 1 by omega, initAvail, List.take_succ_cons]

private theorem genUnits_replicate_one (D g : ℕ) (hg : 2 ≤ g ∧ g ≤ D) :
    genUnits D g (List.replicate D 1) = (initAvail (D - 1)).take (g - 1) := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  rw [genUnits]
  simpa using genUnits_replicate_one_go D (g' + 1) 1 le_rfl (by omega)

private theorem matchDegrees_initAvail_take :
    ∀ (m k : ℕ), m ≤ k →
      matchDegrees ((initAvail k).take m) (initAvail k) [] = some (initAvail (k - m), [])
  | 0, k, _ => by simp [matchDegrees, sortDesc]
  | m + 1, k, hm => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hblt : Nat.blt (k' + 1) (k' + 1) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    have hbeq : Nat.beq (k' + 1) (k' + 1) = true := Nat.beq_eq.mpr rfl
    simp only [initAvail, List.take_succ_cons, matchDegrees, hblt, hbeq, ↓reduceIte,
      Nat.succ_sub_succ_eq_sub]
    exact matchDegrees_initAvail_take m k' (by omega)

private theorem advanceOnes_nil (avail : List ℕ) :
    ∀ k : ℕ, advanceOnes avail [] k = some (avail, [])
  | 0 => rfl
  | k + 1 => by
    simp only [advanceOnes, matchDegrees, sortDesc]
    exact advanceOnes_nil avail k

private theorem sumG3Loop_eq_sum (D : ℕ) (hD : 3 ≤ D) :
    ∀ rem g : ℕ, 3 ≤ g → g + rem = D + 1 →
      sumG3Loop D g rem =
        ∑ j ∈ Finset.Icc g D, (dfsSuffix D (initAvail (D - j)) [] (D - j)).1
  | 0, g, _, hsum => by
    simp [sumG3Loop, Finset.Icc_eq_empty (by omega : ¬ g ≤ D)]
  | r + 1, g, hg, hsum => by
    have hgD : g ≤ D := by omega
    have hgen := genUnits_replicate_one D g ⟨by omega, hgD⟩
    have hmatch := matchDegrees_initAvail_take (g - 1) (D - 1) (by omega)
    have hsub : D - 1 - (g - 1) = D - g := by omega
    rw [hsub] at hmatch
    have hadv := advanceOnes_nil (initAvail (D - g)) (g - 1)
    have ih := sumG3Loop_eq_sum D hD r (g + 1) (by omega) (by omega)
    rw [sumG3Loop, hgen, hmatch]
    dsimp only
    rw [hadv]
    dsimp only
    rw [ih]
    have hIcc : Finset.Icc g D = insert g (Finset.Icc (g + 1) D) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : g ∉ Finset.Icc (g + 1) D := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot]

private theorem suffixRuleParams_eq (D : ℕ) (hD : 3 ≤ D) :
    suffixRuleParams D =
      let p := dfsSuffix D (initAvail (D - 2)) [] (D - 2)
      (p.1, Int.subNatNat (1 + sumG3Loop D 3 (D - 2)) (p.1 + p.2)) := by
  have htake : [D - 1] = (initAvail (D - 1)).take 1 := by
    obtain ⟨k, hk⟩ : ∃ k, D - 1 = k + 1 := ⟨D - 2, by omega⟩
    rw [hk, initAvail, List.take_succ_cons, List.take_zero]
  have hm1 := matchDegrees_initAvail_take 1 (D - 1) (by omega)
  rw [← htake, show D - 1 - 1 = D - 2 by omega] at hm1
  have hm2 : matchDegrees [] (initAvail (D - 2)) [] = some (initAvail (D - 2), []) := by
    simp [matchDegrees, sortDesc]
  rw [suffixRuleParams]
  dsimp only
  rw [hm1]
  dsimp only
  rw [hm2]

private theorem matchDegrees_three_plus_ge2_fails {D : ℕ} (hD : 3 ≤ D)
    {u suf avail h pending avail' h' pending' : List ℕ}
    (hu : ValidWord D u) (hinv : LoopInv D u avail h pending)
    (h_av_nonOne : avail.length + nonOneCount u ≤ D - 1)
    (hu_len : 2 ≤ u.length) {g : ℕ} (hg : 3 ≤ g ∧ g ≤ D)
    (hsuf : ∀ x ∈ suf, 1 ≤ x ∧ x ≤ D)
    (hstep : matchingRuleStep D (avail, h, pending) g = some (avail', h', pending'))
    (hloop : (matchingRuleLoop D (avail', h', pending') suf).isSome = true) :
    u.length + 1 + suf.length ≤ D - 1 := by
  have hg1 : 1 ≤ g ∧ g ≤ D := ⟨by omega, hg.2⟩
  have hinv' := loopInv_step (by omega : 2 ≤ D) hg1 hu hinv hstep
  have hu' : ValidWord D (u ++ [g]) := by
    cases u with
    | nil => simp [ValidWord] at hu
    | cons a rest =>
      refine ⟨by simpa using hu.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hu.2 x hx'
      · rw [List.mem_singleton.mp hx']; exact hg1
  simp only [matchingRuleStep] at hstep
  cases hm : matchDegrees (pending ++ genUnits D g h) avail [] with
  | none => rw [hm] at hstep; simp at hstep
  | some p =>
    rcases p with ⟨av_res, pend_res⟩
    rw [hm] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hav_eq, _hh_eq, hpend_eq⟩
    rw [hav_eq, hpend_eq] at hm
    have hlen_h : h.length = D := by rw [hinv.h_eq, evalWord_fst_length]
    have hspec_h : ∀ i, i < D → h[i]! = evalFun u (i + 1) := by
      intro i hi
      rw [hinv.h_eq, evalWord_fst_getElem! D u hi]
    obtain ⟨_, _, hgen_sum⟩ := genUnits_spec hg1 hu.1 hlen_h hspec_h
    have hgen_len : 1 + u.count 1 ≤ (genUnits D g h).length := by
      have h1 := hgen_sum (fun _ => 1)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at h1
      rw [h1]
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (g - 1) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
        omega
      have hsum_ge := Finset.sum_le_sum_of_subset (f := fun a => evalFun u (a - 1)) hsub
      have hdisj : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
      rw [Finset.sum_insert hdisj, Finset.sum_singleton] at hsum_ge
      simp only [Nat.sub_self, evalFun_zero, show (2 : ℕ) - 1 = 1 by rfl] at hsum_ge
      rw [evalFun_one_eq_count_one u (fun x hx => (hu.2 x hx).1)] at hsum_ge
      exact hsum_ge
    obtain ⟨hlen_m, hsplit, _, _, _, _⟩ :=
      matchDegrees_preserves_deficits (pending ++ genUnits D g h) avail [] avail' pending' hm
    have hlen_av := congrArg List.length hsplit
    rw [List.length_append, List.length_take_of_le hlen_m, List.length_append] at hlen_av
    have hnoc_sum := nonOneCount_add_count_one u (fun x hx => (hu.2 x hx).1)
    have hav'_le : avail'.length + u.length + 1 ≤ D - 1 := by omega
    have hpend'_ne : pending' ≠ [] := by
      by_cases hnoc0 : nonOneCount u = 0
      · have hcnt_u : 2 ≤ u.count 1 := by omega
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
        have hgo : genUnits D (g' + 3) h =
            [D - 1] ++ List.replicate (evalFun u 1) (D - 2) ++ genUnits.go D h 3 g' := by
          rw [genUnits]
          rw [genUnits.go]
          simp only [show Nat.beq 1 1 = true by rfl, ↓reduceIte, List.replicate_one,
            show 1 + 1 = 2 by rfl]
          rw [genUnits.go]
          have hbeq2 : Nat.beq 2 1 = false := by decide
          rw [if_neg (by simp [hbeq2]), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < h.length), Option.getD_some]
          have hs0 := hspec_h 0 (by omega)
          simp only [Nat.zero_add] at hs0
          rw [show (h[0]) = h[0]! by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < h.length)]
            rfl, hs0, List.append_assoc]
        have hev1 : 2 ≤ evalFun u 1 := by
          rw [evalFun_one_eq_count_one u (fun x hx => (hu.2 x hx).1)]
          exact hcnt_u
        by_cases hav_lt : avail.length < D - 1
        · have hmem_D1 : D - 1 ∈ pending ++ genUnits D (g' + 3) h := by
            apply List.mem_append_right
            rw [hgo]
            simp
          exact matchDegrees_pend_nonempty _ avail [] avail' pending' avail.length
            hinv.avail_eq (Or.inl ⟨D - 1, hmem_D1, hav_lt⟩) hm
        · have hav_full : avail.length = D - 1 := by have := hinv.avail_le; omega
          have hpend_nil : pending = [] := by
            by_contra hne
            obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil pending hne
            have := hinv.pend_bound p hp
            omega
          rw [hpend_nil, List.nil_append, hgo] at hm
          obtain ⟨m, hm_eq⟩ : ∃ m, evalFun u 1 = m + 2 := ⟨evalFun u 1 - 2, by omega⟩
          rw [hm_eq] at hm
          have hav_eq_full : avail = (D - 1) :: (D - 2) :: initAvail (D - 3) := by
            rw [hinv.avail_eq, hav_full]
            have hk1 : D - 1 = (D - 3) + 1 + 1 := by omega
            have hk2 : D - 2 = (D - 3) + 1 := by omega
            conv_lhs => rw [hk1, initAvail, initAvail, ← hk1, ← hk2]
          rw [hav_eq_full] at hm
          simp only [List.replicate_succ, List.cons_append, List.nil_append,
            matchDegrees] at hm
          have hblt1 : Nat.blt (D - 1) (D - 1) = false :=
            Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
          have hbeq1 : Nat.beq (D - 1) (D - 1) = true := Nat.beq_eq.mpr rfl
          have hblt2 : Nat.blt (D - 2) (D - 2) = false :=
            Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
          have hbeq2 : Nat.beq (D - 2) (D - 2) = true := Nat.beq_eq.mpr rfl
          simp only [hblt1, hbeq1, Bool.false_eq_true, ↓reduceIte] at hm
          simp only [hblt2, hbeq2, Bool.false_eq_true, ↓reduceIte] at hm
          exact matchDegrees_pend_nonempty _ (initAvail (D - 3)) [] avail' pending' (D - 3) rfl
            (Or.inl ⟨D - 2, List.mem_cons_self, by omega⟩) hm
      · have hav_lt : avail.length < D - 1 := by omega
        have hmem_D1 : D - 1 ∈ pending ++ genUnits D g h := by
          apply List.mem_append_right
          obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
          rw [genUnits, genUnits.go]
          simp
        exact matchDegrees_pend_nonempty _ avail [] avail' pending' avail.length
          hinv.avail_eq (Or.inl ⟨D - 1, hmem_D1, hav_lt⟩) hm
    have hsuf_le := matchingRuleLoop_pending_bound D (by omega : 2 ≤ D) suf (u ++ [g]) avail' h'
      pending' hu' hsuf hinv' hpend'_ne hloop
    omega

private theorem no_ge3_at_ge2 {D n : ℕ} (hD : 3 ≤ D) (hn : D ≤ n) {w : EntryWord}
    (hw : w ∈ acceptedWords D n) :
    ∀ i, 2 ≤ i → i < w.length → w[i]! ≤ 2 := by
  simp only [acceptedWords, Finset.mem_filter, mem_validWordsOfLen (by omega : 1 ≤ D)
    (by omega : 1 ≤ n)] at hw
  rcases hw with ⟨⟨hvw, hlen⟩, hsome⟩
  intro i hi2 hil
  by_contra hgt
  push_neg at hgt
  cases w with
  | nil => simp at hlen; omega
  | cons a tail =>
    have ha : a = 1 := by simpa [ValidWord] using hvw.1
    subst ha
    have htake_v : ValidWord D ((1 :: tail).take i) := validWord_take hvw (by omega : 1 ≤ i)
    have htake_len : ((1 :: tail).take i).length = i := List.length_take_of_le hil.le
    have hw_eq : 1 :: tail =
        (1 :: tail).take i ++ [(1 :: tail)[i]] ++ (1 :: tail).drop (i + 1) := by
      have h1 := List.take_append_drop i (1 :: tail)
      have h2 : (1 :: tail).drop i = (1 :: tail)[i] :: (1 :: tail).drop (i + 1) :=
        List.drop_eq_getElem_cons hil
      conv_rhs => rw [List.append_assoc, List.singleton_append, ← h2, h1]
    have htail_eq : tail =
        ((1 :: tail).take i).tail ++ ([(1 :: tail)[i]] ++ (1 :: tail).drop (i + 1)) := by
      have hdrop_pos : 1 ≤ i := by omega
      cases htk : (1 :: tail).take i with
      | nil => simp [List.take_eq_nil_iff] at htk; omega
      | cons b rest =>
        have hhd : (1 :: tail).take i = 1 :: tail.take (i - 1) := by
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          simp
        rw [hhd] at htk
        have hrest : rest = tail.take (i - 1) := (List.cons.inj htk).2.symm
        have hdrop_tail :
            tail = tail.take (i - 1) ++ [(1 :: tail)[i]] ++ (1 :: tail).drop (i + 1) := by
          have := congrArg List.tail hw_eq
          simpa [hhd] using this
        rw [← hrest] at hdrop_tail
        simpa [htk] using hdrop_tail
    simp only [matchingRuleEval] at hsome
    cases hl : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) tail with
    | none => rw [hl] at hsome; simp at hsome
    | some st_end =>
      rw [htail_eq, matchingRuleLoop_append] at hl
      cases hl1 : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, [])
          ((1 :: tail).take i).tail with
      | none => rw [hl1] at hl; simp at hl
      | some st1 =>
        rcases st1 with ⟨av1, h1, pend1⟩
        rw [hl1] at hl
        simp only [List.singleton_append, matchingRuleLoop] at hl
        cases hs : matchingRuleStep D (av1, h1, pend1) ((1 :: tail)[i]) with
        | none => rw [hs] at hl; simp at hl
        | some st2 =>
          rcases st2 with ⟨av2, h2, pend2⟩
          rw [hs] at hl
          have htake_tail : ∀ x ∈ ((1 :: tail).take i).tail, 1 ≤ x ∧ x ≤ D := by
            intro x hx
            exact htake_v.2 x (List.mem_of_mem_tail hx)
          have hinv1 := loopInv_loop (by omega : 2 ≤ D) ((1 :: tail).take i).tail [1]
            (initAvail (D - 1)) (List.replicate D 1) [] av1 h1 pend1
            ⟨rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, by omega⟩⟩
            htake_tail (loopInv_init (by omega : 2 ≤ D)) hl1
          have h1_tail_eq : [1] ++ ((1 :: tail).take i).tail = (1 :: tail).take i := by
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            simp
          rw [h1_tail_eq] at hinv1
          have h_nonOne := loop_avail_nonOne (by omega : 2 ≤ D) ((1 :: tail).take i).tail [1]
            (initAvail (D - 1)) (List.replicate D 1) [] av1 h1 pend1
            ⟨rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, by omega⟩⟩
            htake_tail (loopInv_init (by omega : 2 ≤ D))
            (by rw [initAvail_length]; simp [nonOneCount]) hl1
          rw [h1_tail_eq] at h_nonOne
          have hgi_bd : 3 ≤ (1 :: tail)[i] ∧ (1 :: tail)[i] ≤ D := by
            have hmem := hvw.2 ((1 :: tail)[i]) (List.getElem_mem hil)
            have hget : (1 :: tail)[i]! = (1 :: tail)[i] := by
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hil]
              rfl
            omega
          have hdrop_bd : ∀ x ∈ (1 :: tail).drop (i + 1), 1 ≤ x ∧ x ≤ D :=
            fun x hx => hvw.2 x (List.mem_of_mem_drop hx)
          have hbound := matchDegrees_three_plus_ge2_fails hD htake_v hinv1 h_nonOne
            (by omega) hgi_bd hdrop_bd hs (by dsimp only at hl; rw [hl]; rfl)
          have hdrop_len : ((1 :: tail).drop (i + 1)).length = (1 :: tail).length - (i + 1) :=
            List.length_drop
          rw [htake_len, hdrop_len, hlen] at hbound
          omega

private theorem replicate_one_cons_two_inj {m₁ m₂ : ℕ} {t₁ t₂ : EntryWord}
    (h₁ : t₁ = [] ∨ t₁.head? = some 2) (h₂ : t₂ = [] ∨ t₂.head? = some 2)
    (heq : List.replicate m₁ 1 ++ t₁ = List.replicate m₂ 1 ++ t₂) :
    m₁ = m₂ ∧ t₁ = t₂ := by
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => simpa using heq
    | succ m₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append]
        at heq
      rcases h₁ with rfl | h1'
      · simp at heq
      · rw [heq] at h1'
        simp at h1'
  | succ m₁ ih =>
    cases m₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append]
        at heq
      rcases h₂ with rfl | h2'
      · simp at heq
      · rw [← heq] at h2'
        simp at h2'
    | succ m₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨hm, ht⟩ := ih heq
      exact ⟨congrArg Nat.succ hm, ht⟩

private def g3Word (n D g : ℕ) (v : EntryWord) : EntryWord :=
  [1, g] ++ List.replicate (n - 2 - (D - g)) 1 ++ v

private def twoPairWord (n r : ℕ) (v : EntryWord) (a : ℕ) : EntryWord :=
  let M := firstTwoDist v
  List.replicate a 1 ++ [2] ++ List.replicate (n - 1 - a - M) 1 ++ v.drop (r - M)

private theorem twoPairWord_inj {n r : ℕ}
    {v₁ v₂ : EntryWord} (hv₁ : v₁ ∈ binWords r) (hv₂ : v₂ ∈ binWords r)
    {a₁ a₂ : ℕ}
    (_ha₁ : 1 ≤ a₁ ∧ a₁ ≤ n - 1 - firstTwoDist v₁)
    (ha₂ : 1 ≤ a₂ ∧ a₂ ≤ n - 1 - firstTwoDist v₂)
    (heq : twoPairWord n r v₁ a₁ = twoPairWord n r v₂ a₂) :
    v₁ = v₂ ∧ a₁ = a₂ := by
  dsimp only [twoPairWord] at heq
  have heq' : List.replicate a₁ 1 ++ ([2] ++ List.replicate (n - 1 - a₁ - firstTwoDist v₁) 1 ++
      v₁.drop (r - firstTwoDist v₁)) =
      List.replicate a₂ 1 ++ ([2] ++ List.replicate (n - 1 - a₂ - firstTwoDist v₂) 1 ++
      v₂.drop (r - firstTwoDist v₂)) := by
    simpa [List.append_assoc] using heq
  obtain ⟨ha_eq, hrest⟩ := replicate_one_cons_two_inj (Or.inr rfl) (Or.inr rfl) heq'
  subst ha_eq
  simp only [List.cons_append, List.cons.injEq, true_and] at hrest
  obtain ⟨hM1, hsp1, h01, h11⟩ := firstTwoDist_split hv₁
  obtain ⟨hM2, hsp2, h02, h12⟩ := firstTwoDist_split hv₂
  have hhd1 : v₁.drop (r - firstTwoDist v₁) = [] ∨
      (v₁.drop (r - firstTwoDist v₁)).head? = some 2 := by
    rcases Nat.eq_zero_or_pos (firstTwoDist v₁) with hz | hp
    · exact Or.inl (h01 hz).2
    · exact Or.inr (h11 hp).2.1
  have hhd2 : v₂.drop (r - firstTwoDist v₂) = [] ∨
      (v₂.drop (r - firstTwoDist v₂)).head? = some 2 := by
    rcases Nat.eq_zero_or_pos (firstTwoDist v₂) with hz | hp
    · exact Or.inl (h02 hz).2
    · exact Or.inr (h12 hp).2.1
  obtain ⟨hm_eq, hdrop_eq⟩ := replicate_one_cons_two_inj hhd1 hhd2 hrest
  have hlen1 : (v₁.drop (r - firstTwoDist v₁)).length = firstTwoDist v₁ := by
    rcases Nat.eq_zero_or_pos (firstTwoDist v₁) with hz | hp
    · rw [(h01 hz).2]; simp [hz]
    · exact (h11 hp).1
  have hlen2 : (v₂.drop (r - firstTwoDist v₂)).length = firstTwoDist v₂ := by
    rcases Nat.eq_zero_or_pos (firstTwoDist v₂) with hz | hp
    · rw [(h02 hz).2]; simp [hz]
    · exact (h12 hp).1
  have hM_eq : firstTwoDist v₁ = firstTwoDist v₂ := by
    have := congrArg List.length hdrop_eq
    omega
  refine ⟨?_, rfl⟩
  rw [hsp1, hsp2, hdrop_eq, hM_eq]

private theorem bin_first_two_tail_bound {D m k : ℕ} (hD : 2 ≤ D) (hm : m < D - 1)
    {u : EntryWord} (hu : ValidWord D u)
    {h : List ℕ} (hinv : LoopInv D u (initAvail m) h [])
    {rest : EntryWord} (hrest : ∀ x ∈ rest, x = 1 ∨ x = 2)
    (hloop : (matchingRuleLoop D (initAvail m, h, [])
      (List.replicate k 1 ++ [2] ++ rest)).isSome = true) :
    rest.length + 1 ≤ m := by
  have hrep_bd : ∀ x ∈ List.replicate k 1, 1 ≤ x ∧ x ≤ D := by
    intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact ⟨le_rfl, by omega⟩
  have hu_k : ValidWord D (u ++ List.replicate k 1) := by
    cases u with
    | nil => simp [ValidWord] at hu
    | cons a rs =>
      refine ⟨by simpa using hu.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hu.2 x hx1
      · exact hrep_bd x hx2
  rw [List.append_assoc, matchingRuleLoop_append] at hloop
  obtain ⟨h_mid, hrep_loop⟩ := matchingRuleLoop_replicate_one_nil D k (initAvail m) h
  rw [hrep_loop] at hloop
  dsimp only at hloop
  have hinv_mid := loopInv_loop hD (List.replicate k 1) u (initAvail m) h []
    (initAvail m) h_mid [] hu hrep_bd hinv hrep_loop
  simp only [List.singleton_append, matchingRuleLoop] at hloop
  cases hs : matchingRuleStep D (initAvail m, h_mid, []) 2 with
  | none => rw [hs] at hloop; simp at hloop
  | some st2 =>
    rcases st2 with ⟨av2, h2, pend2⟩
    rw [hs] at hloop
    have h2_bd : 1 ≤ 2 ∧ 2 ≤ D := ⟨by omega, hD⟩
    have hinv2 := loopInv_step hD h2_bd hu_k hinv_mid hs
    simp only [matchingRuleStep, genUnits_two, List.nil_append] at hs
    cases hm2 : matchDegrees [D - 1] (initAvail m) [] with
    | none => rw [hm2] at hs; simp at hs
    | some p2 =>
      rcases p2 with ⟨av_r, pend_r⟩
      rw [hm2] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨hav_eq, hh_eq, hpend_eq⟩
      rw [hav_eq, hpend_eq] at hm2
      obtain ⟨hlen_m, hsplit, _, _, _, _⟩ :=
        matchDegrees_preserves_deficits [D - 1] (initAvail m) [] av2 pend2 hm2
      rw [initAvail_length] at hlen_m
      simp only [List.length_singleton] at hlen_m
      have hav2_len : av2.length = m - 1 := by
        have := congrArg List.length hsplit
        rw [List.length_append, List.length_take_of_le (by rw [initAvail_length]; exact hlen_m),
          initAvail_length] at this
        simp only [List.length_singleton] at this
        omega
      have hpend2_ne : pend2 ≠ [] :=
        matchDegrees_pend_nonempty [D - 1] (initAvail m) [] av2 pend2 m rfl
          (Or.inl ⟨D - 1, List.mem_cons_self, hm⟩) hm2
      have hrest_bd : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ D := by
        intro x hx
        rcases hrest x hx with rfl | rfl <;> omega
      have hrest_le := matchingRuleLoop_pending_bound D hD rest (u ++ List.replicate k 1 ++ [2])
        av2 h2 pend2
        (by
          cases u with
          | nil => simp [ValidWord] at hu
          | cons a rs =>
            refine ⟨by simpa [List.append_assoc] using hu.1, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact hu_k.2 x hx1
            · rw [List.mem_singleton.mp hx2]; exact h2_bd)
        hrest_bd hinv2 hpend2_ne hloop
      omega

private theorem mem_twoPairWord_le_two {n r : ℕ} {v : EntryWord} (hv : v ∈ binWords r) (a : ℕ) :
    ∀ x ∈ twoPairWord n r v a, x = 1 ∨ x = 2 := by
  intro x hx
  have hv_mem := (mem_binWords.mp hv).2
  dsimp only [twoPairWord] at hx
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | hx_drop
  · left; rfl
  · right; rfl
  · left; rfl
  · exact hv_mem x (List.mem_of_mem_drop hx_drop)

private theorem g3Word_getElem_ge2 {n D g : ℕ} {v : EntryWord} {i' : ℕ}
    (hi : i' + 2 < (g3Word n D g v).length) :
    (g3Word n D g v)[i' + 2] =
      (List.replicate (n - 2 - (D - g)) 1 ++ v)[i']'(by
        simp only [g3Word, List.length_append, List.length_cons, List.length_nil] at hi ⊢
        omega) := by
  simp only [g3Word, List.cons_append, List.nil_append]
  rfl

private theorem stableBand_spec {D n : ℕ} (hD : 3 ≤ D) (hn : D - 1 ≤ n) :
    ∃ W : Finset EntryWord,
      W ⊆ acceptedWords D n ∧
      (∀ w ∈ W, ∀ i : ℕ, 2 ≤ i → i < w.length → w[i]! ≤ 2) ∧
      (∀ w ∈ acceptedWords D n,
        (∀ i : ℕ, 2 ≤ i → i < w.length → w[i]! ≤ 2) → w ∈ W) ∧
      (let (s, b) := suffixRuleParams D
       Int.ofNat W.card = Int.ofNat (s * n) + b) := by
  have hD2 : 2 ≤ D := by omega
  have hn1 : 1 ≤ n := by omega
  rw [suffixRuleParams_eq D hD]
  dsimp only
  set S2 := binAcceptSet D (initAvail (D - 2)) [] (D - 2)
  obtain ⟨hslope, hsumMaxT⟩ := dfsSuffix_eq_binWords D (initAvail (D - 2)) [] (D - 2)
  set onesSet : Finset EntryWord := {List.replicate n 1}
  set g3Pairs := (Finset.Icc 3 D).sigma fun g => binAcceptSet D (initAvail (D - g)) [] (D - g)
  set g3Set : Finset EntryWord := g3Pairs.image fun p => g3Word n D p.1 p.2
  set twoPairs := S2.sigma fun v => Finset.Icc 1 (n - 1 - firstTwoDist v)
  set twoSet : Finset EntryWord := twoPairs.image fun p => twoPairWord n (D - 2) p.1 p.2
  have h_fwd : ∀ w ∈ acceptedWords D n,
      (∀ i : ℕ, 2 ≤ i → i < w.length → w[i]! ≤ 2) →
      w ∈ onesSet ∪ g3Set ∪ twoSet := by
    intro w hw hno3
    simp only [acceptedWords, Finset.mem_filter,
      mem_validWordsOfLen (by omega : 1 ≤ D) hn1] at hw
    rcases hw with ⟨⟨hvw, hlen⟩, hsome⟩
    cases w with
    | nil => simp at hlen; omega
    | cons a tail =>
      have ha : a = 1 := by simpa [ValidWord] using hvw.1
      subst ha
      rcases split_first_non_one tail with hall | ⟨a₀, g, suf, htail_eq, hg_ne⟩
      · have hrep : 1 :: tail = List.replicate n 1 := by
          refine List.ext_getElem (by simp [hlen, List.length_replicate]) fun i hi _ => ?_
          rw [List.getElem_replicate]
          cases i with
          | zero => rfl
          | succ i =>
            have hi' : i < tail.length := by simpa using hi
            exact hall tail[i] (List.getElem_mem hi')
        rw [hrep]
        simp [onesSet]
      · have hw_split : 1 :: tail = List.replicate (a₀ + 1) 1 ++ [g] ++ suf := by
          rw [htail_eq, List.replicate_succ]
          simp [List.append_assoc]
        have hg_bd : 2 ≤ g ∧ g ≤ D := by
          have hm := hvw.2 g (by rw [hw_split]; simp)
          omega
        have hsuf_bin : ∀ x ∈ suf, x = 1 ∨ x = 2 := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have hidx_lt : a₀ + 2 + j < (1 :: tail).length := by
            rw [hw_split]
            simp only [List.length_append, List.length_replicate, List.length_singleton]
            omega
          have hget : (1 :: tail)[a₀ + 2 + j]! = suf[j] := by
            have hbang : (1 :: tail)[a₀ + 2 + j]! = (1 :: tail)[a₀ + 2 + j] := by
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
              rfl
            rw [hbang]
            have hlen_p : (List.replicate (a₀ + 1) 1 ++ [g]).length ≤ a₀ + 2 + j := by
              simp
            simp only [hw_split]
            rw [List.getElem_append_right hlen_p]
            have hlen_eq : (List.replicate (a₀ + 1) 1 ++ [g]).length = a₀ + 2 := by simp
            simp [hlen_eq]
          have hle2 := hno3 (a₀ + 2 + j) (by omega) hidx_lt
          have hmem_s : suf[j] ∈ 1 :: tail := by
            rw [hw_split]
            exact List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩)
          have hge1 := (hvw.2 suf[j] hmem_s).1
          omega
        have hsuf_len : a₀ + 2 + suf.length = n := by
          rw [← hlen, hw_split]
          simp
          omega
        by_cases hg3 : 3 ≤ g
        · have ha0 : a₀ = 0 := by
            by_contra ha0_ne
            have ha0_pos : 1 ≤ a₀ := Nat.pos_of_ne_zero ha0_ne
            have hidx_lt : a₀ + 1 < (1 :: tail).length := by
              rw [hw_split]; simp
            have hget : (1 :: tail)[a₀ + 1]! = g := by
              have hbang : (1 :: tail)[a₀ + 1]! = (1 :: tail)[a₀ + 1] := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
                rfl
              rw [hbang]
              simp [hw_split, List.append_assoc]
            have hle2 := hno3 (a₀ + 1) (by omega) hidx_lt
            omega
          subst ha0
          have hw_g : 1 :: tail = [1, g] ++ suf := by
            simpa [List.replicate_one] using hw_split
          rw [hw_g] at hsome
          simp only [matchingRuleEval, List.cons_append, List.nil_append,
            matchingRuleLoop] at hsome
          have hgen := genUnits_replicate_one D g ⟨by omega, hg_bd.2⟩
          have hmatch := matchDegrees_initAvail_take (g - 1) (D - 1) (by omega)
          rw [show D - 1 - (g - 1) = D - g by omega] at hmatch
          have hstep_g : matchingRuleStep D (initAvail (D - 1), List.replicate D 1, []) g =
              some (initAvail (D - g), extendState (List.replicate D 1) g, []) := by
            simp [matchingRuleStep, hgen, hmatch]
          rw [hstep_g] at hsome
          dsimp only at hsome
          cases hlsuf_g : matchingRuleLoop D (initAvail (D - g),
              extendState (List.replicate D 1) g, []) suf with
          | none => rw [hlsuf_g] at hsome; simp at hsome
          | some _ =>
            have hsome_suf : (matchingRuleLoop D (initAvail (D - g),
                extendState (List.replicate D 1) g, []) suf).isSome = true := by
              rw [hlsuf_g]; rfl
            have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun x hx => by
              rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, by omega⟩⟩
            have hinv_g :=
              loopInv_step hD2 ⟨by omega, hg_bd.2⟩ hw1 (loopInv_init hD2) hstep_g
            have hv_g : ValidWord D [1, g] := ⟨rfl, fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> omega⟩
            rcases split_first_non_one suf with hsuf_ones | ⟨k, g₂, rest, hsuf_eq, hg₂_ne⟩
            · have hsuf_rep : suf = List.replicate (n - 2 - (D - g)) 1 ++
                  List.replicate (D - g) 1 := by
                rw [← List.replicate_add, show n - 2 - (D - g) + (D - g) = suf.length by omega]
                refine List.ext_getElem (by simp) fun i hi _ => ?_
                rw [List.getElem_replicate]
                exact hsuf_ones suf[i] (List.getElem_mem hi)
              have hbin_all : List.replicate (D - g) 1 ∈
                  binAcceptSet D (initAvail (D - g)) [] (D - g) := by
                rw [binAcceptSet, Finset.mem_filter, mem_binWords]
                refine ⟨⟨by simp, fun x hx => Or.inl (List.mem_replicate.mp hx).2⟩, ?_⟩
                simpa using acceptsBin_replicate_one_nil D (D - g) (initAvail (D - g)) []
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              rw [Finset.mem_image]
              refine ⟨⟨g, List.replicate (D - g) 1⟩, Finset.mem_sigma.mpr
                ⟨Finset.mem_Icc.mpr ⟨hg3, hg_bd.2⟩, hbin_all⟩, ?_⟩
              simp [g3Word, hw_g, hsuf_rep]
            · have hg₂_two : g₂ = 2 := by
                have := hsuf_bin g₂ (by rw [hsuf_eq]; simp)
                omega
              subst hg₂_two
              have hrest_bin : ∀ x ∈ rest, x = 1 ∨ x = 2 := fun x hx =>
                hsuf_bin x (by rw [hsuf_eq]; simp [hx])
              have hloop_k : (matchingRuleLoop D (initAvail (D - g),
                  extendState (List.replicate D 1) g, [])
                  (List.replicate k 1 ++ [2] ++ rest)).isSome = true := by
                rw [← hsuf_eq]; exact hsome_suf
              have hrest_bd := bin_first_two_tail_bound hD2 (by omega : D - g < D - 1)
                hv_g hinv_g hrest_bin hloop_k
              have hk_ge : n - 2 - (D - g) ≤ k := by
                have hlen_s : suf.length = k + 1 + rest.length := by
                  rw [hsuf_eq]; simp; omega
                omega
              set p := k - (n - 2 - (D - g))
              set v_tail := List.replicate p 1 ++ [2] ++ rest
              have hv_tail_len : v_tail.length = D - g := by
                have hlen_s : suf.length = k + 1 + rest.length := by
                  rw [hsuf_eq]; simp; omega
                simp [v_tail, p]
                omega
              have hv_tail_bin : v_tail ∈ binWords (D - g) := by
                rw [mem_binWords]
                refine ⟨hv_tail_len, fun x hx => ?_⟩
                simp only [v_tail, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
                rcases hx with (⟨_, rfl⟩ | rfl) | hxr
                · left; rfl
                · right; rfl
                · exact hrest_bin x hxr
              have hsuf_eq2 : suf = List.replicate (n - 2 - (D - g)) 1 ++ v_tail := by
                have hk_eq : n - 2 - (D - g) + p = k := by dsimp only [p]; omega
                rw [hsuf_eq]
                simp only [v_tail, ← List.append_assoc, ← List.replicate_add, hk_eq]
              have hacc : acceptsBin D (initAvail (D - g)) [] v_tail = true := by
                rw [← acceptsBin_replicate_one_nil D (n - 2 - (D - g))
                    (initAvail (D - g)) v_tail, ← hsuf_eq2]
                exact (matchingRuleLoop_bin_iff D suf (initAvail (D - g))
                  (extendState (List.replicate D 1) g) [] hsuf_bin).mp hsome_suf
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              rw [Finset.mem_image]
              refine ⟨⟨g, v_tail⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hg3, hg_bd.2⟩,
                Finset.mem_filter.mpr ⟨hv_tail_bin, hacc⟩⟩, ?_⟩
              simp [g3Word, hw_g, hsuf_eq2]
        · have hg2 : g = 2 := by omega
          subst hg2
          have hw_2 : 1 :: tail = List.replicate (a₀ + 1) 1 ++ [2] ++ suf := hw_split
          have htail_2 : tail = List.replicate a₀ 1 ++ [2] ++ suf := by
            simpa [List.replicate_succ, List.cons_append, List.append_assoc] using
              congrArg List.tail hw_2
          simp only [matchingRuleEval] at hsome
          rw [htail_2, List.append_assoc, matchingRuleLoop_append] at hsome
          obtain ⟨h_a0, hrep_a0⟩ :=
            matchingRuleLoop_replicate_one_nil D a₀ (initAvail (D - 1)) (List.replicate D 1)
          rw [hrep_a0] at hsome
          dsimp only at hsome
          simp only [List.singleton_append, matchingRuleLoop] at hsome
          have hgen2 := genUnits_two D h_a0
          have htake1 : [D - 1] = (initAvail (D - 1)).take 1 := by
            obtain ⟨m, hm⟩ : ∃ m, D - 1 = m + 1 := ⟨D - 2, by omega⟩
            rw [hm, initAvail, List.take_succ_cons, List.take_zero]
          have hmatch2 := matchDegrees_initAvail_take 1 (D - 1) (by omega)
          rw [← htake1, show D - 1 - 1 = D - 2 by omega] at hmatch2
          have hstep2 : matchingRuleStep D (initAvail (D - 1), h_a0, []) 2 =
              some (initAvail (D - 2), extendState h_a0 2, []) := by
            simp [matchingRuleStep, hgen2, hmatch2]
          rw [hstep2] at hsome
          dsimp only at hsome
          cases hlsuf_2 : matchingRuleLoop D (initAvail (D - 2), extendState h_a0 2, []) suf with
          | none => rw [hlsuf_2] at hsome; simp at hsome
          | some _ =>
            have hsome_suf : (matchingRuleLoop D (initAvail (D - 2),
                extendState h_a0 2, []) suf).isSome = true := by
              rw [hlsuf_2]; rfl
            have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun x hx => by
              rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, by omega⟩⟩
            have hrep_bd : ∀ x ∈ List.replicate a₀ 1, 1 ≤ x ∧ x ≤ D := by
              intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨le_rfl, by omega⟩
            have hinv_a0 := loopInv_loop hD2 (List.replicate a₀ 1) [1]
              (initAvail (D - 1)) (List.replicate D 1) [] (initAvail (D - 1)) h_a0 []
              hw1 hrep_bd (loopInv_init hD2) hrep_a0
            have hu_a0 : ValidWord D (List.replicate (a₀ + 1) 1) := ⟨by
              rw [List.replicate_succ]; rfl, fun x hx => by
                rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨le_rfl, by omega⟩⟩
            have hinv_a0' :
                LoopInv D (List.replicate (a₀ + 1) 1) (initAvail (D - 1)) h_a0 [] := by
              simpa [List.replicate_succ] using hinv_a0
            have hinv2 := loopInv_step hD2 ⟨by omega, hD2⟩ hu_a0 hinv_a0' hstep2
            have hu2 : ValidWord D (List.replicate (a₀ + 1) 1 ++ [2]) := ⟨by
              rw [List.replicate_succ, List.cons_append]; rfl, fun x hx => by
                simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
                rcases hx with ⟨_, rfl⟩ | rfl <;> omega⟩
            rcases split_first_non_one suf with hsuf_ones | ⟨k, g₂, rest, hsuf_eq, hg₂_ne⟩
            · set v_all := List.replicate (D - 2) 1
              have hv_all_mem : v_all ∈ S2 := by
                dsimp only [S2, binAcceptSet]
                rw [Finset.mem_filter, mem_binWords]
                refine ⟨⟨by simp [v_all], fun x hx => Or.inl (List.mem_replicate.mp hx).2⟩, ?_⟩
                simpa [v_all] using acceptsBin_replicate_one_nil D (D - 2) (initAvail (D - 2)) []
              have hv_dist0 : firstTwoDist v_all = 0 := by
                simpa [v_all] using firstTwoDist_replicate_one_append (D - 2) []
              refine Finset.mem_union_right _ ?_
              rw [Finset.mem_image]
              refine ⟨⟨v_all, a₀ + 1⟩, Finset.mem_sigma.mpr ⟨hv_all_mem, by
                dsimp only
                rw [hv_dist0, Nat.sub_zero]
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
              have hsuf_rep : suf = List.replicate (n - 1 - (a₀ + 1) - 0) 1 := by
                refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
                rw [List.getElem_replicate]
                exact hsuf_ones suf[i] (List.getElem_mem hi)
              have hdrop0 : v_all.drop (D - 2) = [] := by simp [v_all]
              simp only [twoPairWord, hv_dist0, Nat.sub_zero, hdrop0, List.append_nil, hw_2,
                hsuf_rep, List.append_assoc]
            · have hg₂_two : g₂ = 2 := by
                have := hsuf_bin g₂ (by rw [hsuf_eq]; simp)
                omega
              subst hg₂_two
              have hrest_bin : ∀ x ∈ rest, x = 1 ∨ x = 2 := fun x hx =>
                hsuf_bin x (by rw [hsuf_eq]; simp [hx])
              have hloop_k : (matchingRuleLoop D (initAvail (D - 2), extendState h_a0 2, [])
                  (List.replicate k 1 ++ [2] ++ rest)).isSome = true := by
                rw [← hsuf_eq]; exact hsome_suf
              have hrest_bd := bin_first_two_tail_bound hD2 (by omega : D - 2 < D - 1)
                hu2 hinv2 hrest_bin hloop_k
              set M := rest.length + 1
              set v_tail := List.replicate (D - 2 - M) 1 ++ ([2] ++ rest)
              have hv_tail_mem : v_tail ∈ binWords (D - 2) := by
                rw [mem_binWords]
                refine ⟨by simp [v_tail, M]; omega, fun x hx => ?_⟩
                dsimp only [v_tail] at hx
                rcases List.mem_append.mp hx with h1x | h2x
                · left; exact (List.mem_replicate.mp h1x).2
                · rcases List.mem_cons.mp h2x with rfl | hxr
                  · right; rfl
                  · exact hrest_bin x hxr
              have hv_dist : firstTwoDist v_tail = M := by
                simp [v_tail, firstTwoDist_replicate_one_append, firstTwoDist, M]
              have hv_acc : acceptsBin D (initAvail (D - 2)) [] v_tail = true := by
                rw [show v_tail = List.replicate (D - 2 - M) 1 ++ ([2] ++ rest) from rfl,
                  acceptsBin_replicate_one_nil]
                have hsuf_acc := (matchingRuleLoop_bin_iff D suf (initAvail (D - 2))
                  (extendState h_a0 2) [] hsuf_bin).mp hsome_suf
                rw [hsuf_eq, List.append_assoc, acceptsBin_replicate_one_nil] at hsuf_acc
                exact hsuf_acc
              have hv_drop : v_tail.drop (D - 2 - M) = [2] ++ rest := by
                simp [v_tail]
              refine Finset.mem_union_right _ ?_
              rw [Finset.mem_image]
              have hlen_s : suf.length = k + 1 + rest.length := by
                rw [hsuf_eq]; simp; omega
              refine ⟨⟨v_tail, a₀ + 1⟩, Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨hv_tail_mem, hv_acc⟩, by
                  dsimp only
                  rw [hv_dist]
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
              simp only [twoPairWord, hv_dist, hv_drop]
              rw [hw_2, hsuf_eq]
              simp [List.append_assoc, show n - 1 - (a₀ + 1) - M = k by omega]
  have h_bwd : onesSet ∪ g3Set ∪ twoSet ⊆ acceptedWords D n := by
    intro w hw
    simp only [Finset.mem_union, onesSet, g3Set, twoSet, g3Pairs, twoPairs, S2, binAcceptSet,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_filter] at hw
    simp only [acceptedWords, Finset.mem_filter,
      mem_validWordsOfLen (by omega : 1 ≤ D) hn1]
    rcases hw with (rfl | ⟨p, hp, rfl⟩) | ⟨q, hq, rfl⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      refine ⟨⟨⟨by rw [List.replicate_succ]; rfl, fun x hx => by
        rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨le_rfl, by omega⟩⟩,
        List.length_replicate⟩, ?_⟩
      rw [List.replicate_succ, matchingRuleEval]
      obtain ⟨h_end, hloop⟩ := matchingRuleLoop_replicate_one_nil D n'
        (initAvail (D - 1)) (List.replicate D 1)
      rw [hloop]
      rfl
    · rcases p with ⟨g, v⟩
      dsimp only at hp ⊢
      obtain ⟨hg, hv_mem, hv_acc⟩ := hp
      obtain ⟨hv_len, hv_bin⟩ := mem_binWords.mp hv_mem
      have hvalid : ValidWord D (g3Word n D g v) := by
        refine ⟨rfl, fun x hx => ?_⟩
        dsimp only [g3Word] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate] at hx
        rcases hx with ((rfl | rfl) | ⟨_, rfl⟩) | hxv
        · exact ⟨le_rfl, by omega⟩
        · exact ⟨by omega, hg.2⟩
        · exact ⟨le_rfl, by omega⟩
        · rcases hv_bin x hxv with rfl | rfl <;> omega
      refine ⟨⟨hvalid, by simp [g3Word, hv_len]; omega⟩, ?_⟩
      dsimp only [g3Word]
      simp only [matchingRuleEval, List.cons_append, List.nil_append, matchingRuleLoop]
      have hgen := genUnits_replicate_one D g ⟨by omega, hg.2⟩
      have hmatch := matchDegrees_initAvail_take (g - 1) (D - 1) (by omega)
      rw [show D - 1 - (g - 1) = D - g by omega] at hmatch
      have hstep_g : matchingRuleStep D (initAvail (D - 1), List.replicate D 1, []) g =
          some (initAvail (D - g), extendState (List.replicate D 1) g, []) := by
        simp [matchingRuleStep, hgen, hmatch]
      rw [hstep_g]
      dsimp only
      rw [matchingRuleLoop_append]
      obtain ⟨h_mid, hrep⟩ := matchingRuleLoop_replicate_one_nil D (n - 2 - (D - g))
        (initAvail (D - g)) (extendState (List.replicate D 1) g)
      rw [hrep]
      dsimp only
      cases hl : matchingRuleLoop D (initAvail (D - g), h_mid, []) v with
      | some _ => rfl
      | none =>
        exfalso
        have hsome :=
          (matchingRuleLoop_bin_iff D v (initAvail (D - g)) h_mid [] hv_bin).mpr hv_acc
        rw [hl] at hsome
        simp at hsome
    · rcases q with ⟨v, a⟩
      dsimp only at hq ⊢
      obtain ⟨⟨hv_mem, hv_acc⟩, ha⟩ := hq
      obtain ⟨hv_len, hv_bin⟩ := mem_binWords.mp hv_mem
      obtain ⟨hM_le, hsp, h0, h1⟩ := firstTwoDist_split hv_mem
      have hdrop_bin : ∀ x ∈ v.drop (D - 2 - firstTwoDist v), x = 1 ∨ x = 2 := by
        intro x hx
        exact hv_bin x (List.mem_of_mem_drop hx)
      have hdrop_len : (v.drop (D - 2 - firstTwoDist v)).length = firstTwoDist v := by
        rcases Nat.eq_zero_or_pos (firstTwoDist v) with hz | hp
        · rw [(h0 hz).2]; simp [hz]
        · exact (h1 hp).1
      have hvalid : ValidWord D (twoPairWord n (D - 2) v a) := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        refine ⟨by simp [twoPairWord, List.replicate_succ], fun x hx => ?_⟩
        rcases mem_twoPairWord_le_two hv_mem (a' + 1) x hx with rfl | rfl <;> omega
      refine ⟨⟨hvalid, by
        dsimp only [twoPairWord]
        simp only [List.length_append, List.length_replicate, List.length_singleton, hdrop_len]
        omega⟩, ?_⟩
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      dsimp only [twoPairWord]
      rw [List.replicate_succ]
      simp only [List.cons_append, matchingRuleEval, List.append_assoc, matchingRuleLoop_append]
      obtain ⟨h_a, hrep_a⟩ :=
        matchingRuleLoop_replicate_one_nil D a' (initAvail (D - 1)) (List.replicate D 1)
      rw [hrep_a]
      dsimp only
      simp only [List.nil_append, matchingRuleLoop]
      have hgen2 := genUnits_two D h_a
      have htake1 : [D - 1] = (initAvail (D - 1)).take 1 := by
        obtain ⟨m, hm⟩ : ∃ m, D - 1 = m + 1 := ⟨D - 2, by omega⟩
        rw [hm, initAvail, List.take_succ_cons, List.take_zero]
      have hmatch2 := matchDegrees_initAvail_take 1 (D - 1) (by omega)
      rw [← htake1, show D - 1 - 1 = D - 2 by omega] at hmatch2
      have hstep2 : matchingRuleStep D (initAvail (D - 1), h_a, []) 2 =
          some (initAvail (D - 2), extendState h_a 2, []) := by
        simp [matchingRuleStep, hgen2, hmatch2]
      rw [hstep2]
      dsimp only
      rw [matchingRuleLoop_append]
      obtain ⟨h_mid, hrep_mid⟩ := matchingRuleLoop_replicate_one_nil D
        (n - 1 - (a' + 1) - firstTwoDist v) (initAvail (D - 2)) (extendState h_a 2)
      rw [hrep_mid]
      dsimp only
      have hdrop_acc : acceptsBin D (initAvail (D - 2)) []
          (v.drop (D - 2 - firstTwoDist v)) = true := by
        have := hv_acc
        conv_lhs at this => rw [hsp]
        rwa [acceptsBin_replicate_one_nil] at this
      cases hl : matchingRuleLoop D (initAvail (D - 2), h_mid, [])
          (v.drop (D - 2 - firstTwoDist v)) with
      | some _ => rfl
      | none =>
        exfalso
        have hsome := (matchingRuleLoop_bin_iff D (v.drop (D - 2 - firstTwoDist v))
          (initAvail (D - 2)) h_mid [] hdrop_bin).mpr hdrop_acc
        rw [hl] at hsome
        simp at hsome
  have hd_1_g3 : Disjoint onesSet g3Set := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_singleton] at hw1
    rw [Finset.mem_image] at hw2
    obtain ⟨q, hp, rfl⟩ := hw2
    rcases q with ⟨g, v⟩
    dsimp only at hw1
    have hg := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    dsimp only at hg
    have hmem_g : g ∈ g3Word n D g v := by simp [g3Word]
    rw [hw1, List.mem_replicate] at hmem_g
    omega
  have hd_1g3_two : Disjoint (onesSet ∪ g3Set) twoSet := by
    rw [Finset.disjoint_left]
    intro w hw12 hw3
    rw [Finset.mem_image] at hw3
    obtain ⟨p, hp, rfl⟩ := hw3
    rcases p with ⟨v, a⟩
    have hv_mem := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1
    dsimp only at hv_mem
    have htwo_mem : 2 ∈ twoPairWord n (D - 2) v a := by simp [twoPairWord]
    rcases Finset.mem_union.mp hw12 with hw1 | hw2
    · rw [Finset.mem_singleton] at hw1
      dsimp only at hw1
      rw [hw1, List.mem_replicate] at htwo_mem
      omega
    · rw [Finset.mem_image] at hw2
      obtain ⟨q, hpg, heq_w⟩ := hw2
      rcases q with ⟨g, v'⟩
      dsimp only at heq_w
      have hg := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpg).1).1
      dsimp only at hg
      have hmem_g : g ∈ g3Word n D g v' := by simp [g3Word]
      rw [heq_w] at hmem_g
      rcases mem_twoPairWord_le_two hv_mem a g hmem_g with rfl | rfl <;> omega
  have hcard_ones : onesSet.card = 1 := Finset.card_singleton _
  have hcard_g3 : g3Set.card = sumG3Loop D 3 (D - 2) := by
    have hinj : Set.InjOn (fun p : (g : ℕ) × EntryWord => g3Word n D p.1 p.2) g3Pairs := by
      rintro ⟨g₁, v₁⟩ h₁ ⟨g₂, v₂⟩ h₂ heq
      dsimp only at heq
      have hg₁ : g₁ = g₂ := by
        have := congrArg (fun l : EntryWord => l[1]!) heq
        simpa [g3Word] using this
      subst hg₁
      have hv_eq : v₁ = v₂ := by
        dsimp only [g3Word] at heq
        have hdrop := congrArg (List.drop ([1, g₁] ++ List.replicate (n - 2 - (D - g₁)) 1).length)
          heq
        rwa [List.drop_left, List.drop_left] at hdrop
      subst hv_eq
      rfl
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    rw [sumG3Loop_eq_sum D hD (D - 2) 3 le_rfl (by omega)]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (dfsSuffix_eq_binWords D (initAvail (D - g)) [] (D - g)).1.symm
  have hcard_two : Int.ofNat twoSet.card =
      Int.ofNat ((dfsSuffix D (initAvail (D - 2)) [] (D - 2)).1 * (n - 1)) -
        Int.ofNat (dfsSuffix D (initAvail (D - 2)) [] (D - 2)).2 := by
    simp only [Int.ofNat_eq_natCast]
    have hinj : Set.InjOn (fun p : (v : EntryWord) × ℕ => twoPairWord n (D - 2) p.1 p.2)
        twoPairs := by
      rintro ⟨v₁, a₁⟩ h₁ ⟨v₂, a₂⟩ h₂ heq
      simp only [Finset.mem_coe, twoPairs, Finset.mem_sigma, S2, binAcceptSet, Finset.mem_filter,
        Finset.mem_Icc] at h₁ h₂
      dsimp only at heq
      obtain ⟨hv_eq, ha_eq⟩ := twoPairWord_inj
        h₁.1.1 h₂.1.1 h₁.2 h₂.2 heq
      subst hv_eq; subst ha_eq
      rfl
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    have hsum_nat : ∑ v ∈ S2, (Finset.Icc 1 (n - 1 - firstTwoDist v)).card =
        ∑ v ∈ S2, (n - 1 - firstTwoDist v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.card_Icc]
      omega
    rw [hsum_nat]
    have hsum_int : ((∑ v ∈ S2, (n - 1 - firstTwoDist v) : ℕ) : ℤ) =
        ∑ v ∈ S2, (((n - 1 : ℕ) : ℤ) - ((firstTwoDist v : ℕ) : ℤ)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_mem := (Finset.mem_filter.mp hv).1
      have hM_le := (firstTwoDist_split hv_mem).1
      omega
    rw [hsum_int, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul,
      ← Nat.cast_sum, hslope, hsumMaxT]
  have h_le2 : ∀ w ∈ onesSet ∪ g3Set ∪ twoSet, ∀ i : ℕ,
      2 ≤ i → i < w.length → w[i]! ≤ 2 := by
    intro w hw i hi2 hil
    have hget : w[i]! = w[i] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hil]
      rfl
    rw [hget]
    simp only [Finset.mem_union, onesSet, g3Set, twoSet, g3Pairs, twoPairs, S2, binAcceptSet,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_filter] at hw
    rcases hw with (rfl | ⟨p, hp, rfl⟩) | ⟨q, hq, rfl⟩
    · have := List.getElem_replicate (n := n) (a := 1) (i := i) hil
      omega
    · rcases p with ⟨g, v⟩
      dsimp only at hil ⊢
      have hv_bin := (mem_binWords.mp hp.2.1).2
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      have hil' : i' < (List.replicate (n - 2 - (D - g)) 1 ++ v).length := by
        simp only [g3Word, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hil ⊢
        omega
      have hm : (List.replicate (n - 2 - (D - g)) 1 ++ v)[i'] ∈
          List.replicate (n - 2 - (D - g)) 1 ++ v := List.getElem_mem hil'
      rw [g3Word_getElem_ge2 hil]
      simp only [List.mem_append, List.mem_replicate] at hm
      rcases hm with ⟨_, h1⟩ | hv
      · omega
      · rcases hv_bin _ hv with h1 | h2 <;> omega
    · rcases q with ⟨v, a⟩
      dsimp only at hq ⊢
      dsimp only at hil
      have hm := mem_twoPairWord_le_two hq.1.1 a _ (List.getElem_mem hil)
      omega
  have h_card :
      Int.ofNat (onesSet ∪ g3Set ∪ twoSet).card =
        Int.ofNat ((dfsSuffix D (initAvail (D - 2)) [] (D - 2)).1 * n) +
          Int.subNatNat (1 + sumG3Loop D 3 (D - 2))
            ((dfsSuffix D (initAvail (D - 2)) [] (D - 2)).1 +
              (dfsSuffix D (initAvail (D - 2)) [] (D - 2)).2) := by
    rw [Finset.card_union_of_disjoint hd_1g3_two, Finset.card_union_of_disjoint hd_1_g3,
      hcard_ones, hcard_g3]
    set sl := (dfsSuffix D (initAvail (D - 2)) [] (D - 2)).1
    set sm := (dfsSuffix D (initAvail (D - 2)) [] (D - 2)).2
    have hmul : sl * n = sl * (n - 1) + sl := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [Nat.mul_add]
    have hmul_z : ((sl * n : ℕ) : ℤ) = ((sl * (n - 1) : ℕ) : ℤ) + (sl : ℤ) := by
      exact_mod_cast hmul
    rw [Int.subNatNat_eq_coe]
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at hcard_two ⊢
    omega
  exact ⟨onesSet ∪ g3Set ∪ twoSet, h_bwd, h_le2, h_fwd, h_card⟩

/-- **Exact Band-Cardinality Law (`D ≥ 3, n ≥ D`):**
For every `D ≥ 3` and every band `n ≥ D`, `suffixRuleParams D = (s, b)` gives the exact
number of exact elements in band `n`:
`Int.ofNat ((exactBandSet D n).card) = Int.ofNat (s * n) + b`. -/
theorem exact_band_card_eq_suffixRuleParams {D n : ℕ} (hD : 3 ≤ D) (hn : D ≤ n) :
    let (s, b) := suffixRuleParams D
    Int.ofNat ((exactBandSet D n).card) = Int.ofNat (s * n) + b := by
  have hD2 : 2 ≤ D := by omega
  have hn1 : 1 ≤ n := by omega
  rw [exactBandSet_card_eq_acceptedWords hD2 hn1]
  obtain ⟨W, hW_sub, _, hW_fwd, hW_card⟩ := stableBand_spec hD (by omega : D - 1 ≤ n)
  have hW_eq : acceptedWords D n = W := by
    refine Finset.Subset.antisymm ?_ hW_sub
    intro w hw
    exact hW_fwd w hw (no_ge3_at_ge2 hD hn hw)
  rw [hW_eq]
  exact hW_card

/-- Concrete `E_5` band count `4n - 3` for all `n ≥ 5`. -/
theorem E5_band_card {n : ℕ} (hn : 5 ≤ n) :
    (exactBandSet 5 n).card = 4 * n - 3 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 5) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_6` band count `5n - 4` for all `n ≥ 6`. -/
theorem E6_band_card {n : ℕ} (hn : 6 ≤ n) :
    (exactBandSet 6 n).card = 5 * n - 4 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 6) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_7` band count `6n - 5` for all `n ≥ 7`. -/
theorem E7_band_card {n : ℕ} (hn : 7 ≤ n) :
    (exactBandSet 7 n).card = 6 * n - 5 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 7) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_8` band count `6n - 2` for all `n ≥ 8`. -/
theorem E8_band_card {n : ℕ} (hn : 8 ≤ n) :
    (exactBandSet 8 n).card = 6 * n - 2 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 8) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_9` band count `6n + 1` for all `n ≥ 9`. -/
theorem E9_band_card {n : ℕ} (hn : 9 ≤ n) :
    (exactBandSet 9 n).card = 6 * n + 1 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 9) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.2.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{10}` band count `7n` for all `n ≥ 10`. -/
theorem E10_band_card {n : ℕ} (hn : 10 ≤ n) :
    (exactBandSet 10 n).card = 7 * n := by
  have h := exact_band_card_eq_suffixRuleParams (D := 10) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.2.2.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Consistency of `exact_band_card_eq_suffixRuleParams` with
`OpenProb1.E3_band_card` (`n ≥ 3`). -/
theorem E3_band_card_consistent {n : ℕ} (hn : 3 ≤ n) :
    (exactBandSet 3 n).card = 2 * n - 1 ∧
    (let bandSet := Finset.Icc (N_binom 3 (n - 1) + 1) (N_binom 3 n)
    haveI := Classical.decPred (isExact 3)
    (exactBandSet 3 n).card = (bandSet.filter (isExact 3)).card) := by
  have h := exact_band_card_eq_suffixRuleParams (D := 3) (n := n) le_rfl hn
  rw [suffix_rule_D3_to_D10_decide.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  refine ⟨by omega, ?_⟩
  intro bandSet
  haveI := Classical.decPred (isExact 3)
  rw [exactBandSet_card_eq]

/-- Consistency of `exact_band_card_eq_suffixRuleParams` with
`OpenProb1.E4_band_card` (`n ≥ 4`). -/
theorem E4_band_card_consistent {n : ℕ} (hn : 4 ≤ n) :
    (exactBandSet 4 n).card = 3 * n - 2 ∧
    (let bandSet := Finset.Icc (N_binom 4 (n - 1) + 1) (N_binom 4 n)
    haveI := Classical.decPred (isExact 4)
    (exactBandSet 4 n).card = (bandSet.filter (isExact 4)).card) := by
  have h := exact_band_card_eq_suffixRuleParams (D := 4) (n := n) (by omega) hn
  rw [suffix_rule_D3_to_D10_decide.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  refine ⟨by omega, ?_⟩
  intro bandSet
  haveI := Classical.decPred (isExact 4)
  rw [exactBandSet_card_eq]

/-! ### Part 4D: Offset-Recurrence Equivalence `(11)-(12)` and `E_{11}..E_{25}` -/

/-- Descending offset interval `[c - 1, c - 2, ..., c - k]`. -/
def offRangeDown (c : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (c - 1) :: offRangeDown (c - 1) k

/-- Insertion into an ascending list of `ℕ`. -/
def insertAsc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

/-- Insertion sort into ascending order. -/
def sortAsc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertAsc x (sortAsc xs)

/-- Offset-form greedy matching step (`Eq.(11)` with bound `d = D - 1`). -/
def offMatch (d c : ℕ) : List ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], acc => some (c, sortAsc acc)
  | q :: qs, acc =>
      if c < d ∧ q ≤ c then
        offMatch d (c + 1) qs (offRangeDown c (c - q) ++ acc)
      else
        none

/-- Offset-form binary-suffix DFS equivalent to `dfsSuffix`. -/
def offDfs (d c : ℕ) (q : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | rem + 1 =>
      let r1 := match offMatch d c q [] with
        | none => (0, 0)
        | some (c1, q1) => offDfs d c1 q1 rem
      let r2 := match offMatch d c (q ++ [0]) [] with
        | none => (0, 0)
        | some (c2, q2) =>
            let sub := offDfs d c2 q2 rem
            (sub.1, sub.1 * (rem + 1))
      (r1.1 + r2.1, r1.2 + r2.2)

/-- Sum of accepted binary-suffix counts from initial `a = 2 .. d`. -/
def sumOffG3 (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (offDfs d a [] (d - a)).1 + sumOffG3 d (a + 1) r

/-- Offset-recurrence `(slope, intercept)` matching `suffixRuleParams D` for `D ≥ 3`. -/
def offSuffixParams (D : ℕ) : ℕ × ℤ :=
  let d := D - 1
  let (s, tSum) := offDfs d 1 [] (d - 1)
  let gSum := sumOffG3 d 2 (d - 1)
  (s, Int.subNatNat (1 + gSum) (s + tSum))

/-- Tree enumeration `offGrow` of accepted binary suffixes from `(c, q)` with fuel. -/
def offGrow (d c : ℕ) (q : List ℕ) (cur : EntryWord) : ℕ → List EntryWord
  | 0 => []
  | fuel + 1 =>
      if c ≤ d then
        let b1 := match offMatch d c q [] with
          | none => []
          | some (c1, q1) => offGrow d c1 q1 (cur ++ [1]) fuel
        let b2 := match offMatch d c (q ++ [0]) [] with
          | none => []
          | some (c2, q2) => offGrow d c2 q2 (cur ++ [2]) fuel
        cur :: (b1 ++ b2)
      else []

/-- Exact family `V_a(d)` from Eq.(12) (`[]` plus all accepted suffixes starting with `2`). -/
def offV (d a : ℕ) : List EntryWord :=
  if a ≤ d then
    [] :: match offMatch d a [0] [] with
      | none => []
      | some (c2, q2) => offGrow d c2 q2 [2] (d - a)
  else []

private theorem offRangeDown_lt' :
    ∀ k c : ℕ, k ≤ c → ∀ x ∈ offRangeDown c k, x < c
  | 0, c, _, x, hx => by simp [offRangeDown] at hx
  | k + 1, c, hkc, x, hx => by
    simp only [offRangeDown, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · have := offRangeDown_lt' k (c - 1) (by omega) x hx'
      omega

private theorem offRangeDown_map_sub (d : ℕ) :
    ∀ k c : ℕ, k ≤ c → c ≤ d →
      (offRangeDown c k).map (d - ·) = rangeUp (d - c) k
  | 0, _, _, _ => rfl
  | k + 1, c, hkc, hcd => by
    have h1 : d - (c - 1) = d - c + 1 := by omega
    have h2 : d - c + 1 = d - (c - 1) := by omega
    rw [offRangeDown, List.map_cons, rangeUp, h1,
      offRangeDown_map_sub d k (c - 1) (by omega) (by omega), h2]

private theorem mem_insertAsc {x e : ℕ} {xs : List ℕ} :
    e ∈ insertAsc x xs ↔ e = x ∨ e ∈ xs := by
  induction xs with
  | nil => simp [insertAsc]
  | cons y ys ih =>
    rw [insertAsc]
    split_ifs <;> simp [ih]
    tauto

private theorem mem_sortAsc {e : ℕ} {xs : List ℕ} :
    e ∈ sortAsc xs ↔ e ∈ xs := by
  induction xs with
  | nil => simp [sortAsc]
  | cons x xs ih => simp [sortAsc, mem_insertAsc, ih]

private theorem insertAsc_map_sub (d x : ℕ) (hx : x ≤ d) :
    ∀ xs : List ℕ, (∀ y ∈ xs, y ≤ d) →
      (insertAsc x xs).map (d - ·) = insertDesc (d - x) (xs.map (d - ·))
  | [], _ => rfl
  | y :: ys, hys => by
    have hy : y ≤ d := hys y List.mem_cons_self
    have hys' : ∀ z ∈ ys, z ≤ d := fun z hz => hys z (List.mem_cons_of_mem y hz)
    rw [insertAsc, List.map_cons, insertDesc]
    by_cases hxy : x ≤ y
    · have hble : Nat.ble (d - y) (d - x) = true := Nat.ble_eq.mpr (by omega)
      simp [hxy, hble]
    · have hble : Nat.ble (d - y) (d - x) = false :=
        Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
      simp [hxy, hble, insertAsc_map_sub d x hx ys hys']

private theorem sortAsc_map_sub (d : ℕ) :
    ∀ xs : List ℕ, (∀ y ∈ xs, y ≤ d) →
      (sortAsc xs).map (d - ·) = sortDesc (xs.map (d - ·))
  | [], _ => rfl
  | x :: xs, hxs => by
    have hx : x ≤ d := hxs x List.mem_cons_self
    have hxs' : ∀ z ∈ xs, z ≤ d := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    rw [sortAsc, List.map_cons, sortDesc, insertAsc_map_sub d x hx (sortAsc xs)
      (fun z hz => hxs' z (mem_sortAsc.mp hz)), sortAsc_map_sub d xs hxs']

private theorem offMatch_bounds (d : ℕ) :
    ∀ (q acc : List ℕ) (c c' : ℕ) (q' : List ℕ),
      c ≤ d → (∀ y ∈ acc, y ≤ d) →
      offMatch d c q acc = some (c', q') →
      c' ≤ d ∧ ∀ z ∈ q', z ≤ d
  | [], acc, c, c', q', hcd, hacc, hm => by
    simp only [offMatch, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hcd, fun z hz => hacc z (mem_sortAsc.mp hz)⟩
  | q :: qs, acc, c, c', q', hcd, hacc, hm => by
    rw [offMatch] at hm
    split_ifs at hm with hcond
    have hacc' : ∀ y ∈ offRangeDown c (c - q) ++ acc, y ≤ d := by
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · have := offRangeDown_lt' (c - q) c (by omega) y hy1
        omega
      · exact hacc y hy2
    exact offMatch_bounds d qs (offRangeDown c (c - q) ++ acc) (c + 1) c' q'
      (by omega) hacc' hm

private theorem matchDegrees_eq_offMatch (d : ℕ) :
    ∀ (q acc : List ℕ) (c : ℕ), c ≤ d →
      (∀ x ∈ q, x ≤ d) → (∀ y ∈ acc, y ≤ d) →
      matchDegrees (q.map (d - ·)) (initAvail (d - c)) (acc.map (d - ·)) =
        (offMatch d c q acc).map
          (fun p => (initAvail (d - p.1), p.2.map (d - ·)))
  | [], acc, c, _, _, hacc => by
    simp only [List.map_nil, matchDegrees, offMatch, Option.map_some]
    congr 2
    exact (sortAsc_map_sub d acc hacc).symm
  | x :: xs, acc, c, hcd, hq, hacc => by
    have hx : x ≤ d := hq x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z ≤ d := fun z hz => hq z (List.mem_cons_of_mem x hz)
    by_cases hlt : c < d
    · obtain ⟨m, hm_eq⟩ : ∃ m, d - c = m + 1 := ⟨d - (c + 1), by omega⟩
      have hm_eq' : m = d - (c + 1) := by omega
      rw [offMatch]
      by_cases hxc : x ≤ c
      · rw [if_pos ⟨hlt, hxc⟩, List.map_cons, hm_eq, initAvail, matchDegrees]
        have hblt : Nat.blt (d - x) (m + 1) = false :=
          Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
        rw [if_neg (by simp [hblt])]
        by_cases hxeq : x = c
        · subst hxeq
          have hbeq : Nat.beq (d - x) (m + 1) = true := Nat.beq_eq.mpr (by omega)
          rw [if_pos hbeq, Nat.sub_self, offRangeDown, List.nil_append, hm_eq']
          exact matchDegrees_eq_offMatch d xs acc (x + 1) (by omega) hxs hacc
        · have hbeq : Nat.beq (d - x) (m + 1) = false :=
            Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
          rw [if_neg (by simp [hbeq])]
          have hsub_len : d - x - (m + 1) = c - x := by omega
          have hmap : (offRangeDown c (c - x) ++ acc).map (d - ·) =
              rangeUp (m + 1) (d - x - (m + 1)) ++ acc.map (d - ·) := by
            rw [List.map_append, hsub_len, offRangeDown_map_sub d (c - x) c (by omega) hcd,
              hm_eq]
          have hacc' : ∀ y ∈ offRangeDown c (c - x) ++ acc, y ≤ d := by
            intro y hy
            rcases List.mem_append.mp hy with hy1 | hy2
            · have := offRangeDown_lt' (c - x) c (by omega) y hy1
              omega
            · exact hacc y hy2
          rw [← hmap, hm_eq']
          exact matchDegrees_eq_offMatch d xs (offRangeDown c (c - x) ++ acc)
            (c + 1) (by omega) hxs hacc'
      · rw [if_neg (by omega), List.map_cons, hm_eq, initAvail, matchDegrees]
        have hblt : Nat.blt (d - x) (m + 1) = true := Nat.blt_eq.mpr (by omega)
        rw [if_pos hblt]
        rfl
    · have hcd_eq : d - c = 0 := by omega
      rw [offMatch, if_neg (by omega), hcd_eq, initAvail, List.map_cons, matchDegrees]
      rfl

private theorem dfsSuffix_eq_offDfs (d : ℕ) :
    ∀ (rem c : ℕ) (q : List ℕ), c ≤ d → (∀ x ∈ q, x ≤ d) →
      dfsSuffix (d + 1) (initAvail (d - c)) (q.map (d - ·)) rem = offDfs d c q rem
  | 0, c, q, _, _ => rfl
  | rem + 1, c, q, hcd, hq => by
    rw [dfsSuffix, offDfs]
    dsimp only
    have hm1 := matchDegrees_eq_offMatch d q [] c hcd hq (fun _ h => by simp at h)
    simp only [List.map_nil] at hm1
    have hq2 : ∀ x ∈ q ++ [0], x ≤ d := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hq x hx1
      · rw [List.mem_singleton.mp hx2]; omega
    have hm2 := matchDegrees_eq_offMatch d (q ++ [0]) [] c hcd hq2 (fun _ h => by simp at h)
    simp only [List.map_append, List.map_cons, List.map_nil, Nat.sub_zero] at hm2
    have hd1 : d + 1 - 1 = d := Nat.succ_sub_one d
    rw [hd1, hm1, hm2]
    cases ho1 : offMatch d c q [] with
    | none =>
      cases ho2 : offMatch d c (q ++ [0]) [] with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨c2, q2⟩
        obtain ⟨hc2, hq2'⟩ :=
          offMatch_bounds d (q ++ [0]) [] c c2 q2 hcd (fun _ h => by simp at h) ho2
        simp only [Option.map_none, Option.map_some]
        rw [dfsSuffix_eq_offDfs d rem c2 q2 hc2 hq2']
    | some p1 =>
      rcases p1 with ⟨c1, q1⟩
      obtain ⟨hc1, hq1⟩ :=
        offMatch_bounds d q [] c c1 q1 hcd (fun _ h => by simp at h) ho1
      cases ho2 : offMatch d c (q ++ [0]) [] with
      | none =>
        simp only [Option.map_none, Option.map_some]
        rw [dfsSuffix_eq_offDfs d rem c1 q1 hc1 hq1]
      | some p2 =>
        rcases p2 with ⟨c2, q2⟩
        obtain ⟨hc2, hq2'⟩ :=
          offMatch_bounds d (q ++ [0]) [] c c2 q2 hcd (fun _ h => by simp at h) ho2
        simp only [Option.map_some]
        rw [dfsSuffix_eq_offDfs d rem c1 q1 hc1 hq1, dfsSuffix_eq_offDfs d rem c2 q2 hc2 hq2']

private theorem sumG3Loop_eq_sumOffG3 (d : ℕ) (hd : 2 ≤ d) :
    ∀ rem a : ℕ, 2 ≤ a → a + rem = d + 1 →
      sumG3Loop (d + 1) (a + 1) rem = sumOffG3 d a rem
  | 0, a, _, _ => rfl
  | r + 1, a, ha, hsum => by
    have had : a ≤ d := by omega
    rw [sumG3Loop_eq_sum (d + 1) (by omega) (r + 1) (a + 1) (by omega) (by omega)]
    have ih := sumG3Loop_eq_sumOffG3 d hd r (a + 1) (by omega) (by omega)
    rw [sumG3Loop_eq_sum (d + 1) (by omega) r (a + 2) (by omega) (by omega)] at ih
    have hIcc : Finset.Icc (a + 1) (d + 1) =
        insert (a + 1) (Finset.Icc (a + 2) (d + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : a + 1 ∉ Finset.Icc (a + 2) (d + 1) := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot, ih, sumOffG3]
    congr 1
    have hsub1 : d + 1 - (a + 1) = d - a := by omega
    rw [hsub1]
    have heq := dfsSuffix_eq_offDfs d (d - a) a [] had (fun _ h => by simp at h)
    simpa using congrArg Prod.fst heq

/-- **P5 Equation (11)-(12) Offset Recurrence Equivalence (`D ≥ 3`):**
`suffixRuleParams D` equals `offSuffixParams D`. -/
theorem suffixRuleParams_eq_off {D : ℕ} (hD : 3 ≤ D) :
    suffixRuleParams D = offSuffixParams D := by
  have hd : 2 ≤ D - 1 := by omega
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  rw [suffixRuleParams_eq (d + 1) hD, offSuffixParams]
  dsimp only
  have h1 : d + 1 - 2 = d - 1 := by omega
  have h2 : d + 1 - 1 = d := by omega
  have hdfs := dfsSuffix_eq_offDfs d (d - 1) 1 [] (by omega) (fun _ h => by simp at h)
  have hg3 := sumG3Loop_eq_sumOffG3 d hd (d - 1) 2 le_rfl (by omega)
  simp only [List.map_nil] at hdfs
  rw [h1, h2, hdfs, hg3]

private theorem offGrow_eq_offDfs (d : ℕ) :
    ∀ (rem c : ℕ) (q : List ℕ) (cur : EntryWord), c ≤ d →
      (offGrow d c q cur (rem + 1)).length =
        ∑ j ∈ Finset.range (rem + 1), (offDfs d c q j).1 ∧
      ((offGrow d c q cur (rem + 1)).map List.length).sum =
        ∑ j ∈ Finset.range (rem + 1), (offDfs d c q j).1 * (cur.length + j)
  | 0, c, q, cur, hcd => by
    simp [offGrow, offDfs, hcd]
    cases offMatch d c q [] <;> cases offMatch d c (q ++ [0]) [] <;> simp
  | rem + 1, c, q, cur, hcd => by
    rw [offGrow, if_pos hcd]
    have hb1 :
        (match offMatch d c q [] with
          | none => ([] : List EntryWord)
          | some (c1, q1) => offGrow d c1 q1 (cur ++ [1]) (rem + 1)).length =
          ∑ j ∈ Finset.range (rem + 1),
            (match offMatch d c q [] with
              | none => (0, 0)
              | some (c1, q1) => offDfs d c1 q1 j).1 ∧
        ((match offMatch d c q [] with
          | none => ([] : List EntryWord)
          | some (c1, q1) => offGrow d c1 q1 (cur ++ [1]) (rem + 1)).map
            List.length).sum =
          ∑ j ∈ Finset.range (rem + 1),
            (match offMatch d c q [] with
              | none => (0, 0)
              | some (c1, q1) => offDfs d c1 q1 j).1 * (cur.length + 1 + j) := by
      cases ho1 : offMatch d c q [] with
      | none => simp
      | some p =>
        rcases p with ⟨c1, q1⟩
        obtain ⟨hc1, _⟩ := offMatch_bounds d q [] c c1 q1 hcd (fun _ h => by simp at h) ho1
        have ih := offGrow_eq_offDfs d rem c1 q1 (cur ++ [1]) hc1
        simpa [List.length_append] using ih
    have hb2 :
        (match offMatch d c (q ++ [0]) [] with
          | none => ([] : List EntryWord)
          | some (c2, q2) => offGrow d c2 q2 (cur ++ [2]) (rem + 1)).length =
          ∑ j ∈ Finset.range (rem + 1),
            (match offMatch d c (q ++ [0]) [] with
              | none => (0, 0)
              | some (c2, q2) => offDfs d c2 q2 j).1 ∧
        ((match offMatch d c (q ++ [0]) [] with
          | none => ([] : List EntryWord)
          | some (c2, q2) => offGrow d c2 q2 (cur ++ [2]) (rem + 1)).map
            List.length).sum =
          ∑ j ∈ Finset.range (rem + 1),
            (match offMatch d c (q ++ [0]) [] with
              | none => (0, 0)
              | some (c2, q2) => offDfs d c2 q2 j).1 * (cur.length + 1 + j) := by
      cases ho2 : offMatch d c (q ++ [0]) [] with
      | none => simp
      | some p =>
        rcases p with ⟨c2, q2⟩
        obtain ⟨hc2, _⟩ :=
          offMatch_bounds d (q ++ [0]) [] c c2 q2 hcd (fun _ h => by simp at h) ho2
        have ih := offGrow_eq_offDfs d rem c2 q2 (cur ++ [2]) hc2
        simpa [List.length_append] using ih
    have hsplit_len :
        ∑ j ∈ Finset.range (rem + 2), (offDfs d c q j).1 =
          1 + ∑ j ∈ Finset.range (rem + 1),
            ((match offMatch d c q [] with
              | none => (0, 0)
              | some (c1, q1) => offDfs d c1 q1 j).1 +
             (match offMatch d c (q ++ [0]) [] with
              | none => (0, 0)
              | some (c2, q2) =>
                  let sub := offDfs d c2 q2 j
                  (sub.1, sub.1 * (j + 1))).1) := by
      rw [Finset.sum_range_succ']
      simp [offDfs, Nat.add_comm]
    have hsplit_sum :
        ∑ j ∈ Finset.range (rem + 2), (offDfs d c q j).1 * (cur.length + j) =
          cur.length + ∑ j ∈ Finset.range (rem + 1),
            ((match offMatch d c q [] with
              | none => (0, 0)
              | some (c1, q1) => offDfs d c1 q1 j).1 * (cur.length + 1 + j) +
             (match offMatch d c (q ++ [0]) [] with
              | none => (0, 0)
              | some (c2, q2) =>
                  let sub := offDfs d c2 q2 j
                  (sub.1, sub.1 * (j + 1))).1 * (cur.length + 1 + j)) := by
      rw [Finset.sum_range_succ']
      simp only [offDfs, Nat.add_zero, Nat.one_mul]
      rw [Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Nat.add_mul]
      congr 1 <;> congr 1 <;> omega
    have hpair_r2 : ∀ j,
        (match offMatch d c (q ++ [0]) [] with
          | none => (0, 0)
          | some (c2, q2) =>
              let sub := offDfs d c2 q2 j
              (sub.1, sub.1 * (j + 1))).1 =
        (match offMatch d c (q ++ [0]) [] with
          | none => (0, 0)
          | some (c2, q2) => offDfs d c2 q2 j).1 := by
      intro j
      cases offMatch d c (q ++ [0]) [] <;> rfl
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.length_append, hb1.1, hb2.1, hsplit_len]
      rw [Nat.add_comm _ 1, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [hpair_r2]
    · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        hb1.2, hb2.2, hsplit_sum]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpair_r2]

private theorem offDfs_nil_eq_sum (d a : ℕ) (ha : a ≤ d) :
    ∀ m : ℕ,
      (offDfs d a [] m).1 =
        1 + ∑ j ∈ Finset.range m,
          (match offMatch d a [0] [] with
            | none => (0, 0)
            | some (c2, q2) => offDfs d c2 q2 j).1 ∧
      (offDfs d a [] m).2 =
        ∑ j ∈ Finset.range m,
          (match offMatch d a [0] [] with
            | none => (0, 0)
            | some (c2, q2) => offDfs d c2 q2 j).1 * (1 + j)
  | 0 => by simp [offDfs]
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := offDfs_nil_eq_sum d a ha m
    have hm1 : offMatch d a [] [] = some (a, []) := rfl
    rw [offDfs]
    dsimp only
    rw [hm1]
    dsimp only
    simp only [List.nil_append]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih1, ih2]
    clear ih1 ih2
    cases offMatch d a [0] [] with
    | none => simp
    | some p =>
      dsimp only
      rw [Nat.add_comm m 1]
      exact ⟨Nat.add_assoc _ _ _, rfl⟩

private theorem offV_eq_offDfs (d a : ℕ) (ha : a ≤ d) :
    (offV d a).length = (offDfs d a [] (d - a)).1 ∧
    ((offV d a).map List.length).sum = (offDfs d a [] (d - a)).2 := by
  obtain ⟨h1, h2⟩ := offDfs_nil_eq_sum d a ha (d - a)
  rw [offV, if_pos ha]
  cases ho : offMatch d a [0] [] with
  | none =>
    simp only [ho] at h1 h2
    simp [h1, h2]
  | some p =>
    rcases p with ⟨c2, q2⟩
    simp only [ho] at h1 h2
    have hlt : a < d := by
      rw [offMatch] at ho
      split_ifs at ho with hc
      exact hc.1
    obtain ⟨rem, hrem⟩ : ∃ rem, d - a = rem + 1 := ⟨d - a - 1, by omega⟩
    obtain ⟨hc2, _⟩ := offMatch_bounds d [0] [] a c2 q2 ha (fun _ h => by simp at h) ho
    have hg := offGrow_eq_offDfs d rem c2 q2 [2] hc2
    rw [← hrem] at hg
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_nil,
      Nat.zero_add, hg.1, hg.2]
    exact ⟨by omega, h2.symm⟩

private theorem sumOffG3_eq_sumV (d : ℕ) :
    ∀ rem a : ℕ, 1 ≤ a → a + rem ≤ d + 1 →
      sumOffG3 d a rem = ∑ j ∈ Finset.Icc a (a + rem - 1), (offV d j).length
  | 0, a, ha, _ => by
    simp [sumOffG3, Finset.Icc_eq_empty (by omega : ¬ a ≤ a - 1)]
  | r + 1, a, ha, hle => by
    have had : a ≤ d := by omega
    have ih := sumOffG3_eq_sumV d r (a + 1) (by omega) (by omega)
    rw [sumOffG3, ih, ← (offV_eq_offDfs d a had).1]
    have hIcc : Finset.Icc a (a + (r + 1) - 1) =
        insert a (Finset.Icc (a + 1) (a + 1 + r - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : a ∉ Finset.Icc (a + 1) (a + 1 + r - 1) := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot]

/-- **Equation `(12)` Family Characterization (`D ≥ 3`):**
with `d = D - 1`, `S_d = |V_1(d)|`, `T_d = ∑_{v ∈ V_1(d)} |v|`, `G_d = ∑_{a=2}^d |V_a(d)|`,
`suffixRuleParams D = (S_d, 1 + G_d - S_d - T_d)`. -/
theorem suffixRuleParams_eq_V {D : ℕ} (hD : 3 ≤ D) :
    let d := D - 1
    let S_d := (offV d 1).length
    let T_d := ((offV d 1).map List.length).sum
    let G_d := ∑ a ∈ Finset.Icc 2 d, (offV d a).length
    suffixRuleParams D = (S_d, Int.subNatNat (1 + G_d) (S_d + T_d)) := by
  intro d S_d T_d G_d
  rw [suffixRuleParams_eq_off hD, offSuffixParams]
  dsimp only
  have hv1 := offV_eq_offDfs d 1 (by omega)
  have hsum := sumOffG3_eq_sumV d (d - 1) 2 (by omega) (by omega)
  rw [show 2 + (d - 1) - 1 = d by omega] at hsum
  dsimp only [S_d, T_d, G_d]
  rw [← hv1.1, ← hv1.2, ← hsum]

private theorem off_rule_D11_to_D18 :
    offSuffixParams 11 = (8, -1) ∧
    offSuffixParams 12 = (9, -2) ∧
    offSuffixParams 13 = (10, -3) ∧
    offSuffixParams 14 = (10, 0) ∧
    offSuffixParams 15 = (10, 3) ∧
    offSuffixParams 16 = (10, 6) ∧
    offSuffixParams 17 = (10, 9) ∧
    offSuffixParams 18 = (11, 8) := by
  decide

private theorem off_rule_D19_to_D25 :
    offSuffixParams 19 = (12, 7) ∧
    offSuffixParams 20 = (12, 11) ∧
    offSuffixParams 21 = (12, 15) ∧
    offSuffixParams 22 = (12, 18) ∧
    offSuffixParams 23 = (12, 21) ∧
    offSuffixParams 24 = (12, 24) ∧
    offSuffixParams 25 = (12, 27) := by
  decide

/-- Concrete `E_{11}` band count `8n - 1` for all `n ≥ 11`. -/
theorem E11_band_card {n : ℕ} (hn : 11 ≤ n) :
    (exactBandSet 11 n).card = 8 * n - 1 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 11) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{12}` band count `9n - 2` for all `n ≥ 12`. -/
theorem E12_band_card {n : ℕ} (hn : 12 ≤ n) :
    (exactBandSet 12 n).card = 9 * n - 2 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 12) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{13}` band count `10n - 3` for all `n ≥ 13`. -/
theorem E13_band_card {n : ℕ} (hn : 13 ≤ n) :
    (exactBandSet 13 n).card = 10 * n - 3 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 13) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{14}` band count `10n` for all `n ≥ 14`. -/
theorem E14_band_card {n : ℕ} (hn : 14 ≤ n) :
    (exactBandSet 14 n).card = 10 * n := by
  have h := exact_band_card_eq_suffixRuleParams (D := 14) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{15}` band count `10n + 3` for all `n ≥ 15`. -/
theorem E15_band_card {n : ℕ} (hn : 15 ≤ n) :
    (exactBandSet 15 n).card = 10 * n + 3 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 15) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{16}` band count `10n + 6` for all `n ≥ 16`. -/
theorem E16_band_card {n : ℕ} (hn : 16 ≤ n) :
    (exactBandSet 16 n).card = 10 * n + 6 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 16) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{17}` band count `10n + 9` for all `n ≥ 17`. -/
theorem E17_band_card {n : ℕ} (hn : 17 ≤ n) :
    (exactBandSet 17 n).card = 10 * n + 9 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 17) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.2.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{18}` band count `11n + 8` for all `n ≥ 18`. -/
theorem E18_band_card {n : ℕ} (hn : 18 ≤ n) :
    (exactBandSet 18 n).card = 11 * n + 8 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 18) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D11_to_D18.2.2.2.2.2.2.2] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{19}` band count `12n + 7` for all `n ≥ 19`. -/
theorem E19_band_card {n : ℕ} (hn : 19 ≤ n) :
    (exactBandSet 19 n).card = 12 * n + 7 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 19) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{20}` band count `12n + 11` for all `n ≥ 20`. -/
theorem E20_band_card {n : ℕ} (hn : 20 ≤ n) :
    (exactBandSet 20 n).card = 12 * n + 11 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 20) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{21}` band count `12n + 15` for all `n ≥ 21`. -/
theorem E21_band_card {n : ℕ} (hn : 21 ≤ n) :
    (exactBandSet 21 n).card = 12 * n + 15 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 21) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{22}` band count `12n + 18` for all `n ≥ 22`. -/
theorem E22_band_card {n : ℕ} (hn : 22 ≤ n) :
    (exactBandSet 22 n).card = 12 * n + 18 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 22) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{23}` band count `12n + 21` for all `n ≥ 23`. -/
theorem E23_band_card {n : ℕ} (hn : 23 ≤ n) :
    (exactBandSet 23 n).card = 12 * n + 21 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 23) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{24}` band count `12n + 24` for all `n ≥ 24`. -/
theorem E24_band_card {n : ℕ} (hn : 24 ≤ n) :
    (exactBandSet 24 n).card = 12 * n + 24 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 24) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.2.2.2.2.2.1] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-- Concrete `E_{25}` band count `12n + 27` for all `n ≥ 25`. -/
theorem E25_band_card {n : ℕ} (hn : 25 ≤ n) :
    (exactBandSet 25 n).card = 12 * n + 27 := by
  have h := exact_band_card_eq_suffixRuleParams (D := 25) (n := n) (by omega) hn
  rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.2.2.2.2.2.2] at h
  dsimp only at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-! ### Part 4E: Exact Boundary Correction at `n = D - 1` (`P6`) -/

private theorem evalFun_one_cons_pos (t : EntryWord) (k : ℕ) :
    1 ≤ evalFun (1 :: t) k := by
  induction t using List.reverseRecOn generalizing k with
  | nil =>
    rw [← List.replicate_one, evalFun_replicate_one_eq_K_binom, K_binom_one_right]
  | append_singleton t g ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [← List.cons_append, evalFun_succ]
      have := ih (k + 1)
      split_ifs <;> omega

private theorem genUnits_three_eq {D : ℕ} (hD : 3 ≤ D) {u h : List ℕ}
    (hu : ValidWord D u) (hlen_h : h.length = D)
    (hspec_h : ∀ i, i < D → h[i]! = evalFun u (i + 1)) :
    genUnits D 3 h = (D - 1) :: List.replicate (u.count 1) (D - 2) := by
  rw [genUnits, genUnits.go]
  simp only [show Nat.beq 1 1 = true by rfl, ↓reduceIte, List.replicate_one,
    show 1 + 1 = 2 by rfl]
  rw [genUnits.go]
  have hbeq2 : Nat.beq 2 1 = false := by decide
  rw [if_neg (by simp [hbeq2]), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 0 < h.length), Option.getD_some]
  have hs0 := hspec_h 0 (by omega)
  simp only [Nat.zero_add] at hs0
  rw [show (h[0]) = h[0]! by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < h.length)]
    rfl, hs0, evalFun_one_eq_count_one u (fun x hx => (hu.2 x hx).1)]
  rw [genUnits.go, List.append_nil, List.singleton_append]

private theorem matchDegrees_initAvail_isSome :
    ∀ (k : ℕ) (units acc : List ℕ), units.length ≤ k →
      (∀ u ∈ units, k ≤ u) →
      (matchDegrees units (initAvail k) acc).isSome = true
  | k, [], acc, _, _ => by simp [matchDegrees]
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | m + 1, u :: us, acc, hlen, hge => by
    have hu : m + 1 ≤ u := hge u List.mem_cons_self
    have hblt : Nat.blt u (m + 1) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
    rw [initAvail, matchDegrees, if_neg (by simp [hblt])]
    have hlen' : us.length ≤ m := by simp at hlen; omega
    have hge' : ∀ v ∈ us, m ≤ v := fun v hv => by
      have := hge v (List.mem_cons_of_mem u hv)
      omega
    split_ifs <;> exact matchDegrees_initAvail_isSome m us _ hlen' hge'

private theorem insertDesc_length (x : ℕ) :
    ∀ xs : List ℕ, (insertDesc x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by
    rw [insertDesc]
    split_ifs <;> simp [insertDesc_length x ys]

private theorem sortDesc_length :
    ∀ xs : List ℕ, (sortDesc xs).length = xs.length
  | [] => rfl
  | x :: xs => by simp [sortDesc, insertDesc_length, sortDesc_length xs]

private theorem rangeUp_length (b : ℕ) :
    ∀ k : ℕ, (rangeUp b k).length = k
  | 0 => rfl
  | k + 1 => by simp [rangeUp, rangeUp_length _ k]

private theorem matchDegrees_acc_length_le :
    ∀ (units avail acc av' pend' : List ℕ),
      matchDegrees units avail acc = some (av', pend') →
      acc.length ≤ pend'.length
  | [], avail, acc, av', pend', hm => by
    simp only [matchDegrees, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    simp [sortDesc_length]
  | _ :: _, [], _, _, _, hm => by simp [matchDegrees] at hm
  | e :: es, b :: bs, acc, av', pend', hm => by
    rw [matchDegrees] at hm
    split_ifs at hm with h1 h2
    · exact matchDegrees_acc_length_le es bs acc av' pend' hm
    · have ih := matchDegrees_acc_length_le es bs (rangeUp b (e - b) ++ acc) av' pend' hm
      simp only [List.length_append] at ih
      omega

private theorem loop_pend_eq_nil_avail_tight {D : ℕ} (hD : 3 ≤ D) :
    ∀ (rest pref avail h pending avail' h' pending' : List ℕ),
      ValidWord D pref → (∀ x ∈ rest, 1 ≤ x ∧ x ≤ D) →
      LoopInv D pref avail h pending →
      avail.length + nonOneCount pref ≤ D - 1 →
      matchingRuleLoop D (avail, h, pending) rest = some (avail', h', pending') →
      pending' = [] →
      avail'.length + nonOneCount (pref ++ rest) = D - 1 →
      pending = [] ∧ avail.length + nonOneCount pref = D - 1 ∧
        nonOneCount (pref ++ rest) ≤ nonOneCount pref + 1 ∧
        (∀ x ∈ rest, x = 1 ∨ x = 2) ∧
        (1 ≤ nonOneCount pref → ∀ x ∈ rest, x = 1)
  | [], pref, avail, h, pending, avail', h', pending', _, _, _, _, hl, hp', heq => by
    simp only [matchingRuleLoop, Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩
    simp only [List.append_nil] at heq ⊢
    exact ⟨hp', heq, by omega, fun _ hx => by simp at hx, fun _ _ hx => by simp at hx⟩
  | x :: xs, pref, avail, h, pending, avail', h', pending', hpref, hrest, hinv, hle,
      hl, hp', heq => by
    simp only [matchingRuleLoop] at hl
    cases hs : matchingRuleStep D (avail, h, pending) x with
    | none => rw [hs] at hl; simp at hl
    | some st1 =>
      rcases st1 with ⟨av1, h1, p1⟩
      rw [hs] at hl
      have hx : 1 ≤ x ∧ x ≤ D := hrest x List.mem_cons_self
      have hxs : ∀ y ∈ xs, 1 ≤ y ∧ y ≤ D := fun y hy => hrest y (List.mem_cons_of_mem x hy)
      have hpref1 : ValidWord D (pref ++ [x]) := by
        cases pref with
        | nil => simp [ValidWord] at hpref
        | cons a rs =>
          refine ⟨by simpa using hpref.1, fun z hz => ?_⟩
          rcases List.mem_append.mp hz with hz' | hz'
          · exact hpref.2 z hz'
          · rw [List.mem_singleton.mp hz']; exact hx
      have hinv1 := loopInv_step (by omega : 2 ≤ D) hx hpref hinv hs
      have hle1 := loop_avail_nonOne (by omega : 2 ≤ D) [x] pref avail h pending av1 h1 p1
        hpref (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx) hinv hle
        (by simp [matchingRuleLoop, hs])
      have hl' : matchingRuleLoop D (av1, h1, p1) xs = some (avail', h', pending') := hl
      have heq' : avail'.length + nonOneCount ((pref ++ [x]) ++ xs) = D - 1 := by
        simpa [List.append_assoc] using heq
      obtain ⟨hp1, hav1_eq, hnoc_ih, hbin_xs, hone_xs⟩ :=
        loop_pend_eq_nil_avail_tight hD xs (pref ++ [x]) av1 h1 p1 avail' h' pending'
          hpref1 hxs hinv1 hle1 hl' hp' heq'
      subst hp1
      simp only [matchingRuleStep] at hs
      cases hm : matchDegrees (pending ++ genUnits D x h) avail [] with
      | none => rw [hm] at hs; simp at hs
      | some p =>
        rcases p with ⟨av_res, pend_res⟩
        rw [hm] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨hav_eq, _hh_eq, hpend_eq⟩
        rw [hav_eq, hpend_eq] at hm
        obtain ⟨hlen_m, hsplit, _, _, _, _⟩ :=
          matchDegrees_preserves_deficits (pending ++ genUnits D x h) avail [] av1 [] hm
        have hlen_av := congrArg List.length hsplit
        rw [List.length_append, List.length_take_of_le hlen_m, List.length_append] at hlen_av
        rcases eq_or_lt_of_le hx.1 with rfl | hx2
        · have hnoc1 : nonOneCount (pref ++ [1]) = nonOneCount pref := by
            simp [nonOneCount]
          have hgen1 : genUnits D 1 h = [] := rfl
          rw [hgen1, List.length_nil] at hlen_av
          rw [hnoc1] at hav1_eq
          have hpend_len : pending.length = 0 := by omega
          have hpend_nil : pending = [] := List.eq_nil_of_length_eq_zero hpend_len
          have hnoc_all : nonOneCount (pref ++ 1 :: xs) ≤ nonOneCount pref + 1 := by
            simpa [List.append_assoc, hnoc1] using hnoc_ih
          refine ⟨hpend_nil, by omega, hnoc_all, fun y hy => ?_, fun h1 y hy => ?_⟩
          · rcases List.mem_cons.mp hy with rfl | hys
            · left; rfl
            · exact hbin_xs y hys
          · rcases List.mem_cons.mp hy with rfl | hys
            · rfl
            · exact hone_xs (by omega) y hys
        · rcases eq_or_lt_of_le (by omega : 2 ≤ x) with rfl | hx3
          · have hnoc2 : nonOneCount (pref ++ [2]) = nonOneCount pref + 1 := by
              simp [nonOneCount]
            have hgen2 := genUnits_two D h
            rw [hgen2, List.length_singleton] at hlen_av
            rw [hnoc2] at hav1_eq
            have hpend_len : pending.length = 0 := by omega
            have hpend_nil : pending = [] := List.eq_nil_of_length_eq_zero hpend_len
            have hav_full : avail.length = D - 1 := by
              by_contra hav_lt
              have hav_lt' : avail.length < D - 1 := by
                have := hinv.avail_le; omega
              have hne := matchDegrees_pend_nonempty (pending ++ genUnits D 2 h) avail [] av1 []
                avail.length hinv.avail_eq
                (Or.inl ⟨D - 1, List.mem_append_right _ (by rw [hgen2]; simp), hav_lt'⟩) hm
              exact hne rfl
            have hnoc_pref0 : nonOneCount pref = 0 := by omega
            have hxs1 : ∀ y ∈ xs, y = 1 := hone_xs (by omega)
            have hnoc_xs0 : nonOneCount xs = 0 := by
              rw [nonOneCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro y hy
              rw [hxs1 y hy]
              decide
            have hnoc_all : nonOneCount (pref ++ 2 :: xs) ≤ nonOneCount pref + 1 := by
              rw [nonOneCount_append]
              have hnoc_c : nonOneCount (2 :: xs) = 1 + nonOneCount xs := by
                simp [nonOneCount, Nat.add_comm]
              omega
            refine ⟨hpend_nil, by omega, hnoc_all, fun y hy => ?_, fun h1 _ _ => by omega⟩
            rcases List.mem_cons.mp hy with rfl | hys
            · right; rfl
            · left; exact hxs1 y hys
          · exfalso
            have hlen_h : h.length = D := by rw [hinv.h_eq, evalWord_fst_length]
            have hspec_h : ∀ i, i < D → h[i]! = evalFun pref (i + 1) := by
              intro i hi
              rw [hinv.h_eq, evalWord_fst_getElem! D pref hi]
            obtain ⟨_, _, hgen_sum⟩ := genUnits_spec hx hpref.1 hlen_h hspec_h
            have h1 := hgen_sum (fun _ => 1)
            simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at h1
            have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (x - 1) := by
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
              omega
            have hsum_ge := Finset.sum_le_sum_of_subset (f := fun a => evalFun pref (a - 1)) hsub
            have hdisj : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
            rw [Finset.sum_insert hdisj, Finset.sum_singleton] at hsum_ge
            simp only [Nat.sub_self, evalFun_zero, show (2 : ℕ) - 1 = 1 by rfl] at hsum_ge
            rw [evalFun_one_eq_count_one pref (fun z hz => (hpref.2 z hz).1)] at hsum_ge
            have hcnt_pos : 1 ≤ pref.count 1 := by
              cases pref with
              | nil => simp [ValidWord] at hpref
              | cons a rs =>
                have ha : a = 1 := by simpa [ValidWord] using hpref.1
                subst ha
                rw [List.count_cons_self]
                omega
            have hgen_len : 2 ≤ (genUnits D x h).length := by omega
            have h2x : decide (x ≥ 2) = true := decide_eq_true (by omega)
            have hnoc_x : nonOneCount (pref ++ [x]) = nonOneCount pref + 1 := by
              simp [nonOneCount, h2x]
            omega

private theorem step_three_plus_ge2_tight {D : ℕ} (hD : 4 ≤ D)
    {u suf : EntryWord} {av1 h1 pend1 av2 h2 pend2 : List ℕ} {st3 : List ℕ × List ℕ × List ℕ}
    (hu : ValidWord D u) (hinv : LoopInv D u av1 h1 pend1)
    (hav1 : av1.length + nonOneCount u ≤ D - 1) (hu_len : 2 ≤ u.length)
    {g : ℕ} (hg : 3 ≤ g ∧ g ≤ D) (hsuf : ∀ x ∈ suf, 1 ≤ x ∧ x ≤ D)
    (hstep : matchingRuleStep D (av1, h1, pend1) g = some (av2, h2, pend2))
    (hloop : matchingRuleLoop D (av2, h2, pend2) suf = some st3)
    (hlen_eq : u.length + 1 + suf.length = D - 1) :
    g = 3 ∧ pend1 = [] ∧ av1.length + nonOneCount u = D - 1 ∧
      av2.length = suf.length ∧ pend2 ≠ [] ∧
      matchDegrees (genUnits D 3 h1) av1 [] = some (av2, pend2) := by
  have hg1 : 1 ≤ g ∧ g ≤ D := ⟨by omega, hg.2⟩
  have hinv2 := loopInv_step (by omega : 2 ≤ D) hg1 hu hinv hstep
  have hu2 : ValidWord D (u ++ [g]) := by
    cases u with
    | nil => simp [ValidWord] at hu
    | cons a rs =>
      refine ⟨by simpa using hu.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hu.2 x hx'
      · rw [List.mem_singleton.mp hx']; exact hg1
  simp only [matchingRuleStep] at hstep
  cases hm : matchDegrees (pend1 ++ genUnits D g h1) av1 [] with
  | none => rw [hm] at hstep; simp at hstep
  | some p =>
    rcases p with ⟨av_res, pend_res⟩
    rw [hm] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hav_eq, _hh_eq, hpend_eq⟩
    rw [hav_eq, hpend_eq] at hm
    have hlen_h : h1.length = D := by rw [hinv.h_eq, evalWord_fst_length]
    have hspec_h : ∀ i, i < D → h1[i]! = evalFun u (i + 1) := by
      intro i hi
      rw [hinv.h_eq, evalWord_fst_getElem! D u hi]
    obtain ⟨_, _, hgen_sum⟩ := genUnits_spec hg1 hu.1 hlen_h hspec_h
    have h1_sum := hgen_sum (fun _ => 1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at h1_sum
    have hge_base : 1 + u.count 1 + (if 4 ≤ g then 1 else 0) ≤ (genUnits D g h1).length := by
      by_cases hg4 : 4 ≤ g
      · rw [if_pos hg4, h1_sum]
        have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 (g - 1) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
          omega
        have hsum_ge := Finset.sum_le_sum_of_subset (f := fun a => evalFun u (a - 1)) hsub
        have h1not : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by simp
        have h2not : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
        rw [Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_singleton] at hsum_ge
        simp only [Nat.sub_self, evalFun_zero, show (2 : ℕ) - 1 = 1 by rfl,
          show (3 : ℕ) - 1 = 2 by rfl] at hsum_ge
        rw [evalFun_one_eq_count_one u (fun x hx => (hu.2 x hx).1)] at hsum_ge
        have hev2 : 1 ≤ evalFun u 2 := by
          cases u with
          | nil => simp [ValidWord] at hu
          | cons a rs =>
            have ha : a = 1 := by simpa [ValidWord] using hu.1
            subst ha
            exact evalFun_one_cons_pos rs 2
        omega
      · rw [if_neg hg4, Nat.add_zero, h1_sum]
        have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (g - 1) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
          omega
        have hsum_ge := Finset.sum_le_sum_of_subset (f := fun a => evalFun u (a - 1)) hsub
        have h1not : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
        rw [Finset.sum_insert h1not, Finset.sum_singleton] at hsum_ge
        simp only [Nat.sub_self, evalFun_zero, show (2 : ℕ) - 1 = 1 by rfl] at hsum_ge
        rw [evalFun_one_eq_count_one u (fun x hx => (hu.2 x hx).1)] at hsum_ge
        exact hsum_ge
    obtain ⟨hlen_m, hsplit, _, _, _, _⟩ :=
      matchDegrees_preserves_deficits (pend1 ++ genUnits D g h1) av1 [] av2 pend2 hm
    have hlen_av := congrArg List.length hsplit
    rw [List.length_append, List.length_take_of_le hlen_m, List.length_append] at hlen_av
    have hnoc_sum := nonOneCount_add_count_one u (fun x hx => (hu.2 x hx).1)
    have hpend2_ne : pend2 ≠ [] := by
      by_cases hnoc0 : nonOneCount u = 0
      · have hcnt_u : 2 ≤ u.count 1 := by omega
        have hgo : genUnits D g h1 =
            [D - 1] ++ List.replicate (evalFun u 1) (D - 2) ++ genUnits.go D h1 3 (g - 3) := by
          obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
          rw [genUnits, genUnits.go]
          simp only [show Nat.beq 1 1 = true by rfl, ↓reduceIte, List.replicate_one,
            show 1 + 1 = 2 by rfl]
          rw [genUnits.go]
          have hbeq2 : Nat.beq 2 1 = false := by decide
          rw [if_neg (by simp [hbeq2]), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < h1.length), Option.getD_some]
          have hs0 := hspec_h 0 (by omega)
          simp only [Nat.zero_add] at hs0
          rw [show (h1[0]) = h1[0]! by
            rw [List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 0 < h1.length)]
            rfl, hs0, Nat.add_sub_cancel, List.append_assoc]
        have hev1 : 2 ≤ evalFun u 1 := by
          rw [evalFun_one_eq_count_one u (fun x hx => (hu.2 x hx).1)]
          exact hcnt_u
        by_cases hav_lt : av1.length < D - 1
        · have hmem_D1 : D - 1 ∈ pend1 ++ genUnits D g h1 := by
            apply List.mem_append_right
            rw [hgo]
            simp
          exact matchDegrees_pend_nonempty _ av1 [] av2 pend2 av1.length
            hinv.avail_eq (Or.inl ⟨D - 1, hmem_D1, hav_lt⟩) hm
        · have hav_full : av1.length = D - 1 := by have := hinv.avail_le; omega
          have hpend_nil : pend1 = [] := by
            by_contra hne
            obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil pend1 hne
            have := hinv.pend_bound p hp
            omega
          rw [hpend_nil, List.nil_append, hgo] at hm
          obtain ⟨m, hm_eq⟩ : ∃ m, evalFun u 1 = m + 2 := ⟨evalFun u 1 - 2, by omega⟩
          rw [hm_eq] at hm
          have hav_eq_full : av1 = (D - 1) :: (D - 2) :: initAvail (D - 3) := by
            rw [hinv.avail_eq, hav_full]
            have hk1 : D - 1 = (D - 3) + 1 + 1 := by omega
            have hk2 : D - 2 = (D - 3) + 1 := by omega
            conv_lhs => rw [hk1, initAvail, initAvail, ← hk1, ← hk2]
          rw [hav_eq_full] at hm
          simp only [List.replicate_succ, List.cons_append, List.nil_append,
            matchDegrees] at hm
          have hblt1 : Nat.blt (D - 1) (D - 1) = false :=
            Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
          have hbeq1 : Nat.beq (D - 1) (D - 1) = true := Nat.beq_eq.mpr rfl
          have hblt2 : Nat.blt (D - 2) (D - 2) = false :=
            Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
          have hbeq2 : Nat.beq (D - 2) (D - 2) = true := Nat.beq_eq.mpr rfl
          simp only [hblt1, hbeq1, Bool.false_eq_true, ↓reduceIte] at hm
          simp only [hblt2, hbeq2, Bool.false_eq_true, ↓reduceIte] at hm
          exact matchDegrees_pend_nonempty _ (initAvail (D - 3)) [] av2 pend2 (D - 3) rfl
            (Or.inl ⟨D - 2, List.mem_cons_self, by omega⟩) hm
      · have hav_lt : av1.length < D - 1 := by omega
        have hmem_D1 : D - 1 ∈ pend1 ++ genUnits D g h1 := by
          apply List.mem_append_right
          obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
          rw [genUnits, genUnits.go]
          simp
        exact matchDegrees_pend_nonempty _ av1 [] av2 pend2 av1.length
          hinv.avail_eq (Or.inl ⟨D - 1, hmem_D1, hav_lt⟩) hm
    have hsuf_le := matchingRuleLoop_pending_bound D (by omega : 2 ≤ D) suf (u ++ [g]) av2 h2
      pend2 hu2 hsuf hinv2 hpend2_ne (by rw [hloop]; rfl)
    have hg3 : g = 3 := by
      by_contra hne
      have hg4 : 4 ≤ g := by omega
      rw [if_pos hg4] at hge_base
      omega
    subst hg3
    have hpend1_len : pend1.length = 0 := by omega
    have hpend1_nil : pend1 = [] := List.eq_nil_of_length_eq_zero hpend1_len
    rw [hpend1_nil, List.nil_append] at hm
    exact ⟨rfl, hpend1_nil, by omega, by omega, hpend2_ne, hm⟩

private def extraBoundaryWords (D : ℕ) : Finset EntryWord :=
  insert (List.replicate (D - 2) 1 ++ [3])
    ((Finset.range (D - 3)).image (fun j =>
      List.replicate (j + 1) 1 ++ [2] ++ List.replicate (D - 4 - j) 1 ++ [3])) ∪
  (if D = 5 then {[1, 1, 3, 1]} else ∅)

private theorem extraBoundaryWords_card {D : ℕ} (hD : 4 ≤ D) :
    (extraBoundaryWords D).card = D - 2 + (if D = 5 then 1 else 0) := by
  set w0 : EntryWord := List.replicate (D - 2) 1 ++ [3]
  set img := (Finset.range (D - 3)).image (fun j =>
    List.replicate (j + 1) 1 ++ [2] ++ List.replicate (D - 4 - j) 1 ++ [3])
  have hnot_mem : w0 ∉ img := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨j, _, hj⟩ := h
    have h2 : 2 ∈ List.replicate (j + 1) 1 ++ [2] ++ List.replicate (D - 4 - j) 1 ++ [3] := by
      simp
    rw [hj] at h2
    simp only [w0, List.mem_append, List.mem_replicate, List.mem_singleton] at h2
    omega
  have hinj : Set.InjOn (fun j =>
      List.replicate (j + 1) 1 ++ [2] ++ List.replicate (D - 4 - j) 1 ++ [3])
      (Finset.range (D - 3)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    have heq' : List.replicate (j₁ + 1) 1 ++ ([2] ++ List.replicate (D - 4 - j₁) 1 ++ [3]) =
        List.replicate (j₂ + 1) 1 ++ ([2] ++ List.replicate (D - 4 - j₂) 1 ++ [3]) := by
      simpa [List.append_assoc] using heq
    have := (replicate_one_cons_two_inj (Or.inr rfl) (Or.inr rfl) heq').1
    omega
  have hdisj : Disjoint (insert w0 img) (if D = 5 then {[1, 1, 3, 1]} else ∅) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    by_cases h5 : D = 5
    · rw [if_pos h5, Finset.mem_singleton] at hw2
      subst hw2
      rcases Finset.mem_insert.mp hw1 with hw0 | himg
      · subst h5
        simp [w0] at hw0
      · rw [Finset.mem_image] at himg
        obtain ⟨j, _, hj⟩ := himg
        have hrev := congrArg List.reverse hj
        simp at hrev
    · rw [if_neg h5] at hw2
      simp at hw2
  rw [extraBoundaryWords, Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj, Finset.card_range]
  by_cases h5 : D = 5
  · subst h5; simp
  · rw [if_neg h5, if_neg h5]; simp; omega

private theorem extraBoundaryWords_ge3 {D : ℕ} (hD : 4 ≤ D) :
    ∀ w ∈ extraBoundaryWords D, ∃ i : ℕ, 2 ≤ i ∧ i < w.length ∧ 3 ≤ w[i]! := by
  intro w hw
  simp only [extraBoundaryWords, Finset.mem_union, Finset.mem_insert,
    Finset.mem_image, Finset.mem_range] at hw
  rcases hw with (rfl | ⟨j, hj, rfl⟩) | h5w
  · refine ⟨D - 2, by omega, by simp, ?_⟩
    have hlt : D - 2 < (List.replicate (D - 2) 1 ++ [3]).length := by simp
    have hbang : (List.replicate (D - 2) 1 ++ [3])[D - 2]! =
        (List.replicate (D - 2) 1 ++ [3])[D - 2] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    rw [hbang, List.getElem_append_right (by simp)]
    simp
  · refine ⟨D - 2, by omega, by simp; omega, ?_⟩
    have hlen : (List.replicate (j + 1) 1 ++ [2] ++ List.replicate (D - 4 - j) 1).length =
        D - 2 := by
      simp
      omega
    have hlt : D - 2 < (List.replicate (j + 1) 1 ++ [2] ++
        List.replicate (D - 4 - j) 1 ++ [3]).length := by
      simp; omega
    have hbang : (List.replicate (j + 1) 1 ++ [2] ++
        List.replicate (D - 4 - j) 1 ++ [3])[D - 2]! =
        (List.replicate (j + 1) 1 ++ [2] ++
        List.replicate (D - 4 - j) 1 ++ [3])[D - 2] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    have hmem : (List.replicate (j + 1) 1 ++ [2] ++
        List.replicate (D - 4 - j) 1 ++ [3])[D - 2] = 3 := by
      rw [List.getElem_append_right (by omega)]
      simp
    omega
  · by_cases h5 : D = 5
    · rw [if_pos h5, Finset.mem_singleton] at h5w
      subst h5w
      exact ⟨2, le_rfl, by decide, by decide⟩
    · rw [if_neg h5] at h5w
      simp at h5w

private theorem matchDegrees_head_eq (e : ℕ) (es bs acc : List ℕ) :
    matchDegrees (e :: es) (e :: bs) acc = matchDegrees es bs acc := by
  have hblt : Nat.blt e e = false :=
    Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
  have hbeq : Nat.beq e e = true := Nat.beq_eq.mpr rfl
  simp [matchDegrees, hblt]

private theorem initAvail_succ_eq {k m : ℕ} (h : k = m + 1) :
    initAvail k = k :: initAvail m := by
  subst h; rfl

private theorem replicate_one_two_tail_loop {D j k : ℕ} (hD : 4 ≤ D) :
    ∃ h_end : List ℕ,
      matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, [])
        (List.replicate j 1 ++ [2] ++ List.replicate k 1) =
        some (initAvail (D - 2), h_end, []) ∧
      LoopInv D (List.replicate (j + 1) 1 ++ [2] ++ List.replicate k 1)
        (initAvail (D - 2)) h_end [] := by
  have hD2 : 2 ≤ D := by omega
  obtain ⟨h_a0, hrep_a0⟩ :=
    matchingRuleLoop_replicate_one_nil D j (initAvail (D - 1)) (List.replicate D 1)
  have hgen2 := genUnits_two D h_a0
  have htake1 : [D - 1] = (initAvail (D - 1)).take 1 := by
    obtain ⟨m, hm⟩ : ∃ m, D - 1 = m + 1 := ⟨D - 2, by omega⟩
    rw [hm, initAvail, List.take_succ_cons, List.take_zero]
  have hmatch2 := matchDegrees_initAvail_take 1 (D - 1) (by omega)
  rw [← htake1, show D - 1 - 1 = D - 2 by omega] at hmatch2
  have hstep2 : matchingRuleStep D (initAvail (D - 1), h_a0, []) 2 =
      some (initAvail (D - 2), extendState h_a0 2, []) := by
    simp [matchingRuleStep, hgen2, hmatch2]
  obtain ⟨h_end, hrep_k⟩ :=
    matchingRuleLoop_replicate_one_nil D k (initAvail (D - 2)) (extendState h_a0 2)
  have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun x hx => by
    rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, by omega⟩⟩
  have hbd1 : ∀ n, ∀ x ∈ List.replicate n 1, 1 ≤ x ∧ x ≤ D := fun n x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨le_rfl, by omega⟩
  have hinv_a0 := loopInv_loop hD2 (List.replicate j 1) [1] (initAvail (D - 1))
    (List.replicate D 1) [] (initAvail (D - 1)) h_a0 [] hw1 (hbd1 j)
    (loopInv_init hD2) hrep_a0
  have hu_a0 : ValidWord D (List.replicate (j + 1) 1) := ⟨by
    rw [List.replicate_succ]; rfl, hbd1 (j + 1)⟩
  have hinv_a0' : LoopInv D (List.replicate (j + 1) 1) (initAvail (D - 1)) h_a0 [] := by
    simpa [List.replicate_succ] using hinv_a0
  have hinv2 := loopInv_step hD2 ⟨by omega, hD2⟩ hu_a0 hinv_a0' hstep2
  have hu2 : ValidWord D (List.replicate (j + 1) 1 ++ [2]) := ⟨by
    rw [List.replicate_succ, List.cons_append]; rfl, fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨_, rfl⟩ | rfl <;> omega⟩
  have hinv_end := loopInv_loop hD2 (List.replicate k 1) (List.replicate (j + 1) 1 ++ [2])
    (initAvail (D - 2)) (extendState h_a0 2) [] (initAvail (D - 2)) h_end []
    hu2 (hbd1 k) hinv2 hrep_k
  refine ⟨h_end, ?_, hinv_end⟩
  rw [List.append_assoc, matchingRuleLoop_append, hrep_a0]
  dsimp only
  rw [matchingRuleLoop_append]
  simp only [matchingRuleLoop, hstep2]
  exact hrep_k

private theorem extraBoundaryWords_subset {D : ℕ} (hD : 4 ≤ D) :
    extraBoundaryWords D ⊆ acceptedWords D (D - 1) := by
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hn1 : 1 ≤ D - 1 := by omega
  intro w hw
  simp only [acceptedWords, Finset.mem_filter, mem_validWordsOfLen hD1 hn1]
  simp only [extraBoundaryWords, Finset.mem_union, Finset.mem_insert,
    Finset.mem_image, Finset.mem_range] at hw
  rcases hw with (rfl | ⟨j, hj, rfl⟩) | h5w
  · have hu : ValidWord D (List.replicate (D - 2) 1) := ⟨by
      obtain ⟨m, hm⟩ : ∃ m, D - 2 = m + 1 := ⟨D - 3, by omega⟩
      rw [hm, List.replicate_succ]; rfl, fun x hx => by
        rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨le_rfl, hD1⟩⟩
    have hvalid : ValidWord D (List.replicate (D - 2) 1 ++ [3]) := ⟨by
      obtain ⟨m, hm⟩ : ∃ m, D - 2 = m + 1 := ⟨D - 3, by omega⟩
      rw [hm, List.replicate_succ, List.cons_append]; rfl, fun x hx => by
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, rfl⟩ | rfl <;> omega⟩
    refine ⟨⟨hvalid, by simp; omega⟩, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, D - 2 = m + 1 := ⟨D - 3, by omega⟩
    rw [hm, List.replicate_succ, List.cons_append, matchingRuleEval]
    rw [matchingRuleLoop_append]
    obtain ⟨h_end, hrep_m⟩ := matchingRuleLoop_replicate_one_nil D m
      (initAvail (D - 1)) (List.replicate D 1)
    rw [hrep_m]
    dsimp only
    have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun x hx => by
      rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, hD1⟩⟩
    have hm_bd : ∀ x ∈ List.replicate m 1, 1 ≤ x ∧ x ≤ D := fun x hx => by
      rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨le_rfl, hD1⟩
    have hinv_m := loopInv_loop hD2 (List.replicate m 1) [1] (initAvail (D - 1))
      (List.replicate D 1) [] (initAvail (D - 1)) h_end [] hw1 hm_bd
      (loopInv_init hD2) hrep_m
    have hinv : LoopInv D (List.replicate (D - 2) 1) (initAvail (D - 1)) h_end [] := by
      simpa [hm, List.replicate_succ] using hinv_m
    have hgen := genUnits_three_eq (by omega : 3 ≤ D) hu (h := h_end)
      (by rw [hinv.h_eq, evalWord_fst_length])
      (fun i hi => by rw [hinv.h_eq, evalWord_fst_getElem! D _ hi])
    simp only [matchingRuleLoop, matchingRuleStep, List.nil_append, hgen, List.count_replicate,
      beq_self_eq_true, ↓reduceIte]
    have hav_eq : initAvail (D - 1) = (D - 1) :: initAvail (D - 2) := by
      obtain ⟨k, hk⟩ : ∃ k, D - 1 = k + 1 := ⟨D - 2, by omega⟩
      rw [hk, initAvail, show k = D - 2 by omega]
    rw [hav_eq, matchDegrees_head_eq]
    have hsome := matchDegrees_initAvail_isSome (D - 2) (List.replicate (D - 2) (D - 2)) []
      (by simp) (fun x hx => by rw [(List.mem_replicate.mp hx).2])
    cases hm3 : matchDegrees (List.replicate (D - 2) (D - 2)) (initAvail (D - 2)) [] with
    | none => rw [hm3] at hsome; simp at hsome
    | some p => rfl
  · set u := List.replicate (j + 1) 1 ++ [2] ++ List.replicate (D - 4 - j) 1
    have hvalid : ValidWord D (u ++ [3]) := ⟨by
      simp [u, List.replicate_succ], fun x hx => by
        simp only [u, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl <;> omega⟩
    refine ⟨⟨hvalid, by simp [u]; omega⟩, ?_⟩
    obtain ⟨h_end, hloop_u, hinv_u⟩ := replicate_one_two_tail_loop hD (j := j) (k := D - 4 - j)
    have hu_eq : u = 1 :: (List.replicate j 1 ++ [2] ++ List.replicate (D - 4 - j) 1) := by
      simp [u, List.replicate_succ, List.append_assoc]
    rw [hu_eq, List.cons_append, matchingRuleEval]
    rw [matchingRuleLoop_append, hloop_u]
    dsimp only
    have hu : ValidWord D u := ⟨by simp [u, List.replicate_succ], fun x hx => by
      simp only [u, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega⟩
    have hgen := genUnits_three_eq (by omega : 3 ≤ D) hu (h := h_end)
      (by rw [hinv_u.h_eq, evalWord_fst_length])
      (fun i hi => by rw [hinv_u.h_eq, evalWord_fst_getElem! D _ hi])
    have hcnt : u.count 1 = D - 3 := by
      simp only [u, List.count_append, List.count_replicate, List.count_singleton,
        beq_self_eq_true, ↓reduceIte]
      have h21 : (2 == 1) = false := rfl
      rw [if_neg (by simp [h21])]
      omega
    rw [hcnt] at hgen
    simp only [matchingRuleLoop, matchingRuleStep, List.nil_append, hgen]
    have hsome := matchDegrees_initAvail_isSome (D - 2)
      ((D - 1) :: List.replicate (D - 3) (D - 2)) [] (by simp; omega)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hrx
        · omega
        · rw [(List.mem_replicate.mp hrx).2])
    cases hm3 : matchDegrees ((D - 1) :: List.replicate (D - 3) (D - 2)) (initAvail (D - 2)) []
      with
    | none => rw [hm3] at hsome; simp at hsome
    | some p => rfl
  · by_cases h5 : D = 5
    · rw [if_pos h5, Finset.mem_singleton] at h5w
      subst h5w; subst h5
      decide
    · rw [if_neg h5] at h5w
      simp at h5w

private theorem extraBoundaryWords_complete {D : ℕ} (hD : 4 ≤ D) {w : EntryWord}
    (hw : w ∈ acceptedWords D (D - 1))
    (hge3 : ∃ i : ℕ, 2 ≤ i ∧ i < w.length ∧ 3 ≤ w[i]!) :
    w ∈ extraBoundaryWords D := by
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hn1 : 1 ≤ D - 1 := by omega
  simp only [acceptedWords, Finset.mem_filter, mem_validWordsOfLen hD1 hn1] at hw
  rcases hw with ⟨⟨hvw, hlen⟩, hsome⟩
  obtain ⟨i, hi2, hil, h3⟩ := hge3
  set u := w.take i
  set g := w[i]
  set suf := w.drop (i + 1)
  have hu : ValidWord D u := validWord_take hvw (by omega : 1 ≤ i)
  have hu_len : u.length = i := List.length_take_of_le hil.le
  have hw_eq : w = u ++ [g] ++ suf := by
    have h1 := List.take_append_drop i w
    have h2 : w.drop i = g :: suf := List.drop_eq_getElem_cons hil
    conv_rhs => rw [List.append_assoc, List.singleton_append, ← h2, h1]
  have hg_bd : 3 ≤ g ∧ g ≤ D := by
    have hmem := hvw.2 g (List.getElem_mem hil)
    have hget : w[i]! = g := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hil]
      rfl
    omega
  have hsuf_bd : ∀ x ∈ suf, 1 ≤ x ∧ x ≤ D := fun x hx =>
    hvw.2 x (List.mem_of_mem_drop hx)
  have hlen_eq : u.length + 1 + suf.length = D - 1 := by
    have := congrArg List.length hw_eq
    simp only [List.length_append, List.length_singleton] at this
    omega
  cases w with
  | nil => simp at hlen; omega
  | cons a tail =>
    have ha : a = 1 := by simpa [ValidWord] using hvw.1
    subst ha
    have htail_eq : tail = u.tail ++ ([g] ++ suf) := by
      have h1 : (1 :: tail).take i = 1 :: tail.take (i - 1) := by
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp
      have htail_w := congrArg List.tail hw_eq
      dsimp only [u, g, suf] at htail_w ⊢
      rw [h1] at htail_w ⊢
      simpa [List.tail_cons, List.append_assoc] using htail_w
    have hu_eq_tail : [1] ++ u.tail = u := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp [u]
    have hu_tail_bd : ∀ x ∈ u.tail, 1 ≤ x ∧ x ≤ D := fun x hx =>
      hu.2 x (List.mem_of_mem_tail hx)
    simp only [matchingRuleEval] at hsome
    cases hl : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) tail with
    | none => rw [hl] at hsome; simp at hsome
    | some st_end =>
      rw [htail_eq, matchingRuleLoop_append] at hl
      cases hl1 : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) u.tail with
      | none => rw [hl1] at hl; simp at hl
      | some st1 =>
        rcases st1 with ⟨av1, h1, pend1⟩
        rw [hl1] at hl
        simp only [List.singleton_append, matchingRuleLoop] at hl
        cases hs : matchingRuleStep D (av1, h1, pend1) g with
        | none => rw [hs] at hl; simp at hl
        | some st2 =>
          rcases st2 with ⟨av2, h2, pend2⟩
          rw [hs] at hl
          dsimp only at hl
          have hw1 : ValidWord D ([1] : EntryWord) := ⟨rfl, fun x hx => by
            rw [List.mem_singleton.mp hx]; exact ⟨le_rfl, hD1⟩⟩
          have hinv1 := loopInv_loop hD2 u.tail [1] (initAvail (D - 1))
            (List.replicate D 1) [] av1 h1 pend1 hw1 hu_tail_bd (loopInv_init hD2) hl1
          rw [hu_eq_tail] at hinv1
          have hav1 := loop_avail_nonOne hD2 u.tail [1] (initAvail (D - 1))
            (List.replicate D 1) [] av1 h1 pend1 hw1 hu_tail_bd (loopInv_init hD2)
            (by rw [initAvail_length]; simp [nonOneCount]) hl1
          rw [hu_eq_tail] at hav1
          obtain ⟨hg3, hpend1_nil, hav1_eq, hav2_len, hpend2_ne, hm3⟩ :=
            step_three_plus_ge2_tight hD hu hinv1 hav1 (by omega) hg_bd hsuf_bd hs hl hlen_eq
          subst hpend1_nil
          rw [hg3] at hs htail_eq hw_eq
          have hl1' : matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) u.tail =
              some (av1, h1, []) := hl1
          have hav1_eq' : av1.length + nonOneCount ([1] ++ u.tail) = D - 1 := by
            rw [hu_eq_tail]; exact hav1_eq
          obtain ⟨_, _, hnoc_le, hu_bin, _⟩ :=
            loop_pend_eq_nil_avail_tight (by omega : 3 ≤ D) u.tail [1]
              (initAvail (D - 1)) (List.replicate D 1) [] av1 h1 []
              hw1 hu_tail_bd (loopInv_init hD2)
              (by rw [initAvail_length]; simp [nonOneCount]) hl1' rfl hav1_eq'
          rw [hu_eq_tail] at hnoc_le
          have hnoc1 : nonOneCount ([1] : EntryWord) = 0 := by simp [nonOneCount]
          rw [hnoc1, Nat.zero_add] at hnoc_le
          have hu_all_bin : ∀ x ∈ u, x = 1 ∨ x = 2 := by
            intro x hx
            rw [← hu_eq_tail, List.singleton_append, List.mem_cons] at hx
            rcases hx with rfl | htx
            · left; rfl
            · exact hu_bin x htx
          have hs_g3 : matchingRuleStep D (av1, h1, []) 3 = some (av2, h2, pend2) := hs
          have hinv2 := loopInv_step hD2 ⟨by omega, by omega⟩ hu hinv1 hs_g3
          have hu3 : ValidWord D (u ++ [3]) := ⟨by
            rw [← hu_eq_tail, List.singleton_append, List.cons_append]; rfl, fun x hx => by
              rcases List.mem_append.mp hx with hxu | hx3
              · exact hu.2 x hxu
              · rw [List.mem_singleton.mp hx3]; omega⟩
          have hav1_form : ∃ j0, (nonOneCount u = 0 ∧ av1 = initAvail (D - 1) ∧
                u = List.replicate u.length 1) ∨
              (nonOneCount u = 1 ∧ av1 = initAvail (D - 2) ∧ j0 < u.length - 1 ∧
                u = List.replicate (j0 + 1) 1 ++ [2] ++
                  List.replicate (u.length - j0 - 2) 1) := by
            rcases Nat.eq_zero_or_pos (nonOneCount u) with h0 | hpos
            · have hall1 : ∀ x ∈ u, x = 1 := by
                intro x hx
                rcases hu_all_bin x hx with rfl | rfl
                · rfl
                · exfalso
                  rw [nonOneCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
                  have := h0 2 hx
                  simp at this
              have hrep_u : u = List.replicate u.length 1 := by
                refine List.ext_getElem (by simp) fun k hk _ => ?_
                rw [List.getElem_replicate]
                exact hall1 u[k] (List.getElem_mem hk)
              have htail_rep : u.tail = List.replicate (u.length - 1) 1 := by
                have := congrArg List.tail hrep_u
                obtain ⟨m, hm⟩ : ∃ m, u.length = m + 1 := ⟨u.length - 1, by omega⟩
                rw [hm, List.replicate_succ] at this
                simpa [hm] using this
              rw [htail_rep] at hl1'
              obtain ⟨_, hrep_loop⟩ := matchingRuleLoop_replicate_one_nil D (u.length - 1)
                (initAvail (D - 1)) (List.replicate D 1)
              rw [hrep_loop, Option.some.injEq, Prod.mk.injEq] at hl1'
              exact ⟨0, Or.inl ⟨h0, hl1'.1.symm, hrep_u⟩⟩
            · have hnoc_eq1 : nonOneCount u = 1 := by omega
              rcases split_first_non_one u.tail with hall | ⟨j0, g0, rest_u, htu_eq, hg0_ne⟩
              · exfalso
                have hrep_u : u.tail = List.replicate u.tail.length 1 := by
                  refine List.ext_getElem (by simp) fun k hk _ => ?_
                  rw [List.getElem_replicate]
                  exact hall u.tail[k] (List.getElem_mem hk)
                rw [← hu_eq_tail, hrep_u] at hnoc_eq1
                simp [nonOneCount] at hnoc_eq1
              · have hg0_mem : g0 ∈ u := by
                  rw [← hu_eq_tail, List.singleton_append, List.mem_cons]
                  right
                  rw [htu_eq]
                  simp
                have hg0_2 : g0 = 2 := by rcases hu_all_bin g0 hg0_mem with h1' | h2' <;> omega
                subst hg0_2
                have hlen_tu : u.tail.length = u.length - 1 := by
                  rw [← hu_eq_tail]; simp
                have hlen_rest : j0 + 1 + rest_u.length = u.length - 1 := by
                  have := congrArg List.length htu_eq
                  simp only [List.length_append, List.length_replicate,
                    List.length_singleton] at this
                  omega
                have hnoc_rest0 : nonOneCount rest_u = 0 := by
                  have h1' : nonOneCount u = nonOneCount ([1] ++ u.tail) := by rw [hu_eq_tail]
                  rw [h1', htu_eq] at hnoc_eq1
                  simp only [nonOneCount_append] at hnoc_eq1
                  have ha1 : nonOneCount ([1] : EntryWord) = 0 := by simp [nonOneCount]
                  have ha2 : nonOneCount (List.replicate j0 1) = 0 := by
                    rw [nonOneCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro x hx; rw [(List.mem_replicate.mp hx).2]; decide
                  have ha3 : nonOneCount ([2] : EntryWord) = 1 := by simp [nonOneCount]
                  rw [ha1, ha2, ha3] at hnoc_eq1
                  omega
                have hrest_ones : ∀ x ∈ rest_u, x = 1 := by
                  intro x hx
                  have hxu : x ∈ u := by
                    rw [← hu_eq_tail, List.singleton_append, List.mem_cons]
                    right; rw [htu_eq]; simp [hx]
                  rcases hu_all_bin x hxu with rfl | rfl
                  · rfl
                  · exfalso
                    rw [nonOneCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hnoc_rest0
                    have := hnoc_rest0 2 hx
                    simp at this
                have hrest_rep : rest_u = List.replicate (u.length - j0 - 2) 1 := by
                  refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
                  rw [List.getElem_replicate]
                  exact hrest_ones rest_u[k] (List.getElem_mem hk)
                have htu_rep : u.tail =
                    List.replicate j0 1 ++ [2] ++ List.replicate (u.length - j0 - 2) 1 := by
                  simpa [hrest_rep, List.append_assoc] using htu_eq
                have hu_rep : u =
                    List.replicate (j0 + 1) 1 ++ [2] ++ List.replicate (u.length - j0 - 2) 1 := by
                  conv_lhs => rw [← hu_eq_tail, htu_rep]
                  rw [List.replicate_succ]
                  simp [List.append_assoc]
                obtain ⟨_, hloop_rep, _⟩ :=
                  replicate_one_two_tail_loop hD (j := j0) (k := u.length - j0 - 2)
                rw [htu_rep] at hl1'
                rw [hloop_rep, Option.some.injEq, Prod.mk.injEq] at hl1'
                exact ⟨j0, Or.inr ⟨hnoc_eq1, hl1'.1.symm, by omega, hu_rep⟩⟩
          obtain ⟨j0, hcase⟩ := hav1_form
          have hgen3 := genUnits_three_eq (by omega : 3 ≤ D) hu (h := h1)
            (by rw [hinv1.h_eq, evalWord_fst_length])
            (fun idx hidx => by rw [hinv1.h_eq, evalWord_fst_getElem! D _ hidx])
          rw [hgen3] at hm3
          cases hsuf_eq : suf with
          | nil =>
            rw [hsuf_eq, List.length_nil, Nat.add_zero] at hlen_eq
            rw [hsuf_eq, List.append_nil] at hw_eq
            simp only [extraBoundaryWords, Finset.mem_union, Finset.mem_insert,
              Finset.mem_image, Finset.mem_range]
            rcases hcase with ⟨_, _, hu_rep⟩ | ⟨_, _, hj0, hu_rep⟩
            · left; left
              rw [hw_eq, hu_rep, show u.length = D - 2 by omega]
            · left; right
              refine ⟨j0, by omega, ?_⟩
              rw [hw_eq, hu_rep, show u.length - j0 - 2 = D - 4 - j0 by omega]
          | cons x rest =>
            rw [hsuf_eq] at hl hav2_len hlen_eq hw_eq hsuf_bd
            simp only [matchingRuleLoop] at hl
            cases hsx : matchingRuleStep D (av2, h2, pend2) x with
            | none => rw [hsx] at hl; simp at hl
            | some st3' =>
              rcases st3' with ⟨av3, h3', pend3⟩
              rw [hsx] at hl
              dsimp only at hl
              have hx : 1 ≤ x ∧ x ≤ D := hsuf_bd x List.mem_cons_self
              have hrest_bd : ∀ y ∈ rest, 1 ≤ y ∧ y ≤ D := fun y hy =>
                hsuf_bd y (List.mem_cons_of_mem x hy)
              have hinv3 := loopInv_step hD2 hx hu3 hinv2 hsx
              have hsx' := hsx
              simp only [matchingRuleStep] at hsx'
              cases hmx : matchDegrees (pend2 ++ genUnits D x h2) av2 [] with
              | none => rw [hmx] at hsx'; simp at hsx'
              | some p3 =>
                rcases p3 with ⟨av_r3, pend_r3⟩
                rw [hmx] at hsx'
                simp only [Option.some.injEq, Prod.mk.injEq] at hsx'
                rcases hsx' with ⟨hav3_eq, _hh3_eq, hpend3_eq⟩
                rw [hav3_eq, hpend3_eq] at hmx
                obtain ⟨p0, hp0_mem⟩ := List.exists_mem_of_ne_nil pend2 hpend2_ne
                have hp0_bd : av2.length < p0 := (hinv2.pend_bound p0 hp0_mem).1
                have hpend3_ne : pend3 ≠ [] :=
                  matchDegrees_pend_nonempty (pend2 ++ genUnits D x h2) av2 [] av3 pend3
                    av2.length hinv2.avail_eq
                    (Or.inl ⟨p0, List.mem_append_left _ hp0_mem, hp0_bd⟩) hmx
                have hrest_le := matchingRuleLoop_pending_bound D hD2 rest (u ++ [3] ++ [x])
                  av3 h3' pend3 ⟨by rw [← hu_eq_tail]; rfl, fun z hz => by
                    rcases List.mem_append.mp hz with hz1 | hz2
                    · exact hu3.2 z hz1
                    · rw [List.mem_singleton.mp hz2]; exact hx⟩
                  hrest_bd hinv3 hpend3_ne (by rw [hl]; rfl)
                obtain ⟨hlen_m3, hsplit3, _, _, _, _⟩ :=
                  matchDegrees_preserves_deficits (pend2 ++ genUnits D x h2) av2 [] av3 pend3 hmx
                have hlen_av3 := congrArg List.length hsplit3
                rw [List.length_append, List.length_take_of_le hlen_m3, List.length_append]
                  at hlen_av3
                simp only [List.length_cons] at hav2_len
                have hpend2_pos : 1 ≤ pend2.length := List.length_pos_of_ne_nil hpend2_ne
                have hpend2_le1 : pend2.length + (genUnits D x h2).length ≤ 1 := by omega
                have hpend2_len1 : pend2.length = 1 := by omega
                have hgen_x0 : (genUnits D x h2).length = 0 := by omega
                have hx1 : x = 1 := by
                  by_contra hx_ne
                  have hx2 : 2 ≤ x := by omega
                  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 2 := ⟨x - 2, by omega⟩
                  rw [genUnits, genUnits.go] at hgen_x0
                  simp at hgen_x0
                subst hx1
                have hu_len2 : u.length = 2 ∧ nonOneCount u = 0 ∧ av1 = initAvail (D - 1) ∧
                    u = [1, 1] := by
                  rcases hcase with ⟨hnoc0, hav1_eq0, hu_rep⟩ | ⟨hnoc1, hav1_eq1, _, hu_rep⟩
                  · have hcnt1 : u.count 1 = u.length := by
                      rw [hu_rep, List.count_replicate, beq_self_eq_true, if_pos rfl]
                      simp
                    rw [hcnt1, hav1_eq0] at hm3
                    have hu_le2 : u.length = 2 := by
                      by_contra hu_ne
                      have hu3' : 3 ≤ u.length := by omega
                      have hD6 : 6 ≤ D := by simp only [List.length_cons] at hlen_eq; omega
                      have hav_expand : initAvail (D - 1) = (D - 1) :: (D - 2) :: (D - 3) ::
                          (D - 4) :: initAvail (D - 5) := by
                        rw [initAvail_succ_eq (by omega : D - 1 = (D - 2) + 1),
                          initAvail_succ_eq (by omega : D - 2 = (D - 3) + 1),
                          initAvail_succ_eq (by omega : D - 3 = (D - 4) + 1),
                          initAvail_succ_eq (by omega : D - 4 = (D - 5) + 1)]
                      obtain ⟨m, hm_len⟩ : ∃ m, u.length = m + 3 := ⟨u.length - 3, by omega⟩
                      rw [hm_len, hav_expand, List.replicate_succ, List.replicate_succ,
                        List.replicate_succ, matchDegrees_head_eq, matchDegrees_head_eq] at hm3
                      have hblt3 : Nat.blt (D - 2) (D - 3) = false :=
                        Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
                      have hbeq3 : Nat.beq (D - 2) (D - 3) = false :=
                        Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
                      have hblt4 : Nat.blt (D - 2) (D - 4) = false :=
                        Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
                      have hbeq4 : Nat.beq (D - 2) (D - 4) = false :=
                        Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
                      rw [matchDegrees, if_neg (by simp [hblt3]), if_neg (by simp [hbeq3])] at hm3
                      rw [matchDegrees, if_neg (by simp [hblt4]), if_neg (by simp [hbeq4])] at hm3
                      have hacc := matchDegrees_acc_length_le _ _ _ _ _ hm3
                      simp only [List.length_append, rangeUp_length] at hacc
                      omega
                    rw [hu_le2] at hu_rep
                    exact ⟨hu_le2, hnoc0, hav1_eq0, hu_rep⟩
                  · exfalso
                    have hcnt1 : u.count 1 = u.length - 1 := by
                      have := nonOneCount_add_count_one u (fun z hz => (hu.2 z hz).1)
                      omega
                    rw [hcnt1, hav1_eq1] at hm3
                    have hD5 : 5 ≤ D := by simp only [List.length_cons] at hlen_eq; omega
                    have hav_expand : initAvail (D - 2) =
                        (D - 2) :: (D - 3) :: initAvail (D - 4) := by
                      rw [initAvail_succ_eq (by omega : D - 2 = (D - 3) + 1),
                        initAvail_succ_eq (by omega : D - 3 = (D - 4) + 1)]
                    obtain ⟨m, hm_len⟩ : ∃ m, u.length - 1 = m + 1 := ⟨u.length - 2, by omega⟩
                    rw [hm_len, hav_expand, List.replicate_succ] at hm3
                    have hblt2 : Nat.blt (D - 1) (D - 2) = false :=
                      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
                    have hbeq2 : Nat.beq (D - 1) (D - 2) = false :=
                      Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
                    have hblt3 : Nat.blt (D - 2) (D - 3) = false :=
                      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
                    have hbeq3 : Nat.beq (D - 2) (D - 3) = false :=
                      Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
                    rw [matchDegrees, if_neg (by simp [hblt2]), if_neg (by simp [hbeq2])] at hm3
                    rw [matchDegrees, if_neg (by simp [hblt3]), if_neg (by simp [hbeq3])] at hm3
                    have hacc := matchDegrees_acc_length_le _ _ _ _ _ hm3
                    simp only [List.length_append, rangeUp_length] at hacc
                    omega
                rcases hu_len2 with ⟨hu2_len, _, rfl, hu11⟩
                have hD5 : 5 ≤ D := by simp only [List.length_cons] at hlen_eq; omega
                have hcnt2 : u.count 1 = 2 := by rw [hu11]; rfl
                rw [hcnt2] at hm3
                have hav_expand : initAvail (D - 1) =
                    (D - 1) :: (D - 2) :: (D - 3) :: initAvail (D - 4) := by
                  rw [initAvail_succ_eq (by omega : D - 1 = (D - 2) + 1),
                    initAvail_succ_eq (by omega : D - 2 = (D - 3) + 1),
                    initAvail_succ_eq (by omega : D - 3 = (D - 4) + 1)]
                rw [hav_expand, show (2 : ℕ) = 1 + 1 by rfl, List.replicate_succ,
                  List.replicate_one, matchDegrees_head_eq, matchDegrees_head_eq] at hm3
                have hblt3 : Nat.blt (D - 2) (D - 3) = false :=
                  Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
                have hbeq3 : Nat.beq (D - 2) (D - 3) = false :=
                  Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
                have hr1 : rangeUp (D - 3) (D - 2 - (D - 3)) = [D - 2] := by
                  rw [show D - 2 - (D - 3) = 0 + 1 by omega, rangeUp, rangeUp]
                  simp [show D - 3 + 1 = D - 2 by omega]
                rw [matchDegrees, if_neg (by simp [hblt3]), if_neg (by simp [hbeq3]),
                  hr1, List.append_nil, matchDegrees, sortDesc, sortDesc, insertDesc] at hm3
                simp only [Option.some.injEq, Prod.mk.injEq] at hm3
                rcases hm3 with ⟨hav2_eq, hpend2_eq⟩
                have hrest_nil : rest = [] := by
                  cases rest with
                  | nil => rfl
                  | cons y rest2 =>
                    exfalso
                    have hD6 : 6 ≤ D := by simp only [List.length_cons] at hlen_eq; omega
                    have hav2_expand : av2 = (D - 4) :: initAvail (D - 5) := by
                      rw [← hav2_eq, initAvail_succ_eq (by omega : D - 4 = (D - 5) + 1)]
                    rw [← hpend2_eq, hav2_expand, genUnits, List.append_nil] at hmx
                    have hblt4 : Nat.blt (D - 2) (D - 4) = false :=
                      Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega
                    have hbeq4 : Nat.beq (D - 2) (D - 4) = false :=
                      Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
                    rw [matchDegrees, if_neg (by simp [hblt4]), if_neg (by simp [hbeq4])] at hmx
                    have hpend3_ge2 := matchDegrees_acc_length_le _ _ _ _ _ hmx
                    rw [List.append_nil, rangeUp_length] at hpend3_ge2
                    have hlen_pend3 : 2 ≤ pend3.length := by omega
                    have hlen_av3' : av3.length = 1 + rest2.length := by
                      simp only [List.length_cons] at hav2_len
                      rw [hav2_len] at hlen_av3
                      omega
                    simp only [matchingRuleLoop] at hl
                    cases hsy : matchingRuleStep D (av3, h3', pend3) y with
                    | none => rw [hsy] at hl; simp at hl
                    | some st4 =>
                      rcases st4 with ⟨av4, h4, pend4⟩
                      rw [hsy] at hl
                      dsimp only at hl
                      have hy : 1 ≤ y ∧ y ≤ D := hrest_bd y List.mem_cons_self
                      have hrest2_bd : ∀ z ∈ rest2, 1 ≤ z ∧ z ≤ D := fun z hz =>
                        hrest_bd z (List.mem_cons_of_mem y hz)
                      have hu31 : ValidWord D (u ++ [3] ++ [1]) := ⟨by
                        rw [← hu_eq_tail]; rfl, fun z hz => by
                          rcases List.mem_append.mp hz with hz1 | hz2
                          · exact hu3.2 z hz1
                          · rw [List.mem_singleton.mp hz2]; exact ⟨le_rfl, hD1⟩⟩
                      have hinv4 := loopInv_step hD2 hy hu31 hinv3 hsy
                      have hsy' := hsy
                      simp only [matchingRuleStep] at hsy'
                      cases hmy : matchDegrees (pend3 ++ genUnits D y h3') av3 [] with
                      | none => rw [hmy] at hsy'; simp at hsy'
                      | some p4 =>
                        rcases p4 with ⟨av_r4, pend_r4⟩
                        rw [hmy] at hsy'
                        simp only [Option.some.injEq, Prod.mk.injEq] at hsy'
                        rcases hsy' with ⟨hav4_eq, _hh4_eq, hpend4_eq⟩
                        rw [hav4_eq, hpend4_eq] at hmy
                        obtain ⟨q0, hq0_mem⟩ := List.exists_mem_of_ne_nil pend3 hpend3_ne
                        have hq0_bd : av3.length < q0 := (hinv3.pend_bound q0 hq0_mem).1
                        have hpend4_ne : pend4 ≠ [] :=
                          matchDegrees_pend_nonempty (pend3 ++ genUnits D y h3') av3 [] av4 pend4
                            av3.length hinv3.avail_eq
                            (Or.inl ⟨q0, List.mem_append_left _ hq0_mem, hq0_bd⟩) hmy
                        have hrest2_le := matchingRuleLoop_pending_bound D hD2 rest2
                          (u ++ [3] ++ [1] ++ [y]) av4 h4 pend4
                          ⟨by rw [← hu_eq_tail]; rfl, fun z hz => by
                            rcases List.mem_append.mp hz with hz1 | hz2
                            · exact hu31.2 z hz1
                            · rw [List.mem_singleton.mp hz2]; exact hy⟩
                          hrest2_bd hinv4 hpend4_ne (by rw [hl]; rfl)
                        obtain ⟨hlen_m4, hsplit4, _, _, _, _⟩ :=
                          matchDegrees_preserves_deficits (pend3 ++ genUnits D y h3') av3 []
                            av4 pend4 hmy
                        have hlen_av4 := congrArg List.length hsplit4
                        rw [List.length_append, List.length_take_of_le hlen_m4, List.length_append]
                          at hlen_av4
                        omega
                subst hrest_nil
                have hD_eq5 : D = 5 := by
                  simp only [List.length_cons, List.length_nil] at hlen_eq
                  omega
                subst hD_eq5
                rw [hw_eq, hu11]
                simp [extraBoundaryWords]

/-- **P6 Exact Boundary Correction at `n = D - 1` (`D ≥ 4`):**
`|E_D ∩ band_D(D - 1)| = s_D (D - 1) + b_D + D - 2 + 1_{D = 5}`. -/
theorem exact_band_card_D_minus_one {D : ℕ} (hD : 4 ≤ D) :
    let (s, b) := suffixRuleParams D
    Int.ofNat ((exactBandSet D (D - 1)).card) =
      Int.ofNat (s * (D - 1)) + b + Int.ofNat (D - 2 + if D = 5 then 1 else 0) := by
  have hD2 : 2 ≤ D := by omega
  have hD3 : 3 ≤ D := by omega
  have hn1 : 1 ≤ D - 1 := by omega
  rw [exactBandSet_card_eq_acceptedWords hD2 hn1]
  obtain ⟨W, hW_sub, hW_le2, hW_fwd, hW_card⟩ := stableBand_spec hD3 (le_rfl : D - 1 ≤ D - 1)
  have h_eq : acceptedWords D (D - 1) = W ∪ extraBoundaryWords D := by
    ext w
    constructor
    · intro hw
      by_cases hle : ∀ i : ℕ, 2 ≤ i → i < w.length → w[i]! ≤ 2
      · exact Finset.mem_union_left _ (hW_fwd w hw hle)
      · push_neg at hle
        exact Finset.mem_union_right _ (extraBoundaryWords_complete hD hw hle)
    · intro hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact hW_sub hw1
      · exact extraBoundaryWords_subset hD hw2
  have hdisj : Disjoint W (extraBoundaryWords D) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, hi2, hil, hi3⟩ := extraBoundaryWords_ge3 hD w hw2
    have hle := hW_le2 w hw1 i hi2 hil
    omega
  rw [h_eq, Finset.card_union_of_disjoint hdisj, extraBoundaryWords_card hD]
  dsimp only at hW_card ⊢
  simp only [Int.ofNat_eq_natCast, Nat.cast_add] at hW_card ⊢
  omega

/-! ### Part 4F: Slope Step Law `s_{D+1} - s_D ∈ {0, 1}` and Plateau `19..35` (`P7`) -/

private def rawMatch (c : ℕ) : List ℕ → List ℕ → ℕ × List ℕ
  | [], acc => (c, sortAsc acc)
  | x :: xs, acc => rawMatch (c + 1) xs (offRangeDown c (c - x) ++ acc)

private def rawStep1 (st : ℕ × List ℕ) : ℕ × List ℕ := rawMatch st.1 st.2 []

private def rawStep2 (st : ℕ × List ℕ) : ℕ × List ℕ := rawMatch st.1 (st.2 ++ [0]) []

private def rawEval : ℕ × List ℕ → List Bool → ℕ × List ℕ
  | st, [] => st
  | st, b :: bs => rawEval (if b then rawStep2 st else rawStep1 st) bs

private theorem insertAsc_perm (x : ℕ) :
    ∀ xs : List ℕ, List.Perm (insertAsc x xs) (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
    rw [insertAsc]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insertAsc_perm x ys)).trans (List.Perm.swap x y ys)

private theorem sortAsc_perm : ∀ xs : List ℕ, List.Perm (sortAsc xs) xs
  | [] => List.Perm.refl _
  | x :: xs => by
    rw [sortAsc]
    exact (insertAsc_perm x (sortAsc xs)).trans (List.Perm.cons x (sortAsc_perm xs))

private theorem rawMatch_fst (c : ℕ) :
    ∀ q acc : List ℕ, (rawMatch c q acc).1 = c + q.length
  | [], acc => by simp [rawMatch]
  | x :: xs, acc => by
    rw [rawMatch, rawMatch_fst]
    simp only [List.length_cons]
    omega

private theorem rawMatch_lt_bounds :
    ∀ (q acc : List ℕ) (c : ℕ), (∀ x ∈ q, x ≤ c) → (∀ y ∈ acc, y < c) →
      ∀ z ∈ (rawMatch c q acc).2, z < c + q.length
  | [], acc, c, _, hacc, z, hz => by
    rw [rawMatch] at hz
    simp only [List.length_nil, Nat.add_zero]
    exact hacc z (mem_sortAsc.mp hz)
  | x :: xs, acc, c, hq, hacc, z, hz => by
    rw [rawMatch] at hz
    have hx : x ≤ c := hq x List.mem_cons_self
    have hxs : ∀ w ∈ xs, w ≤ c + 1 := fun w hw => by
      have := hq w (List.mem_cons_of_mem x hw); omega
    have hacc' : ∀ y ∈ offRangeDown c (c - x) ++ acc, y < c + 1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · have := offRangeDown_lt' (c - x) c (by omega) y hy1; omega
      · have := hacc y hy2; omega
    have hz' := rawMatch_lt_bounds xs (offRangeDown c (c - x) ++ acc) (c + 1) hxs hacc' z hz
    simp only [List.length_cons]
    omega

private theorem offMatch_eq_if_rawMatch {d : ℕ} :
    ∀ (q acc : List ℕ) (c : ℕ), c ≤ d → (∀ x ∈ q, x ≤ c) →
      offMatch d c q acc =
        if c + q.length ≤ d then some (rawMatch c q acc) else none
  | [], acc, c, hcd, _ => by
    simp [offMatch, rawMatch, hcd]
  | x :: xs, acc, c, hcd, hq => by
    have hx : x ≤ c := hq x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z ≤ c + 1 := fun z hz => by
      have := hq z (List.mem_cons_of_mem x hz); omega
    by_cases hlt : c < d
    · rw [offMatch, if_pos ⟨hlt, hx⟩, offMatch_eq_if_rawMatch xs _ (c + 1) (by omega) hxs,
        rawMatch]
      simp only [List.length_cons]
      split_ifs <;> first | rfl | (exfalso; omega)
    · rw [offMatch, if_neg (by omega), if_neg (by simp; omega)]

private def boolCount (d c : ℕ) (q : List ℕ) : ℕ → ℕ
  | 0 => if c ≤ d then 1 else 0
  | rem + 1 =>
      let s1 := rawStep1 (c, q)
      let s2 := rawStep2 (c, q)
      boolCount d s1.1 s1.2 rem + boolCount d s2.1 s2.2 rem

private theorem boolCount_eq_zero_of_lt :
    ∀ (rem d c : ℕ) (q : List ℕ), d < c → boolCount d c q rem = 0
  | 0, d, c, q, hgt => by
    simp [boolCount, show ¬ c ≤ d by omega]
  | rem + 1, d, c, q, hgt => by
    rw [boolCount]
    have h1 : d < (rawStep1 (c, q)).1 := by
      rw [rawStep1, rawMatch_fst]; omega
    have h2 : d < (rawStep2 (c, q)).1 := by
      rw [rawStep2, rawMatch_fst]; simp; omega
    rw [boolCount_eq_zero_of_lt rem d _ _ h1, boolCount_eq_zero_of_lt rem d _ _ h2]

private theorem offDfs_eq_boolCount (d : ℕ) :
    ∀ (rem c : ℕ) (q : List ℕ), c ≤ d → (∀ x ∈ q, x < c) →
      (offDfs d c q rem).1 = boolCount d c q rem
  | 0, c, q, hcd, _ => by
    simp [offDfs, boolCount, hcd]
  | rem + 1, c, q, hcd, hq => by
    rw [offDfs, boolCount]
    dsimp only
    have hm1 := offMatch_eq_if_rawMatch (d := d) q [] c hcd (fun x hx => (hq x hx).le)
    have hq0 : ∀ x ∈ q ++ [0], x ≤ c := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact (hq x hx1).le
      · rw [List.mem_singleton.mp hx2]; omega
    have hm2 := offMatch_eq_if_rawMatch (d := d) (q ++ [0]) [] c hcd hq0
    rw [hm1, hm2]
    have h_b1 :
        (match (if c + q.length ≤ d then some (rawMatch c q []) else none) with
          | none => (0, 0)
          | some (c1, q1) => offDfs d c1 q1 rem).1 =
          boolCount d (rawStep1 (c, q)).1 (rawStep1 (c, q)).2 rem := by
      by_cases h1 : c + q.length ≤ d
      · rw [if_pos h1]
        dsimp only
        have hc1 : (rawMatch c q []).1 ≤ d := by rw [rawMatch_fst]; exact h1
        have hq1 : ∀ z ∈ (rawMatch c q []).2, z < (rawMatch c q []).1 := by
          intro z hz
          rw [rawMatch_fst]
          exact rawMatch_lt_bounds q [] c (fun x hx => (hq x hx).le) (fun _ h => by simp at h)
            z hz
        exact offDfs_eq_boolCount d rem (rawMatch c q []).1 (rawMatch c q []).2 hc1 hq1
      · rw [if_neg h1]
        dsimp only
        have hgt : d < (rawStep1 (c, q)).1 := by simp only [rawStep1, rawMatch_fst]; omega
        exact (boolCount_eq_zero_of_lt rem d _ _ hgt).symm
    have h_b2 :
        (match (if c + (q ++ [0]).length ≤ d then some (rawMatch c (q ++ [0]) []) else none) with
          | none => (0, 0)
          | some (c2, q2) =>
              let sub := offDfs d c2 q2 rem
              (sub.1, sub.1 * (rem + 1))).1 =
          boolCount d (rawStep2 (c, q)).1 (rawStep2 (c, q)).2 rem := by
      by_cases h2 : c + (q ++ [0]).length ≤ d
      · rw [if_pos h2]
        dsimp only
        have hc2 : (rawMatch c (q ++ [0]) []).1 ≤ d := by rw [rawMatch_fst]; exact h2
        have hq2 : ∀ z ∈ (rawMatch c (q ++ [0]) []).2, z < (rawMatch c (q ++ [0]) []).1 := by
          intro z hz
          rw [rawMatch_fst]
          exact rawMatch_lt_bounds (q ++ [0]) [] c hq0 (fun _ h => by simp at h) z hz
        exact offDfs_eq_boolCount d rem (rawMatch c (q ++ [0]) []).1
          (rawMatch c (q ++ [0]) []).2 hc2 hq2
      · rw [if_neg h2]
        dsimp only
        simp only [List.length_append, List.length_singleton] at h2
        have hgt : d < (rawStep2 (c, q)).1 := by
          simp only [rawStep2, rawMatch_fst, List.length_append, List.length_singleton]
          omega
        exact (boolCount_eq_zero_of_lt rem d _ _ hgt).symm
    rw [h_b1, h_b2]

private def boolWordsList : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolWordsList n).map (false :: ·) ++ (boolWordsList n).map (true :: ·)

private theorem mem_boolWordsList {n : ℕ} {w : List Bool} :
    w ∈ boolWordsList n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [boolWordsList]
  | succ n ih =>
    simp only [boolWordsList, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [(ih.mp hu)]
      · simp [(ih.mp hu)]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs ∈ boolWordsList n := ih.mpr (by simp at hlen; omega)
        cases b
        · left; exact ⟨bs, hbs, rfl⟩
        · right; exact ⟨bs, hbs, rfl⟩

private theorem boolWordsList_nodup : ∀ n : ℕ, (boolWordsList n).Nodup
  | 0 => by simp [boolWordsList]
  | n + 1 => by
    rw [boolWordsList]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact (boolWordsList_nodup n).map (fun _ _ h => (List.cons.inj h).2)
    · exact (boolWordsList_nodup n).map (fun _ _ h => (List.cons.inj h).2)
    · intro a ha b hb heq
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      simp at heq

private theorem boolCount_eq_filter_length :
    ∀ (rem d c : ℕ) (q : List ℕ),
      boolCount d c q rem =
        ((boolWordsList rem).filter (fun w => decide ((rawEval (c, q) w).1 ≤ d))).length
  | 0, d, c, q => by
    simp only [boolCount, boolWordsList, rawEval, List.filter_cons, List.filter_nil]
    by_cases h : c ≤ d <;> simp [h]
  | rem + 1, d, c, q => by
    rw [boolCount, boolWordsList, List.filter_append, List.length_append,
      List.filter_map, List.length_map, List.filter_map, List.length_map]
    have h1 := boolCount_eq_filter_length rem d (rawStep1 (c, q)).1 (rawStep1 (c, q)).2
    have h2 := boolCount_eq_filter_length rem d (rawStep2 (c, q)).1 (rawStep2 (c, q)).2
    rw [h1, h2]
    rfl

private theorem zero_mem_offRangeDown :
    ∀ (k c : ℕ), 1 ≤ k → k ≤ c → c - k ∈ offRangeDown c k
  | 0, _, hk, _ => by omega
  | 1, c, _, hc => by
    rw [offRangeDown]
    exact List.mem_cons_self
  | k + 2, c, _, hc => by
    rw [offRangeDown]
    apply List.mem_cons_of_mem
    have hsub : c - (k + 2) = (c - 1) - (k + 1) := by omega
    rw [hsub]
    exact zero_mem_offRangeDown (k + 1) (c - 1) (by omega) (by omega)

private theorem rawMatch_zero_mem :
    ∀ (q acc : List ℕ) (c : ℕ), 1 ≤ c → (0 ∈ q ∨ 0 ∈ acc) →
      0 ∈ (rawMatch c q acc).2
  | [], acc, c, _, h0 => by
    rw [rawMatch, mem_sortAsc]
    rcases h0 with h | h
    · simp at h
    · exact h
  | x :: xs, acc, c, hc, h0 => by
    rw [rawMatch]
    apply rawMatch_zero_mem xs _ (c + 1) (by omega)
    rcases h0 with hq | hacc
    · rcases List.mem_cons.mp hq with rfl | hxs
      · right
        apply List.mem_append_left
        simpa [Nat.sub_zero] using zero_mem_offRangeDown c c hc le_rfl
      · left; exact hxs
    · right; exact List.mem_append_right _ hacc

private theorem rawEval_length_lb :
    ∀ (w : List Bool) (c : ℕ) (q : List ℕ), 1 ≤ c → 0 ∈ q →
      c + w.length ≤ (rawEval (c, q) w).1
  | [], c, q, _, _ => by simp [rawEval]
  | b :: bs, c, q, hc, h0 => by
    rw [rawEval]
    have hne : q ≠ [] := List.ne_nil_of_mem h0
    have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hne
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : c + 1 ≤ (rawStep1 (c, q)).1 := by
        simp only [rawStep1, rawMatch_fst]; omega
      have h0' : 0 ∈ (rawStep1 (c, q)).2 := rawMatch_zero_mem q [] c hc (Or.inl h0)
      have ih := rawEval_length_lb bs (rawStep1 (c, q)).1 (rawStep1 (c, q)).2 (by omega) h0'
      rw [Prod.mk.eta] at ih
      simp only [List.length_cons]
      omega
    · simp only [↓reduceIte]
      have h2 : c + 1 ≤ (rawStep2 (c, q)).1 := by
        simp only [rawStep2, rawMatch_fst, List.length_append, List.length_singleton]; omega
      have h0' : 0 ∈ (rawStep2 (c, q)).2 :=
        rawMatch_zero_mem (q ++ [0]) [] c hc (Or.inl (List.mem_append_left _ h0))
      have ih := rawEval_length_lb bs (rawStep2 (c, q)).1 (rawStep2 (c, q)).2 (by omega) h0'
      rw [Prod.mk.eta] at ih
      simp only [List.length_cons]
      omega

private theorem offDfs_one_eq_sum_bool (d : ℕ) (hd : 2 ≤ d) :
    (offDfs d 1 [] (d - 1)).1 =
      1 + ∑ j ∈ Finset.range (d - 1), boolCount d 2 [0] j := by
  have hnil := (offDfs_nil_eq_sum d 1 (by omega) (d - 1)).1
  have hm : offMatch d 1 [0] [] = some (2, [0]) := by
    have hlt : 1 < d := by omega
    simp [offMatch, if_pos hlt, offRangeDown, sortAsc, insertAsc]
  rw [hnil, hm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  exact offDfs_eq_boolCount d j 2 [0] hd (fun x hx => by rw [List.mem_singleton.mp hx]; omega)

private def hRangeLen (a len : ℕ) : List ℕ :=
  (List.range len).map (fun i => a + i)

private def triBlock : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | r + 1 => triBlock r ++ List.replicate r (r + 1)

private def hStep1 (S : ℕ × List ℕ) : ℕ × List ℕ :=
  let r := S.2.length
  (S.1 + r, triBlock r ++ S.2.flatMap (hRangeLen (r + 1)))

private def hStep2 (S : ℕ × List ℕ) : ℕ × List ℕ :=
  hStep1 (S.1, S.2 ++ [S.1])

private def hT (S : ℕ × List ℕ) : ℕ × List ℕ :=
  (S.1 + 1, (S.1 + 1) :: S.2)

private def hEval : ℕ × List ℕ → List Bool → ℕ × List ℕ
  | S, [] => S
  | S, b :: bs => hEval (if b then hStep2 S else hStep1 S) bs

private def toH (S : ℕ × List ℕ) : ℕ × List ℕ :=
  (S.1, S.2.map (S.1 - ·))

private theorem hRangeLen_add (a m n : ℕ) :
    hRangeLen a (m + n) = hRangeLen a m ++ hRangeLen (a + m) n := by
  simp only [hRangeLen, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_def]
  omega

private theorem hRangeLen_one (a : ℕ) : hRangeLen a 1 = [a] := rfl

private theorem hRangeLen_succ (a n : ℕ) :
    hRangeLen a (n + 1) = hRangeLen a n ++ [a + n] := by
  rw [hRangeLen_add, hRangeLen_one]

private theorem offRangeDown_map_sub_hRangeLen (M : ℕ) :
    ∀ k len : ℕ, len ≤ k → k ≤ M →
      (offRangeDown k len).map (M - ·) = hRangeLen (M - k + 1) len
  | _, 0, _, _ => by simp [offRangeDown, hRangeLen]
  | k, len + 1, hlk, hkm => by
    have ih := offRangeDown_map_sub_hRangeLen M (k - 1) len (by omega) (by omega)
    have h1 : M - (k - 1) = M - k + 1 := by omega
    rw [offRangeDown, List.map_cons, ih, show M - (k - 1) + 1 = M - k + 1 + 1 by omega, h1]
    simp only [hRangeLen, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    refine congrArg ((M - k + 1) :: ·) (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_def]
    omega

private theorem triBlock_step (r : ℕ) :
    triBlock (r + 1) = triBlock r ++ List.replicate r (r + 1) := by
  cases r <;> simp [triBlock]

private theorem list_perm_flatMap_append_singleton {α : Type*}
    (L : List ℕ) (f : ℕ → List α) (x : α) :
    List.Perm (L.flatMap (fun t => f t ++ [x]))
      (L.flatMap f ++ List.replicate L.length x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_cons]
    have hrep : List.replicate (as.length + 1) x = [x] ++ List.replicate as.length x := rfl
    rw [hrep]
    have h1 := List.Perm.append_left (f a ++ [x]) ih
    have h2 : List.Perm (f a ++ [x] ++ (as.flatMap f ++ List.replicate as.length x))
        (f a ++ (as.flatMap f ++ ([x] ++ List.replicate as.length x))) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc [x] (as.flatMap f) (List.replicate as.length x)]
      exact (List.Perm.append_right _ List.perm_append_comm).trans (by simp [List.append_assoc])
    simpa only [List.append_assoc] using h1.trans h2

private theorem flatMap_hRangeLen_tri :
    ∀ r : ℕ, List.Perm
      ((List.range r).flatMap (fun t => hRangeLen (r - t + 1) t)) (triBlock r)
  | 0 => by simp [triBlock]
  | r + 1 => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, hRangeLen,
      List.range_zero, List.map_nil, List.nil_append, triBlock_step]
    have hsplit : (List.range r).flatMap (fun t => hRangeLen (r + 1 - t.succ + 1) t.succ) =
        (List.range r).flatMap (fun t => hRangeLen (r - t + 1) t ++ [r + 1]) := by
      refine congrArg List.flatten (List.map_congr_left fun t ht => ?_)
      have ht' : t < r := List.mem_range.mp ht
      rw [Nat.succ_eq_add_one, show r + 1 - (t + 1) + 1 = r - t + 1 by omega, hRangeLen_succ]
      simp [show r - t + 1 + t = r + 1 by omega]
    rw [hsplit]
    exact (list_perm_flatMap_append_singleton (List.range r)
      (fun t => hRangeLen (r - t + 1) t) (r + 1)).trans
      (by simpa [List.length_range] using
        List.Perm.append_right (List.replicate r (r + 1)) (flatMap_hRangeLen_tri r))

private theorem rawMatch_map_perm :
    ∀ (xs acc : List ℕ) (c0 k : ℕ), c0 ≤ k →
      (∀ x ∈ xs, x ≤ c0) → (∀ y ∈ acc, y < k + xs.length) →
      let M := k + xs.length
      let r := M - c0
      List.Perm ((rawMatch k xs acc).2.map (M - ·))
        (acc.map (M - ·) ++
          (List.range xs.length).flatMap (fun t => hRangeLen (xs.length - t + 1) (k - c0 + t)) ++
          (xs.map (c0 - ·)).flatMap (hRangeLen (r + 1)))
  | [], acc, c0, k, hck, _, _ => by
    simp only [rawMatch, List.length_nil, Nat.add_zero, List.range_zero, List.flatMap_nil,
      List.append_nil, List.map_nil]
    exact (sortAsc_perm acc).map _
  | x :: xs, acc, c0, k, hck, hxs, hacc => by
    rw [rawMatch]
    have hx : x ≤ c0 := hxs x List.mem_cons_self
    have hxs' : ∀ z ∈ xs, z ≤ c0 := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    have hM_eq : k + 1 + xs.length = k + (x :: xs).length := by
      simp only [List.length_cons]; omega
    have hacc' : ∀ y ∈ offRangeDown k (k - x) ++ acc, y < k + 1 + xs.length := by
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · have := offRangeDown_lt' (k - x) k (by omega) y hy1; omega
      · have := hacc y hy2; simp only [List.length_cons] at this; omega
    have ih := rawMatch_map_perm xs (offRangeDown k (k - x) ++ acc) c0 (k + 1)
      (by omega) hxs' hacc'
    rw [hM_eq] at ih
    set M := k + (x :: xs).length
    set r := M - c0
    have hord : (offRangeDown k (k - x)).map (M - ·) = hRangeLen (M - k + 1) (k - x) :=
      offRangeDown_map_sub_hRangeLen M k (k - x) (by omega) (by simp [M])
    have hk_sub : k - x = (k - c0) + (c0 - x) := by omega
    have hsplit : hRangeLen (M - k + 1) (k - x) =
        hRangeLen ((x :: xs).length - 0 + 1) (k - c0 + 0) ++
        hRangeLen (r + 1) (c0 - x) := by
      rw [hk_sub, hRangeLen_add]
      congr 1
      · congr 1; simp only [M, List.length_cons]; omega
      · congr 1; simp only [M, r, List.length_cons]; omega
    have hflat_split :
        (List.range (x :: xs).length).flatMap
            (fun t => hRangeLen ((x :: xs).length - t + 1) (k - c0 + t)) =
          hRangeLen ((x :: xs).length - 0 + 1) (k - c0 + 0) ++
          (List.range xs.length).flatMap
            (fun t => hRangeLen (xs.length - t + 1) (k + 1 - c0 + t)) := by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      congr 1
      refine congrArg List.flatten (List.map_congr_left fun t _ => ?_)
      simp only [Nat.succ_eq_add_one]
      congr 1 <;> omega
    have hr_eq : k + (x :: xs).length - c0 = k + 1 + xs.length - c0 := by
      simp only [List.length_cons]; omega
    simp only [List.map_append] at ih
    rw [hord, hsplit] at ih
    refine ih.trans ?_
    rw [hflat_split, List.map_cons, List.flatMap_cons]
    simp only [r, M, List.append_assoc]
    set A := hRangeLen ((x :: xs).length - 0 + 1) (k - c0 + 0)
    set B := hRangeLen (k + (x :: xs).length - c0 + 1) (c0 - x)
    set C := List.map (fun x_1 => k + (x :: xs).length - x_1) acc
    set D := (List.range xs.length).flatMap
      (fun t => hRangeLen (xs.length - t + 1) (k + 1 - c0 + t))
    set E := List.flatMap (hRangeLen (k + (x :: xs).length - c0 + 1)) (List.map (c0 - ·) xs)
    have hp_ac : List.Perm ((A ++ B) ++ C) (C ++ (A ++ B)) := List.perm_append_comm
    have hp_abc := List.Perm.append_right (D ++ E) hp_ac
    simp only [List.append_assoc] at hp_abc
    have hp_bd : List.Perm (B ++ (D ++ E)) (D ++ (B ++ E)) := by
      rw [← List.append_assoc B D E]
      exact (List.Perm.append_right E List.perm_append_comm).trans (by simp [List.append_assoc])
    exact hp_abc.trans (List.Perm.append_left C (List.Perm.append_left A hp_bd))

private theorem toH_rawStep1_perm {c : ℕ} {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    (toH (rawStep1 (c, q))).1 = (hStep1 (toH (c, q))).1 ∧
    List.Perm (toH (rawStep1 (c, q))).2 (hStep1 (toH (c, q))).2 := by
  rw [toH, rawStep1, rawMatch_fst, toH, hStep1]
  simp only [List.length_map]
  refine ⟨trivial, ?_⟩
  have hp := rawMatch_map_perm q [] c c le_rfl hq (fun _ h => by simp at h)
  simp only [List.map_nil, List.nil_append, Nat.sub_self, Nat.zero_add,
    Nat.add_sub_cancel_left] at hp
  exact hp.trans (List.Perm.append_right _ (flatMap_hRangeLen_tri q.length))

private theorem toH_rawStep2_perm {c : ℕ} {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    (toH (rawStep2 (c, q))).1 = (hStep2 (toH (c, q))).1 ∧
    List.Perm (toH (rawStep2 (c, q))).2 (hStep2 (toH (c, q))).2 := by
  have hq0 : ∀ x ∈ q ++ [0], x ≤ c := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hq x hx1
    · rw [List.mem_singleton.mp hx2]; omega
  have h1 := toH_rawStep1_perm (c := c) (q := q ++ [0]) hq0
  have hmap : (toH (c, q ++ [0])).2 = (toH (c, q)).2 ++ [c] := by
    simp [toH]
  simpa [rawStep2, rawStep1, hStep2, hmap, toH] using h1

private theorem hStep1_perm {S₁ S₂ : ℕ × List ℕ} (hc : S₁.1 = S₂.1) (hp : List.Perm S₁.2 S₂.2) :
    (hStep1 S₁).1 = (hStep1 S₂).1 ∧ List.Perm (hStep1 S₁).2 (hStep1 S₂).2 := by
  simp only [hStep1, hp.length_eq, hc]
  refine ⟨trivial, List.Perm.append_left _ ?_⟩
  exact (hp.map (hRangeLen (S₂.2.length + 1))).flatten

private theorem hStep2_perm {S₁ S₂ : ℕ × List ℕ} (hc : S₁.1 = S₂.1) (hp : List.Perm S₁.2 S₂.2) :
    (hStep2 S₁).1 = (hStep2 S₂).1 ∧ List.Perm (hStep2 S₁).2 (hStep2 S₂).2 := by
  rw [hStep2, hStep2]
  exact hStep1_perm hc (hp.append (hc ▸ List.Perm.refl [S₁.1]))

private theorem hEval_perm :
    ∀ (w : List Bool) {S₁ S₂ : ℕ × List ℕ}, S₁.1 = S₂.1 → List.Perm S₁.2 S₂.2 →
      (hEval S₁ w).1 = (hEval S₂ w).1 ∧ List.Perm (hEval S₁ w).2 (hEval S₂ w).2
  | [], _, _, hc, hp => ⟨hc, hp⟩
  | b :: bs, S₁, S₂, hc, hp => by
    rw [hEval, hEval]
    cases b
    · obtain ⟨hc1, hp1⟩ := hStep1_perm hc hp
      exact hEval_perm bs hc1 hp1
    · obtain ⟨hc2, hp2⟩ := hStep2_perm hc hp
      exact hEval_perm bs hc2 hp2

private theorem rawEval_fst_eq_hEval :
    ∀ (w : List Bool) (c : ℕ) (q : List ℕ), (∀ x ∈ q, x ≤ c) →
      (rawEval (c, q) w).1 = (hEval (toH (c, q)) w).1
  | [], _, _, _ => rfl
  | b :: bs, c, q, hq => by
    rw [rawEval, hEval]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hq1 : ∀ z ∈ (rawStep1 (c, q)).2, z ≤ (rawStep1 (c, q)).1 := by
        intro z hz
        rw [rawStep1, rawMatch_fst]
        exact (rawMatch_lt_bounds q [] c hq (fun _ h => by simp at h) z hz).le
      obtain ⟨hc1, hp1⟩ := toH_rawStep1_perm hq
      have hev := (hEval_perm bs hc1 hp1).1
      rw [rawEval_fst_eq_hEval bs _ _ hq1, hev]
    · simp only [↓reduceIte]
      have hq0 : ∀ x ∈ q ++ [0], x ≤ c := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hq x hx1
        · rw [List.mem_singleton.mp hx2]; omega
      have hq2 : ∀ z ∈ (rawStep2 (c, q)).2, z ≤ (rawStep2 (c, q)).1 := by
        intro z hz
        rw [rawStep2, rawMatch_fst]
        exact (rawMatch_lt_bounds (q ++ [0]) [] c hq0 (fun _ h => by simp at h) z hz).le
      obtain ⟨hc2, hp2⟩ := toH_rawStep2_perm hq
      have hev := (hEval_perm bs hc2 hp2).1
      rw [rawEval_fst_eq_hEval bs _ _ hq2, hev]

private def ListDom (H₁ H₂ : List ℕ) : Prop :=
  ∃ Hsub rest : List ℕ, List.Perm (Hsub ++ rest) H₂ ∧ List.Forall₂ (· ≤ ·) H₁ Hsub

private def StateDom (S₁ S₂ : ℕ × List ℕ) : Prop :=
  S₁.1 ≤ S₂.1 ∧ ListDom S₁.2 S₂.2

private theorem forall₂_le_refl : ∀ xs : List ℕ, List.Forall₂ (· ≤ ·) xs xs
  | [] => List.Forall₂.nil
  | _x :: xs => List.Forall₂.cons le_rfl (forall₂_le_refl xs)

private theorem forall₂_append_le {R : ℕ → ℕ → Prop} :
    ∀ {A₁ A₂ B₁ B₂ : List ℕ},
      List.Forall₂ R A₁ A₂ → List.Forall₂ R B₁ B₂ → List.Forall₂ R (A₁ ++ B₁) (A₂ ++ B₂)
  | [], [], _, _, List.Forall₂.nil, hB => hB
  | _ :: _, _ :: _, _, _, List.Forall₂.cons hab hA, hB =>
    List.Forall₂.cons hab (forall₂_append_le hA hB)

private theorem forall₂_perm {α : Type*} {R : α → α → Prop} :
    ∀ {X X' Y : List α}, List.Perm X' X → List.Forall₂ R X Y →
      ∃ Y' : List α, List.Perm Y' Y ∧ List.Forall₂ R X' Y'
  | _, _, _, List.Perm.nil, List.Forall₂.nil => ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
  | _, _, _, List.Perm.cons x hp, List.Forall₂.cons hxy hrel => by
    obtain ⟨Y', hpy, hrel'⟩ := forall₂_perm hp hrel
    exact ⟨_ :: Y', List.Perm.cons _ hpy, List.Forall₂.cons hxy hrel'⟩
  | _, _, _, List.Perm.swap x₁ x₂ xs, List.Forall₂.cons h1 (List.Forall₂.cons h2 hrel) =>
    ⟨_ :: _ :: _, List.Perm.swap _ _ _, List.Forall₂.cons h2 (List.Forall₂.cons h1 hrel)⟩
  | _, _, _, List.Perm.trans hp1 hp2, hrel => by
    obtain ⟨Y₁, hpy1, hrel1⟩ := forall₂_perm hp2 hrel
    obtain ⟨Y₂, hpy2, hrel2⟩ := forall₂_perm hp1 hrel1
    exact ⟨Y₂, hpy2.trans hpy1, hrel2⟩

private theorem ListDom_refl (H : List ℕ) : ListDom H H :=
  ⟨H, [], by simp, forall₂_le_refl H⟩

private theorem ListDom_of_perm {H₁ H₂ : List ℕ} (hp : List.Perm H₁ H₂) : ListDom H₁ H₂ :=
  ⟨H₁, [], by simpa using hp, forall₂_le_refl H₁⟩

private theorem ListDom_perm_right {H₁ H₂ H₃ : List ℕ} (hd : ListDom H₁ H₂)
    (hp : List.Perm H₂ H₃) : ListDom H₁ H₃ := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  exact ⟨Hsub, rest, hperm.trans hp, hrel⟩

private theorem ListDom_perm_left {H₁ H₂ H₃ : List ℕ} (hp : List.Perm H₁ H₂)
    (hd : ListDom H₂ H₃) : ListDom H₁ H₃ := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  obtain ⟨Hsub', hps, hrel'⟩ := forall₂_perm hp hrel
  exact ⟨Hsub', rest, (List.Perm.append_right rest hps).trans hperm, hrel'⟩

private theorem forall₂_le_trans :
    ∀ {A B C : List ℕ},
      List.Forall₂ (· ≤ ·) A B → List.Forall₂ (· ≤ ·) B C → List.Forall₂ (· ≤ ·) A C
  | [], [], [], List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, List.Forall₂.cons h1 hr1, List.Forall₂.cons h2 hr2 =>
    List.Forall₂.cons (Nat.le_trans h1 h2) (forall₂_le_trans hr1 hr2)

private theorem ListDom_trans {H₁ H₂ H₃ : List ℕ}
    (h12 : ListDom H₁ H₂) (h23 : ListDom H₂ H₃) : ListDom H₁ H₃ := by
  rcases h12 with ⟨Hsub1, rest1, hp1, hr1⟩
  rcases h23 with ⟨Hsub2, rest2, hp2, hr2⟩
  obtain ⟨Hsub2', hp_sub2, hr2'⟩ := forall₂_perm hp1 hr2
  have hlen : Hsub1.length ≤ Hsub2'.length := by
    have := hr2'.length_eq
    simp only [List.length_append] at this
    omega
  have htake_drop : Hsub2' = Hsub2'.take Hsub1.length ++ Hsub2'.drop Hsub1.length :=
    (List.take_append_drop _ _).symm
  have hr_split := (List.forall₂_iff_get.mp hr2')
  have hr_left : List.Forall₂ (· ≤ ·) Hsub1 (Hsub2'.take Hsub1.length) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    have hi_a : i < (Hsub1 ++ rest1).length := by simp at hi1 ⊢; omega
    have hi_b : i < Hsub2'.length := by omega
    simpa [List.getElem_take, List.getElem_append_left hi1] using hr_split.2 i hi_a hi_b
  refine ⟨Hsub2'.take Hsub1.length, Hsub2'.drop Hsub1.length ++ rest2, ?_,
    forall₂_le_trans hr1 hr_left⟩
  have h1 : (Hsub2'.take Hsub1.length ++ (Hsub2'.drop Hsub1.length ++ rest2)) =
      Hsub2' ++ rest2 := by
    rw [← List.append_assoc, ← htake_drop]
  rw [h1]
  exact (List.Perm.append_right rest2 hp_sub2).trans hp2

private theorem ListDom_append {A₁ A₂ B₁ B₂ : List ℕ}
    (ha : ListDom A₁ A₂) (hb : ListDom B₁ B₂) : ListDom (A₁ ++ B₁) (A₂ ++ B₂) := by
  rcases ha with ⟨Sa, ra, hpa, hra⟩
  rcases hb with ⟨Sb, rb, hpb, hrb⟩
  refine ⟨Sa ++ Sb, ra ++ rb, ?_, forall₂_append_le hra hrb⟩
  have hm : List.Perm ((Sa ++ Sb) ++ (ra ++ rb)) ((Sa ++ ra) ++ (Sb ++ rb)) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left Sa
      (by
        rw [← List.append_assoc Sb ra rb]
        exact (List.Perm.append_right rb List.perm_append_comm).trans
          (by simp [List.append_assoc]))
  exact hm.trans (hpa.append hpb)

private theorem ListDom_cons {a₁ a₂ : ℕ} {B₁ B₂ : List ℕ}
    (ha : a₁ ≤ a₂) (hb : ListDom B₁ B₂) : ListDom (a₁ :: B₁) (a₂ :: B₂) := by
  rcases hb with ⟨Sb, rb, hpb, hrb⟩
  exact ⟨a₂ :: Sb, rb, List.Perm.cons a₂ hpb, List.Forall₂.cons ha hrb⟩

private theorem ListDom_length_le {H₁ H₂ : List ℕ} (hd : ListDom H₁ H₂) :
    H₁.length ≤ H₂.length := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  have hp := hperm.length_eq
  rw [List.length_append] at hp
  have hr := hrel.length_eq
  omega

private theorem StateDom_refl (S : ℕ × List ℕ) : StateDom S S :=
  ⟨le_rfl, ListDom_refl S.2⟩

private theorem StateDom_trans {S₁ S₂ S₃ : ℕ × List ℕ}
    (h12 : StateDom S₁ S₂) (h23 : StateDom S₂ S₃) : StateDom S₁ S₃ :=
  ⟨Nat.le_trans h12.1 h23.1, ListDom_trans h12.2 h23.2⟩

private theorem StateDom_perm_left {S₁ S₂ S₃ : ℕ × List ℕ}
    (hc : S₁.1 = S₂.1) (hp : List.Perm S₁.2 S₂.2) (hd : StateDom S₂ S₃) :
    StateDom S₁ S₃ :=
  ⟨hc ▸ hd.1, ListDom_perm_left hp hd.2⟩

private theorem StateDom_perm_right {S₁ S₂ S₃ : ℕ × List ℕ}
    (hd : StateDom S₁ S₂) (hc : S₂.1 = S₃.1) (hp : List.Perm S₂.2 S₃.2) :
    StateDom S₁ S₃ :=
  ⟨hc ▸ hd.1, ListDom_perm_right hd.2 hp⟩

private theorem StateDom_hT_self (S : ℕ × List ℕ) : StateDom S (hT S) :=
  ⟨Nat.le_succ _, ⟨S.2, [S.1 + 1], by simp [hT],
    forall₂_le_refl S.2⟩⟩

private theorem StateDom_hT_mono {S₁ S₂ : ℕ × List ℕ} (hd : StateDom S₁ S₂) :
    StateDom (hT S₁) (hT S₂) :=
  ⟨by simp [hT]; exact hd.1, ListDom_cons (Nat.add_le_add_right hd.1 1) hd.2⟩

private theorem ListDom_triBlock {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ListDom (triBlock r₁) (triBlock r₂) := by
  obtain ⟨k, rfl⟩ : ∃ k, r₂ = r₁ + k := ⟨r₂ - r₁, by omega⟩
  clear h
  induction k with
  | zero => simp [ListDom_refl]
  | succ k ih =>
    rw [← Nat.add_assoc, triBlock_step]
    exact ListDom_trans ih ⟨triBlock (r₁ + k), List.replicate (r₁ + k) (r₁ + k + 1),
      List.Perm.refl _, forall₂_le_refl _⟩

private theorem ListDom_hRangeLen {a₁ a₂ len₁ len₂ : ℕ} (ha : a₁ ≤ a₂) (hlen : len₁ ≤ len₂) :
    ListDom (hRangeLen a₁ len₁) (hRangeLen a₂ len₂) := by
  obtain ⟨d, rfl⟩ : ∃ d, len₂ = len₁ + d := ⟨len₂ - len₁, by omega⟩
  rw [hRangeLen_add]
  refine ⟨hRangeLen a₂ len₁, hRangeLen (a₂ + len₁) d, List.Perm.refl _, ?_⟩
  rw [hRangeLen, hRangeLen, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  rw [List.forall₂_iff_get]
  refine ⟨rfl, fun i hi1 hi2 => ?_⟩
  omega

private theorem ListDom_flatMap_hRangeLen {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) {H₁ H₂ : List ℕ}
    (hd : ListDom H₁ H₂) :
    ListDom (H₁.flatMap (hRangeLen a₁)) (H₂.flatMap (hRangeLen a₂)) := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  have hperm_fm :
      List.Perm (Hsub.flatMap (hRangeLen a₂) ++ rest.flatMap (hRangeLen a₂))
        (H₂.flatMap (hRangeLen a₂)) := by
    rw [← List.flatMap_append]
    exact (hperm.map (hRangeLen a₂)).flatten
  suffices hsub : ListDom (H₁.flatMap (hRangeLen a₁)) (Hsub.flatMap (hRangeLen a₂)) from
    ListDom_perm_right (ListDom_trans hsub
      ⟨Hsub.flatMap (hRangeLen a₂), rest.flatMap (hRangeLen a₂), List.Perm.refl _,
        forall₂_le_refl _⟩) hperm_fm
  clear hperm hperm_fm rest H₂
  induction hrel with
  | nil => simp [ListDom_refl]
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    exact ListDom_append (ListDom_hRangeLen ha hab) ih

private theorem StateDom_hStep1 {S₁ S₂ : ℕ × List ℕ} (hd : StateDom S₁ S₂) :
    StateDom (hStep1 S₁) (hStep1 S₂) := by
  have hr : S₁.2.length ≤ S₂.2.length := ListDom_length_le hd.2
  have hc : S₁.1 ≤ S₂.1 := hd.1
  refine ⟨by simp [hStep1]; omega, ?_⟩
  simp only [hStep1]
  exact ListDom_append (ListDom_triBlock hr)
    (ListDom_flatMap_hRangeLen (by omega) hd.2)

private theorem StateDom_hStep2 {S₁ S₂ : ℕ × List ℕ} (hd : StateDom S₁ S₂) :
    StateDom (hStep2 S₁) (hStep2 S₂) := by
  rw [hStep2, hStep2]
  exact StateDom_hStep1 ⟨hd.1, ListDom_append hd.2
    ⟨[S₂.1], [], by simp, List.Forall₂.cons hd.1 List.Forall₂.nil⟩⟩

private theorem hStep1_hT_perm (S : ℕ × List ℕ) :
    (hStep1 (hT S)).1 = (hT (hStep2 S)).1 ∧
    List.Perm (hStep1 (hT S)).2 (hT (hStep2 S)).2 := by
  simp only [hStep1, hT, hStep2, List.length_cons, List.length_append,
    List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil]
  refine ⟨by simp; omega, ?_⟩
  set r := S.2.length
  have hr_split : hRangeLen (r + 2) (S.1 + 1) =
      hRangeLen (r + 2) S.1 ++ [S.1 + r + 2] := by
    rw [hRangeLen_succ, show r + 2 + S.1 = S.1 + r + 2 by omega]
  rw [hr_split]
  set A := hRangeLen (r + 2) S.1
  set B := ([S.1 + r + 2] : List ℕ)
  set C := S.2.flatMap (hRangeLen (r + 2))
  have q1 : List.Perm ((A ++ B) ++ C) (C ++ (A ++ B)) := List.perm_append_comm
  have q2 : List.Perm (C ++ (A ++ B)) ((C ++ A) ++ B) := by
    rw [← List.append_assoc]
  have hp1 : List.Perm (triBlock (r + 1) ++ ((A ++ B) ++ C))
      ((C ++ A ++ B) ++ triBlock (r + 1)) :=
    (List.Perm.append_left _ (q1.trans q2)).trans List.perm_append_comm
  have hp2 : List.Perm ((C ++ A ++ B) ++ triBlock (r + 1))
      (B ++ (triBlock (r + 1) ++ (C ++ A))) := by
    have s1 : List.Perm ((C ++ A ++ B) ++ triBlock (r + 1))
        ((C ++ A) ++ (triBlock (r + 1) ++ B)) := by
      rw [List.append_assoc (C ++ A) B (triBlock (r + 1))]
      exact List.Perm.append_left (C ++ A) List.perm_append_comm
    have s2 : List.Perm ((C ++ A) ++ (triBlock (r + 1) ++ B))
        (B ++ ((C ++ A) ++ triBlock (r + 1))) := by
      rw [← List.append_assoc (C ++ A) (triBlock (r + 1)) B]
      exact List.perm_append_comm
    exact (s1.trans s2).trans (List.Perm.append_left B List.perm_append_comm)
  have hfin := hp1.trans hp2
  simpa [show S.1 + (r + 1) + 1 = S.1 + r + 2 by omega, List.append_assoc] using hfin

private theorem StateDom_hT_hStep1_hStep2 {S : ℕ × List ℕ} (hc : 1 ≤ S.1) :
    StateDom (hT (hStep1 S)) (hStep2 S) := by
  simp only [StateDom, hT, hStep1, hStep2, List.length_append, List.length_singleton,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨by omega, ?_⟩
  set r := S.2.length
  have hlen_c : hRangeLen (r + 2) S.1 =
      hRangeLen (r + 2) (S.1 - 1) ++ [S.1 + r + 1] := by
    conv_lhs => rw [show S.1 = (S.1 - 1) + 1 by omega]
    rw [hRangeLen_succ, show r + 2 + (S.1 - 1) = S.1 + r + 1 by omega]
  have hd_main : ListDom (triBlock r ++ S.2.flatMap (hRangeLen (r + 1)))
      (triBlock (r + 1) ++ S.2.flatMap (hRangeLen (r + 2))) :=
    ListDom_append (ListDom_triBlock (Nat.le_succ r))
      (ListDom_flatMap_hRangeLen (Nat.le_succ (r + 1)) (ListDom_refl S.2))
  have hd_all := ListDom_cons (le_rfl : S.1 + r + 1 ≤ S.1 + r + 1) hd_main
  rw [hlen_c]
  have hd_wrap : ListDom ((S.1 + r + 1) :: (triBlock (r + 1) ++ S.2.flatMap (hRangeLen (r + 2))))
      (triBlock (r + 1) ++ (S.2.flatMap (hRangeLen (r + 2)) ++
        (hRangeLen (r + 2) (S.1 - 1) ++ [S.1 + r + 1]))) := by
    refine ⟨(S.1 + r + 1) :: (triBlock (r + 1) ++ S.2.flatMap (hRangeLen (r + 2))),
      hRangeLen (r + 2) (S.1 - 1), ?_, forall₂_le_refl _⟩
    have hrot : List.Perm
        ([S.1 + r + 1] ++
          (triBlock (r + 1) ++ S.2.flatMap (hRangeLen (r + 2)) ++ hRangeLen (r + 2) (S.1 - 1)))
        ((triBlock (r + 1) ++ S.2.flatMap (hRangeLen (r + 2)) ++ hRangeLen (r + 2) (S.1 - 1)) ++
          [S.1 + r + 1]) :=
      List.perm_append_comm
    simpa [List.append_assoc] using hrot
  exact ListDom_trans hd_all hd_wrap

private theorem StateDom_hStep1_hStep2 {S : ℕ × List ℕ} (hc : 1 ≤ S.1) :
    StateDom (hStep1 S) (hStep2 S) :=
  StateDom_trans (StateDom_hT_self (hStep1 S)) (StateDom_hT_hStep1_hStep2 hc)

private theorem StateDom_hT_hStep2_hStep2_hT (S : ℕ × List ℕ) :
    StateDom (hT (hStep2 S)) (hStep2 (hT S)) := by
  obtain ⟨hc, hp⟩ := hStep1_hT_perm S
  have hd_in : StateDom (hT S) ((hT S).1, (hT S).2 ++ [(hT S).1]) :=
    ⟨le_rfl, ⟨(hT S).2, [(hT S).1], List.Perm.refl _, forall₂_le_refl _⟩⟩
  exact StateDom_perm_left hc.symm hp.symm (StateDom_hStep1 hd_in)

private theorem StateDom_hEval_mono :
    ∀ (w : List Bool) {S₁ S₂ : ℕ × List ℕ}, StateDom S₁ S₂ →
      StateDom (hEval S₁ w) (hEval S₂ w)
  | [], _, _, hd => hd
  | false :: bs, _, _, hd => StateDom_hEval_mono bs (StateDom_hStep1 hd)
  | true :: bs, _, _, hd => StateDom_hEval_mono bs (StateDom_hStep2 hd)

private theorem StateDom_hEval_replicate_true :
    ∀ (m : ℕ) (w : List Bool) (S : ℕ × List ℕ), w.length = m → 1 ≤ S.1 →
      StateDom (hEval S w) (hEval S (List.replicate m true))
  | 0, [], S, _, _ => StateDom_refl S
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | m + 1, [], _, hlen, _ => by simp at hlen
  | m + 1, false :: bs, S, hlen, hc => by
    rw [List.replicate_succ, hEval, hEval]
    have hc1 : 1 ≤ (hStep1 S).1 := by simp [hStep1]; omega
    have ih := StateDom_hEval_replicate_true m bs (hStep1 S) (by simp at hlen; omega) hc1
    exact StateDom_trans ih (StateDom_hEval_mono _ (StateDom_hStep1_hStep2 hc))
  | m + 1, true :: bs, S, hlen, hc => by
    rw [List.replicate_succ, hEval, hEval]
    have hc2 : 1 ≤ (hStep2 S).1 := by simp [hStep2, hStep1]; omega
    exact StateDom_hEval_replicate_true m bs (hStep2 S) (by simp at hlen; omega) hc2

private theorem StateDom_hEval_replicate_false :
    ∀ (m : ℕ) (w : List Bool) (S : ℕ × List ℕ), w.length = m → 1 ≤ S.1 →
      StateDom (hEval S (List.replicate m false)) (hEval S w)
  | 0, [], S, _, _ => StateDom_refl S
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | m + 1, [], _, hlen, _ => by simp at hlen
  | m + 1, false :: bs, S, hlen, hc => by
    rw [List.replicate_succ, hEval, hEval]
    have hc1 : 1 ≤ (hStep1 S).1 := by simp [hStep1]; omega
    exact StateDom_hEval_replicate_false m bs (hStep1 S) (by simp at hlen; omega) hc1
  | m + 1, true :: bs, S, hlen, hc => by
    rw [List.replicate_succ, hEval, hEval]
    simp only
    have hc2 : 1 ≤ (hStep2 S).1 := by simp [hStep2, hStep1]; omega
    have ih := StateDom_hEval_replicate_false m bs (hStep2 S) (by simp at hlen; omega) hc2
    exact StateDom_trans (StateDom_hEval_mono _ (StateDom_hStep1_hStep2 hc)) ih

private theorem hEval_append (S : ℕ × List ℕ) (u v : List Bool) :
    hEval S (u ++ v) = hEval (hEval S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons b bs ih => simp [hEval, ih]

private theorem StateDom_hT_hEval_replicate :
    ∀ (m : ℕ) (S : ℕ × List ℕ),
      StateDom (hT (hEval S (List.replicate m true))) (hEval (hT S) (List.replicate m false))
  | 0, S => StateDom_refl (hT S)
  | m + 1, S => by
    rw [List.replicate_succ', List.replicate_succ', hEval_append, hEval_append, hEval, hEval,
      hEval, hEval]
    obtain ⟨hc, hp⟩ := hStep1_hT_perm (hEval S (List.replicate m true))
    have hstep := StateDom_hStep1 (StateDom_hT_hEval_replicate m S)
    exact StateDom_perm_left hc.symm hp.symm hstep

private theorem hEval_fst_le :
    ∀ (w : List Bool) (S : ℕ × List ℕ), S.1 ≤ (hEval S w).1
  | [], _ => le_rfl
  | false :: bs, S =>
    le_trans (by simp [hStep1]) (hEval_fst_le bs (hStep1 S))
  | true :: bs, S =>
    le_trans (by simp [hStep2, hStep1]) (hEval_fst_le bs (hStep2 S))

private theorem StateDom_hEval_base_step_len (m : ℕ) (u v : List Bool)
    (hu : u.length = m) (hv : v.length = m + 1) :
    StateDom (hT (hEval (2, [2]) u)) (hEval (2, [2]) v) := by
  have h1 := StateDom_hT_mono (StateDom_hEval_replicate_true m u (2, [2]) hu (by omega))
  have h2 := StateDom_hT_hEval_replicate m (2, [2])
  have hbase_perm : (hT (2, [2])).1 = (hStep1 (2, [2])).1 ∧
      List.Perm (hT (2, [2])).2 (hStep1 (2, [2])).2 := by
    have ht : (hT (2, [2])).2 = [3, 2] := rfl
    have hs : (hStep1 (2, [2])).2 = [2, 3] := rfl
    refine ⟨rfl, ?_⟩
    rw [ht, hs]
    exact List.Perm.swap 2 3 []
  obtain ⟨hc0, hp0⟩ := hEval_perm (List.replicate m false) hbase_perm.1 hbase_perm.2
  have h3 := StateDom_hEval_replicate_false (m + 1) v (2, [2]) hv (by omega)
  rw [List.replicate_succ, hEval] at h3
  exact StateDom_trans (StateDom_trans h1 h2) (StateDom_perm_left hc0 hp0 h3)

private theorem hEval_strict_lt_of_len_lt {u v : List Bool} (hlt : u.length < v.length) :
    (hEval (2, [2]) u).1 < (hEval (2, [2]) v).1 := by
  set m := u.length
  have hsplit : v = v.take (m + 1) ++ v.drop (m + 1) := (List.take_append_drop (m + 1) v).symm
  have htk : (v.take (m + 1)).length = m + 1 := List.length_take_of_le hlt
  have hdom := StateDom_hEval_base_step_len m u (v.take (m + 1)) rfl htk
  have hle1 : (hEval (2, [2]) u).1 + 1 ≤ (hEval (2, [2]) (v.take (m + 1))).1 := by
    simpa [hT] using hdom.1
  have hle2 : (hEval (2, [2]) (v.take (m + 1))).1 ≤ (hEval (2, [2]) v).1 := by
    conv_rhs => rw [hsplit, hEval_append]
    exact hEval_fst_le _ _
  omega

private def BoolLexLt : List Bool → List Bool → Prop
  | [], [] => False
  | [], _ :: _ => False
  | _ :: _, [] => False
  | b₁ :: u, b₂ :: v => (b₁ = false ∧ b₂ = true) ∨ (b₁ = b₂ ∧ BoolLexLt u v)

private theorem boolLexLt_dichotomy :
    ∀ u v : List Bool, u.length = v.length → u ≠ v → BoolLexLt u v ∨ BoolLexLt v u
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | b₁ :: us, b₂ :: vs, hlen, hne => by
    cases b₁ <;> cases b₂
    · have hne' : us ≠ vs := fun h => hne (congrArg (false :: ·) h)
      rcases boolLexLt_dichotomy us vs (by simp at hlen; omega) hne' with h | h
      · left; right; exact ⟨rfl, h⟩
      · right; right; exact ⟨rfl, h⟩
    · left; left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · have hne' : us ≠ vs := fun h => hne (congrArg (true :: ·) h)
      rcases boolLexLt_dichotomy us vs (by simp at hlen; omega) hne' with h | h
      · left; right; exact ⟨rfl, h⟩
      · right; right; exact ⟨rfl, h⟩

private theorem StateDom_hEval_boolLexLt :
    ∀ (u v : List Bool) (S : ℕ × List ℕ), 1 ≤ S.1 → u.length = v.length → BoolLexLt u v →
      StateDom (hT (hEval S u)) (hEval S v)
  | [], [], _, _, _, hlex => by simp [BoolLexLt] at hlex
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | b₁ :: us, b₂ :: vs, S, hc, hlen, hlex => by
    simp only [List.length_cons] at hlen
    rcases hlex with ⟨rfl, rfl⟩ | ⟨rfl, hlex'⟩
    · rw [hEval, hEval]
      have hc1 : 1 ≤ (hStep1 S).1 := by simp [hStep1]; omega
      have h1 := StateDom_hT_mono
        (StateDom_hEval_replicate_true us.length us (hStep1 S) rfl hc1)
      have h2 := StateDom_hT_hEval_replicate us.length (hStep1 S)
      have h3 := StateDom_hEval_mono (List.replicate us.length false)
        (StateDom_hT_hStep1_hStep2 hc)
      have h4 := StateDom_hEval_replicate_false vs.length vs (hStep2 S) (by omega)
        (by simp [hStep2, hStep1]; omega)
      rw [show us.length = vs.length by omega] at h1 h2 h3
      exact StateDom_trans (StateDom_trans h1 h2) (StateDom_trans h3 h4)
    · rw [hEval, hEval]
      cases b₁
      · exact StateDom_hEval_boolLexLt us vs (hStep1 S) (by simp [hStep1]; omega)
          (by omega) hlex'
      · exact StateDom_hEval_boolLexLt us vs (hStep2 S) (by simp [hStep2, hStep1]; omega)
          (by omega) hlex'

private theorem rawEval_inj {u v : List Bool} (hne : u ≠ v) :
    (rawEval (2, [0]) u).1 ≠ (rawEval (2, [0]) v).1 := by
  have hq0 : ∀ x ∈ ([0] : List ℕ), x ≤ 2 := by
    intro x hx; rw [List.mem_singleton.mp hx]; omega
  rw [rawEval_fst_eq_hEval u 2 [0] hq0, rawEval_fst_eq_hEval v 2 [0] hq0]
  have hto : toH (2, [0]) = (2, [2]) := rfl
  rw [hto]
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · have h := hEval_strict_lt_of_len_lt hlt
    omega
  · rcases boolLexLt_dichotomy u v heq hne with hlex | hlex
    · have h := (StateDom_hEval_boolLexLt u v (2, [2]) (by omega) heq hlex).1
      simp only [hT] at h
      omega
    · have h := (StateDom_hEval_boolLexLt v u (2, [2]) (by omega) heq.symm hlex).1
      simp only [hT] at h
      omega
  · have h := hEval_strict_lt_of_len_lt hgt
    omega

private theorem list_filter_succ_len (f : List Bool → ℕ) (d : ℕ) :
    ∀ L : List (List Bool),
      (L.filter (fun w => decide (f w ≤ d + 1))).length =
        (L.filter (fun w => decide (f w ≤ d))).length +
          (L.filter (fun w => decide (f w = d + 1))).length
  | [] => by simp
  | x :: xs => by
    have ih := list_filter_succ_len f d xs
    simp only [List.filter_cons]
    by_cases h1 : f x ≤ d
    · have h2 : f x ≤ d + 1 := by omega
      have h3 : ¬ (f x = d + 1) := by omega
      simp [h1, h2, h3, ih]
      omega
    · by_cases h3 : f x = d + 1
      · simp [h3, ih]
        omega
      · have h2 : ¬ (f x ≤ d + 1) := by omega
        simp [h1, h2, h3, ih]

private theorem list_flatMap_range_filter_len {α : Type*} (p : α → Bool) (f : ℕ → List α) :
    ∀ n : ℕ, (((List.range n).flatMap f).filter p).length =
      ∑ j ∈ Finset.range n, ((f j).filter p).length
  | 0 => by simp [Finset.range_zero]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
      List.length_append, Finset.sum_range_succ, list_flatMap_range_filter_len p f n]

private theorem flatMap_boolWordsList_nodup :
    ∀ n : ℕ, ((List.range n).flatMap boolWordsList).Nodup
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine List.nodup_append.mpr ⟨flatMap_boolWordsList_nodup n, boolWordsList_nodup n, ?_⟩
    intro a ha b hb heq
    rw [List.mem_flatMap] at ha
    obtain ⟨j, hj, hwj⟩ := ha
    have hj' : j < n := List.mem_range.mp hj
    have hlen1 := mem_boolWordsList.mp hwj
    have hlen2 := mem_boolWordsList.mp hb
    rw [heq] at hlen1
    omega

private theorem list_length_le_one_of_nodup_all_eq {α : Type*} {L : List α}
    (hnd : L.Nodup) (hall : ∀ a ∈ L, ∀ b ∈ L, a = b) : L.length ≤ 1 := by
  cases L with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b ys =>
      exfalso
      have hab : a = b := hall a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
      rw [hab, List.nodup_cons] at hnd
      exact hnd.1 List.mem_cons_self

/-- **P7 Slope Step Law (`D ≥ 3`):**
The asymptotic band slope increases by at most `1` at each dimension step:
`s_{D+1} - s_D ∈ {0, 1}`. -/
theorem suffix_slope_step {D : ℕ} (hD : 3 ≤ D) :
    (suffixRuleParams (D + 1)).1 = (suffixRuleParams D).1 ∨
      (suffixRuleParams (D + 1)).1 = (suffixRuleParams D).1 + 1 := by
  set d := D - 1
  have hd : 2 ≤ d := by omega
  have hD1 : 3 ≤ D + 1 := by omega
  rw [suffixRuleParams_eq_off hD, suffixRuleParams_eq_off hD1, offSuffixParams, offSuffixParams]
  dsimp only
  rw [show D + 1 - 1 = d + 1 by omega, show d + 1 - 1 = d by omega]
  have hs1 := offDfs_one_eq_sum_bool (d + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hs1
  rw [offDfs_one_eq_sum_bool d hd, hs1]
  have hzero : boolCount d 2 [0] (d - 1) = 0 := by
    rw [boolCount_eq_filter_length, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro w hw
    have hlen := mem_boolWordsList.mp hw
    have hlb := rawEval_length_lb w 2 [0] (by omega) List.mem_cons_self
    simp only [decide_eq_true_eq]
    omega
  have hsum_d : ∑ j ∈ Finset.range (d - 1), boolCount d 2 [0] j =
      ∑ j ∈ Finset.range d, boolCount d 2 [0] j := by
    conv_rhs =>
      rw [show Finset.range d = Finset.range ((d - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ, hzero, Nat.add_zero]
  rw [hsum_d]
  have hsum_diff :
      ∑ j ∈ Finset.range d, boolCount (d + 1) 2 [0] j =
        ∑ j ∈ Finset.range d, boolCount d 2 [0] j +
          (((List.range d).flatMap boolWordsList).filter
            (fun w => decide ((rawEval (2, [0]) w).1 = d + 1))).length := by
    rw [list_flatMap_range_filter_len]
    simp only [boolCount_eq_filter_length]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact list_filter_succ_len (fun w => (rawEval (2, [0]) w).1) d (boolWordsList j)
  have hall_eq : ∀ w₁ ∈ ((List.range d).flatMap boolWordsList).filter
        (fun w => decide ((rawEval (2, [0]) w).1 = d + 1)),
      ∀ w₂ ∈ ((List.range d).flatMap boolWordsList).filter
        (fun w => decide ((rawEval (2, [0]) w).1 = d + 1)), w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂
    simp only [List.mem_filter, decide_eq_true_eq] at hw₁ hw₂
    by_contra hne
    exact rawEval_inj hne (by omega)
  have hnd : (((List.range d).flatMap boolWordsList).filter
      (fun w => decide ((rawEval (2, [0]) w).1 = d + 1))).Nodup :=
    (flatMap_boolWordsList_nodup d).filter _
  have hle1 := list_length_le_one_of_nodup_all_eq hnd hall_eq
  omega

private theorem suffix_slope_mono {D₁ D₂ : ℕ} (hD : 3 ≤ D₁) (hle : D₁ ≤ D₂) :
    (suffixRuleParams D₁).1 ≤ (suffixRuleParams D₂).1 := by
  obtain ⟨k, rfl⟩ : ∃ k, D₂ = D₁ + k := ⟨D₂ - D₁, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := suffix_slope_step (D := D₁ + k) (by omega)
    have ih' := ih (by omega)
    rw [← Nat.add_assoc]
    rcases hstep with h | h <;> omega

private theorem offDfs_D35_slope : (offDfs 34 1 [] 33).1 = 12 := by decide

/-- **P7 Slope Plateau Law (`19 ≤ D ≤ 35`):**
Between `D = 19` and `D = 35`, the asymptotic band slope is constantly `12`. -/
theorem suffix_slope_plateau_19_35 {D : ℕ} (h19 : 19 ≤ D) (h35 : D ≤ 35) :
    (suffixRuleParams D).1 = 12 := by
  have h19_val : (suffixRuleParams 19).1 = 12 := by
    rw [suffixRuleParams_eq_off (by omega), off_rule_D19_to_D25.1]
  have h35_val : (suffixRuleParams 35).1 = 12 := by
    rw [suffixRuleParams_eq_off (by omega), offSuffixParams]
    dsimp only
    exact offDfs_D35_slope
  have hlo := suffix_slope_mono (by omega : 3 ≤ 19) h19
  have hhi := suffix_slope_mono (by omega : 3 ≤ D) h35
  omega

end CbsLean.OpenProb1Bridge
