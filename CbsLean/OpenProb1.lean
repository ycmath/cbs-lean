import CbsLean.MacaulayDeficits

/-!
# Macaulay Open Problem 1 (`CBS-O04`): Canonical Trajectories, Exactness Sets, and Dips

This module formalizes core theorems of Macaulay Open Problem 1 (`CBS-O04`) in `CbsLean.OpenProb1`:

* `N_binom`: multiset binomial coefficients `N_j(n) = C(n + j - 1, j)` (`N_j(0) = 0`).
* Normalized entry-level words (`EntryWord`, `ValidWord`, `extendState`, `evalWord`, `hD`, `hD1`),
  their equivalence to `NestedChains.h` on nested index sets `wordSets`, and the reverse-Macaulay
  complement lower bound `Macaulay.Phi D (hD D w) ≤ hD1 D w`.
* Scalar peeling operators `Lmax` (`Macaulay.Lmax`) and `P_peel`, with Identities (1), (5), (6)
  (`P_peel_mono`, `Phi_eq_add_Phi_P_peel`, `Phi_N_add_one`, `P_peel_N_add`).
* Theorem 1a: Canonical `Φ_D`-trajectory criterion and uniqueness (`evalWord_eq_Phi_iff_canonical`,
  `canonical_word_unique`).
* Theorem 2a: Exactness set `E_3` characterization (`2n - 1` per band, cumulative `n^2`) and
  `decide` verification of the `D = 8` `6n - 2` suffix-matching rule for `D = 3..10`.
* Theorem 3a: Oversized-prefix lemma (`oversized_prefix` with `|A_j| > k` / `{1..j}` guard),
  universal top-minus-two dip lower bound, exact evaluation of `W_{D,n}`, and `D = 3` closed form.
-/

open Finset
open scoped BigOperators

namespace CbsLean
namespace OpenProb1

open Macaulay hiding Phi Lmax
open NestedChains

/-! ### Section 1: Multiset binomial coefficients `N_binom` and bands -/

/-- Multiset binomial coefficient `N_j(n) = C(n + j - 1, j)` for `n ≥ 1`, and `0` for `n = 0`. -/
def N_binom (j n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.choose (n + j - 1) j

@[simp] theorem N_binom_zero_right (j : ℕ) : N_binom j 0 = 0 := by
  simp [N_binom]

theorem N_binom_zero_left {n : ℕ} (hn : 1 ≤ n) : N_binom 0 n = 1 := by
  simp [N_binom, Nat.ne_of_gt hn]

@[simp] theorem N_binom_one_right (j : ℕ) : N_binom j 1 = 1 := by
  simp [N_binom]

@[simp] theorem N_binom_one_left (n : ℕ) : N_binom 1 n = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [N_binom, Nat.ne_of_gt hn]

theorem N_binom_eq_choose {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    N_binom j n = Nat.choose (n + j - 1) j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.choose_eq_zero_of_lt (by omega : j - 1 < j)]
  · simp [N_binom, Nat.ne_of_gt hn]

theorem N_binom_two (n : ℕ) : N_binom 2 n = Nat.choose (n + 1) 2 := by
  rw [N_binom_eq_choose (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rfl

theorem N_binom_pascal {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    N_binom (j + 1) n = N_binom (j + 1) (n - 1) + N_binom j n := by
  rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega), N_binom_eq_choose hj]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [show m + 2 + (j + 1) - 1 = (m + 1 + j) + 1 by omega,
      show m + 2 - 1 + (j + 1) - 1 = m + 1 + j by omega,
      show m + 2 + j - 1 = m + 1 + j by omega]
    rw [Nat.choose_succ_succ' (m + 1 + j) j, Nat.add_comm]

theorem N_binom_succ_n {j n : ℕ} (hj : 1 ≤ j) :
    N_binom (j + 1) (n + 1) = N_binom (j + 1) n + N_binom j (n + 1) := by
  simpa using N_binom_pascal hj (n := n + 1) (by omega)

theorem N_binom_succ_n_one {n : ℕ} : N_binom 1 (n + 1) = N_binom 1 n + 1 := by
  simp [N_binom_one_left]

theorem N_binom_pos {j n : ℕ} (hn : 1 ≤ n) : 0 < N_binom j n := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [N_binom_zero_left hn]; exact Nat.one_pos
  · rw [N_binom_eq_choose hj]
    exact Nat.choose_pos (by omega)

theorem N_binom_strictMono {j : ℕ} (hj : 1 ≤ j) : StrictMono (N_binom j) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [N_binom_one_left]
  · rw [N_binom_succ_n hr]
    have hpos : 0 < N_binom r (n + 1) := N_binom_pos (by omega)
    omega

theorem N_binom_mono (j : ℕ) : Monotone (N_binom j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [N_binom_zero_left ha, N_binom_zero_left (by omega)]
  · exact (N_binom_strictMono hj).monotone

theorem Phi_N_binom {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    Macaulay.Phi j (N_binom j n) = N_binom (j + 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Macaulay.Phi_zero_right]
  · rw [N_binom_eq_choose hj, N_binom_eq_choose (by omega), Macaulay.Phi_choose hj]
    congr 1; omega

/-- Band index `n ≥ 1` of `x ≥ 1` in dimension `D ≥ 1`, satisfying
`N_binom D (n - 1) < x ≤ N_binom D n`. -/
def band (D x : ℕ) : ℕ := Macaulay.ctop D x + 1 - D

theorem band_pos {D x : ℕ} (hD : 1 ≤ D) (hx : 0 < x) : 1 ≤ band D x := by
  have hc := Macaulay.le_ctop hD hx
  unfold band
  omega

theorem band_spec {D x : ℕ} (hD : 1 ≤ D) (hx : 0 < x) :
    N_binom D (band D x - 1) < x ∧ x ≤ N_binom D (band D x) := by
  obtain ⟨h1, h2⟩ := Macaulay.ctop_spec hD hx
  have hc := Macaulay.le_ctop hD hx
  have hb_pos : 1 ≤ band D x := band_pos hD hx
  have hct_eq : Macaulay.ctop D x = band D x + D - 1 := by
    unfold band; omega
  have hct_sub : Macaulay.ctop D x - 1 = (band D x - 1) + D - 1 := by
    unfold band; omega
  rw [N_binom_eq_choose hD, N_binom_eq_choose hD, ← hct_eq, ← hct_sub]
  exact ⟨h1, h2⟩

theorem band_eq_of {D x n : ℕ} (hD : 1 ≤ D) (h1 : N_binom D (n - 1) < x)
    (h2 : x ≤ N_binom D n) : band D x = n := by
  have hx : 0 < x := by omega
  have hn : 1 ≤ n := by
    by_contra hn0
    obtain rfl : n = 0 := by omega
    simp at h2
    omega
  rw [N_binom_eq_choose hD] at h1 h2
  have hc : Macaulay.ctop D x = n + D - 1 := by
    refine Macaulay.ctop_eq_of hD ?_ h2
    have heq : n + D - 1 - 1 = n - 1 + D - 1 := by omega
    rwa [heq]
  unfold band
  omega

/-! ### Section 2: Normalized entry-level words and nested multichain counts -/

/-- Entry-level word `w = [j_1, …, j_m]`. -/
abbrev EntryWord := List ℕ

/-- Normalized entry-level word in dimension `D`: starts with `1` and has all entries in `1..D`. -/
def ValidWord (D : ℕ) (w : EntryWord) : Prop :=
  w.head? = some 1 ∧ ∀ j ∈ w, 1 ≤ j ∧ j ≤ D

instance decidableValidWord (D : ℕ) (w : EntryWord) : Decidable (ValidWord D w) :=
  inferInstanceAs (Decidable (w.head? = some 1 ∧ ∀ j ∈ w, 1 ≤ j ∧ j ≤ D))

theorem validWord_pos_D {D : ℕ} {w : EntryWord} (hw : ValidWord D w) : 1 ≤ D := by
  cases w with
  | nil => simp [ValidWord] at hw
  | cons a rest =>
    have h1 := hw.2 a List.mem_cons_self
    omega

theorem validWord_ne_nil {D : ℕ} {w : EntryWord} (hw : ValidWord D w) : w ≠ [] := by
  rintro rfl
  simp [ValidWord] at hw

theorem validWord_take {D : ℕ} {w : EntryWord} (hw : ValidWord D w) {t : ℕ} (ht : 1 ≤ t) :
    ValidWord D (w.take t) := by
  cases w with
  | nil => simp [ValidWord] at hw
  | cons a rest =>
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [ValidWord, List.take_succ_cons, List.head?_cons] at hw ⊢
    refine ⟨hw.1, fun j hj => hw.2 j ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (List.mem_of_mem_take hj')

theorem validWord_dropLast {D : ℕ} {w : EntryWord} (hw : ValidWord D w) (hlen : 2 ≤ w.length) :
    ValidWord D w.dropLast := by
  have hdl : w.dropLast = w.take (w.length - 1) := List.dropLast_eq_take
  rw [hdl]
  exact validWord_take hw (by omega)

theorem validWord_filter_le {D j : ℕ} {w : EntryWord} (hw : ValidWord D w) (hj : 1 ≤ j) :
    ValidWord j (w.filter (· ≤ j)) := by
  cases w with
  | nil => simp [ValidWord] at hw
  | cons a rest =>
    simp only [ValidWord, List.head?_cons, Option.some.injEq] at hw
    obtain ⟨rfl, hall⟩ := hw
    have hfilt : ((1 :: rest).filter (· ≤ j)) = 1 :: rest.filter (· ≤ j) := by
      rw [List.filter_cons, if_pos (decide_eq_true hj)]
    rw [hfilt]
    refine ⟨rfl, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨le_rfl, hj⟩
    · rw [List.mem_filter] at hg'
      exact ⟨(hall g (List.mem_cons_of_mem 1 hg'.1)).1, by simpa using hg'.2⟩

/-- Helper for `extendState`: advances coordinates starting at `1`-based index `idx` with previous
coordinate `prev`. -/
def extendStateAux (j idx prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
      let next := if idx < j then a else a + prev
      next :: extendStateAux j (idx + 1) next rest

/-- Single-step state transition `(h_1, …, h_K) ↦ (h'_1, …, h'_K)` for entry level `j`. -/
def extendState (h : List ℕ) (j : ℕ) : List ℕ :=
  extendStateAux j 1 1 h

/-- Evaluate word `w` in dimension `D`, returning `(state_1..D, h_{D+1})`. -/
def evalWord (D : ℕ) (w : EntryWord) : List ℕ × ℕ :=
  w.foldl (fun (st, acc) j =>
    let st' := extendState st j
    (st', acc + st'.getLastD 0)) (List.replicate D 0, 0)

/-- Degree-`D` multichain count `H_D(w)`. -/
def hD (D : ℕ) (w : EntryWord) : ℕ := (evalWord D w).1.getLastD 0

/-- Degree-`(D+1)` multichain count `H_{D+1}(w)` (`A_{D+1} = A_D`). -/
def hD1 (D : ℕ) (w : EntryWord) : ℕ := (evalWord D w).2

/-- Dimension-independent coordinate evaluation `extendCoord f j i = H'_i` (`H'_0 = 1`). -/
def extendCoord (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if i + 1 < j then f (i + 1) else f (i + 1) + extendCoord f j i

/-- Dimension-independent coordinate function `evalFun w i = H_i(w)`. -/
def evalFun (w : EntryWord) : ℕ → ℕ :=
  w.foldl extendCoord (fun i => if i = 0 then 1 else 0)

@[simp] theorem evalFun_nil (i : ℕ) : evalFun [] i = if i = 0 then 1 else 0 := rfl

theorem evalFun_append_singleton (w : EntryWord) (g : ℕ) :
    evalFun (w ++ [g]) = extendCoord (evalFun w) g := by
  simp [evalFun, List.foldl_append]

@[simp] theorem evalFun_zero (w : EntryWord) : evalFun w 0 = 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w g _ =>
    rw [evalFun_append_singleton, extendCoord]

theorem evalFun_succ (w : EntryWord) (g i : ℕ) :
    evalFun (w ++ [g]) (i + 1) =
      if i + 1 < g then evalFun w (i + 1)
      else evalFun w (i + 1) + evalFun (w ++ [g]) i := by
  rw [evalFun_append_singleton, extendCoord]

@[simp] theorem evalFun_singleton (i : ℕ) : evalFun [1] i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := evalFun_succ [] 1 i
    simp only [List.nil_append] at h
    rw [h, if_neg (by omega), evalFun_nil, if_neg (Nat.succ_ne_zero i), ih, Nat.zero_add]

theorem evalFun_mono_append (w : EntryWord) (g i : ℕ) : evalFun w i ≤ evalFun (w ++ [g]) i := by
  induction i with
  | zero => simp
  | succ i _ =>
    rw [evalFun_succ]
    split_ifs <;> omega

theorem evalFun_pos_of_head {w : EntryWord} (hw : w.head? = some 1) (i : ℕ) : 1 ≤ evalFun w i := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w g ih =>
    cases w with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hw
      subst hw
      simp
    | cons a rest =>
      have hw' : (a :: rest).head? = some 1 := by simpa using hw
      exact (ih hw').trans (evalFun_mono_append _ g i)

private theorem extendStateAux_length (j idx prev : ℕ) (h : List ℕ) :
    (extendStateAux j idx prev h).length = h.length := by
  induction h generalizing idx prev with
  | nil => simp [extendStateAux]
  | cons a rest ih => simp [extendStateAux, ih]

theorem extendState_length (h : List ℕ) (j : ℕ) : (extendState h j).length = h.length :=
  extendStateAux_length j 1 1 h

theorem evalWord_fst_length (D : ℕ) (w : EntryWord) : (evalWord D w).1.length = D := by
  unfold evalWord
  suffices h : ∀ (l : EntryWord) (st : List ℕ) (acc : ℕ), st.length = D →
      (l.foldl (fun (p : List ℕ × ℕ) j =>
        let st' := extendState p.1 j
        (st', p.2 + st'.getLastD 0)) (st, acc)).1.length = D from
    h w (List.replicate D 0) 0 (List.length_replicate)
  intro l
  induction l with
  | nil => intro st acc hlen; simpa using hlen
  | cons a rest ih =>
    intro st acc hlen
    exact ih _ _ (by rw [extendState_length, hlen])

theorem evalWord_append_singleton (D : ℕ) (w : EntryWord) (g : ℕ) :
    (evalWord D (w ++ [g])).1 = extendState (evalWord D w).1 g ∧
      hD1 D (w ++ [g]) = hD1 D w + hD D (w ++ [g]) := by
  simp only [hD1, hD, evalWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
  trivial

private theorem extendStateAux_getD (f : ℕ → ℕ) (j : ℕ) :
    ∀ (m k : ℕ) (h : List ℕ),
      (∀ t, t < h.length → h[t]! = f (m + t + 1)) →
      k < h.length →
      (extendStateAux j (m + 1) (extendCoord f j m) h)[k]! = extendCoord f j (m + k + 1)
  | m, k, [], _, hk => by simp at hk
  | m, k, a :: rest, hspec, hk => by
    have ha : a = f (m + 1) := by
      have := hspec 0 (by simp)
      simpa using this
    rw [extendStateAux]
    cases k with
    | zero =>
      simp only [List.getElem!_cons_zero]
      rw [ha, extendCoord]
    | succ k' =>
      simp only [List.getElem!_cons_succ]
      have hnext : (if m + 1 < j then a else a + extendCoord f j m) =
          extendCoord f j (m + 1) := by
        rw [ha, extendCoord]
      rw [hnext]
      have hspec' : ∀ t, t < rest.length → rest[t]! = f (m + 1 + t + 1) := by
        intro t ht
        have := hspec (t + 1) (by simpa using Nat.succ_lt_succ ht)
        rw [show m + 1 + t + 1 = m + (t + 1) + 1 by omega]
        simpa using this
      have ih := extendStateAux_getD f j (m + 1) k' rest hspec' (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

theorem evalWord_fst_getElem! (D : ℕ) (w : EntryWord) {i : ℕ} (hi : i < D) :
    (evalWord D w).1[i]! = evalFun w (i + 1) := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    simp [evalWord, hi]
  | append_singleton w g ih =>
    rw [(evalWord_append_singleton D w g).1, evalFun_append_singleton]
    have hlen : (evalWord D w).1.length = D := evalWord_fst_length D w
    simpa [extendState, extendCoord] using extendStateAux_getD (evalFun w) g 0 i (evalWord D w).1
      (fun t ht => by simpa using ih (i := t) (by omega)) (by omega)

theorem hD_eq_evalFun {D : ℕ} (hD_pos : 1 ≤ D) (w : EntryWord) :
    hD D w = evalFun w D := by
  unfold hD
  have hlen : (evalWord D w).1.length = D := evalWord_fst_length D w
  have hlast : (evalWord D w).1.getLastD 0 = (evalWord D w).1[D - 1]! := by
    cases h : (evalWord D w).1 with
    | nil => simp [h] at hlen; omega
    | cons x xs =>
      have hlen' : (x :: xs).length = D := by rw [← h, hlen]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp [hlen', List.getElem!_eq_getElem?_getD]
  rw [hlast, evalWord_fst_getElem! D w (by omega), Nat.sub_add_cancel hD_pos]

theorem hD1_eq_evalFun {D : ℕ} (hD_pos : 1 ≤ D) {w : EntryWord}
    (hle : ∀ g ∈ w, g ≤ D) : hD1 D w = evalFun w (D + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp [hD1, evalWord]
  | append_singleton w g ih =>
    have hle' : ∀ x ∈ w, x ≤ D := fun x hx => hle x (List.mem_append_left [g] hx)
    have hg : g ≤ D := hle g (List.mem_append_right w List.mem_cons_self)
    rw [(evalWord_append_singleton D w g).2, ih hle', hD_eq_evalFun hD_pos, evalFun_succ,
      if_neg (by omega)]

theorem hD_pos_of_valid {D : ℕ} {w : EntryWord} (hw : ValidWord D w) : 1 ≤ hD D w := by
  rw [hD_eq_evalFun (validWord_pos_D hw)]
  exact evalFun_pos_of_head hw.1 D

/-! ### Section 3: Equivalence with `NestedChains.h` and Reverse-Macaulay Bound -/

/-- Nested finite sets `A_k = {t < w.length | w[t] ≤ min (k + 1) D}` (0-indexed levels). -/
def wordSets (D : ℕ) (w : EntryWord) (k : ℕ) : Finset ℕ :=
  (Finset.range w.length).filter (fun idx => w.getD idx 0 ≤ min (k + 1) D)

theorem wordSets_mono (D : ℕ) (w : EntryWord) : Monotone (wordSets D w) := by
  intro i j hij idx hidx
  simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hidx ⊢
  exact ⟨hidx.1, hidx.2.trans (min_le_min (by omega) le_rfl)⟩

private theorem ends_lt_length (D : ℕ) (w : EntryWord) (k v : ℕ) (hv : w.length ≤ v) :
    NestedChains.ends (wordSets D w) k v = 0 := by
  cases k with
  | zero =>
    simp only [NestedChains.ends, wordSets, Finset.mem_filter, Finset.mem_range]
    rw [if_neg (by omega)]
  | succ k =>
    simp only [NestedChains.ends, wordSets, Finset.mem_filter, Finset.mem_range]
    rw [if_neg (by omega)]

private theorem wordSets_append_singleton (D : ℕ) (w : EntryWord) (g k : ℕ) :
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

private theorem mem_wordSets_append_lt {D : ℕ} {w : EntryWord} {g k v : ℕ}
    (hv : v < w.length) :
    v ∈ wordSets D (w ++ [g]) k ↔ v ∈ wordSets D w k := by
  rw [wordSets_append_singleton]
  split_ifs <;> simp [Finset.mem_insert, Nat.ne_of_lt hv]

private theorem ends_wordSets_append_lt (D : ℕ) (w : EntryWord) (g k v : ℕ)
    (hv : v < w.length) :
    NestedChains.ends (wordSets D (w ++ [g])) k v = NestedChains.ends (wordSets D w) k v := by
  induction k generalizing v with
  | zero =>
    rw [NestedChains.ends, NestedChains.ends]
    simp only [mem_wordSets_append_lt hv]
  | succ k ih =>
    simp only [NestedChains.ends]
    by_cases hv_mem : v ∈ wordSets D w (k + 1)
    · rw [if_pos ((mem_wordSets_append_lt hv).mpr hv_mem), if_pos hv_mem]
      have hfil : (wordSets D (w ++ [g]) k).filter (· ≤ v) =
          (wordSets D w k).filter (· ≤ v) := by
        rw [wordSets_append_singleton]
        split_ifs
        · rw [Finset.filter_insert, if_neg (by omega)]
        · rfl
      rw [hfil]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_lt : u < w.length := by
        have := (Finset.mem_filter.mp hu).1
        simp only [wordSets, Finset.mem_filter, Finset.mem_range] at this
        exact this.1
      exact ih u hu_lt
    · rw [if_neg (fun h => hv_mem ((mem_wordSets_append_lt hv).mp h)), if_neg hv_mem]

private theorem h_wordSets_append_eq (D : ℕ) (w : EntryWord) (g : ℕ)
    (hg : 1 ≤ g ∧ g ≤ D) (k : ℕ) :
    NestedChains.h (wordSets D (w ++ [g])) k =
      if k = 0 then 1
      else if k ≤ D then
        if k < g then NestedChains.h (wordSets D w) k
        else NestedChains.h (wordSets D w) k + NestedChains.h (wordSets D (w ++ [g])) (k - 1)
      else NestedChains.h (wordSets D w) k + NestedChains.h (wordSets D (w ++ [g])) (k - 1) := by
  cases k with
  | zero => simp [NestedChains.h]
  | succ k =>
    have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [if_neg hk_ne, Nat.add_sub_cancel]
    have hmem_last : w.length ∈ wordSets D (w ++ [g]) k ↔ g ≤ min (k + 1) D := by
      rw [wordSets_append_singleton]
      split_ifs with h
      · simp [h]
      · constructor
        · intro hm
          simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hm
          omega
        · intro h'; exact absurd h' h
    have hlast : NestedChains.ends (wordSets D (w ++ [g])) k w.length =
        if g ≤ min (k + 1) D then NestedChains.h (wordSets D (w ++ [g])) k else 0 := by
      cases k with
      | zero =>
        rw [NestedChains.ends, NestedChains.h]
        by_cases hcond : g ≤ min (0 + 1) D
        · rw [if_pos (hmem_last.mpr hcond), if_pos hcond]
        · rw [if_neg (fun h => hcond (hmem_last.mp h)), if_neg hcond]
      | succ k' =>
        rw [NestedChains.ends]
        by_cases hcond : g ≤ min (k' + 1 + 1) D
        · rw [if_pos (hmem_last.mpr hcond), if_pos hcond]
          have hfil : (wordSets D (w ++ [g]) k').filter (· ≤ w.length) =
              wordSets D (w ++ [g]) k' := by
            refine Finset.filter_true_of_mem fun u hu => ?_
            simp only [wordSets, Finset.mem_filter, Finset.mem_range, List.length_append,
              List.length_cons, List.length_nil] at hu
            omega
          rw [hfil, NestedChains.h]
        · rw [if_neg (fun h => hcond (hmem_last.mp h)), if_neg hcond]
    have hsum_eq : NestedChains.h (wordSets D (w ++ [g])) (k + 1) =
        NestedChains.h (wordSets D w) (k + 1) +
          NestedChains.ends (wordSets D (w ++ [g])) k w.length := by
      rw [NestedChains.h, NestedChains.h, wordSets_append_singleton]
      split_ifs with hcond
      · have hnot : w.length ∉ wordSets D w k := by
          simp only [wordSets, Finset.mem_filter, Finset.mem_range]
          omega
        rw [Finset.sum_insert hnot, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lt : u < w.length := by
          simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hu
          exact hu.1
        exact ends_wordSets_append_lt D w g k u hu_lt
      · rw [hlast, if_neg hcond, Nat.add_zero]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lt : u < w.length := by
          simp only [wordSets, Finset.mem_filter, Finset.mem_range] at hu
          exact hu.1
        exact ends_wordSets_append_lt D w g k u hu_lt
    rw [hsum_eq, hlast]
    by_cases hkD : k + 1 ≤ D
    · rw [if_pos hkD, min_eq_left hkD]
      by_cases hlt : k + 1 < g
      · rw [if_pos hlt, if_neg (by omega), Nat.add_zero]
      · rw [if_neg hlt, if_pos (by omega)]
    · rw [if_neg hkD, min_eq_right (by omega), if_pos hg.2]

/-- `NestedChains.h` on `wordSets D w` agrees identically with `evalFun w k`. -/
theorem h_wordSets_eq_evalFun {D : ℕ} {w : EntryWord} (hw : ∀ g ∈ w, 1 ≤ g ∧ g ≤ D) (k : ℕ) :
    NestedChains.h (wordSets D w) k = evalFun w k := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    cases k with
    | zero => simp [NestedChains.h]
    | succ k => simp [NestedChains.h, wordSets]
  | append_singleton w g ih =>
    have hw' : ∀ x ∈ w, 1 ≤ x ∧ x ≤ D := fun x hx => hw x (List.mem_append_left [g] hx)
    have hg : 1 ≤ g ∧ g ≤ D := hw g (List.mem_append_right w List.mem_cons_self)
    induction k with
    | zero => simp [NestedChains.h]
    | succ k ihk =>
      rw [h_wordSets_append_eq D w g hg (k + 1), Nat.add_sub_cancel, evalFun_succ,
        ih hw' (k + 1), ihk]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hkD : k + 1 ≤ D
      · rw [if_pos hkD]
      · rw [if_neg hkD, if_neg (by omega)]

/-- Exact nested-multichain correspondence for `hD` and `hD1`. -/
theorem h_wordSets_eq {D : ℕ} (hD_pos : 1 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    (∀ k, 1 ≤ k → k ≤ D → NestedChains.h (wordSets D w) k = hD k w) ∧
    NestedChains.h (wordSets D w) (D + 1) = hD1 D w := by
  have hall : ∀ g ∈ w, 1 ≤ g ∧ g ≤ D := hw.2
  refine ⟨fun k hk _ => ?_, ?_⟩
  · rw [h_wordSets_eq_evalFun hall k, hD_eq_evalFun hk]
  · rw [h_wordSets_eq_evalFun hall (D + 1), hD1_eq_evalFun hD_pos (fun g hg => (hall g hg).2)]

/-- Reverse-Macaulay complement lower bound along every coordinate `1 ≤ j ≤ D`:
`Macaulay.Phi j (hD j w) ≤ hD (j + 1) w` (and `Macaulay.Phi D (hD D w) ≤ hD1 D w`). -/
theorem Phi_hD_le_hD1 {D : ℕ} (hD_pos : 1 ≤ D) {w : EntryWord} (hw : ValidWord D w) :
    Macaulay.Phi D (hD D w) ≤ hD1 D w := by
  have hbridge := h_wordSets_eq hD_pos hw
  have hnc := NestedChains.nested_complement (wordSets D w) (wordSets_mono D w) D hD_pos
  rwa [hbridge.1 D hD_pos le_rfl, hbridge.2] at hnc

theorem Phi_evalFun_le_succ {D j : ℕ} (hj : 1 ≤ j) (_hjD : j ≤ D) {w : EntryWord}
    (hw : ValidWord D w) :
    Macaulay.Phi j (evalFun w j) ≤ evalFun w (j + 1) := by
  have hnc := NestedChains.nested_complement (wordSets D w) (wordSets_mono D w) j hj
  rwa [h_wordSets_eq_evalFun hw.2 j, h_wordSets_eq_evalFun hw.2 (j + 1)] at hnc

/-! ### Section 4: Scalar peeling operators `Lmax`, `P_peel` and Identities (1), (5), (6) -/

/-- Alias for `Macaulay.Lmax D x = max {y ≤ x : Φ_{D-1}(y) ≤ x}`. -/
abbrev Lmax (D x : ℕ) : ℕ := Macaulay.Lmax D x

/-- Canonical predecessor operator `P_D(x) = x - L_D(x)`. -/
def P_peel (D x : ℕ) : ℕ := x - Lmax D x

@[simp] theorem P_peel_zero (D : ℕ) : P_peel D 0 = 0 := by
  simp [P_peel, Lmax, Macaulay.Lmax]

theorem P_peel_one {D : ℕ} (hD : 2 ≤ D) : P_peel D 1 = 0 := by
  have h1 : Macaulay.Phi (D - 1) 1 ≤ 1 := by
    have h := Macaulay.Phi_choose (by omega : 1 ≤ D - 1) (D - 1)
    rw [Nat.choose_self, show D - 1 + 1 = D by omega, Nat.choose_self] at h
    exact h.le
  have h2 := Macaulay.le_Lmax hD h1
  have h3 := Macaulay.Lmax_le D 1
  unfold P_peel Lmax
  omega

theorem Lmax_succ_le {D : ℕ} (hD : 2 ≤ D) (x : ℕ) : Lmax D (x + 1) ≤ Lmax D x + 1 := by
  unfold Lmax
  by_contra hlt
  push_neg at hlt
  have h1 : x < Macaulay.Phi (D - 1) (Macaulay.Lmax D x + 1) := by
    by_contra hle
    push_neg at hle
    have := Macaulay.le_Lmax hD hle
    omega
  have h2 : Macaulay.Phi (D - 1) (Macaulay.Lmax D x + 1) <
      Macaulay.Phi (D - 1) (Macaulay.Lmax D (x + 1)) :=
    Macaulay.Phi_strictMono (by omega) hlt
  have h3 : Macaulay.Phi (D - 1) (Macaulay.Lmax D (x + 1)) ≤ x + 1 :=
    Macaulay.Phi_Lmax_le hD (x + 1)
  omega

/-- Monotonicity of `P_D` (`2 ≤ D`). -/
theorem P_peel_mono {D : ℕ} (hD : 2 ≤ D) : Monotone (P_peel D) := by
  refine monotone_nat_of_le_succ fun x => ?_
  have h1 := Lmax_succ_le hD x
  have h2 := Macaulay.Lmax_le D x
  have h3 := Macaulay.Lmax_le D (x + 1)
  unfold P_peel Lmax at *
  omega

/-- Identity (1), scalar peel recurrence: `Φ_D(x) = x + Φ_D(P_D(x))` for `2 ≤ D`. -/
theorem Phi_eq_add_Phi_P_peel {D : ℕ} (hD : 2 ≤ D) (x : ℕ) :
    Macaulay.Phi D x = x + Macaulay.Phi D (P_peel D x) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Macaulay.Phi_zero_right]
  · exact Macaulay.Phi_fixed hD hx

private theorem up_choose_sub_one {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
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

/-- Identity (5): `Φ_j(N_j(k) + 1) = N_{j+1}(k) + k + 1` for `j ≥ 1, k ≥ 1`. -/
theorem Phi_N_add_one {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Macaulay.Phi j (N_binom j k + 1) = N_binom (j + 1) k + k + 1 := by
  rcases lt_or_ge j 2 with hj1 | hj2
  · obtain rfl : j = 1 := by omega
    rw [N_binom_one_left, N_binom_two, Macaulay.Phi_one, Macaulay.up_one]
    have hpas := Nat.choose_succ_succ' (k + 1) 1
    rw [Nat.choose_one_right, show k + 1 + 1 = k + 2 by omega,
      show (1 : ℕ) + 1 = 2 by rfl] at hpas
    rw [show k + 1 + 1 = k + 2 by omega]
    omega
  · have hb1 : Nat.choose (k + j - 1) j < N_binom j k + 1 := by
      rw [N_binom_eq_choose hj]; omega
    have hN_succ := N_binom_succ_n (j := j - 1) (n := k) (by omega)
    rw [show j - 1 + 1 = j by omega] at hN_succ
    have hNm_pos : 2 ≤ N_binom (j - 1) (k + 1) := by
      have hmono := N_binom_mono (j - 1) (by omega : 2 ≤ k + 1)
      rcases lt_or_ge (j - 1) 2 with h2 | h2
      · obtain heq : j - 1 = 1 := by omega
        rw [heq, N_binom_one_left]; omega
      · have hval : N_binom (j - 1) 2 = j := by
          rw [N_binom_eq_choose (by omega), show 2 + (j - 1) - 1 = j by omega,
            ← Nat.choose_symm (by omega : j - 1 ≤ j), show j - (j - 1) = 1 by omega,
            Nat.choose_one_right]
        omega
    have hNk1 : N_binom j (k + 1) = Nat.choose (k + j) j := by
      rw [N_binom_eq_choose hj]; congr 1; omega
    have hb2 : N_binom j k + 1 ≤ Nat.choose (k + j) j := by omega
    have hband := Macaulay.Phi_band hj2 (b := k + j) (x := N_binom j k + 1)
      (by simpa [Nat.add_sub_cancel] using hb1) hb2
    have hdiff : Nat.choose (k + j) j - (N_binom j k + 1) =
        Nat.choose (k + (j - 1)) (j - 1) - 1 := by
      have hNkm : N_binom (j - 1) (k + 1) = Nat.choose (k + (j - 1)) (j - 1) := by
        rw [N_binom_eq_choose (by omega)]; congr 1; omega
      omega
    have hup := up_choose_sub_one (d := j - 1) (k := k) (by omega) hk
    have hpas_top : Nat.choose (k + j + 1) (j + 1) =
        N_binom (j + 1) k + Nat.choose (k + (j - 1) + 1) (j - 1 + 1) := by
      rw [N_binom_eq_choose (by omega : 1 ≤ j + 1), show k + (j + 1) - 1 = k + j by omega,
        show k + (j - 1) + 1 = k + j by omega, show j - 1 + 1 = j by omega,
        Nat.add_comm (Nat.choose (k + j) (j + 1)) (Nat.choose (k + j) j)]
      exact Nat.choose_succ_succ' (k + j) j
    rw [hdiff] at hband
    omega

/-- Identity (6): `P_D(N_D(k) + s) = N_D(k - 1) + s` for `2 ≤ D, 1 ≤ k, s ≤ k`. -/
theorem P_peel_N_add {D k s : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k) (hs : s ≤ k) :
    P_peel D (N_binom D k + s) = N_binom D (k - 1) + s := by
  have hL : Lmax D (N_binom D k + s) = N_binom (D - 1) k := by
    unfold Lmax
    have hE : 1 ≤ D - 1 := by omega
    have heq : D = (D - 1) + 1 := by omega
    conv_lhs => rw [heq]
    apply Macaulay.Lmax_eq_aux hE
    · rw [Phi_N_binom hE k, ← heq]
      omega
    · rw [Phi_N_add_one hE hk, ← heq]
      omega
  have hpas := N_binom_pascal (by omega : 1 ≤ D - 1) hk
  rw [show D - 1 + 1 = D by omega] at hpas
  unfold P_peel
  rw [hL]
  omega

/-- Concrete non-vacuous sanity witnesses for `P_peel`, Identity (5), and Identity (6). -/
theorem scalar_peels_sanity :
    P_peel 3 1 = 0 ∧
    hD 3 [1, 3, 2, 1] = 8 ∧
    hD1 3 [1, 3, 2, 1] = 15 ∧
    Macaulay.Phi 2 (N_binom 2 2 + 1) = N_binom 3 2 + 2 + 1 ∧
    P_peel 3 (N_binom 3 2 + 2) = N_binom 3 1 + 2 := by
  refine ⟨P_peel_one (by omega), by decide, by decide,
    by rw [Phi_N_add_one (by omega) (by omega)],
    by rw [P_peel_N_add (by omega) (by omega) (by omega)]⟩

/-! ### Section 5: Theorem 1a — Canonical `Φ_D`-trajectory criterion and uniqueness -/

theorem evalFun_le_N_binom (w : EntryWord) {i : ℕ} (hi : 1 ≤ i) :
    evalFun w i ≤ N_binom i w.length := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [evalFun_nil, Nat.ne_of_gt hi]
  | append_singleton w g ih =>
    have hlen : (w ++ [g]).length = w.length + 1 := by simp
    rw [hlen]
    induction i, hi using Nat.le_induction with
    | base =>
      rw [evalFun_succ, show (0 : ℕ) + 1 = 1 by rfl]
      split_ifs
      · exact (ih (i := 1) le_rfl).trans (N_binom_mono 1 (by omega))
      · rw [evalFun_zero, N_binom_one_left]
        have h1 : evalFun w 1 ≤ w.length := by
          simpa [N_binom_one_left] using ih (i := 1) le_rfl
        omega
    | succ i hi ihi =>
      rw [evalFun_succ]
      split_ifs
      · exact (ih (i := i + 1) (by omega)).trans (N_binom_mono (i + 1) (by omega))
      · have h1 := ih (i := i + 1) (by omega : 1 ≤ i + 1)
        have hpas := N_binom_succ_n hi (n := w.length)
        omega

theorem hD_le_N_binom {D : ℕ} (hD_pos : 1 ≤ D) (w : EntryWord) :
    hD D w ≤ N_binom D w.length := by
  rw [hD_eq_evalFun hD_pos]
  exact evalFun_le_N_binom w hD_pos

theorem band_le_length {D n : ℕ} (hD_pos : 1 ≤ D) {w : EntryWord}
    (hband : N_binom D (n - 1) < hD D w) : n ≤ w.length := by
  have hcap := hD_le_N_binom hD_pos w
  by_contra hlt
  push_neg at hlt
  have hle := N_binom_mono D (by omega : w.length ≤ n - 1)
  omega

private theorem take_succ_append {w : EntryWord} {t : ℕ} (ht : t < w.length) :
    w.take (t + 1) = w.take t ++ [w[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]

private theorem take_one_of_head {w : EntryWord} (hw : w.head? = some 1) :
    w.take 1 = [1] := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    simp

theorem P_peel_take_le {D : ℕ} (hD2 : 2 ≤ D) {w : EntryWord} (hw : ValidWord D w)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ w.length) :
    P_peel D (hD D (w.take t)) ≤ hD D (w.take (t - 1)) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_gt
  · rw [take_one_of_head hw.1, hD_eq_evalFun (by omega), evalFun_singleton, P_peel_one hD2]
    exact Nat.zero_le _
  · have ht_sub : t - 1 < w.length := by omega
    have htake : w.take t = w.take (t - 1) ++ [w[t - 1]] := by
      have ht := take_succ_append ht_sub
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at ht
    have hw_take : ValidWord D (w.take t) := validWord_take hw ht1
    have hg : w[t - 1] ≤ D := (hw.2 (w[t - 1]) (List.getElem_mem ht_sub)).2
    have hsum : hD D (w.take t) = hD D (w.take (t - 1)) + evalFun (w.take t) (D - 1) := by
      rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)]
      conv_lhs => rw [htake, show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
        ← htake, show (D - 1) + 1 = D by omega]
    have hphi : Macaulay.Phi (D - 1) (evalFun (w.take t) (D - 1)) ≤ hD D (w.take t) := by
      have h1 := Phi_evalFun_le_succ (D := D) (j := D - 1) (by omega) (by omega) hw_take
      rw [show D - 1 + 1 = D by omega, ← hD_eq_evalFun (by omega : 1 ≤ D)] at h1
      exact h1
    have hL : evalFun (w.take t) (D - 1) ≤ Lmax D (hD D (w.take t)) :=
      Macaulay.le_Lmax hD2 hphi
    unfold P_peel
    omega

theorem iterate_P_peel_eq_zero {D : ℕ} (hD : 2 ≤ D) :
    ∀ n x : ℕ, x ≤ N_binom D n → (P_peel D)^[n] x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp at hx
    simpa using hx
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    apply ih
    have h1 := P_peel_mono hD hx
    have h2 := P_peel_N_add hD (k := n + 1) (s := 0) (by omega) (Nat.zero_le _)
    simp only [Nat.add_zero, Nat.add_sub_cancel] at h2
    omega

theorem Phi_eq_sum_iterate_P_peel {D : ℕ} (hD : 2 ≤ D) :
    ∀ n x : ℕ, x ≤ N_binom D n →
      Macaulay.Phi D x = ∑ r ∈ Finset.range n, (P_peel D)^[r] x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [N_binom_zero_right, Nat.le_zero] at hx
    subst hx
    simp [Macaulay.Phi_zero_right]
  | succ n ih =>
    intro x hx
    have hp_le : P_peel D x ≤ N_binom D n := by
      have h1 := P_peel_mono hD hx
      have h2 := P_peel_N_add hD (k := n + 1) (s := 0) (by omega) (Nat.zero_le _)
      simp only [Nat.add_zero, Nat.add_sub_cancel] at h2
      omega
    rw [Phi_eq_add_Phi_P_peel hD x, ih (P_peel D x) hp_le, Finset.sum_range_succ']
    simp [Nat.add_comm]

theorem hD1_eq_sum_take {D : ℕ} (_hD_pos : 1 ≤ D) (w : EntryWord) :
    hD1 D w = ∑ t ∈ Finset.Icc 1 w.length, hD D (w.take t) := by
  induction w using List.reverseRecOn with
  | nil => simp [hD1, evalWord]
  | append_singleton w g ih =>
    rw [(evalWord_append_singleton D w g).2, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hIcc : Finset.Icc 1 (w.length + 1) =
        insert (w.length + 1) (Finset.Icc 1 w.length) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : w.length + 1 ∉ Finset.Icc 1 w.length := by simp
    rw [hIcc, Finset.sum_insert hnot, Nat.add_comm]
    congr 1
    · rw [show w.length + 1 = (w ++ [g]).length by simp, List.take_length]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le : t ≤ w.length := (Finset.mem_Icc.mp ht).2
      rw [List.take_append_of_le_length ht_le]

/-- **Theorem 1a (Canonical `Φ_D`-Trajectory Criterion):**
For `2 ≤ D` and normalized `w` in band `n = band D (hD D w)`, `hD1 D w = Macaulay.Phi D (hD D w)`
if and only if `w.length = n` and every prefix satisfies
`hD D (w.take (t - 1)) = P_peel D (hD D (w.take t))`. -/
theorem evalWord_eq_Phi_iff_canonical {D : ℕ} (hD2 : 2 ≤ D) {w : EntryWord}
    (hw : ValidWord D w) :
    hD1 D w = Macaulay.Phi D (hD D w) ↔
      w.length = band D (hD D w) ∧
        ∀ t ∈ Finset.Icc 1 (band D (hD D w)),
          hD D (w.take (t - 1)) = P_peel D (hD D (w.take t)) := by
  set x := hD D w
  set n := band D x
  have hx_pos : 0 < x := hD_pos_of_valid hw
  obtain ⟨hb1, hb2⟩ := band_spec (by omega : 1 ≤ D) hx_pos
  have hn_pos : 1 ≤ n := band_pos (by omega : 1 ≤ D) hx_pos
  have hm_ge : n ≤ w.length := band_le_length (by omega : 1 ≤ D) hb1
  have hphi_sum : Macaulay.Phi D x = ∑ r ∈ Finset.range n, (P_peel D)^[r] x :=
    Phi_eq_sum_iterate_P_peel hD2 n x hb2
  have hpeel_dom : ∀ r < n, (P_peel D)^[r] x ≤ hD D (w.take (w.length - r)) := by
    intro r hr
    induction r with
    | zero => simp [x]
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have hstep := P_peel_take_le hD2 hw (t := w.length - r) (by omega) (by omega)
      have hsub : w.length - r - 1 = w.length - (r + 1) := by omega
      rw [hsub] at hstep
      exact (P_peel_mono hD2 (ih (by omega))).trans hstep
  have hsum_tail : ∑ r ∈ Finset.range n, hD D (w.take (w.length - r)) =
      ∑ t ∈ Finset.Icc (w.length - n + 1) w.length, hD D (w.take t) := by
    have hmap : Finset.Icc (w.length - n + 1) w.length =
        (Finset.range n).image (fun r => w.length - r) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨ht1, ht2⟩
        exact ⟨w.length - t, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        omega
    rw [hmap, Finset.sum_image]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab
    omega
  have hIcc_split : Finset.Icc 1 w.length =
      Finset.Icc 1 (w.length - n) ∪ Finset.Icc (w.length - n + 1) w.length := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (w.length - n))
      (Finset.Icc (w.length - n + 1) w.length) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  have hsum_full : hD1 D w =
      (∑ t ∈ Finset.Icc 1 (w.length - n), hD D (w.take t)) +
        ∑ r ∈ Finset.range n, hD D (w.take (w.length - r)) := by
    rw [hD1_eq_sum_take (by omega : 1 ≤ D) w, hIcc_split,
      Finset.sum_union hIcc_disj, hsum_tail]
  constructor
  · intro heq
    have hm_eq : w.length = n := by
      by_contra hne
      have hlt : 1 ≤ w.length - n := by omega
      have h1_mem : 1 ∈ Finset.Icc 1 (w.length - n) := Finset.mem_Icc.mpr ⟨le_rfl, hlt⟩
      have h1_pos : 1 ≤ hD D (w.take 1) := by
        rw [take_one_of_head hw.1, hD_eq_evalFun (by omega), evalFun_singleton]
      have hhead_pos : 1 ≤ ∑ t ∈ Finset.Icc 1 (w.length - n), hD D (w.take t) :=
        h1_pos.trans (Finset.single_le_sum (f := fun t => hD D (w.take t))
          (fun _ _ => Nat.zero_le _) h1_mem)
      have htail_le : Macaulay.Phi D x ≤ ∑ r ∈ Finset.range n, hD D (w.take (w.length - r)) := by
        rw [hphi_sum]
        exact Finset.sum_le_sum fun r hr => hpeel_dom r (Finset.mem_range.mp hr)
      omega
    refine ⟨hm_eq, fun t ht => ?_⟩
    have htail_eq : ∑ r ∈ Finset.range n, hD D (w.take (n - r)) =
        ∑ r ∈ Finset.range n, (P_peel D)^[r] x := by
      rw [hm_eq, Nat.sub_self] at hsum_full
      simp at hsum_full
      omega
    have hall_eq : ∀ r ∈ Finset.range n,
        hD D (w.take (n - r)) = (P_peel D)^[r] x := by
      intro r hr
      by_contra hne
      have hlt_r : (P_peel D)^[r] x < hD D (w.take (n - r)) := by
        have := hpeel_dom r (Finset.mem_range.mp hr)
        rw [hm_eq] at this
        omega
      have hsum_lt : ∑ i ∈ Finset.range n, (P_peel D)^[i] x <
          ∑ i ∈ Finset.range n, hD D (w.take (n - i)) := by
        refine Finset.sum_lt_sum (fun i hi => ?_) ⟨r, hr, hlt_r⟩
        have := hpeel_dom i (Finset.mem_range.mp hi)
        rwa [hm_eq] at this
      omega
    rw [Finset.mem_Icc] at ht
    obtain ⟨ht1, htn⟩ := ht
    have hr : n - t ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hcur := hall_eq (n - t) hr
    rw [show n - (n - t) = t by omega] at hcur
    rcases eq_or_lt_of_le ht1 with rfl | ht_gt
    · rw [Nat.sub_self, List.take_zero]
      have h0 : hD D [] = 0 := by rw [hD_eq_evalFun (by omega), evalFun_nil, if_neg (by omega)]
      rw [h0, take_one_of_head hw.1, hD_eq_evalFun (by omega), evalFun_singleton, P_peel_one hD2]
    · have hr1 : n - (t - 1) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hprev := hall_eq (n - (t - 1)) hr1
      rw [show n - (n - (t - 1)) = t - 1 by omega,
        show n - (t - 1) = (n - t) + 1 by omega, Function.iterate_succ_apply'] at hprev
      rw [hprev, ← hcur]
  · rintro ⟨hm_eq, hcan⟩
    have hall_eq : ∀ r, r ≤ n → hD D (w.take (n - r)) = (P_peel D)^[r] x := by
      intro r
      induction r with
      | zero => intro _; simp [x, ← hm_eq]
      | succ r ih =>
        intro hr
        have hprev := hcan (n - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [show n - r - 1 = n - (r + 1) by omega] at hprev
        rw [hprev, ih (by omega), Function.iterate_succ_apply']
    have hm0 : w.length - n = 0 := by omega
    rw [hsum_full, hm0, hm_eq]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, Nat.zero_add,
      hphi_sum]
    exact Finset.sum_congr rfl fun r hr => hall_eq r (Finset.mem_range.mp hr).le

theorem evalFun_append_strictAnti {D : ℕ} {w : EntryWord} (hw : w.head? = some 1)
    {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (h12 : j₁ < j₂) (hj2 : j₂ ≤ D) :
    evalFun (w ++ [j₂]) D < evalFun (w ++ [j₁]) D := by
  have hstep : ∀ k, j₁ ≤ k → evalFun (w ++ [j₂]) k < evalFun (w ++ [j₁]) k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨j', rfl⟩ : ∃ j', j₁ = j' + 1 := ⟨j₁ - 1, by omega⟩
      rw [evalFun_succ, evalFun_succ, if_pos h12, if_neg (by omega)]
      have hpos : 1 ≤ evalFun (w ++ [j' + 1]) j' :=
        (evalFun_pos_of_head hw j').trans (evalFun_mono_append w (j' + 1) j')
      omega
    | succ k hk ih =>
      rw [evalFun_succ, evalFun_succ]
      have hpos : 1 ≤ evalFun (w ++ [j₁]) k :=
        (evalFun_pos_of_head hw k).trans (evalFun_mono_append w j₁ k)
      split_ifs <;> omega
  exact hstep D (h12.le.trans hj2)

/-- **Theorem 1a (Uniqueness of Exact Normalized Word):**
At most one normalized entry-level word achieves `Φ_D(x)` in dimension `D ≥ 2`. -/
theorem canonical_word_unique {D : ℕ} (hD2 : 2 ≤ D) {w₁ w₂ : EntryWord}
    (hw₁ : ValidWord D w₁) (hw₂ : ValidWord D w₂)
    (hx : hD D w₁ = hD D w₂)
    (heq₁ : hD1 D w₁ = Macaulay.Phi D (hD D w₁))
    (heq₂ : hD1 D w₂ = Macaulay.Phi D (hD D w₂)) : w₁ = w₂ := by
  obtain ⟨hlen₁, hcan₁⟩ := (evalWord_eq_Phi_iff_canonical hD2 hw₁).mp heq₁
  obtain ⟨hlen₂, hcan₂⟩ := (evalWord_eq_Phi_iff_canonical hD2 hw₂).mp heq₂
  set x := hD D w₁
  set n := band D x
  have hn_pos : 1 ≤ n := band_pos (by omega : 1 ≤ D) (hD_pos_of_valid hw₁)
  have hband_eq : band D (hD D w₂) = n := by rw [← hx]
  rw [hband_eq] at hlen₂ hcan₂
  have hpeel₁ : ∀ r, r ≤ n → hD D (w₁.take (n - r)) = (P_peel D)^[r] x := by
    intro r
    induction r with
    | zero => intro _; simp [x, ← hlen₁]
    | succ r ih =>
      intro hr
      have hprev := hcan₁ (n - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show n - r - 1 = n - (r + 1) by omega] at hprev
      rw [hprev, ih (by omega), Function.iterate_succ_apply']
  have hpeel₂ : ∀ r, r ≤ n → hD D (w₂.take (n - r)) = (P_peel D)^[r] x := by
    intro r
    induction r with
    | zero => intro _; simp [x, ← hx, ← hlen₂]
    | succ r ih =>
      intro hr
      have hprev := hcan₂ (n - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show n - r - 1 = n - (r + 1) by omega] at hprev
      rw [hprev, ih (by omega), Function.iterate_succ_apply']
  have hpref_eq : ∀ t, t ≤ n → w₁.take t = w₂.take t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [take_one_of_head hw₁.1, take_one_of_head hw₂.1]
      · have hu := ih (by omega)
        have hlt₁ : t < w₁.length := by omega
        have hlt₂ : t < w₂.length := by omega
        rw [take_succ_append hlt₁, take_succ_append hlt₂, hu]
        have heq_t : hD D (w₂.take t ++ [w₁[t]]) = hD D (w₂.take t ++ [w₂[t]]) := by
          have h1 := hpeel₁ (n - (t + 1)) (by omega)
          have h2 := hpeel₂ (n - (t + 1)) (by omega)
          rw [show n - (n - (t + 1)) = t + 1 by omega, take_succ_append hlt₁, hu] at h1
          rw [show n - (n - (t + 1)) = t + 1 by omega, take_succ_append hlt₂] at h2
          omega
        have hj₁ := hw₁.2 w₁[t] (List.getElem_mem hlt₁)
        have hj₂ := hw₂.2 w₂[t] (List.getElem_mem hlt₂)
        have hhead : (w₂.take t).head? = some 1 := (validWord_take hw₂ ht_pos).1
        rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)] at heq_t
        rcases lt_trichotomy w₁[t] w₂[t] with hlt | heq | hgt
        · have := evalFun_append_strictAnti hhead hj₁.1 hlt hj₂.2
          omega
        · rw [heq]
        · have := evalFun_append_strictAnti hhead hj₂.1 hgt hj₁.2
          omega
  have hfull := hpref_eq n le_rfl
  rw [← hlen₁, List.take_length, hlen₁, ← hlen₂, List.take_length] at hfull
  exact hfull

/-! ### Section 6: Theorem 2a — `E_3` characterization and `D = 3..10` suffix-matching rule -/

/-- Predicate expressing that `x` attains exact equality `F_D^{nest}(x) = Φ_D(x)`. -/
def isExact (D x : ℕ) : Prop :=
  ∃ w : EntryWord, ValidWord D w ∧ hD D w = x ∧ hD1 D w = Macaulay.Phi D x

/-- Exact complement set `c = N_3(n) - x` in band `n` for `D = 3`. -/
def e3Complements (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅
  else if n = 1 then {0}
  else {0} ∪ ((Finset.Icc 1 (n - 1)).image (fun k => N_binom 2 k)) ∪
    ((Finset.Icc 2 (n - 1)).image (fun k => N_binom 2 k + 1)) ∪ {N_binom 2 n - 1}

theorem mem_e3Complements_lt {n c : ℕ} (hn : 1 ≤ n) (hc : c ∈ e3Complements n) :
    c < N_binom 2 n := by
  unfold e3Complements at hc
  rw [if_neg (by omega)] at hc
  split_ifs at hc with hn1
  · subst hn1
    simp only [Finset.mem_singleton] at hc
    subst hc; decide
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at hc
    rcases hc with ((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl
    · exact N_binom_pos hn
    · exact (N_binom_strictMono (by omega : 1 ≤ 2)) (by omega)
    · have h1 : N_binom 2 k + 1 < N_binom 2 (k + 1) := by
        have hp := N_binom_succ_n (j := 1) (n := k) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
        omega
      have h2 := (N_binom_strictMono (by omega : 1 ≤ 2)).monotone (by omega : k + 1 ≤ n)
      omega
    · have hpos := N_binom_pos hn (j := 2)
      omega

theorem card_e3Complements {n : ℕ} (hn : 1 ≤ n) : (e3Complements n).card = 2 * n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [e3Complements]
  · unfold e3Complements
    rw [if_neg (by omega), if_neg (by omega)]
    have hinj : Set.InjOn (fun k => N_binom 2 k) (Finset.Icc 1 (n - 1)) :=
      fun a _ b _ hab => (N_binom_strictMono (by omega : 1 ≤ 2)).injective hab
    have hinj2 : Set.InjOn (fun k => N_binom 2 k + 1) (Finset.Icc 2 (n - 1)) := by
      intro a _ b _ hab
      dsimp only at hab
      exact (N_binom_strictMono (by omega : 1 ≤ 2)).injective (by omega)
    have hd1 : Disjoint ({0} : Finset ℕ) ((Finset.Icc 1 (n - 1)).image (fun k => N_binom 2 k)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨k, hk, h0⟩
      rw [Finset.mem_Icc] at hk
      have := N_binom_pos hk.1 (j := 2)
      omega
    have hd2 : Disjoint ({0} ∪ (Finset.Icc 1 (n - 1)).image (fun k => N_binom 2 k))
        ((Finset.Icc 2 (n - 1)).image (fun k => N_binom 2 k + 1)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Icc] at hy1 hy2
      obtain ⟨k₂, hk₂, rfl⟩ := hy2
      rcases hy1 with h0 | ⟨k₁, hk₁, hk_eq⟩
      · omega
      · rcases le_or_gt k₁ k₂ with hle | hgt
        · have := (N_binom_strictMono (by omega : 1 ≤ 2)).monotone hle
          omega
        · have hsucc := N_binom_succ_n (j := 1) (n := k₂) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hsucc
          have := (N_binom_strictMono (by omega : 1 ≤ 2)).monotone (by omega : k₂ + 1 ≤ k₁)
          omega
    have hd3 : Disjoint ({0} ∪ (Finset.Icc 1 (n - 1)).image (fun k => N_binom 2 k) ∪
        (Finset.Icc 2 (n - 1)).image (fun k => N_binom 2 k + 1)) {N_binom 2 n - 1} := by
      rw [Finset.disjoint_singleton_right]
      intro hy
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at hy
      have hsucc := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hsucc
      have hpos2 : 3 ≤ N_binom 2 2 := by decide
      have hge3 : 3 ≤ N_binom 2 n :=
        hpos2.trans ((N_binom_strictMono (by omega : 1 ≤ 2)).monotone hn2)
      rcases hy with (h0 | ⟨k, hk, hk_eq⟩) | ⟨k, hk, hk_eq⟩
      · omega
      · have := (N_binom_strictMono (by omega : 1 ≤ 2)).monotone hk.2
        omega
      · have := (N_binom_strictMono (by omega : 1 ≤ 2)).monotone hk.2
        omega
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_singleton, Finset.card_singleton,
      Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn hinj2,
      Nat.card_Icc, Nat.card_Icc]
    omega

theorem evalFun_replicate_one (m i : ℕ) (hi : 1 ≤ i) :
    evalFun (List.replicate m 1) i = N_binom i m := by
  induction m generalizing i with
  | zero => simp [evalFun_nil, Nat.ne_of_gt hi]
  | succ m ih =>
    rw [List.replicate_succ']
    induction i, hi using Nat.le_induction with
    | base =>
      rw [evalFun_succ, if_neg (by omega), evalFun_zero, ih 1 le_rfl,
        N_binom_one_left, N_binom_one_left]
    | succ i hi ihi =>
      rw [evalFun_succ, if_neg (by omega), ih (i + 1) (by omega), ihi, N_binom_succ_n hi]

theorem evalFun_singleTwo {a : ℕ} (_ha : 1 ≤ a) (b : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    evalFun (List.replicate a 1 ++ [2] ++ List.replicate b 1) i + N_binom (i - 1) (b + 1) =
      N_binom i (a + 1 + b) := by
  induction b generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
    induction i, hi using Nat.le_induction with
    | base =>
      rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one a 1 le_rfl,
        Nat.sub_self, N_binom_zero_left le_rfl, N_binom_one_left, N_binom_one_left]
    | succ i hi ihi =>
      rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one a (i + 1) (by omega),
        Nat.add_sub_cancel, N_binom_succ_n hi, N_binom_one_right]
      simp only [Nat.zero_add] at ihi ⊢
      have h1 : N_binom (i - 1) 1 = 1 := N_binom_one_right (i - 1)
      omega
  | succ b ihb =>
    rw [List.replicate_succ', ← List.append_assoc]
    induction i, hi using Nat.le_induction with
    | base =>
      rw [evalFun_succ, if_neg (by omega), evalFun_zero, Nat.sub_self, N_binom_zero_left (by omega),
        N_binom_one_left, show (0 : ℕ) + 1 = 1 by rfl]
      have h1 := ihb (i := 1) le_rfl
      rw [Nat.sub_self, N_binom_zero_left (by omega), N_binom_one_left] at h1
      omega
    | succ i hi ihi =>
      rw [evalFun_succ, if_neg (by omega), Nat.add_sub_cancel]
      have h1 := ihb (i := i + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1
      have hpas : N_binom (i + 1) (a + 1 + (b + 1)) =
          N_binom (i + 1) (a + 1 + b) + N_binom i (a + 1 + (b + 1)) := by
        simpa [Nat.add_assoc] using N_binom_succ_n hi (n := a + 1 + b)
      have hpas2 : N_binom i (b + 1 + 1) = N_binom i (b + 1) + N_binom (i - 1) (b + 1 + 1) := by
        rcases eq_or_lt_of_le hi with rfl | hi2
        · rw [N_binom_one_left, N_binom_one_left, N_binom_zero_left (by omega)]
        · have := N_binom_succ_n (by omega : 1 ≤ i - 1) (n := b + 1)
          rwa [show i - 1 + 1 = i by omega] at this
      omega

theorem evalFun_twoTwosEnd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let w := List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]
    evalFun w 1 = a + b - 1 ∧
    evalFun w 2 + (b + 2) = N_binom 2 (a + b + 1) ∧
    evalFun w 3 + (N_binom 2 (b + 1) + 1) = N_binom 3 (a + b + 1) ∧
    evalFun w 4 + (N_binom 3 (b + 1) + 1) = N_binom 4 (a + b + 1) := by
  intro w
  let u := List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1
  have hw : w = u ++ [2] := rfl
  have hu1 : evalFun u 1 = a + b - 1 := by
    have h := evalFun_singleTwo ha (b - 1) (i := 1) le_rfl
    rw [Nat.sub_self, N_binom_zero_left (by omega), N_binom_one_left] at h
    change evalFun u 1 + 1 = a + 1 + (b - 1) at h
    omega
  have hu2 : evalFun u 2 + b = N_binom 2 (a + b) := by
    have h := evalFun_singleTwo ha (b - 1) (i := 2) (by omega)
    rw [show (2 : ℕ) - 1 = 1 by rfl, N_binom_one_left, show b - 1 + 1 = b by omega,
      show a + 1 + (b - 1) = a + b by omega] at h
    exact h
  have hu3 : evalFun u 3 + N_binom 2 b = N_binom 3 (a + b) := by
    have h := evalFun_singleTwo ha (b - 1) (i := 3) (by omega)
    rw [show (3 : ℕ) - 1 = 2 by rfl, show b - 1 + 1 = b by omega,
      show a + 1 + (b - 1) = a + b by omega] at h
    exact h
  have hu4 : evalFun u 4 + N_binom 3 b = N_binom 4 (a + b) := by
    have h := evalFun_singleTwo ha (b - 1) (i := 4) (by omega)
    rw [show (4 : ℕ) - 1 = 3 by rfl, show b - 1 + 1 = b by omega,
      show a + 1 + (b - 1) = a + b by omega] at h
    exact h
  have hw1 : evalFun w 1 = a + b - 1 := by
    rw [hw, evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
    exact hu1
  have hw2 : evalFun w 2 + (b + 2) = N_binom 2 (a + b + 1) := by
    rw [hw, evalFun_succ, if_neg (by omega), ← hw, hw1, show (1 : ℕ) + 1 = 2 by rfl]
    have hp := N_binom_succ_n (j := 1) (n := a + b) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
    omega
  have hw3 : evalFun w 3 + (N_binom 2 (b + 1) + 1) = N_binom 3 (a + b + 1) := by
    rw [hw, evalFun_succ, if_neg (by omega), ← hw, show (2 : ℕ) + 1 = 3 by rfl]
    have hp1 := N_binom_succ_n (j := 2) (n := a + b) (by omega)
    have hp2 := N_binom_succ_n (j := 1) (n := b) le_rfl
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp1
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    omega
  have hw4 : evalFun w 4 + (N_binom 3 (b + 1) + 1) = N_binom 4 (a + b + 1) := by
    rw [hw, evalFun_succ, if_neg (by omega), ← hw, show (3 : ℕ) + 1 = 4 by rfl]
    have hp1 := N_binom_succ_n (j := 3) (n := a + b) (by omega)
    have hp2 := N_binom_succ_n (j := 2) (n := b) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp1
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp2
    omega
  exact ⟨hw1, hw2, hw3, hw4⟩

theorem evalFun_initThree (m : ℕ) :
    let w := [1, 3] ++ List.replicate m 1
    evalFun w 1 = m + 1 ∧
    evalFun w 2 = N_binom 2 (m + 1) ∧
    evalFun w 3 = N_binom 3 (m + 1) + 1 ∧
    evalFun w 4 = N_binom 4 (m + 1) + m + 2 := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add, N_binom_one_right]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ m ih =>
    intro w
    have hw : w = ([1, 3] ++ List.replicate m 1) ++ [1] := by
      simp [w, List.replicate_succ']
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    have h1 : evalFun w 1 = m + 2 := by
      rw [hw, evalFun_succ, if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl]
      omega
    have h2 : evalFun w 2 = N_binom 2 (m + 2) := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h1, show (1 : ℕ) + 1 = 2 by rfl]
      have hp := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    have h3 : evalFun w 3 = N_binom 3 (m + 2) + 1 := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h2, show (2 : ℕ) + 1 = 3 by rfl]
      have hp := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    have h4 : evalFun w 4 = N_binom 4 (m + 2) + (m + 1) + 2 := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h3, show (3 : ℕ) + 1 = 4 by rfl]
      have hp := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
      rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    exact ⟨h1, h2, h3, h4⟩

theorem Phi_2_T_sub {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    Macaulay.Phi 2 (N_binom 2 m - r) = N_binom 3 m - N_binom 2 r := by
  have hp : N_binom 2 m = N_binom 2 (m - 1) + m := by
    have := N_binom_pascal (j := 1) (n := m) le_rfl hm
    rwa [N_binom_one_left] at this
  have h1 : Nat.choose (m + 1 - 1) 2 < N_binom 2 m - r := by
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, ← N_binom_two (m - 1)]
    omega
  have h2 : N_binom 2 m - r ≤ Nat.choose (m + 1) 2 := by
    rw [← N_binom_two m]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 2) le_rfl (b := m + 1) (x := N_binom 2 m - r)
    (by simpa [Nat.add_sub_cancel] using h1) h2
  rw [← N_binom_two m, Nat.sub_sub_self (by omega), Macaulay.up_one,
    ← N_binom_two r, show m + 1 + 1 = m + 3 - 1 by omega,
    ← N_binom_eq_choose (by omega : 1 ≤ 3) m] at hb
  omega

theorem Phi_3_sub_Tk {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    Macaulay.Phi 3 (N_binom 3 n - N_binom 2 k) = N_binom 4 n - N_binom 3 k := by
  have hlt : N_binom 2 k < N_binom 2 n := N_binom_strictMono (by omega : 1 ≤ 2) hkn
  have hp : N_binom 3 n = N_binom 3 (n - 1) + N_binom 2 n :=
    N_binom_pascal (by omega) (by omega)
  have hle4 : N_binom 3 k ≤ N_binom 4 n := by
    have h1 := N_binom_mono 3 hkn.le
    have h2 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at h2
    omega
  have h1 : Nat.choose (n + 2 - 1) 3 < N_binom 3 n - N_binom 2 k := by
    rw [show n + 2 - 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
    omega
  have h2 : N_binom 3 n - N_binom 2 k ≤ Nat.choose (n + 2) 3 := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 3) (by omega) (b := n + 2)
    (x := N_binom 3 n - N_binom 2 k) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 2) 3 - (N_binom 3 n - N_binom 2 k) = N_binom 2 k := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
    omega
  have hch4 : Nat.choose (n + 2 + 1) (3 + 1) = N_binom 4 n := by
    rw [N_binom_eq_choose (by omega : 1 ≤ 4), show n + 2 + 1 = n + 4 - 1 by omega,
      show (3 : ℕ) + 1 = 4 by rfl]
  rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, N_binom_two k, Macaulay.up_choose (by omega) (k + 1),
    show k + 1 + 1 = k + 3 - 1 by omega, show (2 : ℕ) + 1 = 3 by rfl,
    ← N_binom_eq_choose (by omega : 1 ≤ 3) k, hch4,
    show (k + 1).choose 2 = N_binom 2 k from (N_binom_two k).symm] at hb
  exact Nat.eq_sub_of_add_eq hb

theorem Phi_3_sub_Tk_add_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    Macaulay.Phi 3 (N_binom 3 n - (N_binom 2 k + 1)) = N_binom 4 n - (N_binom 3 k + 1) := by
  have hlt : N_binom 2 k + 1 < N_binom 2 n := by
    have hsucc := N_binom_succ_n (j := 1) (n := k) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hsucc
    have hm := (N_binom_strictMono (by omega : 1 ≤ 2)).monotone (by omega : k + 1 ≤ n)
    omega
  have hp : N_binom 3 n = N_binom 3 (n - 1) + N_binom 2 n :=
    N_binom_pascal (by omega) (by omega)
  have hle4 : N_binom 3 k + 1 ≤ N_binom 4 n := by
    have h1 := N_binom_mono 3 (by omega : k + 1 ≤ n)
    have hp3 := N_binom_pascal (j := 2) (n := k + 1) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
    have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
    have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    omega
  have h1 : Nat.choose (n + 2 - 1) 3 < N_binom 3 n - (N_binom 2 k + 1) := by
    rw [show n + 2 - 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
    omega
  have h2 : N_binom 3 n - (N_binom 2 k + 1) ≤ Nat.choose (n + 2) 3 := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 3) (by omega) (b := n + 2)
    (x := N_binom 3 n - (N_binom 2 k + 1)) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 2) 3 - (N_binom 3 n - (N_binom 2 k + 1)) =
      Nat.choose (k + 1) 2 + 1 := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n, ← N_binom_two]
    omega
  have hup : Macaulay.up 2 (Nat.choose (k + 1) 2 + 1) = N_binom 3 k + 1 := by
    have hlt1 : (1 : ℕ) < Nat.choose (k + 1) 1 := by rw [Nat.choose_one_right]; omega
    rw [Macaulay.up_split (D := 1) (a := k + 1) (r := 1) hlt1, Macaulay.up_one,
      show (1 + 1 : ℕ) = 2 by rfl, show k + 1 + 1 = k + 3 - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ 3) k]
    rfl
  rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hup, show n + 2 + 1 = n + 4 - 1 by omega,
    show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) n] at hb
  omega

theorem Phi_3_sub_Tn_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Macaulay.Phi 3 (N_binom 3 n - (N_binom 2 n - 1)) = N_binom 4 n - (N_binom 3 n - n) := by
  have hp : N_binom 3 n = N_binom 3 (n - 1) + N_binom 2 n := N_binom_pascal (by omega) (by omega)
  have hpos := N_binom_pos (by omega : 1 ≤ n) (j := 2)
  have hle4 : N_binom 3 n - n ≤ N_binom 4 n := by
    have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    omega
  have h1 : Nat.choose (n + 2 - 1) 3 < N_binom 3 n - (N_binom 2 n - 1) := by
    rw [show n + 2 - 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
    omega
  have h2 : N_binom 3 n - (N_binom 2 n - 1) ≤ Nat.choose (n + 2) 3 := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 3) (by omega) (b := n + 2)
    (x := N_binom 3 n - (N_binom 2 n - 1)) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 2) 3 - (N_binom 3 n - (N_binom 2 n - 1)) =
      Nat.choose ((n - 1) + 2) 2 - 1 := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n,
      show n - 1 + 2 = n + 1 by omega, ← N_binom_two n]
    omega
  have hup := up_choose_sub_one (d := 2) (k := n - 1) (by omega) (by omega)
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 + 1 = n + 3 - 1 by omega,
    show (2 : ℕ) + 1 = 3 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 3) n] at hup
  rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show n + 2 + 1 = n + 4 - 1 by omega,
    show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) n] at hb
  omega

/-- Canonical `D = 3` word shape. -/
private def IsCanonE3Word (w : EntryWord) : Prop :=
  (1 ≤ w.length ∧ w = List.replicate w.length 1) ∨
  (∃ a b, 1 ≤ a ∧ a + 1 + b = w.length ∧ w = List.replicate a 1 ++ [2] ++ List.replicate b 1) ∨
  (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 1 = w.length ∧
    w = List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ∨
  (2 ≤ w.length ∧ w = [1, 3] ++ List.replicate (w.length - 2) 1)

private theorem isCanonE3Word_valid {w : EntryWord} (hw : IsCanonE3Word w) : ValidWord 3 w := by
  rcases hw with ⟨hl, hw_eq⟩ | ⟨a, b, ha, -, rfl⟩ | ⟨a, b, ha, -, -, rfl⟩ | ⟨hl, hw_eq⟩
  · obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
    rw [hw_eq, hm]
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    rw [List.mem_replicate] at hg
    omega
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hg
    rcases hg with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩ <;> omega
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hg
    rcases hg with ((⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩) | rfl <;> omega
  · rw [hw_eq]
    refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hg
    rcases hg with (rfl | rfl) | ⟨-, rfl⟩ <;> omega

private theorem isCanonE3Word_step {u : EntryWord} (hu : IsCanonE3Word u) {g : ℕ}
    (hg : 1 ≤ g ∧ g ≤ 3) (hstep : hD 3 (u ++ [g]) < Macaulay.Phi 2 (hD 2 (u ++ [g]) + 1)) :
    IsCanonE3Word (u ++ [g]) := by
  have hvu : ValidWord 3 u := isCanonE3Word_valid hu
  have hw_v : ValidWord 3 (u ++ [g]) := by
    cases u with
    | nil => simp [ValidWord] at hvu
    | cons a rest =>
      refine ⟨by simpa using hvu.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hvu.2 x hx'
      · rw [List.mem_singleton.mp hx']; exact hg
  rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)] at hstep
  have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases hu with ⟨hul, hu_eq⟩ | ⟨a, b, ha, hlen, hu_eq⟩ | ⟨a, b, ha, hb, hlen, hu_eq⟩ |
      ⟨hul, hu_eq⟩
  · -- Shape 1: u = [1]^t
    rw [hu_eq] at hstep ⊢
    generalize u.length = t at hul hstep ⊢
    rcases hg_cases with rfl | rfl | rfl
    · left
      refine ⟨by simp, ?_⟩
      simp [List.replicate_succ']
    · right; left
      exact ⟨t, 0, hul, by simp, by simp⟩
    · rcases eq_or_lt_of_le hul with rfl | ht2
      · right; right; right
        refine ⟨by simp, rfl⟩
      · exfalso
        have h2 : evalFun (List.replicate t 1 ++ [3]) 2 = N_binom 2 t := by
          rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one t 2 (by omega)]
        have h3 : evalFun (List.replicate t 1 ++ [3]) 3 = N_binom 3 t + N_binom 2 t := by
          rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one t 3 (by omega), h2]
        have hphi := Phi_N_add_one (j := 2) (k := t) (by omega) (by omega)
        have ht_lt : t + 1 ≤ N_binom 2 t := by
          have hle : N_binom 2 2 ≤ N_binom 2 t :=
            (N_binom_strictMono (by omega : 1 ≤ 2)).monotone ht2
          have hpas : N_binom 2 t = N_binom 2 (t - 1) + t := by
            have := N_binom_pascal (j := 1) (n := t) le_rfl (by omega)
            rwa [N_binom_one_left] at this
          have hpos2 : 1 ≤ N_binom 2 (t - 1) := N_binom_pos (by omega)
          omega
        rw [h2, h3, hphi, show (2 : ℕ) + 1 = 3 by rfl] at hstep
        omega
  · -- Shape 2: u = [1]^a ++ [2] ++ [1]^b
    rw [hu_eq] at hstep ⊢
    set t := u.length
    have ht_pos : 2 ≤ t := by omega
    rcases hg_cases with rfl | rfl | rfl
    · right; left
      exact ⟨a, b + 1, ha, by simp; omega, by simp [List.replicate_succ', List.append_assoc]⟩
    · right; right; left
      exact ⟨a, b + 1, ha, by omega, by simp; omega, by simp⟩
    · exfalso
      have h2_u : evalFun (List.replicate a 1 ++ [2] ++ List.replicate b 1) 2 + (b + 1) =
          N_binom 2 t := by
        have h := evalFun_singleTwo ha b (i := 2) (by omega)
        rwa [show (2 : ℕ) - 1 = 1 by rfl, N_binom_one_left, show a + 1 + b = t by omega] at h
      have h3_u : evalFun (List.replicate a 1 ++ [2] ++ List.replicate b 1) 3 + N_binom 2 (b + 1) =
          N_binom 3 t := by
        have h := evalFun_singleTwo ha b (i := 3) (by omega)
        rwa [show (3 : ℕ) - 1 = 2 by rfl, show a + 1 + b = t by omega] at h
      have h2 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 2 =
          N_binom 2 t - (b + 1) := by
        rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
        have hb_lt : b + 1 < N_binom 2 t := by
          have := N_binom_mono 2 (by omega : b + 2 ≤ t)
          have hp := N_binom_pascal (j := 1) (n := b + 2) le_rfl (by omega)
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
          have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
          omega
        omega
      have h3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 =
          N_binom 3 t - N_binom 2 (b + 1) + (N_binom 2 t - (b + 1)) := by
        rw [evalFun_succ, if_neg (by omega), h2, show (2 : ℕ) + 1 = 3 by rfl]
        have hle3 : N_binom 2 (b + 1) ≤ N_binom 3 t := by
          have h1 := N_binom_mono 2 (by omega : b + 1 ≤ t)
          have hp := N_binom_pascal (j := 2) (n := t) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          omega
        omega
      have hphi : Macaulay.Phi 2 (N_binom 2 t - (b + 1) + 1) = N_binom 3 t - N_binom 2 b := by
        have hsub : N_binom 2 t - (b + 1) + 1 = N_binom 2 t - b := by
          have hb_lt : b + 1 < N_binom 2 t := by
            have := N_binom_mono 2 (by omega : b + 2 ≤ t)
            have hp := N_binom_pascal (j := 1) (n := b + 2) le_rfl (by omega)
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
            have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
            omega
          omega
        rw [hsub]
        rcases Nat.eq_zero_or_pos b with rfl | hb_pos
        · rw [Nat.sub_zero, N_binom_zero_right, Nat.sub_zero, Phi_N_binom (by omega) t]
        · exact Phi_2_T_sub (by omega) (by omega)
      have hcmp : N_binom 2 (b + 1) + (b + 1) ≤ N_binom 2 t + N_binom 2 b := by
        have hp_b := N_binom_succ_n (j := 1) (n := b) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp_b
        have hle_t : N_binom 2 (b + 2) ≤ N_binom 2 t := N_binom_mono 2 (by omega)
        have hp_t := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp_t
        have hpos_b : 1 ≤ N_binom 2 b + 1 := by omega
        omega
      rw [h2, h3, hphi] at hstep
      omega
  · -- Shape 3: u = [1]^a ++ [2] ++ [1]^{b-1} ++ [2]
    exfalso
    rw [hu_eq] at hstep
    set t := u.length
    have hlt : b + 1 < t := by omega
    obtain ⟨hw1, hw2, hw3, -⟩ := evalFun_twoTwosEnd ha hb
    rw [hlen] at hw2 hw3
    have hw1' : evalFun (List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) 1 = t - 2 :=
        by
      rw [hw1]; omega
    rcases hg_cases with rfl | rfl | rfl
    · have h1 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [1]) 1 =
          t - 1 := by
        rw [evalFun_succ, if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl]
        omega
      have h2 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [1]) 2 +
          (b + 4) = N_binom 2 (t + 1) := by
        rw [evalFun_succ, if_neg (by omega), h1, show (1 : ℕ) + 1 = 2 by rfl]
        have hp := N_binom_succ_n (j := 1) (n := t) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
        omega
      have h3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [1]) 3 +
          (N_binom 2 (b + 2) + 3) = N_binom 3 (t + 1) := by
        rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        have hp1 := N_binom_succ_n (j := 2) (n := t) (by omega)
        have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp1
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
        omega
      have hsub : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
          [1]) 2 + 1 =
          N_binom 2 (t + 1) - (b + 3) := by
        have hlt_b : b + 4 ≤ N_binom 2 (t + 1) := by
          have := N_binom_mono 2 (by omega : b + 3 ≤ t + 1)
          have hval : N_binom 2 (b + 3) ≥ b + 4 := by
            have hp1 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show b + 2 + 1 = b + 3 by omega] at hp1
            have hpos := N_binom_pos (by omega : 1 ≤ b + 2) (j := 2)
            omega
          omega
        omega
      rcases lt_or_ge (b + 2) t with hbt | hbt
      · have hphi := Phi_2_T_sub (m := t + 1) (r := b + 3) (by omega) (by omega)
        have hgt : N_binom 2 (b + 2) + 3 < N_binom 2 (b + 3) := by
          have hp := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp
          omega
        have hle3 : N_binom 2 (b + 3) ≤ N_binom 3 (t + 1) := by
          have := N_binom_mono 2 (by omega : b + 3 ≤ t + 1)
          have hp := N_binom_pascal (j := 2) (n := t + 1) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          omega
        rw [hsub, hphi] at hstep
        omega
      · have ht_eq : t = b + 2 := by omega
        have hp2 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp2
        have hphi : Macaulay.Phi 2 (N_binom 2 (t + 1) - (b + 3)) = N_binom 3 (b + 2) := by
          rw [ht_eq, show b + 2 + 1 = b + 3 by omega, hp2, Nat.add_sub_cancel,
            Phi_N_binom (by omega) (b + 2)]
        have hp3 := N_binom_succ_n (j := 2) (n := b + 2) (by omega)
        have hp2b := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
        rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 + 1 = b + 3 by omega] at hp3
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp2b
        rw [hsub, hphi] at hstep
        rw [ht_eq, show b + 2 + 1 = b + 3 by omega] at h3
        omega
    · have h1 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [2]) 1 =
          t - 2 := by
        rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
        exact hw1'
      have h2 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [2]) 2 +
          (b + 5) = N_binom 2 (t + 1) := by
        rw [evalFun_succ, if_neg (by omega), h1, show (1 : ℕ) + 1 = 2 by rfl]
        have hp := N_binom_succ_n (j := 1) (n := t) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
        omega
      have h3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [2]) 3 +
          (N_binom 2 (b + 2) + 4) = N_binom 3 (t + 1) := by
        rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        have hp1 := N_binom_succ_n (j := 2) (n := t) (by omega)
        have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp1
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
        omega
      rcases lt_or_ge (b + 3) t with hbt | hbt
      · have hsub : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
          [2]) 2 + 1 =
            N_binom 2 (t + 1) - (b + 4) := by
          have := N_binom_mono 2 (by omega : b + 4 ≤ t + 1)
          have hp := N_binom_succ_n (j := 1) (n := b + 3) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 3 + 1 = b + 4 by omega] at hp
          have hpos := N_binom_pos (by omega : 1 ≤ b + 3) (j := 2)
          omega
        have hphi := Phi_2_T_sub (m := t + 1) (r := b + 4) (by omega) (by omega)
        have hgt : N_binom 2 (b + 2) + 4 < N_binom 2 (b + 4) := by
          have hp1 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
          have hp2 := N_binom_succ_n (j := 1) (n := b + 3) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp1
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 3 + 1 = b + 4 by omega] at hp2
          omega
        have hle3 : N_binom 2 (b + 4) ≤ N_binom 3 (t + 1) := by
          have := N_binom_mono 2 (by omega : b + 4 ≤ t + 1)
          have hp := N_binom_pascal (j := 2) (n := t + 1) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          omega
        rw [hsub, hphi] at hstep
        omega
      · rcases eq_or_lt_of_le (by omega : b + 2 ≤ t) with hbt_eq | hbt_gt
        · have ht_eq : t = b + 2 := hbt_eq.symm
          have hp2 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp2
          have hpos := N_binom_pos (by omega : 1 ≤ b + 2) (j := 2)
          have hsub : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [2]) 2 + 1 =
              N_binom 2 (b + 2) - 1 := by
            rw [ht_eq, show b + 2 + 1 = b + 3 by omega, hp2] at h2
            omega
          have hphi := Phi_2_T_sub (m := b + 2) (r := 1) (by omega) (by omega)
          have hp3 := N_binom_succ_n (j := 2) (n := b + 2) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 + 1 = b + 3 by omega] at hp3
          rw [ht_eq, show b + 2 + 1 = b + 3 by omega] at h3
          rw [hsub, hphi, N_binom_one_right] at hstep
          omega
        · have ht_eq : t = b + 3 := by omega
          have hp2 := N_binom_succ_n (j := 1) (n := b + 3) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 3 + 1 = b + 4 by omega] at hp2
          have hphi : Macaulay.Phi 2 (evalFun ((List.replicate a 1 ++ [2] ++
              List.replicate (b - 1) 1 ++ [2]) ++ [2]) 2 + 1) =
              N_binom 3 (b + 3) := by
            have hsub : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
                [2]) 2 + 1 =
                N_binom 2 (b + 3) := by
              rw [ht_eq, show b + 3 + 1 = b + 4 by omega, hp2] at h2
              omega
            rw [hsub, Phi_N_binom (by omega) (b + 3)]
          have hp3 := N_binom_succ_n (j := 2) (n := b + 3) (by omega)
          have hp2a := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
          have hp2b := N_binom_succ_n (j := 1) (n := b + 3) le_rfl
          rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 3 + 1 = b + 4 by omega] at hp3
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
            show b + 2 + 1 = b + 3 by omega] at hp2a
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
            show b + 3 + 1 = b + 4 by omega] at hp2b
          rw [hphi] at hstep
          rw [ht_eq, show b + 3 + 1 = b + 4 by omega] at h3
          omega
    · have h2 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [3]) 2 =
          N_binom 2 t - (b + 2) := by
        rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
        have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
        have hle := N_binom_mono 2 (by omega : b + 2 ≤ t)
        have hp := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp
        omega
      have h3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [3]) 3 +
          (N_binom 2 (b + 1) + 1) = N_binom 3 t + (N_binom 2 t - (b + 2)) := by
        rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl, h2]
        have hle3 : N_binom 2 (b + 1) + 1 ≤ N_binom 3 t := by
          have hle := N_binom_mono 2 (by omega : b + 2 ≤ t)
          have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
          have hp3 := N_binom_pascal (j := 2) (n := t) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          omega
        omega
      have hsub : N_binom 2 t - (b + 2) + 1 = N_binom 2 t - (b + 1) := by
        have := N_binom_mono 2 (by omega : b + 2 ≤ t)
        have hp := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp
        have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
        omega
      have hphi := Phi_2_T_sub (m := t) (r := b + 1) (by omega) (by omega)
      have hcmp : N_binom 2 (b + 1) + (b + 2) < N_binom 2 t + N_binom 2 (b + 1) := by
        have := N_binom_mono 2 (by omega : b + 2 ≤ t)
        have hp := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp
        have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
        omega
      have hle_b2 : b + 2 ≤ N_binom 2 t := by
        have := N_binom_mono 2 (by omega : b + 2 ≤ t)
        have hp := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp
        have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
        omega
      have hle3' : N_binom 2 (b + 1) ≤ N_binom 3 t := by
        have := N_binom_mono 2 (by omega : b + 2 ≤ t)
        have hp3 := N_binom_pascal (j := 2) (n := t) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
        omega
      rw [h2, hsub, hphi] at hstep
      omega
  · -- Shape 4: u = [1, 3] ++ [1]^{t-2}
    rw [hu_eq] at hstep ⊢
    set t := u.length
    obtain ⟨m, hm⟩ : ∃ m, t - 2 = m := ⟨t - 2, rfl⟩
    rw [hm] at hstep ⊢
    obtain ⟨hi1, hi2, hi3, -⟩ := evalFun_initThree m
    rcases hg_cases with rfl | rfl | rfl
    · right; right; right
      refine ⟨by simp, ?_⟩
      simp [List.length_append, List.replicate_succ', show m + 2 + 1 - 2 = m + 1 by omega]
    · exfalso
      have h1 : evalFun (([1, 3] ++ List.replicate m 1) ++ [2]) 1 = m + 1 := by
        rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl, hi1]
      have h2 : evalFun (([1, 3] ++ List.replicate m 1) ++ [2]) 2 = N_binom 2 (m + 2) - 1 := by
        rw [evalFun_succ, if_neg (by omega), h1, show (1 : ℕ) + 1 = 2 by rfl, hi2]
        have hp := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp
        omega
      have h3 : evalFun (([1, 3] ++ List.replicate m 1) ++ [2]) 3 = N_binom 3 (m + 2) := by
        rw [evalFun_succ, if_neg (by omega), h2, show (2 : ℕ) + 1 = 3 by rfl, hi3]
        have hp := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
        have hpos := N_binom_pos (by omega : 1 ≤ m + 2) (j := 2)
        omega
      have hsub : N_binom 2 (m + 2) - 1 + 1 = N_binom 2 (m + 2) := by
        have hpos := N_binom_pos (by omega : 1 ≤ m + 2) (j := 2); omega
      rw [h2, h3, hsub, Phi_N_binom (by omega) (m + 2), show (2 : ℕ) + 1 = 3 by rfl] at hstep
      omega
    · exfalso
      have h2 : evalFun (([1, 3] ++ List.replicate m 1) ++ [3]) 2 = N_binom 2 (m + 1) := by
        rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl, hi2]
      have h3 : evalFun (([1, 3] ++ List.replicate m 1) ++ [3]) 3 =
          N_binom 3 (m + 1) + 1 + N_binom 2 (m + 1) := by
        rw [evalFun_succ, if_neg (by omega), h2, show (2 : ℕ) + 1 = 3 by rfl, hi3]
      have hphi := Phi_N_add_one (j := 2) (k := m + 1) (by omega) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl] at hphi
      have hle : m + 2 ≤ N_binom 2 (m + 1) + 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · decide
        · have hp := N_binom_succ_n (j := 1) (n := m) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
          have hpos := N_binom_pos hm_pos (j := 2)
          omega
      have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
      rw [h2, h3, hphi] at hstep
      omega

private theorem canonical_prefix_exact_D3 {w : EntryWord} (hw : ValidWord 3 w)
    (heq : hD1 3 w = Macaulay.Phi 3 (hD 3 w)) :
    ∀ t, 1 ≤ t → t ≤ w.length →
      IsCanonE3Word (w.take t) := by
  obtain ⟨hlen, hcan⟩ := (evalWord_eq_Phi_iff_canonical (by omega : 2 ≤ 3) hw).mp heq
  intro t ht1 ht2
  induction t, ht1 using Nat.le_induction with
  | base =>
    rw [take_one_of_head hw.1]
    left; exact ⟨by simp, rfl⟩
  | succ t ht1 ih =>
    have hu := ih (by omega)
    have hlt : t < w.length := by omega
    rw [take_succ_append hlt]
    have hpeel := hcan (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hpeel
    have hL : Lmax 3 (hD 3 (w.take (t + 1))) = hD 2 (w.take (t + 1)) := by
      have hw_t := validWord_take hw (by omega : 1 ≤ t + 1)
      have hg := (hw.2 w[t] (List.getElem_mem hlt)).2
      have htake_sum : hD 3 (w.take (t + 1)) = hD 3 (w.take t) + hD 2 (w.take (t + 1)) := by
        have hstep := evalFun_succ (w.take t) w[t] 2
        rw [if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl, ← take_succ_append hlt] at hstep
        rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)]
        exact hstep
      have hLle := Macaulay.Lmax_le 3 (hD 3 (w.take (t + 1)))
      unfold P_peel Lmax at hpeel
      unfold Lmax
      omega
    have hstep : hD 3 (w.take (t + 1)) < Macaulay.Phi 2 (hD 2 (w.take (t + 1)) + 1) := by
      by_contra hle
      push_neg at hle
      have := Macaulay.le_Lmax (D := 3) (by omega) hle
      unfold Lmax at hL
      omega
    rw [take_succ_append hlt] at hstep
    exact isCanonE3Word_step hu (hw.2 w[t] (List.getElem_mem hlt)) hstep

/-- **Theorem 2a (Complete Characterization of `E_3`):**
For every band `n ≥ 1` and `c < N_binom 2 n`, `N_binom 3 n - c` attains exact equality `Φ_3`
if and only if `c ∈ e3Complements n`. -/
theorem E3_iff {n c : ℕ} (hn : 1 ≤ n) (hc : c < N_binom 2 n) :
    isExact 3 (N_binom 3 n - c) ↔ c ∈ e3Complements n := by
  have hp3 : N_binom 3 n = N_binom 3 (n - 1) + N_binom 2 n := by
    have h := N_binom_pascal (j := 2) (n := n) (by omega) hn
    rwa [show (2 : ℕ) + 1 = 3 by rfl] at h
  constructor
  · rintro ⟨w, hw, hx, heq⟩
    have hband : band 3 (N_binom 3 n - c) = n := by
      apply band_eq_of (by omega) _ (Nat.sub_le _ _)
      omega
    have heq' : hD1 3 w = Macaulay.Phi 3 (hD 3 w) := by rwa [hx]
    have hlen : w.length = n := by
      have := ((evalWord_eq_Phi_iff_canonical (by omega : 2 ≤ 3) hw).mp heq').1
      rwa [hx, hband] at this
    have hcan := canonical_prefix_exact_D3 hw heq' w.length (by omega) le_rfl
    rw [List.take_length] at hcan
    rcases hcan with ⟨-, hw_eq⟩ | ⟨a, b, ha, hab, hw_eq⟩ | ⟨a, b, ha, hb, hab, hw_eq⟩ |
        ⟨hl2, hw_eq⟩
    · have hx_val : hD 3 w = N_binom 3 n := by
        rw [hD_eq_evalFun (by omega), hw_eq, hlen, evalFun_replicate_one n 3 (by omega)]
      have hc0 : c = 0 := by omega
      subst hc0
      unfold e3Complements
      rw [if_neg (by omega)]
      split_ifs <;> simp
    · have hx_val : hD 3 w + N_binom 2 (b + 1) = N_binom 3 n := by
        rw [hD_eq_evalFun (by omega), hw_eq]
        simpa [show (3 : ℕ) - 1 = 2 by rfl, hab, hlen] using
          evalFun_singleTwo ha b (i := 3) (by omega)
      have hc_eq : c = N_binom 2 (b + 1) := by omega
      have hn2 : 2 ≤ n := by omega
      unfold e3Complements
      rw [if_neg (by omega), if_neg (by omega), hc_eq]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      left; left; right
      exact ⟨b + 1, ⟨by omega, by omega⟩, rfl⟩
    · obtain ⟨-, -, hw3, -⟩ := evalFun_twoTwosEnd ha hb
      rw [hab, hlen] at hw3
      have hx_val : hD 3 w + (N_binom 2 (b + 1) + 1) = N_binom 3 n := by
        rwa [hD_eq_evalFun (by omega), hw_eq]
      have hc_eq : c = N_binom 2 (b + 1) + 1 := by omega
      have hn3 : 3 ≤ n := by omega
      unfold e3Complements
      rw [if_neg (by omega), if_neg (by omega), hc_eq]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      left; right
      exact ⟨b + 1, ⟨by omega, by omega⟩, rfl⟩
    · obtain ⟨-, -, hw3, -⟩ := evalFun_initThree (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega] at hw3
      have hsub_len : w.length - 2 = n - 2 := by rw [hlen]
      have hx_val : hD 3 w = N_binom 3 (n - 1) + 1 := by
        rw [hD_eq_evalFun (by omega), hw_eq, hsub_len]
        exact hw3
      have hc_eq : c = N_binom 2 n - 1 := by omega
      have hn2 : 2 ≤ n := by omega
      unfold e3Complements
      rw [if_neg (by omega), if_neg (by omega), hc_eq]
      simp
  · intro hmem
    rcases eq_or_lt_of_le hn with rfl | hn2
    · unfold e3Complements at hmem
      rw [if_neg (by omega), if_pos rfl, Finset.mem_singleton] at hmem
      subst hmem
      refine ⟨[1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
    · unfold e3Complements at hmem
      rw [if_neg (by omega), if_neg (by omega)] at hmem
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at hmem
      rcases hmem with ((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl
      · refine ⟨List.replicate n 1, ?_, ?_, ?_⟩
        · exact isCanonE3Word_valid (Or.inl ⟨by simp [hn], by simp⟩)
        · rw [hD_eq_evalFun (by omega), evalFun_replicate_one n 3 (by omega), Nat.sub_zero]
        · rw [hD1_eq_evalFun (by omega) (fun g hg => by rw [List.mem_replicate] at hg; omega),
            evalFun_replicate_one n 4 (by omega), Nat.sub_zero, Phi_N_binom (by omega) n]
      · let w := List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 1) 1
        refine ⟨w, isCanonE3Word_valid (Or.inr (Or.inl
          ⟨n - k, k - 1, by omega, by simp [w]; omega, rfl⟩)), ?_, ?_⟩
        · have h := evalFun_singleTwo (a := n - k) (by omega) (k - 1) (i := 3) (by omega)
          rw [show (3 : ℕ) - 1 = 2 by rfl, show k - 1 + 1 = k by omega,
            show n - k + 1 + (k - 1) = n by omega] at h
          have hle3 : N_binom 2 k ≤ N_binom 3 n := by
            have := N_binom_mono 2 hk.2
            omega
          rw [hD_eq_evalFun (by omega)]
          change evalFun (List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 1) 1) 3 = _
          omega
        · have h3 := evalFun_singleTwo (a := n - k) (by omega) (k - 1) (i := 3) (by omega)
          have h4 := evalFun_singleTwo (a := n - k) (by omega) (k - 1) (i := 4) (by omega)
          rw [show (3 : ℕ) - 1 = 2 by rfl, show k - 1 + 1 = k by omega,
            show n - k + 1 + (k - 1) = n by omega] at h3
          rw [show (4 : ℕ) - 1 = 3 by rfl, show k - 1 + 1 = k by omega,
            show n - k + 1 + (k - 1) = n by omega] at h4
          have hle4 : ∀ g ∈ w, g ≤ 3 := fun g hg =>
            ((isCanonE3Word_valid (Or.inr (Or.inl
              ⟨n - k, k - 1, by omega, by simp; omega, rfl⟩))).2 g hg).2
          have hle3 : N_binom 2 k ≤ N_binom 3 n := by
            have := N_binom_mono 2 hk.2
            omega
          have hkn_le : N_binom 3 k ≤ N_binom 4 n := by
            have := N_binom_mono 3 hk.2
            have hp := N_binom_pascal (j := 3) (n := n) (by omega) hn
            rw [show (3 : ℕ) + 1 = 4 by rfl] at hp
            omega
          rw [hD1_eq_evalFun (by omega) hle4]
          change evalFun (List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 1) 1) 4 = _
          rw [Phi_3_sub_Tk hk.1 (by omega : k < n)]
          omega
      · let w := List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 2) 1 ++ [2]
        have hshape : IsCanonE3Word w :=
          Or.inr (Or.inr (Or.inl ⟨n - k, k - 1, by omega, by omega, by simp [w]; omega,
            by simp [w, show k - 1 - 1 = k - 2 by omega]⟩))
        obtain ⟨-, -, hw3, hw4⟩ := evalFun_twoTwosEnd (a := n - k) (b :=
          k - 1) (by omega) (by omega)
        rw [show k - 1 + 1 = k by omega, show n - k + (k - 1) + 1 = n by omega,
          show k - 1 - 1 = k - 2 by omega] at hw3 hw4
        have hle3 : N_binom 2 k + 1 ≤ N_binom 3 n := by omega
        have hle4k : N_binom 3 k + 1 ≤ N_binom 4 n := by
          have h1 := N_binom_mono 3 (by omega : k + 1 ≤ n)
          have hp3 := N_binom_pascal (j := 2) (n := k + 1) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
          have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
          have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) hn
          rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
          omega
        refine ⟨w, isCanonE3Word_valid hshape, ?_, ?_⟩
        · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
        · have hle4 : ∀ g ∈ w, g ≤ 3 := fun g hg => ((isCanonE3Word_valid hshape).2 g hg).2
          rw [hD1_eq_evalFun (by omega) hle4]
          change evalFun (List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 2) 1 ++ [2]) 4 = _
          rw [Phi_3_sub_Tk_add_one hk.1 (by omega : k < n)]
          omega
      · let w := [1, 3] ++ List.replicate (n - 2) 1
        have hshape : IsCanonE3Word w := Or.inr (Or.inr (Or.inr ⟨by simp [w], by simp [w]⟩))
        obtain ⟨-, -, hw3, hw4⟩ := evalFun_initThree (n - 2)
        rw [show n - 2 + 1 = n - 1 by omega] at hw3 hw4
        have hpos2 := N_binom_pos hn (j := 2)
        have hle3 : N_binom 2 n - 1 ≤ N_binom 3 n := by omega
        have hn_le3 : n ≤ N_binom 3 n := by
          have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl hn
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
          have hpos3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
          have hpos2' := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
          omega
        refine ⟨w, isCanonE3Word_valid hshape, ?_, ?_⟩
        · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
        · have hle4 : ∀ g ∈ w, g ≤ 3 := fun g hg => ((isCanonE3Word_valid hshape).2 g hg).2
          rw [hD1_eq_evalFun (by omega) hle4, Phi_3_sub_Tn_sub_one hn2]
          have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) hn
          rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
          change evalFun ([1, 3] ++ List.replicate (n - 2) 1) 4 = _
          omega

/-- **Theorem 2a (`E_3` band count `2n - 1`):** -/
theorem E3_band_card {n : ℕ} (hn : 1 ≤ n) :
    let bandSet := Finset.Icc (N_binom 3 (n - 1) + 1) (N_binom 3 n)
    haveI := Classical.decPred (isExact 3)
    (bandSet.filter (isExact 3)).card = 2 * n - 1 := by
  intro bandSet
  classical
  have hp := N_binom_pascal (j := 2) (n := n) (by omega) hn
  rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
  rw [← card_e3Complements hn]
  refine Finset.card_bij (fun x _ => N_binom 3 n - x) ?_ ?_ ?_
  · intro x hx
    simp only [bandSet, Finset.mem_filter, Finset.mem_Icc] at hx
    have hlt : N_binom 3 n - x < N_binom 2 n := by omega
    have hxe : x = N_binom 3 n - (N_binom 3 n - x) := by omega
    rw [hxe] at hx
    exact (E3_iff hn hlt).mp hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    simp only [bandSet, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
    omega
  · intro c hc
    have hlt := mem_e3Complements_lt hn hc
    refine ⟨N_binom 3 n - c, ?_, by dsimp only; omega⟩
    simp only [bandSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, Nat.sub_le _ _⟩, (E3_iff hn hlt).mpr hc⟩

/-- **Theorem 2a (`E_3` cumulative count `n^2`):** -/
theorem E3_cum_card (n : ℕ) :
    haveI := Classical.decPred (isExact 3)
    ((Finset.Icc 1 (N_binom 3 n)).filter (isExact 3)).card = n ^ 2 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hmono : N_binom 3 n ≤ N_binom 3 (n + 1) := N_binom_mono 3 (by omega)
    have hsplit : Finset.Icc 1 (N_binom 3 (n + 1)) =
        Finset.Icc 1 (N_binom 3 n) ∪ Finset.Icc (N_binom 3 n + 1) (N_binom 3 (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Icc 1 (N_binom 3 n)).filter (isExact 3))
        ((Finset.Icc (N_binom 3 n + 1) (N_binom 3 (n + 1))).filter (isExact 3)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
    have hb := E3_band_card (n := n + 1) (by omega)
    dsimp only at hb
    rw [Nat.add_sub_cancel] at hb
    rw [hb, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    ring

/-! ### Section 6B: `decide` verification of the `D = 8` `6n - 2`
suffix-matching rule for `D = 3..10` -/

/-- Insert `e` into a descending-sorted `List ℕ` using fast kernel Boolean comparisons. -/
def insertDesc (e : ℕ) : List ℕ → List ℕ
  | [] => [e]
  | x :: xs => if Nat.ble x e then e :: x :: xs else x :: insertDesc e xs

/-- Sort a `List ℕ` in descending order. -/
def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Descending range `[b + 1, …, b + k]` generated without `List.range` / `map`. -/
def rangeUp (b k : ℕ) : List ℕ :=
  match k with
  | 0 => []
  | m + 1 => (b + 1) :: rangeUp (b + 1) m

/-- Greedily match pending/new degrees against `avail`, forwarding `b + 1 .. e` when `e > b`. -/
def matchDegrees : List ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | [], avail, nextPending => some (avail, sortDesc nextPending)
  | _ :: _, [], _ => none
  | e :: es, b :: bs, nextPending =>
      if Nat.blt e b then none
      else if Nat.beq e b then matchDegrees es bs nextPending
      else matchDegrees es bs (rangeUp b (e - b) ++ nextPending)

/-- Generate newly unlocked degree units for entry letter `g` against state `h`. -/
def genUnits (D g : ℕ) (h : List ℕ) : List ℕ :=
  match g with
  | 0 => []
  | 1 => []
  | g' + 2 =>
      let rec go (a k : ℕ) : List ℕ :=
        match k with
        | 0 => []
        | m + 1 =>
            let cnt := if Nat.beq a 1 then 1 else h.getD (a - 2) 0
            List.replicate cnt (D - a) ++ go (a + 1) m
      go 1 (g' + 1)

/-- Single step of the greedy degree-matching rule for letter `g` (`1 ≤ g ≤ D`). -/
def matchingRuleStep (D : ℕ) (st : List ℕ × List ℕ × List ℕ) (g : ℕ) :
    Option (List ℕ × List ℕ × List ℕ) :=
  let (avail, h, pending) := st
  let units := pending ++ genUnits D g h
  let h' := extendState h g
  match matchDegrees units avail [] with
  | none => none
  | some (avail', pending') => some (avail', h', pending')

/-- Tail-recursive evaluator loop for `matchingRuleEval`. -/
def matchingRuleLoop (D : ℕ) (st : List ℕ × List ℕ × List ℕ) :
    List ℕ → Option (List ℕ × List ℕ × List ℕ)
  | [] => some st
  | g :: gs =>
      match matchingRuleStep D st g with
      | none => none
      | some st' => matchingRuleLoop D st' gs

/-- Initial descending available degree list `[k, k - 1, …, 1]`. -/
def initAvail : ℕ → List ℕ
  | 0 => []
  | k + 1 => (k + 1) :: initAvail k

/-- Evaluate the greedy degree-matching rule on normalized word `w` in dimension `D`. -/
def matchingRuleEval (D : ℕ) (w : EntryWord) : Option ℕ :=
  match w with
  | [] => none
  | _ :: tail =>
      match matchingRuleLoop D (initAvail (D - 1), List.replicate D 1, []) tail with
      | none => none
      | some (_, h, _) => some (h.getLastD 0)

/-- Pruned binary-suffix DFS over `{1, 2}^rem` computing `(valid_count, sum_max_right_dist)`. -/
def dfsSuffix (D : ℕ) (avail pending : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | rem + 1 =>
      let r1 := match matchDegrees pending avail [] with
        | none => (0, 0)
        | some (av1, pend1) => dfsSuffix D av1 pend1 rem
      let r2 := match matchDegrees (pending ++ [D - 1]) avail [] with
        | none => (0, 0)
        | some (av2, pend2) =>
            let sub := dfsSuffix D av2 pend2 rem
            (sub.1, sub.1 * (rem + 1))
      (r1.1 + r2.1, r1.2 + r2.2)

/-- Advance `k` consecutive `1`s under the greedy matching rule. -/
def advanceOnes (avail pending : List ℕ) : ℕ → Option (List ℕ × List ℕ)
  | 0 => some (avail, pending)
  | k + 1 =>
      match matchDegrees pending avail [] with
      | none => none
      | some (av', pend') => advanceOnes av' pend' k

/-- Sum valid `{1, 2}^{D - g}` suffix counts across `g = 3 .. D`. -/
def sumG3Loop (D g rem : ℕ) : ℕ :=
  match rem with
  | 0 => 0
  | r + 1 =>
      let units := genUnits D g (List.replicate D 1)
      let cur := match matchDegrees units (initAvail (D - 1)) [] with
        | none => 0
        | some (av1, pend1) =>
            match advanceOnes av1 pend1 (g - 1) with
            | none => 0
            | some (av2, pend2) => (dfsSuffix D av2 pend2 (D - g)).1
      cur + sumG3Loop D (g + 1) r

/-- Compute `(slope, intercept)` as `(slope, 1 + sum_g_ge_3 - slope - sum_max_T)` (in `ℤ`)
for the stable suffix-matching rule in dimension `D ≥ 3`. -/
def suffixRuleParams (D : ℕ) : ℕ × ℤ :=
  let (slope, sumMaxT) :=
    match matchDegrees [D - 1] (initAvail (D - 1)) [] with
    | none => (0, 0)
    | some (av1, pend1) =>
        match matchDegrees pend1 av1 [] with
        | none => (0, 0)
        | some (av2, pend2) => dfsSuffix D av2 pend2 (D - 2)
  let sumG3 := sumG3Loop D 3 (D - 2)
  (slope, Int.subNatNat (1 + sumG3) (slope + sumMaxT))

/-- **Theorem 2a (`decide` verification of `D = 3..10` suffix-matching rule
& `D = 8` `6n - 2` shift):** -/
theorem suffix_rule_D3_to_D10_decide :
    suffixRuleParams 3 = (2, -1) ∧
    suffixRuleParams 4 = (3, -2) ∧
    suffixRuleParams 5 = (4, -3) ∧
    suffixRuleParams 6 = (5, -4) ∧
    suffixRuleParams 7 = (6, -5) ∧
    suffixRuleParams 8 = (6, -2) ∧
    suffixRuleParams 9 = (6, 1) ∧
    suffixRuleParams 10 = (7, 0) ∧
    (matchingRuleEval 8 [1, 2, 1, 1, 2, 1, 1, 1]).isNone ∧
    (matchingRuleEval 8 [1, 2, 1, 1, 2, 1, 1, 2]).isNone ∧
    (matchingRuleEval 8 [1, 2, 1, 1, 1, 2, 2, 1]).isNone := by
  decide

/-! ### Section 7: Theorem 3a — Oversized-Prefix Lemma, Top-Minus-Two Dip,
`W_{D,n}`, and `D = 3` Exact Form -/

theorem evalFun_filter_le (w : EntryWord) (i j : ℕ) (hi : i ≤ j) :
    evalFun (w.filter (· ≤ j)) i = evalFun w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp
  | append_singleton w g ih =>
    rw [List.filter_append]
    by_cases hg : g ≤ j
    · have hflt : [g].filter (· ≤ j) = [g] := by simp [hg]
      rw [hflt]
      suffices h : ∀ k, k ≤ j →
          evalFun (w.filter (· ≤ j) ++ [g]) k = evalFun (w ++ [g]) k from h i hi
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [evalFun_succ, evalFun_succ, ih (k + 1) hk, ihk (by omega)]
    · have hflt : [g].filter (· ≤ j) = [] := by simp [hg]
      rw [hflt, List.append_nil]
      cases i with
      | zero => simp
      | succ i =>
        rw [evalFun_succ, if_pos (by omega), ih (i + 1) hi]

theorem evalFun_filter_succ_add {j : ℕ} (hj : 1 ≤ j) {w : EntryWord}
    (hw : w.head? = some 1) (hle : ∀ g ∈ w, g ≤ j + 1) :
    evalFun (w.filter (· ≤ j)) (j + 1) + w.count (j + 1) ≤ evalFun w (j + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w g ih =>
    cases w with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hw
      subst hw
      have hflt : ([1] : EntryWord).filter (· ≤ j) = [1] := by simp [hj]
      have hcnt : ([1] : EntryWord).count (j + 1) = 0 :=
        List.count_eq_zero.mpr (by simp; omega)
      rw [List.nil_append, hflt, hcnt, Nat.add_zero]
    | cons a rest =>
      have hw' : (a :: rest).head? = some 1 := by simpa using hw
      have hle' : ∀ x ∈ a :: rest, x ≤ j + 1 := fun x hx =>
        hle x (List.mem_append_left [g] hx)
      have ih' := ih hw' hle'
      have hg_le : g ≤ j + 1 := hle g (List.mem_append_right (a :: rest) List.mem_cons_self)
      rw [List.filter_append, List.count_append]
      by_cases hg : g ≤ j
      · have hflt : [g].filter (· ≤ j) = [g] := by simp [hg]
        have hcnt : [g].count (j + 1) = 0 := List.count_eq_zero.mpr (by simp; omega)
        rw [hflt, hcnt, Nat.add_zero]
        rw [evalFun_succ, if_neg (by omega), evalFun_succ, if_neg (by omega)]
        have hmid := evalFun_filter_le ((a :: rest) ++ [g]) j j le_rfl
        rw [List.filter_append, hflt] at hmid
        omega
      · obtain rfl : g = j + 1 := by omega
        have hflt : [j + 1].filter (· ≤ j) = [] := by simp
        have hcnt : [j + 1].count (j + 1) = 1 := by simp
        rw [hflt, hcnt, List.append_nil, evalFun_succ, if_neg (by omega)]
        have hhead : ((a :: rest) ++ [j + 1]).head? = some 1 := by simpa using hw'
        have hpos : 1 ≤ evalFun ((a :: rest) ++ [j + 1]) j := evalFun_pos_of_head hhead j
        omega

private theorem filter_le_filter_succ (w : EntryWord) (j : ℕ) :
    (w.filter (· ≤ j + 1)).filter (· ≤ j) = w.filter (· ≤ j) := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    by_cases h1 : a ≤ j + 1
    · by_cases h0 : a ≤ j
      · simp only [List.filter_cons, h1, h0, decide_true, ↓reduceIte, ih]
      · simp only [List.filter_cons, h1, h0, decide_true, decide_false, ↓reduceIte, ih]
    · have h0 : ¬(a ≤ j) := by omega
      simp only [List.filter_cons, h1, h0, decide_false]
      exact ih

/-- **Theorem 3a (Oversized-Prefix Lemma):**
In dimension `j ≥ 2`, if normalized `u` has length `|u| > k` and `hD j u ≥ N_j(k)` (`1 ≤ k`),
then `hD1 j u ≥ N_{j+1}(k) + k`. -/
theorem oversized_prefix {j k : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k) {u : EntryWord}
    (hu : ValidWord j u) (hlen : k < u.length) (hN : N_binom j k ≤ hD j u) :
    N_binom (j + 1) k + k ≤ hD1 j u := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hsum := hD1_eq_sum_take (by omega : 1 ≤ j) u
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 u.length := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ht ⊢
      omega
    have hle : ∑ t ∈ ({1, 2} : Finset ℕ), hD j (u.take t) ≤
        ∑ t ∈ Finset.Icc 1 u.length, hD j (u.take t) := Finset.sum_le_sum_of_subset hsub
    have hdisj : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
    rw [Finset.sum_insert hdisj, Finset.sum_singleton] at hle
    have h1 := hD_pos_of_valid (validWord_take hu (t := 1) le_rfl)
    have h2 := hD_pos_of_valid (validWord_take hu (t := 2) (by omega))
    rw [N_binom_one_right]
    omega
  · rcases lt_or_eq_of_le hN with hgt | heq
    · have hphi := Phi_hD_le_hD1 (by omega : 1 ≤ j) hu
      have hmono : Macaulay.Phi j (N_binom j k + 1) ≤ Macaulay.Phi j (hD j u) :=
        (Macaulay.Phi_strictMono (by omega : 1 ≤ j)).monotone (by omega)
      rw [Phi_N_add_one (by omega : 1 ≤ j) hk] at hmono
      omega
    · have hlen2 : 2 ≤ u.length := by omega
      set u' := u.dropLast
      have hu' : ValidWord j u' := validWord_dropLast hu hlen2
      have hlt_last : u.length - 1 < u.length := by omega
      set g := u[u.length - 1]
      have hg : 1 ≤ g ∧ g ≤ j := hu.2 g (List.getElem_mem hlt_last)
      have hu'_take : u' = u.take (u.length - 1) := List.dropLast_eq_take
      have hu_eq : u = u' ++ [g] := by
        have ht := take_succ_append hlt_last
        rw [Nat.sub_add_cancel (by omega : 1 ≤ u.length), List.take_length] at ht
        simpa [u', hu'_take, g] using ht
      have hpeel := P_peel_take_le (by omega : 2 ≤ j) hu (t := u.length) (by omega) le_rfl
      rw [List.take_length, ← hu'_take, ← heq] at hpeel
      have hpn := P_peel_N_add (D := j) (k := k) (s := 0) hj hk (Nat.zero_le k)
      rw [Nat.add_zero, Nat.add_zero] at hpn
      rw [hpn] at hpeel
      rcases lt_or_eq_of_le hpeel with hlt' | heq'
      · have hphi' := Phi_hD_le_hD1 (by omega : 1 ≤ j) hu'
        have hmono' : Macaulay.Phi j (N_binom j (k - 1) + 1) ≤ Macaulay.Phi j (hD j u') :=
          (Macaulay.Phi_strictMono (by omega : 1 ≤ j)).monotone (by omega)
        rw [Phi_N_add_one (by omega : 1 ≤ j) (by omega : 1 ≤ k - 1)] at hmono'
        have hev := (evalWord_append_singleton j u' g).2
        rw [← hu_eq] at hev
        have hpas := N_binom_pascal (by omega : 1 ≤ j) hk
        omega
      · exfalso
        have hstep_sum : hD j u = hD j u' + evalFun u (j - 1) := by
          rw [hD_eq_evalFun (by omega) u, hD_eq_evalFun (by omega) u']
          conv_lhs => rw [hu_eq, show j = (j - 1) + 1 by omega, evalFun_succ,
            if_neg (by omega), ← hu_eq]
          rw [show j - 1 + 1 = j by omega]
        have hpas := N_binom_pascal (j := j - 1) (n := k) (by omega) hk
        rw [show j - 1 + 1 = j by omega] at hpas
        have hm1 : evalFun u (j - 1) = N_binom (j - 1) k := by omega
        set v := u.filter (· ≤ j - 1)
        have hv : ValidWord (j - 1) v := validWord_filter_le hu (by omega)
        have hv_eq : evalFun v (j - 1) = N_binom (j - 1) k := by
          rw [evalFun_filter_le u (j - 1) (j - 1) le_rfl, hm1]
        have hphi_v : N_binom j k ≤ evalFun v j := by
          have hnc := Phi_evalFun_le_succ (D := j - 1) (j := j - 1) (by omega) le_rfl hv
          rw [show j - 1 + 1 = j by omega, hv_eq, Phi_N_binom (by omega : 1 ≤ j - 1) k,
            show j - 1 + 1 = j by omega] at hnc
          exact hnc
        have hflt_add := evalFun_filter_succ_add (j := j - 1) (by omega) hu.1
          (fun x hx => by have := (hu.2 x hx).2; omega)
        rw [show j - 1 + 1 = j by omega] at hflt_add
        change evalFun v j + u.count j ≤ evalFun u j at hflt_add
        rw [← hD_eq_evalFun (by omega) u, ← heq] at hflt_add
        have hcnt0 : u.count j = 0 := by omega
        have hj_not_mem : j ∉ u := List.count_eq_zero.mp hcnt0
        have hu_sub : ValidWord (j - 1) u := by
          refine ⟨hu.1, fun x hx => ⟨(hu.2 x hx).1, ?_⟩⟩
          have hle := (hu.2 x hx).2
          have hne : x ≠ j := fun hxj => hj_not_mem (hxj ▸ hx)
          omega
        rcases eq_or_lt_of_le hj with rfl | hj3
        · have hu_rep : u = List.replicate u.length 1 := by
            rw [List.eq_replicate_iff]
            refine ⟨rfl, fun x hx => ?_⟩
            have := hu_sub.2 x hx
            omega
          have hu_val : hD 2 u = N_binom 2 u.length := by
            rw [hD_eq_evalFun (by omega), hu_rep, evalFun_replicate_one u.length 2 (by omega),
              List.length_replicate]
          have hlt_N := N_binom_strictMono (by omega : 1 ≤ 2) hlen
          omega
        · have hband : band (j - 1) (hD (j - 1) u) = k := by
            rw [hD_eq_evalFun (by omega), hm1]
            apply band_eq_of (by omega) _ le_rfl
            exact N_binom_strictMono (by omega) (by omega)
          have heq_sub : hD1 (j - 1) u = Macaulay.Phi (j - 1) (hD (j - 1) u) := by
            rw [hD1_eq_evalFun (by omega) (fun x hx => (hu_sub.2 x hx).2),
              show j - 1 + 1 = j by omega, hD_eq_evalFun (by omega), hm1,
              Phi_N_binom (by omega) k, show j - 1 + 1 = j by omega,
              ← hD_eq_evalFun (by omega) u, ← heq]
          have hcan := (evalWord_eq_Phi_iff_canonical (by omega : 2 ≤ j - 1) hu_sub).mp heq_sub
          omega

/-- **Theorem 3a (Ambient `[P1-06]` Guarded Oversized-Prefix Lemma):**
Under explicit `{1..j}` restriction (`k < |w.filter (· ≤ j)|`, representing `|A_j| > k`),
`N_{j+1}(k) + k ≤ hD1 j (w.filter (· ≤ j)) ≤ evalFun w (j + 1)` whenever `2 ≤ j ≤ D` and
`N_j(k) ≤ hD j w`. -/
theorem oversized_prefix_ambient {D j k : ℕ} (hj : 2 ≤ j) (_hjD : j ≤ D) (hk : 1 ≤ k)
    {w : EntryWord} (hw : ValidWord D w)
    (hlen : k < (w.filter (· ≤ j)).length) (hN : N_binom j k ≤ hD j w) :
    N_binom (j + 1) k + k ≤ hD1 j (w.filter (· ≤ j)) ∧
      N_binom (j + 1) k + k ≤ evalFun w (j + 1) := by
  have hu := validWord_filter_le hw (by omega : 1 ≤ j)
  have hN' : N_binom j k ≤ hD j (w.filter (· ≤ j)) := by
    rw [hD_eq_evalFun (by omega), evalFun_filter_le w j j le_rfl, ← hD_eq_evalFun (by omega)]
    exact hN
  have h1 := oversized_prefix hj hk hu hlen hN'
  have hle_j : ∀ x ∈ w.filter (· ≤ j), x ≤ j := fun x hx => (hu.2 x hx).2
  have hv := validWord_filter_le hw (j := j + 1) (by omega)
  have hflt := evalFun_filter_succ_add (j := j) (by omega) hv.1 (fun x hx => (hv.2 x hx).2)
  rw [filter_le_filter_succ] at hflt
  have heq_v : evalFun (w.filter (· ≤ j + 1)) (j + 1) = evalFun w (j + 1) :=
    evalFun_filter_le w (j + 1) (j + 1) le_rfl
  rw [hD1_eq_evalFun (by omega) hle_j] at h1
  refine ⟨by rw [hD1_eq_evalFun (by omega) hle_j]; exact h1, by omega⟩

private theorem extendCoord_mono_fun {f₁ f₂ : ℕ → ℕ} (hf : ∀ i, f₁ i ≤ f₂ i) (g i : ℕ) :
    extendCoord f₁ g i ≤ extendCoord f₂ g i := by
  induction i with
  | zero => simp [extendCoord]
  | succ i ih =>
    rw [extendCoord, extendCoord]
    split_ifs
    · exact hf (i + 1)
    · have := hf (i + 1); omega

private theorem extendCoord_anti_letter (f : ℕ → ℕ) {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (i : ℕ) :
    extendCoord f g₂ i ≤ extendCoord f g₁ i := by
  induction i with
  | zero => simp [extendCoord]
  | succ i ih =>
    rw [extendCoord, extendCoord]
    split_ifs <;> omega

theorem evalFun_le_of_forall₂ {w₁ w₂ : EntryWord} (h : List.Forall₂ (· ≤ ·) w₁ w₂) :
    ∀ i, evalFun w₂ i ≤ evalFun w₁ i := by
  suffices hgen : ∀ (f₁ f₂ : ℕ → ℕ), (∀ i, f₂ i ≤ f₁ i) →
      ∀ {u₁ u₂ : EntryWord}, List.Forall₂ (· ≤ ·) u₁ u₂ →
        ∀ i, u₂.foldl extendCoord f₂ i ≤ u₁.foldl extendCoord f₁ i from
    hgen _ _ (fun _ => le_rfl) h
  intro f₁ f₂ hf u₁ u₂ hu
  induction hu generalizing f₁ f₂ with
  | nil => exact hf
  | @cons a b l₁ l₂ hab _ ih =>
    intro i
    simp only [List.foldl_cons]
    refine ih _ _ (fun k => ?_) i
    exact (extendCoord_anti_letter f₂ hab k).trans (extendCoord_mono_fun hf a k)

theorem evalFun_lastThree {m i : ℕ} (_hm : 1 ≤ m) (hi : 2 ≤ i) :
    evalFun (List.replicate m 1 ++ [3]) i + (m + 1) = N_binom i (m + 1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one m 2 (by omega)]
    have hp := N_binom_succ_n (j := 1) (n := m) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
    omega
  | succ i hi ih =>
    rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one m (i + 1) (by omega)]
    have hp := N_binom_succ_n (by omega : 1 ≤ i) (n := m)
    omega

private theorem forall₂_of_getElem {w₁ w₂ : EntryWord} (hlen : w₁.length = w₂.length)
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

/-- Any normalized word in dimension `D ≥ 3` attaining `N_D(n) - 2` (`n ≥ 3`) must have
length at least `n + 1`. -/
theorem length_ge_succ_of_N_sub_two {D n : ℕ} (hD3 : 3 ≤ D) (hn3 : 3 ≤ n) {w : EntryWord}
    (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2) : n + 1 ≤ w.length := by
  have hNm1 : N_binom (D - 1) n ≥ 6 := by
    have h1 := N_binom_mono (D - 1) (a := 3) (b := n) hn3
    have h2 : N_binom (D - 1) 3 ≥ 6 := by
      rw [N_binom_eq_choose (by omega)]
      have heq2 : 3 + (D - 1) - 1 = (D - 1) + 2 := by omega
      have hsym : Nat.choose ((D - 1) + 2) (D - 1) = Nat.choose ((D - 1) + 2) 2 := by
        rw [← Nat.choose_symm (by omega : D - 1 ≤ (D - 1) + 2), show (D - 1) + 2 - (D - 1) =
          2 by omega]
      rw [heq2, hsym]
      have hle_c := Nat.choose_le_choose 2 (by omega : 4 ≤ (D - 1) + 2)
      have hch4 : Nat.choose 4 2 = 6 := by decide
      omega
    omega
  have hp := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hp
  have hband_lt : N_binom D (n - 1) < hD D w := by omega
  have hlen_ge : n ≤ w.length := band_le_length (by omega : 1 ≤ D) hband_lt
  by_contra hlt
  have hm_eq : w.length = n := by omega
  by_cases hmid : ∃ t, ∃ (_ : t < n - 1), 2 ≤ w[t]!
  · obtain ⟨t, ht, ht2⟩ := hmid
    have ht_w : t < w.length := by omega
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · cases w with
        | nil => simp at hm_eq; omega
        | cons a rest =>
          simp only [ValidWord, List.head?_cons, Option.some.injEq] at hw
          obtain ⟨rfl, _⟩ := hw
          simp at ht2
      · exact hpos
    let w1 := List.replicate t 1 ++ [2] ++ List.replicate (n - 1 - t) 1
    have hfa : List.Forall₂ (· ≤ ·) w1 w := by
      apply forall₂_of_getElem (by simp [w1, hm_eq]; omega)
      intro idx h1 h2
      rcases lt_trichotomy idx t with hlt_t | rfl | hgt_t
      · have hval : w1[idx] = 1 := by
          dsimp only [w1]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
        rw [hval]
        exact (hw.2 w[idx] (List.getElem_mem h2)).1
      · have hval : w1[idx] = 2 := by
          dsimp only [w1]
          rw [List.getElem_append_left (by simp),
            List.getElem_append_right (by simp)]
          have hl : idx - (List.replicate idx 1).length = 0 := by simp
          simp only [hl, List.getElem_cons_zero]
        rw [hval]
        have heq_w : w[idx]! = w[idx] := getElem!_pos w idx h2
        omega
      · have hval : w1[idx] = 1 := by
          dsimp only [w1]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        rw [hval]
        exact (hw.2 w[idx] (List.getElem_mem h2)).1
    have hle := evalFun_le_of_forall₂ hfa D
    dsimp only [w1] at hle
    have hs := evalFun_singleTwo ht_pos (n - 1 - t) (i := D) (by omega)
    rw [show t + 1 + (n - 1 - t) = n by omega] at hs
    have hsub_ge : 3 ≤ N_binom (D - 1) (n - 1 - t + 1) := by
      have hb2 : 2 ≤ n - 1 - t + 1 := by omega
      have hm1 := N_binom_mono (D - 1) hb2
      have hD2 : 3 ≤ N_binom (D - 1) 2 := by
        rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
          ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
          Nat.choose_one_right]
        exact hD3
      omega
    rw [hD_eq_evalFun (by omega)] at hx
    omega
  · push_neg at hmid
    have hpref : ∀ t (ht : t < n - 1), w[t] = 1 := by
      intro t ht
      have hlt_w : t < w.length := by omega
      have hge1 := (hw.2 w[t] (List.getElem_mem hlt_w)).1
      have hlt2 := hmid t ht
      have heq_w : w[t]! = w[t] := getElem!_pos w t hlt_w
      omega
    have hl_lt : n - 1 < w.length := by omega
    set gl := w[n - 1]
    have hgl_ge1 : 1 ≤ gl := (hw.2 gl (List.getElem_mem hl_lt)).1
    rcases lt_trichotomy gl 2 with h1 | h2 | h3
    · have hrep : w = List.replicate n 1 := by
        apply List.ext_getElem (by simp [hm_eq])
        intro idx hi1 hi2
        rw [List.getElem_replicate]
        rcases lt_or_ge idx (n - 1) with hlt' | hge'
        · exact hpref idx hlt'
        · obtain rfl : idx = n - 1 := by omega
          have : gl = 1 := by omega
          exact this
      rw [hD_eq_evalFun (by omega), hrep, evalFun_replicate_one n D (by omega)] at hx
      omega
    · have hrep : w = List.replicate (n - 1) 1 ++ [2] := by
        apply List.ext_getElem (by simp [hm_eq]; omega)
        intro idx hi1 hi2
        rcases lt_or_ge idx (n - 1) with hlt' | hge'
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          exact hpref idx hlt'
        · obtain rfl : idx = n - 1 := by omega
          rw [List.getElem_append_right (by simp)]
          have hl : n - 1 - (List.replicate (n - 1) 1).length = 0 := by simp
          simp only [hl, List.getElem_cons_zero]
          exact h2
      have hs := evalFun_singleTwo (a := n - 1) (by omega) 0 (i := D) (by omega)
      rw [show n - 1 + 1 + 0 = n by omega, N_binom_one_right, List.replicate_zero,
        List.append_nil] at hs
      rw [hD_eq_evalFun (by omega), hrep] at hx
      omega
    · have hfa : List.Forall₂ (· ≤ ·) (List.replicate (n - 1) 1 ++ [3]) w := by
        apply forall₂_of_getElem (by simp [hm_eq]; omega)
        intro idx hi1 hi2
        rcases lt_or_ge idx (n - 1) with hlt' | hge'
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          exact (hw.2 w[idx] (List.getElem_mem hi2)).1
        · obtain rfl : idx = n - 1 := by omega
          rw [List.getElem_append_right (by simp)]
          have hl : n - 1 - (List.replicate (n - 1) 1).length = 0 := by simp
          simp only [hl, List.getElem_cons_zero]
          omega
      have hle := evalFun_le_of_forall₂ hfa D
      have h3v := evalFun_lastThree (m := n - 1) (i := D) (by omega) (by omega)
      rw [show n - 1 + 1 = n by omega] at h3v
      rw [hD_eq_evalFun (by omega)] at hx
      omega

theorem Phi_N_sub_two {D n : ℕ} (hD3 : 3 ≤ D) (hn3 : 3 ≤ n) :
    Macaulay.Phi D (N_binom D n - 2) = N_binom (D + 1) n - 2 := by
  have hp := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hp
  have hNm1 : 3 ≤ N_binom (D - 1) n := by
    have h1 := N_binom_mono (D - 1) (by omega : 2 ≤ n)
    have h2 : N_binom (D - 1) 2 = D := by
      rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
        ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
        Nat.choose_one_right]
    omega
  have h1 : Nat.choose (n + D - 1 - 1) D < N_binom D n - 2 := by
    rw [show n + D - 1 - 1 = (n - 1) + D - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ D)]
    omega
  have h2 : N_binom D n - 2 ≤ Nat.choose (n + D - 1) D := by
    rw [← N_binom_eq_choose (by omega : 1 ≤ D)]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := D) (by omega : 2 ≤ D) (b := n + D - 1)
    (x := N_binom D n - 2) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + D - 1) D - (N_binom D n - 2) = 2 := by
    rw [← N_binom_eq_choose (by omega : 1 ≤ D)]
    omega
  have hup1 : Macaulay.up (D - 2) 1 = 1 := by
    have hs1 : (1 : ℕ) = Nat.choose (D - 2) (D - 2) := (Nat.choose_self (D - 2)).symm
    conv_lhs => rw [hs1]
    rw [Macaulay.up_choose (by omega) (D - 2), Nat.choose_self]
  have hup2 : Macaulay.up (D - 1) 2 = 2 := by
    have hsum2 : 2 = Nat.choose (D - 1) (D - 1) + 1 := by rw [Nat.choose_self]
    have hlt : 1 < Nat.choose (D - 1) (D - 2) := by
      rw [← Nat.choose_symm (by omega : D - 2 ≤ D - 1),
        show D - 1 - (D - 2) = 1 by omega, Nat.choose_one_right]
      omega
    have hs := Macaulay.up_split (D := D - 2) (a := D - 1) (r := 1) hlt
    rw [show D - 2 + 1 = D - 1 by omega] at hs
    conv_lhs => rw [hsum2]
    rw [hs, show D - 2 + 2 = D - 1 + 1 by omega, Nat.choose_self, hup1]
  rw [hdiff, hup2, show n + D - 1 + 1 = n + (D + 1) - 1 by omega,
    ← N_binom_eq_choose (by omega : 1 ≤ D + 1)] at hb
  have hpos : 2 ≤ N_binom (D + 1) n := by
    have := N_binom_mono (D + 1) (by omega : 2 ≤ n)
    have hval : N_binom (D + 1) 2 = D + 2 := by
      rw [N_binom_eq_choose (by omega), show 2 + (D + 1) - 1 = D + 2 by omega,
        ← Nat.choose_symm (by omega : D + 1 ≤ D + 2),
        show D + 2 - (D + 1) = 1 by omega, Nat.choose_one_right]
    omega
  omega

theorem P_peel_N_sub_two {D n : ℕ} (hD3 : 3 ≤ D) (hn3 : 3 ≤ n) :
    P_peel D (N_binom D n - 2) = N_binom D (n - 1) := by
  have hp := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hp
  have hNm1 : 3 ≤ N_binom (D - 1) n := by
    have h1 := N_binom_mono (D - 1) (by omega : 2 ≤ n)
    have h2 : N_binom (D - 1) 2 = D := by
      rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
        ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
        Nat.choose_one_right]
    omega
  have hPhi_sub1 : Macaulay.Phi (D - 1) (N_binom (D - 1) n - 1) = N_binom D n - 1 := by
    have hp' := N_binom_pascal (j := D - 2) (n := n) (by omega) (by omega)
    rw [show D - 2 + 1 = D - 1 by omega] at hp'
    have hNm2 : 2 ≤ N_binom (D - 2) n := by
      have := N_binom_mono (D - 2) (by omega : 2 ≤ n)
      rcases eq_or_lt_of_le (by omega : 1 ≤ D - 2) with h1 | h2
      · have heq : D - 2 = 1 := h1.symm
        rw [heq, N_binom_one_left]; omega
      · have hval : N_binom (D - 2) 2 = D - 1 := by
          rw [N_binom_eq_choose (by omega), show 2 + (D - 2) - 1 = D - 1 by omega,
            ← Nat.choose_symm (by omega : D - 2 ≤ D - 1),
            show D - 1 - (D - 2) = 1 by omega, Nat.choose_one_right]
        omega
    have ha : Nat.choose (n + (D - 1) - 1 - 1) (D - 1) < N_binom (D - 1) n - 1 := by
      rw [show n + (D - 1) - 1 - 1 = (n - 1) + (D - 1) - 1 by omega,
        ← N_binom_eq_choose (by omega : 1 ≤ D - 1)]
      omega
    have hb2 : N_binom (D - 1) n - 1 ≤ Nat.choose (n + (D - 1) - 1) (D - 1) := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ D - 1)]
      exact Nat.sub_le _ _
    have hband := Macaulay.Phi_band (D := D - 1) (by omega : 2 ≤ D - 1) (b := n + (D - 1) - 1)
      (x := N_binom (D - 1) n - 1) (by simpa [Nat.add_sub_cancel] using ha) hb2
    have hdiff : Nat.choose (n + (D - 1) - 1) (D - 1) - (N_binom (D - 1) n - 1) = 1 := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ D - 1)]
      omega
    have hup1 : Macaulay.up (D - 2) 1 = 1 := by
      have hs1 : (1 : ℕ) = Nat.choose (D - 2) (D - 2) := (Nat.choose_self (D - 2)).symm
      conv_lhs => rw [hs1]
      rw [Macaulay.up_choose (by omega) (D - 2), Nat.choose_self]
    rw [show D - 1 - 1 = D - 2 by omega, hdiff, hup1,
      show n + (D - 1) - 1 + 1 = n + D - 1 by omega, show D - 1 + 1 = D by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ D)] at hband
    have hpos : 1 ≤ N_binom D n := N_binom_pos (by omega)
    omega
  have hPhi_sub2 : Macaulay.Phi (D - 1) (N_binom (D - 1) n - 2) ≤ N_binom D n - 2 := by
    rcases eq_or_lt_of_le hD3 with rfl | hD4
    · rw [show (3 : ℕ) - 1 = 2 by rfl, Phi_2_T_sub (m := n) (r := 2) (by omega) (by omega)]
      have hT2 : N_binom 2 2 = 3 := by decide
      omega
    · rw [Phi_N_sub_two (by omega : 3 ≤ D - 1) hn3, show D - 1 + 1 = D by omega]
  have hL' : Lmax ((D - 1) + 1) (N_binom D n - 2) = N_binom (D - 1) n - 2 := by
    unfold Lmax
    apply Macaulay.Lmax_eq_aux (by omega : 1 ≤ D - 1) hPhi_sub2
    rw [show N_binom (D - 1) n - 2 + 1 = N_binom (D - 1) n - 1 by omega, hPhi_sub1]
    omega
  rw [show D - 1 + 1 = D by omega] at hL'
  unfold P_peel
  rw [hL']
  omega

/-- **Theorem 3a (Universal Top-Minus-Two Dip Lower Bound):**
For every `D ≥ 3`, `n ≥ 3`, and normalized word `w` with `hD D w = N_D(n) - 2`,
`Macaulay.Phi D (N_D(n) - 2) + (n - 1) ≤ hD1 D w`. -/
theorem top_minus_two_lower {D n : ℕ} (hD3 : 3 ≤ D) (hn3 : 3 ≤ n) {w : EntryWord}
    (hw : ValidWord D w) (hx : hD D w = N_binom D n - 2) :
    Macaulay.Phi D (N_binom D n - 2) + (n - 1) ≤ hD1 D w := by
  have hlen : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two hD3 hn3 hw hx
  set u := w.dropLast
  have hu : ValidWord D u := validWord_dropLast hw (by omega)
  have hu_len : n - 1 < u.length := by simp [u]; omega
  have hlt_last : w.length - 1 < w.length := by omega
  set g := w[w.length - 1]
  have hu_take : u = w.take (w.length - 1) := List.dropLast_eq_take
  have hw_eq : w = u ++ [g] := by
    have ht := take_succ_append hlt_last
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w.length), List.take_length] at ht
    simpa [u, hu_take, g] using ht
  have hpeel := P_peel_take_le (by omega : 2 ≤ D) hw (t := w.length) (by omega) le_rfl
  rw [List.take_length, ← hu_take, hx, P_peel_N_sub_two hD3 hn3] at hpeel
  have hov := oversized_prefix (by omega : 2 ≤ D) (by omega : 1 ≤ n - 1) hu hu_len hpeel
  have hev := (evalWord_append_singleton D u g).2
  rw [← hw_eq, hx] at hev
  have hpas := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
  have hpos : 2 ≤ N_binom D n := by
    have := N_binom_mono D (by omega : 2 ≤ n)
    have hval : N_binom D 2 = D + 1 := by
      rw [N_binom_eq_choose (by omega), show 2 + D - 1 = D + 1 by omega,
        ← Nat.choose_symm (by omega : D ≤ D + 1), show D + 1 - D = 1 by omega,
        Nat.choose_one_right]
    omega
  rw [Phi_N_sub_two hD3 hn3]
  omega

theorem evalFun_shift_append {D : ℕ} (hD_pos : 1 ≤ D) {p q : EntryWord} (r δ : ℕ)
    (h_lt : ∀ i, i < D → evalFun p i = evalFun q i)
    (h_D : evalFun p D = evalFun q D + r)
    (h_D1 : evalFun p (D + 1) = evalFun q (D + 1) + δ)
    (v : EntryWord) (hv : ∀ g ∈ v, g ≤ D) :
    (∀ i, i < D → evalFun (p ++ v) i = evalFun (q ++ v) i) ∧
    evalFun (p ++ v) D = evalFun (q ++ v) D + r ∧
    evalFun (p ++ v) (D + 1) = evalFun (q ++ v) (D + 1) + δ + r * v.length := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨by simpa using h_lt, by simpa using h_D, by simpa using h_D1⟩
  | append_singleton v g ih =>
    have hv' : ∀ x ∈ v, x ≤ D := fun x hx => hv x (List.mem_append_left [g] hx)
    have hg : g ≤ D := hv g (List.mem_append_right v List.mem_cons_self)
    obtain ⟨ih_lt, ih_D, ih_D1⟩ := ih hv'
    rw [← List.append_assoc, ← List.append_assoc]
    have hstep_lt : ∀ i, i < D → evalFun (p ++ v ++ [g]) i = evalFun (q ++ v ++ [g]) i := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        rw [evalFun_succ, evalFun_succ, ih_lt (i + 1) hi, ihi (by omega)]
    have hstep_D : evalFun (p ++ v ++ [g]) D = evalFun (q ++ v ++ [g]) D + r := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega)]
      conv_rhs => rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega)]
      rw [hstep_lt (D - 1) (by omega), show (D - 1) + 1 = D by omega, ih_D]
      omega
    have hstep_D1 : evalFun (p ++ v ++ [g]) (D + 1) =
        evalFun (q ++ v ++ [g]) (D + 1) + δ + r * (v ++ [g]).length := by
      rw [evalFun_succ, if_neg (by omega), evalFun_succ, if_neg (by omega),
        ih_D1, hstep_D, List.length_append, List.length_cons, List.length_nil]
      ring
    exact ⟨hstep_lt, hstep_D, hstep_D1⟩

theorem evalFun_init_D_rep (D r : ℕ) (hD_pos : 1 ≤ D) :
    (∀ i, i < D → evalFun ([1] ++ List.replicate r D) i = evalFun [1] i) ∧
    evalFun ([1] ++ List.replicate r D) D = 1 + r ∧
    evalFun ([1] ++ List.replicate r D) (D + 1) = N_binom 2 (r + 1) := by
  induction r with
  | zero => simp [evalFun_singleton]
  | succ r ih =>
    obtain ⟨ih_lt, ih_D, ih_D1⟩ := ih
    rw [List.replicate_succ', ← List.append_assoc]
    have hlt : ∀ i, i < D →
        evalFun (([1] ++ List.replicate r D) ++ [D]) i = evalFun [1] i := by
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        rw [evalFun_succ, if_pos (by omega), ih_lt (i + 1) hi]
    have hD_eq : evalFun (([1] ++ List.replicate r D) ++ [D]) D = 1 + (r + 1) := by
      have hD_step : evalFun (([1] ++ List.replicate r D) ++ [D]) D =
          evalFun ([1] ++ List.replicate r D) D +
            evalFun (([1] ++ List.replicate r D) ++ [D]) (D - 1) := by
        have h := evalFun_succ ([1] ++ List.replicate r D) D (D - 1)
        rwa [show (D - 1) + 1 = D by omega, if_neg (by omega)] at h
      rw [hD_step, hlt (D - 1) (by omega), ih_D, evalFun_singleton]
      omega
    have hD1_eq : evalFun (([1] ++ List.replicate r D) ++ [D]) (D + 1) = N_binom 2 (r + 2) := by
      rw [evalFun_succ, if_neg (by omega), ih_D1, hD_eq]
      have hp := N_binom_succ_n (j := 1) (n := r + 1) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show r + 1 + 1 = r + 2 by omega] at hp
      omega
    exact ⟨hlt, hD_eq, hD1_eq⟩

/-- Explicit near-extremal family `W_{D,n} = 1 D^{D-2} 1^{n-3} 2 1` (`D ≥ 3, n ≥ 3`). -/
def W_Dn (D n : ℕ) : EntryWord :=
  [1] ++ List.replicate (D - 2) D ++ List.replicate (n - 3) 1 ++ [2, 1]

theorem W_Dn_valid {D n : ℕ} (hD3 : 3 ≤ D) : ValidWord D (W_Dn D n) := by
  refine ⟨by simp [W_Dn], fun g hg => ?_⟩
  simp only [W_Dn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hg
  rcases hg with ((rfl | ⟨-, rfl⟩) | ⟨-, rfl⟩) | (rfl | rfl) <;> omega

theorem W_Dn_eval {D n : ℕ} (hD3 : 3 ≤ D) (hn3 : 3 ≤ n) :
    hD D (W_Dn D n) = N_binom D n - 2 ∧
      hD1 D (W_Dn D n) + (D + 2) = N_binom (D + 1) n + (D - 2) * (n - 1) + N_binom 2 (D - 1) := by
  have hp_init := evalFun_init_D_rep D (D - 2) (by omega)
  obtain ⟨h_lt, h_D, h_D1⟩ := hp_init
  rw [show 1 + (D - 2) = D - 1 by omega] at h_D
  rw [show D - 2 + 1 = D - 1 by omega] at h_D1
  have h_D' : evalFun ([1] ++ List.replicate (D - 2) D) D = evalFun [1] D + (D - 2) := by
    rw [evalFun_singleton]; omega
  have h_D1' : evalFun ([1] ++ List.replicate (D - 2) D) (D + 1) =
      evalFun [1] (D + 1) + (N_binom 2 (D - 1) - 1) := by
    rw [evalFun_singleton]
    have hpos := N_binom_pos (by omega : 1 ≤ D - 1) (j := 2)
    omega
  let v := List.replicate (n - 3) 1 ++ [2, 1]
  have hv_le : ∀ g ∈ v, g ≤ D := by
    intro g hg
    simp only [v, List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with ⟨-, rfl⟩ | rfl | rfl <;> omega
  have hsh := evalFun_shift_append (by omega : 1 ≤ D) (D - 2) (N_binom 2 (D - 1) - 1)
    h_lt h_D' h_D1' v hv_le
  have hW_eq : W_Dn D n = ([1] ++ List.replicate (D - 2) D) ++ v := by
    simp [W_Dn, v, List.append_assoc]
  have hq_eq : [1] ++ v = List.replicate (n - 2) 1 ++ [2] ++ List.replicate 1 1 := by
    have hr : List.replicate (n - 2) 1 = 1 :: List.replicate (n - 3) 1 := by
      rw [show n - 2 = (n - 3) + 1 by omega, List.replicate_succ]
    simp [v, hr, List.append_assoc]
  have hsD := evalFun_singleTwo (a := n - 2) (by omega) 1 (i := D) (by omega)
  have hsD1 := evalFun_singleTwo (a := n - 2) (by omega) 1 (i := D + 1) (by omega)
  rw [show n - 2 + 1 + 1 = n by omega, show (1 : ℕ) + 1 = 2 by rfl] at hsD hsD1
  have hND2 : N_binom (D - 1) 2 = D := by
    rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
      ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) = 1 by omega,
      Nat.choose_one_right]
  have hND12 : N_binom D 2 = D + 1 := by
    rw [N_binom_eq_choose (by omega), show 2 + D - 1 = D + 1 by omega,
      ← Nat.choose_symm (by omega : D ≤ D + 1), show D + 1 - D = 1 by omega,
      Nat.choose_one_right]
  rw [hND2] at hsD
  rw [← hq_eq] at hsD
  rw [Nat.add_sub_cancel, hND12, ← hq_eq] at hsD1
  have hv_len : v.length = n - 1 := by simp [v]; omega
  have hN2pos : 1 ≤ N_binom 2 (D - 1) := N_binom_pos (by omega)
  rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) (fun g hg => ((W_Dn_valid hD3).2 g hg).2),
    hW_eq]
  obtain ⟨-, hsh_D, hsh_D1⟩ := hsh
  rw [hv_len] at hsh_D1
  refine ⟨by omega, by omega⟩

/-- **Theorem 3a (Exact `D = 3` Closed Form at Top-Minus-Two):**
In dimension `D = 3`, `W_{3,n}` achieves the universal lower bound identically for every `n ≥ 3`. -/
theorem top_minus_two_D3_exact {n : ℕ} (hn3 : 3 ≤ n) :
    hD 3 (W_Dn 3 n) = N_binom 3 n - 2 ∧
    hD1 3 (W_Dn 3 n) = Macaulay.Phi 3 (N_binom 3 n - 2) + (n - 1) ∧
    (∀ w : EntryWord, ValidWord 3 w → hD 3 w = N_binom 3 n - 2 →
      hD1 3 (W_Dn 3 n) ≤ hD1 3 w) := by
  obtain ⟨hD_val, hD1_val⟩ := W_Dn_eval (by omega : 3 ≤ 3) hn3
  have hN22 : N_binom 2 2 = 3 := by decide
  rw [show (3 : ℕ) + 2 = 5 by rfl, show (3 : ℕ) - 2 = 1 by rfl, Nat.one_mul,
    show (3 : ℕ) - 1 = 2 by rfl, hN22, show (3 : ℕ) + 1 = 4 by rfl] at hD1_val
  have heq : hD1 3 (W_Dn 3 n) = Macaulay.Phi 3 (N_binom 3 n - 2) + (n - 1) := by
    have hphi := Phi_N_sub_two (by omega : 3 ≤ 3) hn3
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hphi
    rw [hphi]
    have hpos : 2 ≤ N_binom 4 n := by
      have := N_binom_mono 4 (by omega : 2 ≤ n)
      have hval : N_binom 4 2 = 5 := by decide
      omega
    omega
  exact ⟨hD_val, heq, fun w hw hx => heq ▸ top_minus_two_lower (by omega) hn3 hw hx⟩

/-- Concrete non-vacuous `decide` witnesses for `W_{D,n}` and `Φ_3(N_3(3) - 2) + 2 = 15`. -/
theorem thm3a_sanity :
    W_Dn 3 3 = [1, 3, 2, 1] ∧
    W_Dn 4 4 = [1, 4, 4, 1, 2, 1] ∧
    hD 3 (W_Dn 3 3) = 8 ∧
    hD1 3 (W_Dn 3 3) = 15 ∧
    hD 4 (W_Dn 4 4) = 33 ∧
    hD1 4 (W_Dn 4 4) = 62 := by
  decide

/-! ## 8. Stretch Theorems: Secant Lemma, n₀(D) Witnesses, D = 3 Six-Hole Law, and E_4 -/

/-! ### 8A. Binomial Lift Secant Lemma and Φ Secant Lower Bound -/

theorem up_zero_self (D : ℕ) : Macaulay.up D 0 = 0 := by
  cases D <;> simp [Macaulay.up]

private theorem choose_absorption (a k : ℕ) :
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
          (a + 2) * Nat.choose (a + 1) (k + 1) := by
        nlinarith
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, hp1] using hmul

private theorem choose_diff_mul (a k : ℕ) :
    (a - k) * Nat.choose a k = (k + 1) * Nat.choose a (k + 1) := by
  induction a generalizing k with
  | zero =>
    cases k <;> simp
  | succ a ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases le_or_gt (k + 1) a with hka | hka
      · have hp : Nat.choose (a + 1) (k + 1) = Nat.choose a k + Nat.choose a (k + 1) :=
          Nat.choose_succ_succ a k
        have hab : (k + 2) * Nat.choose (a + 1) (k + 2) = (a + 1) * Nat.choose a (k + 1) :=
          choose_absorption a (k + 1)
        have ihk := ih k
        have hsub : a + 1 - (k + 1) = a - k := by omega
        have hadd : a - k + (k + 1) = a + 1 := by omega
        rw [hsub, hp, hab]
        nlinarith
      · have h0 : a + 1 - (k + 1) = 0 := by omega
        have hlt : a + 1 < k + 2 := by omega
        rw [h0, Nat.choose_eq_zero_of_lt hlt]
        simp

/-- **Binomial Lift Secant Lemma (Lemma A1):**
For `1 ≤ m`, `1 ≤ u`, and `y ≤ N_m(u)`, `(m + 1) * U_m(y) ≤ (u + m) * y`,
with strict inequality whenever `0 < y < N_m(u)`. -/
theorem binomial_lift_secant {m u y : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u) (hy : y ≤ N_binom m u) :
    (m + 1) * Macaulay.up m y ≤ (u + m) * y ∧
      (0 < y → y < N_binom m u → (m + 1) * Macaulay.up m y < (u + m) * y) := by
  induction m, hm using Nat.le_induction generalizing u y with
  | base =>
    rw [N_binom_one_left] at hy ⊢
    rw [Macaulay.up_one]
    have hab : 2 * Nat.choose (y + 1) 2 = (y + 1) * y := by
      have h := choose_absorption y 1
      rwa [Nat.choose_one_right] at h
    rw [show (1 : ℕ) + 1 = 2 by rfl, hab]
    exact ⟨by nlinarith, fun hy0 hylt => by nlinarith⟩
  | succ m hm ih =>
    have hN_eq : N_binom (m + 1) u = Nat.choose (u + m) (m + 1) := by
      rw [N_binom_eq_choose (by omega), show u + (m + 1) - 1 = u + m by omega]
    rcases Nat.eq_zero_or_pos y with rfl | hy_pos
    · rw [up_zero_self]
      exact ⟨by simp, fun h => by omega⟩
    · rcases eq_or_lt_of_le hy with rfl | hy_lt
      · rw [hN_eq, Macaulay.up_choose (by omega) (u + m)]
        have hab := choose_absorption (u + m) (m + 1)
        rw [show m + 1 + 1 = m + 2 by rfl, show u + m + 1 = u + (m + 1) by omega] at hab ⊢
        exact ⟨by omega, fun _ hlt => by omega⟩
      · have hy_lt_ch : y < Nat.choose (u + m) (m + 1) := hN_eq ▸ hy_lt
        set a := Macaulay.top (m + 1) y
        have htop := Macaulay.top_spec (D := m + 1) (by omega) hy_pos
        have hle_a : m + 1 ≤ a := Macaulay.le_top (D := m + 1) (by omega) hy_pos
        have ha_lt : a < u + m := by
          by_contra h
          rw [not_lt] at h
          have hc := Nat.choose_le_choose (m + 1) h
          have : y < y := lt_of_lt_of_le (lt_of_lt_of_le hy_lt_ch hc) htop.1
          omega
        set r := y - Nat.choose a (m + 1)
        have hy_split : y = Nat.choose a (m + 1) + r := (Nat.add_sub_cancel' htop.1).symm
        have hr_lt : r < Nat.choose a m := by
          have htop' : Nat.choose a (m + 1) ≤ y ∧ y < Nat.choose (a + 1) (m + 1) := htop
          have hp := Nat.choose_succ_succ a m
          change Nat.choose (a + 1) (m + 1) = Nat.choose a m + Nat.choose a (m + 1) at hp
          omega
        have hih := (ih (u := a - m + 1) (y := r) (by omega) (by
          rw [N_binom_eq_choose hm, show a - m + 1 + m - 1 = a by omega]
          exact hr_lt.le)).1
        rw [show a - m + 1 + m = a + 1 by omega] at hih
        have hup_unfold : Macaulay.up (m + 1) y =
            Nat.choose (a + 1) (m + 2) + Macaulay.up m r := by
          conv_lhs => simp only [Macaulay.up, if_neg (Nat.ne_of_gt hy_pos)]
        have hab := choose_absorption a (m + 1)
        have hdm := choose_diff_mul a m
        set d := a - m
        have hd_pos : 1 ≤ d := by omega
        have ha_eq : a = m + d := by omega
        rw [ha_eq] at ha_lt hr_lt hab hdm hih hup_unfold hy_split
        rw [show m + 1 + 1 = m + 2 by rfl] at hab
        set C0 := Nat.choose (m + d) (m + 1)
        set C1 := Nat.choose (m + d + 1) (m + 2)
        set Cm := Nat.choose (m + d) m
        set U := Macaulay.up m r
        set t := u - (d + 1)
        have hu_eq : u = d + t + 1 := by omega
        have hC1' : (m + 1) * ((m + 2) * C1) = (m + d + 1) * ((m + 1) * C0) := by
          calc (m + 1) * ((m + 2) * C1) = (m + 1) * ((m + d + 1) * C0) := by rw [hab]
            _ = (m + d + 1) * ((m + 1) * C0) := by ring
        have hU' : (m + 1) * ((m + 2) * U) ≤ (m + 2) * ((m + d + 1) * r) := by
          calc (m + 1) * ((m + 2) * U) = (m + 2) * ((m + 1) * U) := by ring
            _ ≤ (m + 2) * ((m + d + 1) * r) := Nat.mul_le_mul_left (m + 2) hih
        have hC0' : (t + 1) * ((m + 1) * C0) = (t + 1) * d * Cm := by
          rw [← hdm]; ring
        have hCm_mul : (t + 1) * d * (r + 1) ≤ (t + 1) * d * Cm :=
          Nat.mul_le_mul_left ((t + 1) * d) hr_lt
        have htd : 1 ≤ (t + 1) * d := Nat.mul_pos (Nat.succ_pos t) hd_pos
        have hmul : (m + 1) * ((m + 2) * (C1 + U)) <
            (m + 1) * ((u + (m + 1)) * (C0 + r)) := by
          rw [hu_eq]
          have h_lhs : (m + 1) * ((m + 2) * (C1 + U)) ≤
              (m + d + 1) * ((m + 1) * C0) + (m + 2) * ((m + d + 1) * r) := by
            calc (m + 1) * ((m + 2) * (C1 + U))
                = (m + 1) * ((m + 2) * C1) + (m + 1) * ((m + 2) * U) := by ring
              _ ≤ (m + d + 1) * ((m + 1) * C0) + (m + 2) * ((m + d + 1) * r) := by omega
          have h_rhs : (m + d + 1) * ((m + 1) * C0) + (m + 2) * ((m + d + 1) * r) + 1 ≤
              (m + 1) * ((d + t + 1 + (m + 1)) * (C0 + r)) := by
            have hrem : 0 ≤ t * ((m + d + 1) * r) := Nat.zero_le _
            calc (m + d + 1) * ((m + 1) * C0) + (m + 2) * ((m + d + 1) * r) + 1
                ≤ (m + d + 1) * ((m + 1) * C0) + (m + 2) * ((m + d + 1) * r) +
                    (t + 1) * d + t * ((m + d + 1) * r) := by omega
              _ = (m + d + 1) * ((m + 1) * C0) + (t + 1) * d * (r + 1) +
                    (m + 1) * ((d + t + 1 + (m + 1)) * r) := by ring
              _ ≤ (m + d + 1) * ((m + 1) * C0) + (t + 1) * ((m + 1) * C0) +
                    (m + 1) * ((d + t + 1 + (m + 1)) * r) := by omega
              _ = (m + 1) * ((d + t + 1 + (m + 1)) * (C0 + r)) := by ring
          omega
        have hmul' : (m + 1) * ((m + 2) * Macaulay.up (m + 1) y) <
            (m + 1) * ((u + (m + 1)) * y) := by
          rwa [hup_unfold, hy_split]
        have hstrict : (m + 2) * Macaulay.up (m + 1) y < (u + (m + 1)) * y := by
          by_contra h
          rw [not_lt] at h
          have := Nat.mul_le_mul_left (m + 1) h
          omega
        exact ⟨hstrict.le, fun _ _ => hstrict⟩

/-- **Secant Lower Bound on `Φ_{j-1}` (Corollary A2):**
For `3 ≤ j`, `1 ≤ u ≤ i`, and `d ≤ N_{j-2}(u)`,
`(j - 1) * (N_j(i) - N_{j-1}(u)) + (u + j - 2) * d ≤
  (j - 1) * Φ_{j-1}(N_{j-1}(i) - N_{j-2}(u) + d)`. -/
theorem Phi_secant_lower {j i u d : ℕ} (hj : 3 ≤ j) (hu : 1 ≤ u) (hui : u ≤ i)
    (hd : d ≤ N_binom (j - 2) u) :
    (j - 1) * (N_binom j i - N_binom (j - 1) u) + (u + j - 2) * d ≤
      (j - 1) * Macaulay.Phi (j - 1) (N_binom (j - 1) i - N_binom (j - 2) u + d) := by
  have hpas_i := N_binom_pascal (j := j - 2) (n := i) (by omega) (by omega)
  rw [show j - 2 + 1 = j - 1 by omega] at hpas_i
  have hpas_ji := N_binom_pascal (j := j - 1) (n := i) (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at hpas_ji
  have hmono_u : N_binom (j - 2) u ≤ N_binom (j - 2) i := N_binom_mono (j - 2) hui
  have hle_ui : N_binom (j - 1) u ≤ N_binom (j - 1) i := N_binom_mono (j - 1) hui
  by_cases h0 : u = i ∧ d = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hp_j := N_binom_pascal (j := j - 1) (n := u) (by omega) hu
    rw [show j - 1 + 1 = j by omega] at hp_j
    have hsub1 : N_binom (j - 1) u - N_binom (j - 2) u + 0 = N_binom (j - 1) (u - 1) := by omega
    have hphi := Phi_N_binom (j := j - 1) (by omega) (u - 1)
    rw [show j - 1 + 1 = j by omega] at hphi
    rw [hsub1, hphi, Nat.mul_zero, Nat.add_zero,
      show N_binom j u - N_binom (j - 1) u = N_binom j (u - 1) by omega]
  · have hstrict_low : N_binom (j - 1) (i - 1) < N_binom (j - 1) i - N_binom (j - 2) u + d := by
      rcases eq_or_lt_of_le hui with rfl | hui_lt
      · have hd_pos : 0 < d := by omega
        omega
      · have hlt2 : N_binom (j - 2) u < N_binom (j - 2) i :=
          N_binom_strictMono (by omega : 1 ≤ j - 2) hui_lt
        omega
    have h1 : Nat.choose (i + (j - 1) - 1 - 1) (j - 1) <
        N_binom (j - 1) i - N_binom (j - 2) u + d := by
      rw [show i + (j - 1) - 1 - 1 = i - 1 + (j - 1) - 1 by omega,
        ← N_binom_eq_choose (by omega : 1 ≤ j - 1)]
      exact hstrict_low
    have h2 : N_binom (j - 1) i - N_binom (j - 2) u + d ≤
        Nat.choose (i + (j - 1) - 1) (j - 1) := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ j - 1)]
      omega
    have hb := Macaulay.Phi_band (D := j - 1) (by omega) (b := i + (j - 1) - 1)
      (x := N_binom (j - 1) i - N_binom (j - 2) u + d)
      (by simpa [Nat.add_sub_cancel] using h1) h2
    have hdiff : Nat.choose (i + (j - 1) - 1) (j - 1) -
        (N_binom (j - 1) i - N_binom (j - 2) u + d) = N_binom (j - 2) u - d := by
      rw [← N_binom_eq_choose (by omega : 1 ≤ j - 1)]
      omega
    rw [show j - 1 - 1 = j - 2 by omega, hdiff,
      show i + (j - 1) - 1 + 1 = i + j - 1 by omega, show j - 1 + 1 = j by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ j) i] at hb
    set y := N_binom (j - 2) u - d
    have hsec := (binomial_lift_secant (m := j - 2) (u := u) (y := y)
      (by omega) hu (Nat.sub_le _ _)).1
    rw [show j - 2 + 1 = j - 1 by omega, show u + (j - 2) = u + j - 2 by omega] at hsec
    have hab := choose_absorption (u + j - 3) (j - 2)
    rw [show j - 2 + 1 = j - 1 by omega, show u + j - 3 + 1 = u + (j - 1) - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ j - 1) u,
      show u + j - 3 = u + (j - 2) - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ j - 2) u,
      show u + (j - 1) - 1 = u + j - 2 by omega] at hab
    have hy_add : y + d = N_binom (j - 2) u := Nat.sub_add_cancel hd
    have hji_le : N_binom (j - 1) u ≤ N_binom j i := by omega
    have hji_add : (N_binom j i - N_binom (j - 1) u) + N_binom (j - 1) u = N_binom j i :=
      Nat.sub_add_cancel hji_le
    nlinarith

/-! ### 8B. Theorem B1: Explicit `U_{D,n}` and `V_{D,a}` Lower Bounds on `n₀(D)` -/

private theorem evalFun_append_ones_binom {D b₀ : ℕ} (hD : 2 ≤ D) (hb0 : 1 ≤ b₀)
    (u : EntryWord) (h_lt : ∀ i, i < D → evalFun u i = N_binom i b₀) (m : ℕ) :
    (∀ i, i < D → evalFun (u ++ List.replicate m 1) i = N_binom i (m + b₀)) ∧
    evalFun (u ++ List.replicate m 1) D + N_binom D b₀ =
      N_binom D (m + b₀) + evalFun u D ∧
    evalFun (u ++ List.replicate m 1) (D + 1) + m * N_binom D b₀ + N_binom (D + 1) b₀ =
      N_binom (D + 1) (m + b₀) + evalFun u (D + 1) + m * evalFun u D := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact ⟨h_lt, Nat.add_comm _ _, Nat.add_comm _ _⟩
  | succ m ih =>
    obtain ⟨ih_lt, ih_D, ih_D1⟩ := ih
    rw [List.replicate_succ', ← List.append_assoc]
    have h_lt' : ∀ i, i < D → evalFun ((u ++ List.replicate m 1) ++ [1]) i =
        N_binom i (m + 1 + b₀) := by
      intro i hi
      induction i with
      | zero =>
        rw [evalFun_zero, N_binom_zero_left (by omega)]
      | succ i ihi =>
        have h1 := evalFun_succ (u ++ List.replicate m 1) 1 i
        rw [h1, if_neg (by omega), ih_lt (i + 1) hi, ihi (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · rw [N_binom_zero_left (by omega), N_binom_one_left, N_binom_one_left]
          omega
        · rw [show m + 1 + b₀ = (m + b₀) + 1 by omega,
            N_binom_succ_n (j := i) (n := m + b₀) hi_pos]
    have hD' : evalFun ((u ++ List.replicate m 1) ++ [1]) D + N_binom D b₀ =
        N_binom D (m + 1 + b₀) + evalFun u D := by
      have h1 := evalFun_succ (u ++ List.replicate m 1) 1 (D - 1)
      rw [show D - 1 + 1 = D by omega, if_neg (by omega), h_lt' (D - 1) (by omega)] at h1
      have hp := N_binom_succ_n (j := D - 1) (n := m + b₀) (by omega)
      rw [show D - 1 + 1 = D by omega, show m + b₀ + 1 = m + 1 + b₀ by omega] at hp
      omega
    have hD1' : evalFun ((u ++ List.replicate m 1) ++ [1]) (D + 1) +
        (m + 1) * N_binom D b₀ + N_binom (D + 1) b₀ =
        N_binom (D + 1) (m + 1 + b₀) + evalFun u (D + 1) + (m + 1) * evalFun u D := by
      have h1 := evalFun_succ (u ++ List.replicate m 1) 1 D
      rw [if_neg (by omega)] at h1
      have hp := N_binom_succ_n (j := D) (n := m + b₀) (by omega)
      rw [show m + b₀ + 1 = m + 1 + b₀ by omega] at hp
      have hm1 : (m + 1) * N_binom D b₀ = m * N_binom D b₀ + N_binom D b₀ := Nat.succ_mul _ _
      have hm2 : (m + 1) * evalFun u D = m * evalFun u D + evalFun u D := Nat.succ_mul _ _
      omega
    exact ⟨h_lt', hD', hD1'⟩

private theorem evalFun_append_three_high {D n : ℕ} (hD : 4 ≤ D) (hn : 2 ≤ n)
    (v : EntryWord) (h_lt : ∀ i, 1 ≤ i → i < D → evalFun v i = N_binom i (n - 1)) :
    (∀ j, 3 ≤ j → j < D → evalFun (v ++ [3]) j + n = N_binom j n) ∧
    evalFun (v ++ [3]) D + n = evalFun v D + N_binom (D - 1) n := by
  have hmid : ∀ j, 3 ≤ j → j < D → evalFun (v ++ [3]) j + n = N_binom j n := by
    intro j hj3 hjD
    induction j, hj3 using Nat.le_induction with
    | base =>
      have h3 := evalFun_succ v 3 2
      rw [show (2 : ℕ) + 1 = 3 by rfl, if_neg (by omega)] at h3
      have h2 := evalFun_succ v 3 1
      rw [show (1 : ℕ) + 1 = 2 by rfl, if_pos (by omega)] at h2
      rw [h3, h2, h_lt 3 (by omega) hjD, h_lt 2 (by omega) (by omega)]
      have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
      have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
      omega
    | succ j hj3 ih =>
      have hstep := evalFun_succ v 3 j
      rw [if_neg (by omega)] at hstep
      have ihj := ih (by omega)
      rw [h_lt (j + 1) (by omega) hjD] at hstep
      have hp := N_binom_pascal (j := j) (n := n) (by omega) (by omega)
      have hle : n ≤ N_binom j n := by
        have hm := N_binom_mono j (by omega : 2 ≤ n)
        have hpos := N_binom_pos (by omega : 1 ≤ n) (j := j)
        have hp' := N_binom_pascal (j := j - 1) (n := n) (by omega) (by omega)
        rw [show j - 1 + 1 = j by omega] at hp'
        have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl (by omega)
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
        rcases eq_or_lt_of_le (by omega : 2 ≤ j - 1) with hj2 | hj2
        · rw [← hj2] at hp'; omega
        · have h1 : n ≤ N_binom 2 n := by omega
          have h2 : N_binom 2 n ≤ N_binom (j - 1) n := by
            have hmono_j : ∀ a, 2 ≤ a → N_binom 2 n ≤ N_binom a n := by
              intro a ha
              induction a, ha using Nat.le_induction with
              | base => exact le_rfl
              | succ a ha iha =>
                have hp_a := N_binom_pascal (j := a) (n := n) (by omega) (by omega)
                have hp_pos := N_binom_pos (by omega : 1 ≤ n - 1) (j := a + 1)
                omega
            exact hmono_j (j - 1) (by omega)
          omega
      omega
  have hD_eq : evalFun (v ++ [3]) D + n = evalFun v D + N_binom (D - 1) n := by
    have hstep := evalFun_succ v 3 (D - 1)
    rw [show D - 1 + 1 = D by omega, if_neg (by omega)] at hstep
    have hm := hmid (D - 1) (by omega) (by omega)
    omega
  exact ⟨hmid, hD_eq⟩

/-- Witness word `U_{D,n} = 1 D^{n-2} 1^{n-2} 3` beating `W_{D,n}` for `3 ≤ n < D`. -/
def U_Dn (D n : ℕ) : EntryWord :=
  [1] ++ List.replicate (n - 2) D ++ List.replicate (n - 2) 1 ++ [3]

theorem U_Dn_valid {D n : ℕ} (hD : 3 ≤ D) : ValidWord D (U_Dn D n) := by
  refine ⟨by simp [U_Dn], fun g hg => ?_⟩
  simp only [U_Dn, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
  rcases hg with ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl <;> omega

theorem U_Dn_eval {D n : ℕ} (hD4 : 4 ≤ D) (hn3 : 3 ≤ n) :
    hD D (U_Dn D n) = N_binom D n - 2 ∧
      hD1 D (U_Dn D n) + 3 = N_binom (D + 1) n + (n - 2) * (n - 2) + N_binom 2 (n - 1) := by
  let u0 := [1] ++ List.replicate (n - 2) D
  have hp0 := evalFun_init_D_rep D (n - 2) (by omega)
  obtain ⟨h0_lt, h0_D, h0_D1⟩ := hp0
  rw [show 1 + (n - 2) = n - 1 by omega] at h0_D
  rw [show n - 2 + 1 = n - 1 by omega] at h0_D1
  have h0_lt' : ∀ i, i < D → evalFun u0 i = N_binom i 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [evalFun_zero, N_binom_zero_left le_rfl]
    · rw [h0_lt i hi, evalFun_singleton, N_binom_one_right]
  have hp1 := evalFun_append_ones_binom (D := D) (b₀ := 1) (by omega) le_rfl u0 h0_lt' (n - 2)
  obtain ⟨h1_lt, h1_D, h1_D1⟩ := hp1
  rw [show n - 2 + 1 = n - 1 by omega] at h1_lt h1_D h1_D1
  simp only [N_binom_one_right] at h1_D h1_D1
  let v := u0 ++ List.replicate (n - 2) 1
  have hp3 := evalFun_append_three_high hD4 (by omega : 2 ≤ n) v (fun i _ hi => h1_lt i hi)
  obtain ⟨_, h3_D⟩ := hp3
  have hU_eq : U_Dn D n = v ++ [3] := rfl
  have hpas_D := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas_D
  have hpas_D1 := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
  have h_le2 : 2 ≤ N_binom D n := by
    have := N_binom_mono D (by omega : 2 ≤ n)
    have hp := N_binom_pascal (j := D - 1) (n := 2) (by omega) (by omega)
    rw [show D - 1 + 1 = D by omega, show (2 : ℕ) - 1 = 1 by rfl, N_binom_one_right] at hp
    have hpos := N_binom_pos (by omega : 1 ≤ 2) (j := D - 1)
    omega
  have hD_val : evalFun (v ++ [3]) D = N_binom D n - 2 := by
    dsimp only [v, u0] at h3_D ⊢
    dsimp only [u0] at h1_D
    omega
  have hD1_step := evalFun_succ v 3 D
  rw [if_neg (by omega)] at hD1_step
  have hv_valid : ∀ g ∈ U_Dn D n, g ≤ D := fun g hg => ((U_Dn_valid (by omega : 3 ≤ D)).2 g hg).2
  rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) hv_valid, hU_eq]
  refine ⟨hD_val, ?_⟩
  rw [hD1_step, hD_val]
  dsimp only [v, u0]
  dsimp only [u0] at h1_D1
  rw [h0_D] at h1_D1
  have hmul : (n - 2) * (n - 1) = (n - 2) * (n - 2) + (n - 2) := by
    have hge : 1 ≤ n - 1 := by omega
    calc (n - 2) * (n - 1) = (n - 2) * ((n - 2) + 1) := by congr 1; omega
      _ = (n - 2) * (n - 2) + (n - 2) := by ring
  rw [hmul] at h1_D1
  omega

/-- **Theorem B1a (`U_{D,n}` beats `W_{D,n}` for `3 ≤ n < D`):**
For `4 ≤ D` and `3 ≤ n < D`, `U_{D,n}` achieves the same `H_D = N_D(n) - 2` with
strictly smaller `H_{D+1}` than `W_{D,n}`, forcing `n₀(D) ≥ D`. -/
theorem U_Dn_beats_W_Dn {D n : ℕ} (hD4 : 4 ≤ D) (hn3 : 3 ≤ n) (hnD : n < D) :
    hD D (U_Dn D n) = hD D (W_Dn D n) ∧ hD1 D (U_Dn D n) < hD1 D (W_Dn D n) := by
  obtain ⟨hDU, h1U⟩ := U_Dn_eval hD4 hn3
  obtain ⟨hDW, h1W⟩ := W_Dn_eval (by omega : 3 ≤ D) hn3
  have hN2n : 2 * N_binom 2 (n - 1) = (n - 1) * n := by
    have h := choose_absorption (n - 1) 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (n - 1),
      show n - 1 + 1 = n by omega] at h
    rw [mul_comm n (n - 1)] at h
    exact h
  have hN2D : 2 * N_binom 2 (D - 1) = (D - 1) * D := by
    have h := choose_absorption (D - 1) 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (D - 1),
      show D - 1 + 1 = D by omega] at h
    rw [mul_comm D (D - 1)] at h
    exact h
  set d := D - n
  have hd_pos : 1 ≤ d := by omega
  have hD_eq : D = n + d := by omega
  set m := n - 2
  have hm_pos : 1 ≤ m := by omega
  have hn_eq : n = m + 2 := by omega
  refine ⟨by omega, ?_⟩
  rw [hD_eq] at h1U h1W hN2D ⊢
  rw [hn_eq] at h1U h1W hN2n hN2D ⊢
  rw [show m + 2 + d - 2 = m + d by omega, show m + 2 + d - 1 = m + d + 1 by omega,
    show m + 2 - 1 = m + 1 by omega] at h1W
  rw [show m + 2 - 1 = m + 1 by omega] at h1U hN2n
  rw [show m + 2 + d - 1 = m + d + 1 by omega] at hN2D
  nlinarith

/-- Witness word `V_{D,a} = 1 D^a 1 D 1^{D+a-1} 3` at `n = D + 2 + a` beating `W_{D,n}`
for `3a + 8 ≤ D`. -/
def V_Da (D a : ℕ) : EntryWord :=
  [1] ++ List.replicate a D ++ [1, D] ++ List.replicate (D + a - 1) 1 ++ [3]

theorem V_Da_valid {D a : ℕ} (hD : 3 ≤ D) : ValidWord D (V_Da D a) := by
  refine ⟨by simp [V_Da], fun g hg => ?_⟩
  simp only [V_Da, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hg
  rcases hg with (((rfl | ⟨_, rfl⟩) | (rfl | rfl)) | ⟨_, rfl⟩) | rfl <;> omega

theorem V_Da_eval {D a : ℕ} (hD4 : 4 ≤ D) :
    hD D (V_Da D a) = N_binom D (D + 2 + a) - 2 ∧
      hD1 D (V_Da D a) + 2 =
        N_binom (D + 1) (D + 2 + a) + (D + a - 1) * (D + a) +
          N_binom 2 (a + 1) + 2 * D + 2 * a := by
  let u0 := [1] ++ List.replicate a D
  have hp0 := evalFun_init_D_rep D a (by omega)
  obtain ⟨h0_lt, h0_D, h0_D1⟩ := hp0
  let u1 := u0 ++ [1]
  have h1_lt : ∀ i, i < D → evalFun u1 i = i + 1 := by
    intro i hi
    induction i with
    | zero => rw [evalFun_zero]
    | succ i ihi =>
      have hs := evalFun_succ u0 1 i
      dsimp only [u1]
      rw [hs, if_neg (by omega), h0_lt (i + 1) hi, evalFun_singleton]
      have := ihi (by omega)
      dsimp only [u1] at this
      omega
  have h1_D : evalFun u1 D = D + a + 1 := by
    have hs := evalFun_succ u0 1 (D - 1)
    rw [show D - 1 + 1 = D by omega, if_neg (by omega)] at hs
    dsimp only [u1]
    rw [hs]
    have h1d := h1_lt (D - 1) (by omega)
    dsimp only [u1, u0] at h1d h0_D ⊢
    omega
  have h1_D1 : evalFun u1 (D + 1) = N_binom 2 (a + 1) + D + a + 1 := by
    have hs := evalFun_succ u0 1 D
    rw [if_neg (by omega)] at hs
    have hu1 : u1 = u0 ++ [1] := rfl
    rw [hu1, hs, ← hu1, h1_D]
    dsimp only [u0]
    omega
  let u2 := u1 ++ [D]
  have h2_lt : ∀ i, i < D → evalFun u2 i = N_binom i 2 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [evalFun_zero, N_binom_zero_left (by omega)]
    · have hs := evalFun_succ u1 D (i - 1)
      rw [show i - 1 + 1 = i by omega, if_pos hi, h1_lt i hi] at hs
      have hN2 : N_binom i 2 = i + 1 := by
        rw [N_binom_eq_choose hi_pos, show 2 + i - 1 = i + 1 by omega,
          ← Nat.choose_symm (by omega : i ≤ i + 1), show i + 1 - i = 1 by omega,
          Nat.choose_one_right]
      exact hs.trans hN2.symm
  have h2_D : evalFun u2 D = 2 * D + a + 1 := by
    have hs := evalFun_succ u1 D (D - 1)
    rw [show D - 1 + 1 = D by omega, if_neg (by omega)] at hs
    dsimp only [u2]
    rw [hs]
    have h2d := h2_lt (D - 1) (by omega)
    dsimp only [u2] at h2d
    have hN2 : N_binom (D - 1) 2 = D := by
      rw [N_binom_eq_choose (by omega), show 2 + (D - 1) - 1 = D by omega,
        ← Nat.choose_symm (by omega : D - 1 ≤ D), show D - (D - 1) =
          1 by omega, Nat.choose_one_right]
    omega
  have h2_D1 : evalFun u2 (D + 1) = N_binom 2 (a + 1) + 3 * D + 2 * a + 2 := by
    have hs := evalFun_succ u1 D D
    dsimp only [u2]
    rw [hs]
    simp only [if_neg (by omega : ¬(D + 1 < D))]
    have : evalFun (u1 ++ [D]) D = evalFun u2 D := rfl
    omega
  have hND2 : N_binom D 2 = D + 1 := by
    rw [N_binom_eq_choose (by omega), show 2 + D - 1 = D + 1 by omega,
      ← Nat.choose_symm (by omega : D ≤ D + 1), show D + 1 - D = 1 by omega, Nat.choose_one_right]
  have hND12 : N_binom (D + 1) 2 = D + 2 := by
    rw [N_binom_eq_choose (by omega), show 2 + (D + 1) - 1 = D + 2 by omega,
      ← Nat.choose_symm (by omega : D + 1 ≤ D + 2), show D + 2 - (D + 1) = 1 by omega,
      Nat.choose_one_right]
  have hp3 := evalFun_append_ones_binom (D := D) (b₀ := 2) (by omega) (by omega)
    u2 h2_lt (D + a - 1)
  obtain ⟨h3_lt, h3_D, h3_D1⟩ := hp3
  rw [show D + a - 1 + 2 = D + 2 + a - 1 by omega] at h3_lt h3_D h3_D1
  rw [hND2] at h3_D h3_D1
  rw [hND12] at h3_D1
  let v := u2 ++ List.replicate (D + a - 1) 1
  have hp4 := evalFun_append_three_high hD4 (by omega : 2 ≤ D + 2 + a) v
    (fun i _ hi => h3_lt i hi)
  obtain ⟨_, h4_D⟩ := hp4
  have hV_eq : V_Da D a = v ++ [3] := by
    simp only [V_Da, v, u2, u1, u0, List.append_assoc, List.cons_append, List.nil_append]
  have hpas_D := N_binom_pascal (j := D - 1) (n := D + 2 + a) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas_D
  have hpas_D1 := N_binom_pascal (j := D) (n := D + 2 + a) (by omega) (by omega)
  have h_le2 : 2 ≤ N_binom D (D + 2 + a) := by
    have := N_binom_mono D (by omega : 2 ≤ D + 2 + a)
    omega
  have hD_val : evalFun (v ++ [3]) D = N_binom D (D + 2 + a) - 2 := by
    dsimp only [v] at h4_D ⊢
    omega
  have hD1_step := evalFun_succ v 3 D
  rw [if_neg (by omega)] at hD1_step
  have hv_valid : ∀ g ∈ V_Da D a, g ≤ D := fun g hg => ((V_Da_valid (by omega : 3 ≤ D)).2 g hg).2
  rw [hD_eq_evalFun (by omega), hD1_eq_evalFun (by omega) hv_valid, hV_eq]
  refine ⟨hD_val, ?_⟩
  rw [hD1_step, hD_val]
  have hmul_eq : (D + a - 1) * (2 * D + a + 1) = (D + a - 1) * (D + 1) + (D + a - 1) * (D + a) := by
      ring
  rw [h2_D, h2_D1, hmul_eq] at h3_D1
  dsimp only [v]
  omega

/-- **Theorem B1b (`V_{D,a}` beats `W_{D,n}` at `n = D + 2 + a` for `3a + 8 ≤ D`):**
For `3a + 8 ≤ D`, `V_{D,a}` improves strictly upon `W_{D, D + 2 + a}`,
forcing `n₀(D) ≥ ⌊(4D + 1)/3⌋`. -/
theorem V_Da_beats_W_Dn {D a : ℕ} (hD8 : 3 * a + 8 ≤ D) :
    hD D (V_Da D a) = hD D (W_Dn D (D + 2 + a)) ∧
      hD1 D (V_Da D a) < hD1 D (W_Dn D (D + 2 + a)) := by
  obtain ⟨hDV, h1V⟩ := V_Da_eval (a := a) (by omega : 4 ≤ D)
  obtain ⟨hDW, h1W⟩ := W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ D + 2 + a)
  have hN2a : 2 * N_binom 2 (a + 1) = (a + 1) * (a + 2) := by
    have h := choose_absorption (a + 1) 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (a + 1),
      show a + 1 + 1 = a + 2 by omega] at h
    rw [mul_comm (a + 2) (a + 1)] at h
    exact h
  have hN2D : 2 * N_binom 2 (D - 1) = (D - 1) * D := by
    have h := choose_absorption (D - 1) 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (D - 1),
      show D - 1 + 1 = D by omega] at h
    rw [mul_comm D (D - 1)] at h
    exact h
  set t := D - (3 * a + 8)
  have hD_eq : D = 3 * a + 8 + t := by omega
  refine ⟨by omega, ?_⟩
  rw [show D + a - 1 = 4 * a + 7 + t by omega, show D + a = 4 * a + 8 + t by omega] at h1V
  rw [show D + 2 + a - 1 = 4 * a + 9 + t by omega] at h1W
  rw [hD_eq] at h1V h1W hN2D ⊢
  rw [show 3 * a + 8 + t - 1 = 3 * a + 7 + t by omega] at h1W hN2D
  rw [show 3 * a + 8 + t - 2 = 3 * a + 6 + t by omega] at h1W
  nlinarith

/-- Concrete witness at `(D, n) = (8, 10)`: `V_{8,0}` attains `(24308, 48691)` strictly beating
`W_{8,10}` `(24308, 48692)`, proving `n₀(8) ≥ 11`. -/
theorem V8_0_beats_W8_10_decide :
    hD 8 (V_Da 8 0) = 24308 ∧
    hD 8 (W_Dn 8 10) = 24308 ∧
    hD1 8 (V_Da 8 0) = 48691 ∧
    hD1 8 (W_Dn 8 10) = 48692 := by
  decide

/-! ### 8C. Theorem 5: The D = 3 Six-Hole Law {2, 5, 8, 12, 23, 33} -/

/-- Exact set of non-negative integers not representable as a sum of distinct triangular numbers. -/
def triHoles : Finset ℕ := {2, 5, 8, 12, 23, 33}

private def triHolesList : List ℕ := [2, 5, 8, 12, 23, 33]

private def triVal (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem triVal_eq_N_binom (k : ℕ) : triVal k = N_binom 2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [triVal]
  · have hab := choose_absorption k 1
    rw [Nat.choose_one_right, ← N_binom_two k] at hab
    unfold triVal
    rw [mul_comm k (k + 1), ← hab, Nat.mul_div_right _ (by decide)]

private def shiftOrBools (bs : List Bool) (s : ℕ) : List Bool :=
  List.zipWith (· || ·) bs (List.replicate s false ++ bs)

private theorem shiftOrBools_length (bs : List Bool) (s : ℕ) :
    (shiftOrBools bs s).length = bs.length := by
  unfold shiftOrBools
  rw [List.length_zipWith, List.length_append, List.length_replicate]
  omega

private theorem shiftOrBools_getElem (bs : List Bool) (s c : ℕ) (hc : c < bs.length) :
    (shiftOrBools bs s)[c]?.getD false =
      (bs[c]?.getD false || (decide (s ≤ c) && bs[c - s]?.getD false)) := by
  unfold shiftOrBools
  have hc2 : c < (List.replicate s false ++ bs).length := by
    rw [List.length_append, List.length_replicate]; omega
  rw [List.getElem?_zipWith, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hc2]
  simp only [Option.getD_some]
  rcases lt_or_ge c s with hcs | hsc
  · rw [List.getElem_append_left (by simp [hcs]), List.getElem_replicate,
      decide_eq_false (by omega)]
    simp
  · rw [List.getElem_append_right (by simp [hsc])]
    simp only [List.length_replicate, List.getElem?_eq_getElem (by omega : c - s < bs.length),
      decide_eq_true hsc]
    simp

private def triBoolsInit : List Bool := true :: List.replicate 86 false

private def triBoolsDP : ℕ → List Bool
  | 0 => triBoolsInit
  | k + 1 => shiftOrBools (triBoolsDP k) (triVal (k + 1))

private theorem triBoolsDP_length (k : ℕ) : (triBoolsDP k).length = 87 := by
  induction k with
  | zero => simp [triBoolsDP, triBoolsInit]
  | succ k ih => simp [triBoolsDP, shiftOrBools_length, ih]

private theorem triBoolsDP_sound (k c : ℕ) (hc : c < 87)
    (h : (triBoolsDP k)[c]?.getD false = true) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ ∑ j ∈ S, N_binom 2 j = c := by
  induction k generalizing c with
  | zero =>
    unfold triBoolsDP triBoolsInit at h
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc_pos) with ⟨c', rfl⟩
      simp only [List.getElem?_cons_succ] at h
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at h
      simp at h
  | succ k ih =>
    unfold triBoolsDP at h
    rw [shiftOrBools_getElem _ _ _ (by rw [triBoolsDP_length]; exact hc), triVal_eq_N_binom] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h0 | ⟨hle, h1⟩
    · obtain ⟨S, hS, hsum⟩ := ih c hc h0
      exact ⟨S, fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hx)).1,
        by have := (Finset.mem_Icc.mp (hS hx)).2; omega⟩, hsum⟩
    · obtain ⟨S, hS, hsum⟩ := ih (c - N_binom 2 (k + 1)) (by omega) h1
      have hnot : k + 1 ∉ S := fun hk => by
        have := (Finset.mem_Icc.mp (hS hk)).2; omega
      refine ⟨insert (k + 1) S, Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hx)).1,
          by have := (Finset.mem_Icc.mp (hS hx)).2; omega⟩⟩, ?_⟩
      rw [Finset.sum_insert hnot, hsum]
      omega

private theorem triBoolsDP_complete (k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 k)
    (hc : ∑ j ∈ S, N_binom 2 j < 87) :
    (triBoolsDP k)[∑ j ∈ S, N_binom 2 j]?.getD false = true := by
  induction k generalizing S with
  | zero =>
    have h0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := Finset.mem_Icc.mp (hS hx); omega
    subst h0
    decide
  | succ k ih =>
    unfold triBoolsDP
    rw [shiftOrBools_getElem _ _ _ (by rw [triBoolsDP_length]; exact hc), triVal_eq_N_binom]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : k + 1 ∈ S
    · right
      have hS' : S.erase (k + 1) ⊆ Finset.Icc 1 k := fun x hx => by
        have h1 := Finset.mem_erase.mp hx
        have h2 := Finset.mem_Icc.mp (hS h1.2)
        exact Finset.mem_Icc.mpr ⟨h2.1, by omega⟩
      have hsum : ∑ j ∈ S, N_binom 2 j = N_binom 2 (k + 1) + ∑ j ∈ S.erase (k + 1), N_binom 2 j :=
          by
        rw [← Finset.add_sum_erase S (fun j => N_binom 2 j) hk]
      refine ⟨by omega, ?_⟩
      rw [hsum, Nat.add_sub_cancel_left]
      exact ih (S.erase (k + 1)) hS' (by omega)
    · left
      exact ih S (fun x hx => by
        have h2 := Finset.mem_Icc.mp (hS hx)
        exact Finset.mem_Icc.mpr ⟨h2.1, by
          rcases eq_or_lt_of_le h2.2 with rfl | hlt
          · exact absurd hx hk
          · omega⟩) hc

private def triBools8 : List Bool := triBoolsDP 8

private theorem tri8_decide :
    let bs := triBools8
    triHolesList.all (fun c => !bs[c]?.getD false) = true ∧
    (List.range 87).all (fun c => triHolesList.elem c || bs[c]?.getD false) = true := by
  decide

private theorem mem_triHoles_iff_list (c : ℕ) : c ∈ triHoles ↔ c ∈ triHolesList := by
  simp [triHoles, triHolesList]

private def triPartialSum (m : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 m, N_binom 2 j

private theorem triPartialSum_8 : triPartialSum 8 = 120 := by decide

private theorem triPartialSum_gap {m : ℕ} (hm : 8 ≤ m) :
    67 + N_binom 2 (m + 1) ≤ triPartialSum m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [triPartialSum_8]
    have h9 : N_binom 2 (8 + 1) = 45 := by decide
    omega
  | succ m hm ih =>
    have hps : triPartialSum (m + 1) = triPartialSum m + N_binom 2 (m + 1) := by
      unfold triPartialSum
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hpas := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hpas
    have hN2 : m + 2 ≤ N_binom 2 (m + 1) := by
      have := N_binom_mono 2 (by omega : 9 ≤ m + 1)
      have h9 : N_binom 2 9 = 45 := by decide
      have hab := choose_absorption (m + 1) 1
      rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (m + 1)] at hab
      nlinarith
    omega

private theorem tri_richert_interval {m : ℕ} (hm : 8 ≤ m) :
    ∀ c, 34 ≤ c → c + 34 ≤ triPartialSum m →
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ ∑ j ∈ S, N_binom 2 j = c := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro c hc34 hc_hi
    rw [triPartialSum_8] at hc_hi
    have hc87 : c < 87 := by omega
    have hbit : triBools8[c]?.getD false = true := by
      have hall := List.all_eq_true.mp tri8_decide.2 c (List.mem_range.mpr hc87)
      simp only [Bool.or_eq_true] at hall
      rcases hall with helem | htb
      · exfalso
        have hmem : c ∈ triHolesList := by simpa [triHolesList] using helem
        simp [triHolesList] at hmem
        omega
      · exact htb
    exact triBoolsDP_sound 8 c hc87 hbit
  | succ m hm ih =>
    intro c hc34 hc_hi
    have hps : triPartialSum (m + 1) = triPartialSum m + N_binom 2 (m + 1) := by
      unfold triPartialSum
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hgap := triPartialSum_gap hm
    rcases le_or_gt (c + 34) (triPartialSum m) with hle | hgt
    · obtain ⟨S, hS, hsum⟩ := ih c hc34 hle
      exact ⟨S, fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hx)).1,
        by have := (Finset.mem_Icc.mp (hS hx)).2; omega⟩, hsum⟩
    · have hc_lo : 34 ≤ c - N_binom 2 (m + 1) := by omega
      have hc_top : (c - N_binom 2 (m + 1)) + 34 ≤ triPartialSum m := by omega
      obtain ⟨S, hS, hsum⟩ := ih (c - N_binom 2 (m + 1)) hc_lo hc_top
      have hnot : m + 1 ∉ S := fun hk => by
        have := (Finset.mem_Icc.mp (hS hk)).2; omega
      refine ⟨insert (m + 1) S, Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hx)).1,
          by have := (Finset.mem_Icc.mp (hS hx)).2; omega⟩⟩, ?_⟩
      rw [Finset.sum_insert hnot, hsum]
      omega

/-- Exact classification of sums of distinct positive triangular numbers:
every `c ∉ {2, 5, 8, 12, 23, 33}` is a finite sum of distinct `N_2(j)` (`1 ≤ j`),
and none of the six holes `{2, 5, 8, 12, 23, 33}` is representable. -/
theorem triangular_sum_iff_not_mem_holes (c : ℕ) :
    (∃ S : Finset ℕ, (∀ j ∈ S, 1 ≤ j) ∧ ∑ j ∈ S, N_binom 2 j = c) ↔ c ∉ triHoles := by
  constructor
  · rintro ⟨S, hS1, hsum⟩ hc_mem
    have hmem_list : c ∈ triHolesList := (mem_triHoles_iff_list c).mp hc_mem
    have hc33 : c ≤ 33 := by
      simp [triHolesList] at hmem_list
      omega
    have hS8 : S ⊆ Finset.Icc 1 8 := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨hS1 j hj, ?_⟩
      by_contra h9
      rw [not_le] at h9
      have hle_j : N_binom 2 9 ≤ N_binom 2 j := N_binom_mono 2 h9
      have hsingle : N_binom 2 j ≤ ∑ x ∈ S, N_binom 2 x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
      have h45 : N_binom 2 9 = 45 := by decide
      omega
    have htb : triBools8[c]?.getD false = true := hsum ▸ triBoolsDP_complete 8 S hS8 (by omega)
    have hfalse := List.all_eq_true.mp tri8_decide.1 c hmem_list
    simp [htb] at hfalse
  · intro hc_not
    rcases lt_or_ge c 87 with hc87 | hc87
    · have hbit : triBools8[c]?.getD false = true := by
        have hall := List.all_eq_true.mp tri8_decide.2 c (List.mem_range.mpr hc87)
        simp only [Bool.or_eq_true] at hall
        rcases hall with helem | htb
        · exfalso
          have hmem : c ∈ triHolesList := by simpa [triHolesList] using helem
          exact hc_not ((mem_triHoles_iff_list c).mpr hmem)
        · exact htb
      obtain ⟨S, hS, hsum⟩ := triBoolsDP_sound 8 c hc87 hbit
      exact ⟨S, fun j hj => (Finset.mem_Icc.mp (hS hj)).1, hsum⟩
    · have hm8 : 8 ≤ c := by omega
      have hle_sum : c + 34 ≤ triPartialSum c := by
        have hsingle : N_binom 2 c ≤ triPartialSum c := by
          unfold triPartialSum
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega,
            le_rfl⟩)
        have hab := choose_absorption c 1
        rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two c] at hab
        nlinarith
      obtain ⟨S, hS, hsum⟩ := tri_richert_interval hm8 c (by omega) hle_sum
      exact ⟨S, fun j hj => (Finset.mem_Icc.mp (hS hj)).1, hsum⟩

private def binSum (w : EntryWord) (i : ℕ) : ℕ :=
  ∑ t ∈ (Finset.range w.length).filter (fun t => w[t]! = 2), N_binom (i - 1) (w.length - t)

private theorem binSum_succ_one (w : EntryWord) {i : ℕ} (hi : 1 ≤ i) :
    binSum (w ++ [1]) i =
      if i = 1 then binSum w 1
      else binSum w i + binSum (w ++ [1]) (i - 1) := by
  unfold binSum
  have hlen : (w ++ [1]).length = w.length + 1 := by simp
  have hfilt : (Finset.range (w ++ [1]).length).filter (fun t => (w ++ [1])[t]! = 2) =
      (Finset.range w.length).filter (fun t => w[t]! = 2) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, hlen]
    constructor
    · rintro ⟨ht, hval⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · have he1 : (w ++ [1])[t]! = w[t]! := by
          rw [getElem!_pos (w ++ [1]) t (by simp; omega),
            List.getElem_append_left hlt, getElem!_pos w t hlt]
        exact ⟨hlt, he1 ▸ hval⟩
      · have he2 : (w ++ [1])[w.length]! = 1 := by
          rw [getElem!_pos (w ++ [1]) w.length (by simp), List.getElem_append_right le_rfl]
          simp
        omega
    · rintro ⟨ht, hval⟩
      have he1 : (w ++ [1])[t]! = w[t]! := by
        rw [getElem!_pos (w ++ [1]) t (by simp; omega),
          List.getElem_append_left ht, getElem!_pos w t ht]
      exact ⟨by omega, he1 ▸ hval⟩
  rw [hfilt]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [if_pos rfl]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    rw [show (1 : ℕ) - 1 = 0 by rfl, N_binom_zero_left (by omega),
      N_binom_zero_left (by omega)]
  · rw [if_neg (by omega), hlen, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
    · rw [show (2 : ℕ) - 1 = 1 by rfl, show (1 : ℕ) - 1 = 0 by rfl,
        N_binom_one_left, N_binom_one_left, N_binom_zero_left (by omega)]
      omega
    · have hp := N_binom_succ_n (j := i - 2) (n := w.length - t) (by omega)
      rw [show i - 2 + 1 = i - 1 by omega, show w.length - t + 1 = w.length + 1 - t by omega] at hp
      rw [show i - 1 - 1 = i - 2 by omega]
      exact hp

private theorem binSum_succ_two (w : EntryWord) {i : ℕ} (hi : 1 ≤ i) :
    binSum (w ++ [2]) i =
      if i = 1 then binSum w 1 + 1
      else binSum w i + binSum (w ++ [2]) (i - 1) := by
  unfold binSum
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
          rw [getElem!_pos (w ++ [2]) t (by simp; omega),
            List.getElem_append_left hlt, getElem!_pos w t hlt]
        exact ⟨hlt, he1 ▸ hval⟩
      · left; rfl
    · rintro (rfl | ⟨ht, hval⟩)
      · refine ⟨by omega, ?_⟩
        rw [getElem!_pos (w ++ [2]) w.length (by simp), List.getElem_append_right le_rfl]
        simp
      · refine ⟨by omega, ?_⟩
        rw [getElem!_pos (w ++ [2]) t (by simp; omega),
          List.getElem_append_left ht, getElem!_pos w t ht] at *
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

private theorem evalFun_binary_exact {w : EntryWord} (hw : ∀ g ∈ w, g = 1 ∨ g = 2) :
    ∀ i, 1 ≤ i → evalFun w i + binSum w i = N_binom i w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i hi
    simp [binSum, evalFun_nil, Nat.ne_of_gt hi]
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
        have hb := binSum_succ_one w le_rfl
        rw [if_pos rfl] at hb
        have h1 := ih hw_sub 1 le_rfl
        rw [N_binom_one_left] at h1
        omega
      · have hs := evalFun_succ w 2 0
        rw [if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl] at hs
        have hb := binSum_succ_two w le_rfl
        rw [if_pos rfl] at hb
        have h1 := ih hw_sub 1 le_rfl
        rw [N_binom_one_left] at h1
        omega
    | succ i hi ihi =>
      have hp := N_binom_succ_n (j := i) (n := w.length) hi
      rcases hg with rfl | rfl
      · have hs := evalFun_succ w 1 i
        rw [if_neg (by omega)] at hs
        have hb := binSum_succ_one w (by omega : 1 ≤ i + 1)
        rw [if_neg (by omega), show i + 1 - 1 = i by rfl] at hb
        have h2 := ih hw_sub (i + 1) (by omega)
        rw [List.length_append, List.length_singleton] at ihi ⊢
        omega
      · have hs := evalFun_succ w 2 i
        rw [if_neg (by omega)] at hs
        have hb := binSum_succ_two w (by omega : 1 ≤ i + 1)
        rw [if_neg (by omega), show i + 1 - 1 = i by rfl] at hb
        have h2 := ih hw_sub (i + 1) (by omega)
        rw [List.length_append, List.length_singleton] at ihi ⊢
        omega

private def binWord (n : ℕ) (S : Finset ℕ) : EntryWord :=
  (List.range n).map (fun t => if n - t ∈ S then 2 else 1)

private theorem binWord_eval {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ n - 1) :
    ValidWord 3 (binWord n S) ∧
    (binWord n S).length = n ∧
    hD 3 (binWord n S) + ∑ ℓ ∈ S, N_binom 2 ℓ = N_binom 3 n := by
  have hn_not : n ∉ S := fun h => by have := (hS n h).2; omega
  have hhead : (binWord n S).head? = some 1 := by
    unfold binWord
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.head?_cons, Nat.sub_zero, if_neg hn_not]
  have hmem12 : ∀ g ∈ binWord n S, g = 1 ∨ g = 2 := by
    intro g hg
    unfold binWord at hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨t, _, rfl⟩ := hg
    split_ifs <;> [right; left] <;> rfl
  have hval : ValidWord 3 (binWord n S) := ⟨hhead, fun g hg => by
    rcases hmem12 g hg with rfl | rfl <;> omega⟩
  have hlen : (binWord n S).length = n := by simp [binWord]
  have hbin := evalFun_binary_exact hmem12 3 (by omega)
  rw [hlen, ← hD_eq_evalFun (by omega : 1 ≤ 3)] at hbin
  have hsum_eq : binSum (binWord n S) 3 = ∑ ℓ ∈ S, N_binom 2 ℓ := by
    unfold binSum
    rw [hlen, show (3 : ℕ) - 1 = 2 by rfl]
    refine Finset.sum_bij (fun t _ => n - t) ?_ ?_ ?_ ?_
    · intro t ht
      have h1 := Finset.mem_filter.mp ht
      have hlt := Finset.mem_range.mp h1.1
      have hget : (binWord n S)[t]! = if n - t ∈ S then 2 else 1 := by
        rw [getElem!_pos (binWord n S) t (by simp [hlen, hlt])]
        simp [binWord]
      rw [hget] at h1
      by_contra hnot
      rw [if_neg hnot] at h1
      exact absurd h1.2 (by decide)
    · intro t1 ht1 t2 ht2 heq
      have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
      have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
      dsimp only at heq
      omega
    · intro ℓ hℓ
      have hℓb := hS ℓ hℓ
      refine ⟨n - ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
        by dsimp only; omega⟩
      have hget : (binWord n S)[n - ℓ]! = if n - (n - ℓ) ∈ S then 2 else 1 := by
        rw [getElem!_pos (binWord n S) (n - ℓ) (by simp [hlen]; omega)]
        simp [binWord]
      rw [hget, show n - (n - ℓ) = ℓ by omega, if_pos hℓ]
    · intro _ _
      rfl
  rw [hsum_eq] at hbin
  exact ⟨hval, hlen, hbin⟩

/-- **Theorem 5 (Non-hole Bounded Excess):**
For every `c ∉ {2, 5, 8, 12, 23, 33}`, for all sufficiently large bands `n ≥ n₀`,
there exists a valid length-`n` word realizing `H_3 = N_3(n) - c`
with `H_4 ≤ Φ_3(N_3(n) - c) + U_2(c)`,
i.e., `O_c(1)` excess independent of `n`. -/
theorem D3_non_hole_bounded_excess {c : ℕ} (hc : c ∉ triHoles) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ w : EntryWord, ValidWord 3 w ∧
      hD 3 w = N_binom 3 n - c ∧ hD1 3 w ≤ Macaulay.Phi 3 (N_binom 3 n - c) + Macaulay.up 2 c := by
  obtain ⟨S, hS1, hsum⟩ := (triangular_sum_iff_not_mem_holes c).mpr hc
  refine ⟨max (S.sup id + 1) (c + 2), fun n hn => ?_⟩
  have hS_bound : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ n - 1 := fun ℓ hℓ => by
    have hsup : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
    have : S.sup id + 1 ≤ n := le_trans (le_max_left _ _) hn
    exact ⟨hS1 ℓ hℓ, by omega⟩
  obtain ⟨hval, hlen, hDeq⟩ := binWord_eval (by omega : 1 ≤ n) S hS_bound
  rw [hsum] at hDeq
  have hcN2 : c < N_binom 2 n := by
    have hn2 : c + 2 ≤ n := le_trans (le_max_right _ _) hn
    have hmono := N_binom_mono 2 hn2
    have hge : c + 2 ≤ N_binom 2 (c + 2) := by
      have hab := choose_absorption (c + 2) 1
      rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (c + 2)] at hab
      nlinarith
    omega
  have hpas := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
  rw [show (2 : ℕ) + 1 = 3 by rfl] at hpas
  have h1 : Nat.choose (n + 2 - 1) 3 < N_binom 3 n - c := by
    rw [show n + 2 - 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
    omega
  have h2 : N_binom 3 n - c ≤ Nat.choose (n + 2) 3 := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 3) (by omega) (b := n + 2) (x := N_binom 3 n - c)
    (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 2) 3 - (N_binom 3 n - c) = c := by
    rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
    omega
  rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show n + 2 + 1 = n + 4 - 1 by omega,
    show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) n] at hb
  have hD1_le : hD1 3 (binWord n S) ≤ N_binom 4 n := by
    rw [hD1_eq_evalFun (by omega) (fun g hg => (hval.2 g hg).2)]
    have hle := evalFun_le_N_binom (binWord n S) (i := 4) (by omega)
    rw [hlen] at hle
    exact hle
  exact ⟨binWord n S, hval, by omega, by omega⟩

private theorem evalFun_middleThree (j m : ℕ) (hj : 1 ≤ j) :
    evalFun (List.replicate j 1 ++ [3] ++ List.replicate m 1) 1 = j + m ∧
    evalFun (List.replicate j 1 ++ [3] ++ List.replicate m 1) 2 + (j + 1 + m) =
      N_binom 2 (j + 1 + m) ∧
    evalFun (List.replicate j 1 ++ [3] ++ List.replicate m 1) 3 +
      (N_binom 2 (j + 1 + m) - N_binom 2 j) = N_binom 3 (j + 1 + m) := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
    have h1 : evalFun (List.replicate j 1 ++ [3]) 1 = j := by
      rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one j 1 le_rfl, N_binom_one_left]
    have h2 : evalFun (List.replicate j 1 ++ [3]) 2 = N_binom 2 j := by
      rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one j 2 (by omega)]
    have h3 : evalFun (List.replicate j 1 ++ [3]) 3 = N_binom 3 j + N_binom 2 j := by
      rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one j 3 (by omega), h2]
    have hp2 := N_binom_succ_n (j := 1) (n := j) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    have hp3 := N_binom_succ_n (j := 2) (n := j) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    refine ⟨h1, by omega, ?_⟩
    rw [h3]; omega
  | succ m ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [List.replicate_succ', ← List.append_assoc]
    have h1 : evalFun ((List.replicate j 1 ++ [3] ++ List.replicate m 1) ++ [1]) 1 = j + (m + 1) :=
        by
      rw [evalFun_succ, if_neg (by omega), evalFun_zero, ih1]; omega
    have h2 : evalFun ((List.replicate j 1 ++ [3] ++ List.replicate m 1) ++ [1]) 2 +
        (j + 1 + (m + 1)) = N_binom 2 (j + 1 + (m + 1)) := by
      rw [evalFun_succ, if_neg (by omega), show (1 : ℕ) + 1 = 2 by rfl, h1]
      have hp := N_binom_succ_n (j := 1) (n := j + 1 + m) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show j + 1 + m + 1 =
        j + 1 + (m + 1) by omega] at hp
      omega
    have h3 : evalFun ((List.replicate j 1 ++ [3] ++ List.replicate m 1) ++ [1]) 3 +
        (N_binom 2 (j + 1 + (m + 1)) - N_binom 2 j) = N_binom 3 (j + 1 + (m + 1)) := by
      rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
      have hp2 := N_binom_succ_n (j := 1) (n := j + 1 + m) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show j + 1 + m + 1 =
        j + 1 + (m + 1) by omega] at hp2
      have hp3 := N_binom_succ_n (j := 2) (n := j + 1 + m) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show j + 1 + m + 1 = j + 1 + (m + 1) by omega] at hp3
      have hmono := N_binom_mono 2 (by omega : j ≤ j + 1 + m)
      have hmono' := N_binom_mono 2 (by omega : j ≤ j + 1 + (m + 1))
      have hle2 : j + 1 + (m + 1) ≤ N_binom 2 (j + 1 + (m + 1)) := by
        have hab := choose_absorption (j + 1 + (m + 1)) 1
        rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right,
          ← N_binom_two (j + 1 + (m + 1))] at hab
        nlinarith
      omega
    exact ⟨h1, h2, h3⟩

private theorem length_n_three_le {n : ℕ} {w : EntryWord} (hw : ValidWord 3 w)
    (hlen : w.length = n) (h3 : 3 ∈ w) : evalFun w 3 + n ≤ N_binom 3 n := by
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp h3
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · have hw0 : w.head? = some 1 := hw.1
      cases w with
      | nil => simp at hw0
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hw0
        simp only [List.getElem_cons_zero] at hj_eq
        omega
    · exact hpos
  let u := List.replicate j 1 ++ [3] ++ List.replicate (n - 1 - j) 1
  have hu_len : u.length = n := by simp [u]; omega
  have hfa : List.Forall₂ (· ≤ ·) u w := by
    apply forall₂_of_getElem (by omega)
    intro idx h1 h2
    rcases lt_trichotomy idx j with hlt | rfl | hgt
    · have hval : u[idx] = 1 := by
        dsimp only [u]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hval]
      exact (hw.2 w[idx] (List.getElem_mem h2)).1
    · have hval : u[idx] = 3 := by
        dsimp only [u]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        have hl : idx - (List.replicate idx 1).length = 0 := by simp
        simp only [hl, List.getElem_cons_zero]
      rw [hval, hj_eq]
    · have hval : u[idx] = 1 := by
        dsimp only [u]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rw [hval]
      exact (hw.2 w[idx] (List.getElem_mem h2)).1
  have hle := evalFun_le_of_forall₂ hfa 3
  obtain ⟨_, _, hm3⟩ := evalFun_middleThree j (n - 1 - j) hj1
  rw [show j + 1 + (n - 1 - j) = n by omega] at hm3
  have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl (by omega)
  rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
  have hmono := N_binom_mono 2 (by omega : j ≤ n - 1)
  have hmono' := N_binom_mono 2 (by omega : j ≤ n)
  dsimp only [u] at hle
  omega

/-- **Theorem 5 (Six-Hole Obstruction):**
For every `c ∈ {2, 5, 8, 12, 23, 33}` and every band `n` with `c < n` and `c < N_2(n)`,
no valid word can achieve `H_3 = N_3(n) - c` in length `n`: every such word has
`w.length ≥ n + 1` and `H_4 ≥ Φ_3(N_3(n) - c) + 1`. -/
theorem D3_six_hole_obstruction {c : ℕ} (hc : c ∈ triHoles) {n : ℕ}
    (hcn : c < n) (hc2 : c < N_binom 2 n) {w : EntryWord} (hw : ValidWord 3 w)
    (hD_eq : hD 3 w = N_binom 3 n - c) :
    n + 1 ≤ w.length ∧ Macaulay.Phi 3 (N_binom 3 n - c) + 1 ≤ hD1 3 w := by
  have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
  rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
  have hband_lo : N_binom 3 (n - 1) < hD 3 w := by omega
  have hle_n : n ≤ w.length := band_le_length (by omega : 1 ≤ 3) hband_lo
  have hlen_gt : n + 1 ≤ w.length := by
    by_contra hle
    have hlen_eq : w.length = n := by omega
    by_cases h3 : 3 ∈ w
    · have h3_le := length_n_three_le hw hlen_eq h3
      rw [← hD_eq_evalFun (by omega : 1 ≤ 3), hD_eq] at h3_le
      omega
    · have hw12 : ∀ g ∈ w, g = 1 ∨ g = 2 := fun g hg => by
        have h13 := hw.2 g hg
        have hne : g ≠ 3 := fun heq => h3 (heq ▸ hg)
        omega
      have hex := evalFun_binary_exact hw12 3 (by omega)
      rw [hlen_eq, ← hD_eq_evalFun (by omega : 1 ≤ 3), hD_eq] at hex
      have hc_le : c ≤ N_binom 3 n := by omega
      have hc_sum : binSum w 3 = c := by omega
      have hc_not : c ∉ triHoles := by
        rw [← triangular_sum_iff_not_mem_holes]
        refine ⟨((Finset.range w.length).filter (fun t => w[t]! = 2)).image (fun t => w.length - t),
          fun ℓ hℓ => ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hℓ
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          omega
        · rw [Finset.sum_image]
          · simpa [binSum] using hc_sum
          · intro t1 ht1 t2 ht2 heq
            have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
            have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
            dsimp only at heq
            omega
      exact hc_not hc
  have hband_n : band 3 (N_binom 3 n - c) = n := by
    apply band_eq_of (by omega)
    · omega
    · exact Nat.sub_le _ _
  have hneq : hD1 3 w ≠ Macaulay.Phi 3 (hD 3 w) := by
    intro heq
    obtain ⟨hlen_eq, _⟩ := (evalWord_eq_Phi_iff_canonical (by omega : 2 ≤ 3) hw).mp heq
    rw [hD_eq, hband_n] at hlen_eq
    omega
  have hle_phi := Phi_hD_le_hD1 (by omega : 1 ≤ 3) hw
  rw [hD_eq] at hle_phi hneq
  exact ⟨hlen_gt, by omega⟩

/-! ### 8D. Theorem 2b: Exactness Set `E_4` Characterization -/

/-- Exact complement set in band `n` for dimension `D = 4` (`1, 4, 9` for `n = 1, 2, 3`, and
`3n - 2` for `n ≥ 4`). -/
def e4Complements (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅
  else if n = 1 then {0}
  else if n = 2 then {0, 1, 2, 3}
  else if n = 3 then {0, 1, 3, 4, 5, 6, 7, 8, 9}
  else
    {0} ∪
    (Finset.Icc 1 (n - 1)).image (fun k => N_binom 3 k) ∪
    (Finset.Icc 2 (n - 1)).image (fun k => N_binom 3 k + 1) ∪
    (Finset.Icc 3 (n - 1)).image (fun k => N_binom 3 k + 4) ∪
    {N_binom 3 n - n, N_binom 3 n - n + 1, N_binom 3 n - 1}

theorem mem_e4Complements_lt {n c : ℕ} (hn : 1 ≤ n) (hc : c ∈ e4Complements n) :
    c < N_binom 3 n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · unfold e4Complements at hc
    rw [if_neg (by omega), if_pos rfl, Finset.mem_singleton] at hc
    subst hc; decide
  · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
    · unfold e4Complements at hc
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      have h4 : N_binom 3 2 = 4 := by decide
      rcases hc with rfl | rfl | rfl | rfl <;> omega
    · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
      · unfold e4Complements at hc
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        have h10 : N_binom 3 3 = 10 := by decide
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · unfold e4Complements at hc
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hc
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_Icc] at hc
        have hpos3 := N_binom_pos hn (j := 3)
        have hle_n : n + 1 ≤ N_binom 3 n := by
          have := N_binom_mono 3 (by omega : 4 ≤ n)
          have h20 : N_binom 3 4 = 20 := by decide
          have hab := choose_absorption (n + 2) 2
          have hpas := N_binom_pascal (j := 2) (n := n) (by omega) hn
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hpas
          have hm2 := N_binom_mono 2 (by omega : 4 ≤ n)
          have h24 : N_binom 2 4 = 10 := by decide
          have hab2 := choose_absorption n 1
          rw [Nat.choose_one_right, ← N_binom_two n] at hab2
          nlinarith
        rcases hc with ((((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
            rfl | rfl | rfl)
        · exact hpos3
        · exact N_binom_strictMono (by omega : 1 ≤ 3) (by omega : k < n)
        · have hlt : N_binom 3 k < N_binom 3 n :=
            N_binom_strictMono (by omega : 1 ≤ 3) (by omega : k < n)
          have hle : N_binom 3 k + 1 ≤ N_binom 3 (k + 1) := by
            have hp := N_binom_succ_n (j := 2) (n := k) (by omega)
            rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
            have hpos := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
            omega
          have hmn := N_binom_mono 3 (by omega : k + 1 ≤ n)
          have hk_lt : k + 1 ≤ n - 1 ∨ k + 1 = n := by omega
          rcases hk_lt with h1 | hk_eq
          · have hlt2 := N_binom_strictMono (by omega : 1 ≤ 3) (by omega : k + 1 < n)
            omega
          · have hp := N_binom_pascal (j := 2) (n := n) (by omega) hn
            rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
            have hpos2 := N_binom_mono 2 (by omega : 4 ≤ n)
            have h10 : N_binom 2 4 = 10 := by decide
            have hk_sub : k = n - 1 := by omega
            try rw [hk_eq] at hle ⊢
            try rw [hk_sub] at hle ⊢
            omega
        · have hmn := N_binom_mono 3 (by omega : k ≤ n - 1)
          have hp := N_binom_pascal (j := 2) (n := n) (by omega) hn
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          have hm2 := N_binom_mono 2 (by omega : 4 ≤ n)
          have h10 : N_binom 2 4 = 10 := by decide
          omega
        · omega
        · omega
        · omega

private theorem up_two_gap_3 {x : ℕ} (hx : 3 ≤ x) : x + 1 ≤ Macaulay.up 2 x := by
  have hS := Macaulay.S_mono 2 hx
  have h3 : Macaulay.S 2 3 = 1 := by decide
  have hu := Macaulay.up_eq_add_up_S (D := 2) (by omega) x
  have hle := Macaulay.le_up (D := 2) (by omega) (Macaulay.S 2 x)
  omega

private theorem up_two_gap_5 {x : ℕ} (hx : 5 ≤ x) : x + 2 ≤ Macaulay.up 2 x := by
  have hS := Macaulay.S_mono 2 hx
  have h5 : Macaulay.S 2 5 = 2 := by decide
  have hu := Macaulay.up_eq_add_up_S (D := 2) (by omega) x
  have hle := Macaulay.le_up (D := 2) (by omega) (Macaulay.S 2 x)
  omega

private theorem up_two_gap_8 {x : ℕ} (hx : 8 ≤ x) : x + 5 ≤ Macaulay.up 2 x := by
  have hS := Macaulay.S_mono 2 hx
  have h8 : Macaulay.S 2 8 = 4 := by decide
  have hu := Macaulay.up_eq_add_up_S (D := 2) (by omega) x
  have hm := Macaulay.up_mono 2 (by omega : 4 ≤ Macaulay.S 2 x)
  have hu4 : Macaulay.up 2 4 = 5 := by decide
  omega

private theorem evalFun_twoTwosEnd_five {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalFun (List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) 5 +
      (N_binom 4 (b + 1) + 1) = N_binom 5 (a + b + 1) := by
  let u := List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1
  have hu5 : evalFun u 5 + N_binom 4 b = N_binom 5 (a + b) := by
    have h := evalFun_singleTwo ha (b - 1) (i := 5) (by omega)
    rw [show (5 : ℕ) - 1 = 4 by rfl, show b - 1 + 1 = b by omega,
      show a + 1 + (b - 1) = a + b by omega] at h
    exact h
  have hw := evalFun_succ u 2 4
  rw [if_neg (by omega), show (4 : ℕ) + 1 = 5 by rfl] at hw
  obtain ⟨_, _, _, hw4⟩ := evalFun_twoTwosEnd ha hb
  dsimp only [u] at hu5 hw
  have hp5 := N_binom_succ_n (j := 4) (n := a + b) (by omega)
  have hp4 := N_binom_succ_n (j := 3) (n := b) (by omega)
  rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
  omega

private theorem evalFun_threeTwos {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    let w := List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]
    evalFun w 1 = a + b - 1 ∧
    evalFun w 2 + (b + 3) = N_binom 2 (a + b + 1) ∧
    evalFun w 3 + (N_binom 2 (b + 1) + 3) = N_binom 3 (a + b + 1) ∧
    evalFun w 4 + (N_binom 3 (b + 1) + 4) = N_binom 4 (a + b + 1) ∧
    evalFun w 5 + (N_binom 4 (b + 1) + 5) = N_binom 5 (a + b + 1) := by
  intro w
  let u := List.replicate a 1 ++ [2] ++ List.replicate ((b - 1) - 1) 1 ++ [2]
  have hw_eq : w = u ++ [1] := by
    simp only [w, u, List.append_assoc, List.cons_append, List.nil_append,
      show b - 1 - 1 = b - 2 by omega]
  obtain ⟨hu1, hu2, hu3, hu4⟩ := evalFun_twoTwosEnd ha (by omega : 1 ≤ b - 1)
  have hu5 := evalFun_twoTwosEnd_five ha (by omega : 1 ≤ b - 1)
  rw [show a + (b - 1) - 1 = a + b - 2 by omega] at hu1
  rw [show b - 1 - 1 = b - 2 by omega, show b - 1 + 2 = b + 1 by omega,
    show a + (b - 1) + 1 = a + b by omega] at hu2
  rw [show b - 1 - 1 = b - 2 by omega, show b - 1 + 1 = b by omega,
    show a + (b - 1) + 1 = a + b by omega] at hu3 hu4 hu5
  have h1 : evalFun w 1 = a + b - 1 := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl]
    dsimp only [u]
    omega
  have h2 : evalFun w 2 + (b + 3) = N_binom 2 (a + b + 1) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, h1, show (1 : ℕ) + 1 = 2 by rfl]
    have hp := N_binom_succ_n (j := 1) (n := a + b) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
    dsimp only [u]
    rw [show b - 1 - 1 = b - 2 by omega]
    omega
  have h3 : evalFun w 3 + (N_binom 2 (b + 1) + 3) = N_binom 3 (a + b + 1) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, show (2 : ℕ) + 1 = 3 by rfl]
    have hp1 := N_binom_succ_n (j := 2) (n := a + b) (by omega)
    have hp2 := N_binom_succ_n (j := 1) (n := b) le_rfl
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp1
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    dsimp only [u]
    rw [show b - 1 - 1 = b - 2 by omega]
    omega
  have h4 : evalFun w 4 + (N_binom 3 (b + 1) + 4) = N_binom 4 (a + b + 1) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, show (3 : ℕ) + 1 = 4 by rfl]
    have hp1 := N_binom_succ_n (j := 3) (n := a + b) (by omega)
    have hp2 := N_binom_succ_n (j := 2) (n := b) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp1
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp2
    dsimp only [u]
    rw [show b - 1 - 1 = b - 2 by omega]
    omega
  have h5 : evalFun w 5 + (N_binom 4 (b + 1) + 5) = N_binom 5 (a + b + 1) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, show (4 : ℕ) + 1 = 5 by rfl]
    have hp1 := N_binom_succ_n (j := 4) (n := a + b) (by omega)
    have hp2 := N_binom_succ_n (j := 3) (n := b) (by omega)
    rw [show (4 : ℕ) + 1 = 5 by rfl] at hp1
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp2
    dsimp only [u]
    rw [show b - 1 - 1 = b - 2 by omega]
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem evalFun_initThree_five (m : ℕ) :
    evalFun ([1, 3] ++ List.replicate m 1) 5 = N_binom 5 (m + 1) + N_binom 2 (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hw : [1, 3] ++ List.replicate (m + 1) 1 = ([1, 3] ++ List.replicate m 1) ++ [1] := by
      simp [List.replicate_succ']
    obtain ⟨_, _, _, h4⟩ := evalFun_initThree (m + 1)
    rw [hw, evalFun_succ, if_neg (by omega), ← hw, show (4 : ℕ) + 1 = 5 by rfl, h4, ih]
    have hp5 := N_binom_succ_n (j := 4) (n := m + 1) (by omega)
    have hp2 := N_binom_succ_n (j := 1) (n := m + 2) le_rfl
    rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    rw [show m + 1 + 1 = m + 2 by omega] at hp5 ⊢
    rw [show m + 2 + 1 = m + 3 by omega] at hp2
    rw [show m + 1 + 2 = m + 3 by omega]
    omega

private theorem evalFun_initThree_endTwo (m : ℕ) :
    let w := [1, 3] ++ List.replicate m 1 ++ [2]
    evalFun w 1 = m + 1 ∧
    evalFun w 2 + 1 = N_binom 2 (m + 2) ∧
    evalFun w 3 = N_binom 3 (m + 2) ∧
    evalFun w 4 = N_binom 4 (m + 2) + m + 2 ∧
    evalFun w 5 + 1 = N_binom 5 (m + 2) + N_binom 2 (m + 3) := by
  intro w
  let u := [1, 3] ++ List.replicate m 1
  have hw_eq : w = u ++ [2] := rfl
  obtain ⟨hu1, hu2, hu3, hu4⟩ := evalFun_initThree m
  have hu5 := evalFun_initThree_five m
  have h1 : evalFun w 1 = m + 1 := by
    rw [hw_eq, evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
    exact hu1
  have h2 : evalFun w 2 + 1 = N_binom 2 (m + 2) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, h1, show (1 : ℕ) + 1 = 2 by rfl]
    have hp := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp
    dsimp only [u]
    omega
  have h3 : evalFun w 3 = N_binom 3 (m + 2) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, show (2 : ℕ) + 1 = 3 by rfl]
    have hp := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
    dsimp only [u]
    omega
  have h4 : evalFun w 4 = N_binom 4 (m + 2) + m + 2 := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, h3, show (3 : ℕ) + 1 = 4 by rfl]
    have hp := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
    dsimp only [u]
    omega
  have h5 : evalFun w 5 + 1 = N_binom 5 (m + 2) + N_binom 2 (m + 3) := by
    rw [hw_eq, evalFun_succ, if_neg (by omega), ← hw_eq, h4, show (4 : ℕ) + 1 = 5 by rfl]
    have hp5 := N_binom_succ_n (j := 4) (n := m + 1) (by omega)
    have hp2 := N_binom_succ_n (j := 1) (n := m + 2) le_rfl
    rw [show (4 : ℕ) + 1 = 5 by rfl, show m + 1 + 1 = m + 2 by omega] at hp5
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 2 + 1 = m + 3 by omega] at hp2
    dsimp only [u]
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem evalFun_initFour (m : ℕ) :
    let w := [1, 4] ++ List.replicate m 1
    evalFun w 1 = m + 1 ∧
    evalFun w 2 = N_binom 2 (m + 1) ∧
    evalFun w 3 = N_binom 3 (m + 1) ∧
    evalFun w 4 = N_binom 4 (m + 1) + 1 ∧
    evalFun w 5 = N_binom 5 (m + 1) + m + 2 := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add, N_binom_one_right]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ m ih =>
    intro w
    have hw : w = ([1, 4] ++ List.replicate m 1) ++ [1] := by
      simp [w, List.replicate_succ']
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih
    have h1 : evalFun w 1 = m + 2 := by
      rw [hw, evalFun_succ, if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl]
      omega
    have h2 : evalFun w 2 = N_binom 2 (m + 2) := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h1, show (1 : ℕ) + 1 = 2 by rfl]
      have hp := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    have h3 : evalFun w 3 = N_binom 3 (m + 2) := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h2, show (2 : ℕ) + 1 = 3 by rfl]
      have hp := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    have h4 : evalFun w 4 = N_binom 4 (m + 2) + 1 := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h3, show (3 : ℕ) + 1 = 4 by rfl]
      have hp := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
      rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    have h5 : evalFun w 5 = N_binom 5 (m + 2) + (m + 1) + 2 := by
      rw [hw, evalFun_succ, if_neg (by omega), ← hw, h4, show (4 : ℕ) + 1 = 5 by rfl]
      have hp := N_binom_succ_n (j := 4) (n := m + 1) (by omega)
      rw [show (4 : ℕ) + 1 = 5 by rfl, show m + 1 + 1 = m + 2 by omega] at hp
      omega
    exact ⟨h1, h2, h3, h4, h5⟩

theorem Phi_4_sub_T3k {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    Macaulay.Phi 4 (N_binom 4 n - N_binom 3 k) = N_binom 5 n - N_binom 4 k := by
  have hlt : N_binom 3 k < N_binom 3 n := N_binom_strictMono (by omega : 1 ≤ 3) hkn
  have hp := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp
  have h1 : Nat.choose (n + 3 - 1) 4 < N_binom 4 n - N_binom 3 k := by
    rw [show n + 3 - 1 = n - 1 + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1)]
    omega
  have h2 : N_binom 4 n - N_binom 3 k ≤ Nat.choose (n + 3) 4 := by
    rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 4) (by omega) (b := n + 3)
    (x := N_binom 4 n - N_binom 3 k) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 3) 4 - (N_binom 4 n - N_binom 3 k) = Nat.choose (k + 2) 3 := by
    rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n,
      show k + 2 = k + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) k]
    omega
  rw [show (4 : ℕ) - 1 = 3 by rfl, hdiff, Macaulay.up_choose (by omega) (k + 2),
    show (3 : ℕ) + 1 = 4 by rfl, show k + 2 + 1 = k + 4 - 1 by omega,
    ← N_binom_eq_choose (by omega : 1 ≤ 4) k, show n + 3 + 1 = n + 5 - 1 by omega,
    show (4 : ℕ) + 1 = 5 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 5) n] at hb
  exact Nat.eq_sub_of_add_eq hb

theorem Phi_4_sub_T3k_add_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    Macaulay.Phi 4 (N_binom 4 n - (N_binom 3 k + 1)) = N_binom 5 n - (N_binom 4 k + 1) := by
  have hlt : N_binom 3 k + 1 < N_binom 3 n := by
    have hp := N_binom_succ_n (j := 2) (n := k) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
    have h2 : 2 ≤ N_binom 2 (k + 1) := by
      have := N_binom_mono 2 (by omega : 3 ≤ k + 1)
      have h23 : N_binom 2 3 = 6 := by decide
      omega
    have hm := N_binom_mono 3 (by omega : k + 1 ≤ n)
    omega
  have hp := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp
  have h1 : Nat.choose (n + 3 - 1) 4 < N_binom 4 n - (N_binom 3 k + 1) := by
    rw [show n + 3 - 1 = n - 1 + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1)]
    omega
  have h2 : N_binom 4 n - (N_binom 3 k + 1) ≤ Nat.choose (n + 3) 4 := by
    rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 4) (by omega) (b := n + 3)
    (x := N_binom 4 n - (N_binom 3 k + 1)) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 3) 4 - (N_binom 4 n - (N_binom 3 k + 1)) =
      Nat.choose (k + 2) 3 + 1 := by
    rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n,
      show k + 2 = k + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) k]
    omega
  have hlt1 : (1 : ℕ) < Nat.choose (k + 2) 2 := by
    rw [show k + 2 = k + 1 + 1 by omega, ← N_binom_two (k + 1)]
    have := N_binom_mono 2 (by omega : 3 ≤ k + 1)
    have h23 : N_binom 2 3 = 6 := by decide
    omega
  have hup1 : Macaulay.up 2 1 = 1 := by decide
  rw [show (4 : ℕ) - 1 = 3 by rfl, hdiff, Macaulay.up_split (D := 2) (a := k + 2) (r := 1) hlt1,
    hup1, show (2 : ℕ) + 2 = 4 by rfl,
    show k + 2 + 1 = k + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) k,
    show n + 3 + 1 = n + 5 - 1 by omega, show (4 : ℕ) + 1 = 5 by rfl,
    ← N_binom_eq_choose (by omega : 1 ≤ 5) n] at hb
  exact Nat.eq_sub_of_add_eq hb

theorem Phi_4_sub_T3k_add_four {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k < n) :
    Macaulay.Phi 4 (N_binom 4 n - (N_binom 3 k + 4)) = N_binom 5 n - (N_binom 4 k + 5) := by
  have hlt : N_binom 3 k + 4 < N_binom 3 n := by
    have hp := N_binom_succ_n (j := 2) (n := k) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
    have h2 : 5 ≤ N_binom 2 (k + 1) := by
      have := N_binom_mono 2 (by omega : 4 ≤ k + 1)
      have h24 : N_binom 2 4 = 10 := by decide
      omega
    have hm := N_binom_mono 3 (by omega : k + 1 ≤ n)
    omega
  have hp := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp
  have h1 : Nat.choose (n + 3 - 1) 4 < N_binom 4 n - (N_binom 3 k + 4) := by
    rw [show n + 3 - 1 = n - 1 + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1)]
    omega
  have h2 : N_binom 4 n - (N_binom 3 k + 4) ≤ Nat.choose (n + 3) 4 := by
    rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n]
    exact Nat.sub_le _ _
  have hb := Macaulay.Phi_band (D := 4) (by omega) (b := n + 3)
    (x := N_binom 4 n - (N_binom 3 k + 4)) (by simpa [Nat.add_sub_cancel] using h1) h2
  have hdiff : Nat.choose (n + 3) 4 - (N_binom 4 n - (N_binom 3 k + 4)) =
      Nat.choose (k + 2) 3 + 4 := by
    rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n,
      show k + 2 = k + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) k]
    omega
  have hlt4 : (4 : ℕ) < Nat.choose (k + 2) 2 := by
    rw [show k + 2 = k + 1 + 1 by omega, ← N_binom_two (k + 1)]
    have := N_binom_mono 2 (by omega : 4 ≤ k + 1)
    have h24 : N_binom 2 4 = 10 := by decide
    omega
  have hup4 : Macaulay.up 2 4 = 5 := by decide
  rw [show (4 : ℕ) - 1 = 3 by rfl, hdiff, Macaulay.up_split (D := 2) (a := k + 2) (r := 4) hlt4,
    hup4, show (2 : ℕ) + 2 = 4 by rfl,
    show k + 2 + 1 = k + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) k,
    show n + 3 + 1 = n + 5 - 1 by omega, show (4 : ℕ) + 1 = 5 by rfl,
    ← N_binom_eq_choose (by omega : 1 ≤ 5) n] at hb
  exact Nat.eq_sub_of_add_eq hb

theorem Phi_4_sub_T3n_sub_n {n : ℕ} (hn2 : 2 ≤ n) :
    Macaulay.Phi 4 (N_binom 4 n - (N_binom 3 n - n)) =
      N_binom 5 n - (N_binom 4 n - N_binom 2 n) := by
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · decide
  · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
    · decide
    · have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
      have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl (by omega)
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
      have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
      rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
      have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) (by omega)
      rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
      have hp3' := N_binom_pascal (j := 2) (n := n - 1) (by omega) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show n - 1 - 1 = n - 2 by omega] at hp3'
      have hpos3 := N_binom_pos (by omega : 1 ≤ n - 2) (j := 3)
      have hpos2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
      have h1 : Nat.choose (n + 3 - 1) 4 < N_binom 4 n - (N_binom 3 n - n) := by
        rw [show n + 3 - 1 = n - 1 + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1)]
        omega
      have h2 : N_binom 4 n - (N_binom 3 n - n) ≤ Nat.choose (n + 3) 4 := by
        rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n]
        exact Nat.sub_le _ _
      have hb := Macaulay.Phi_band (D := 4) (by omega) (b := n + 3)
        (x := N_binom 4 n - (N_binom 3 n - n)) (by simpa [Nat.add_sub_cancel] using h1) h2
      have hdiff : Nat.choose (n + 3) 4 - (N_binom 4 n - (N_binom 3 n - n)) =
          Nat.choose (n + 1) 3 + N_binom 2 (n - 1) := by
        rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n,
          show n + 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
        omega
      have hlt : N_binom 2 (n - 1) < Nat.choose (n + 1) 2 := by
        rw [← N_binom_two n]
        have hp2' := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hp2'
        omega
      rw [show (4 : ℕ) - 1 = 3 by rfl, hdiff,
        Macaulay.up_split (D := 2) (a := n + 1) (r := N_binom 2 (n - 1)) hlt,
        N_binom_two (n - 1), show n - 1 + 1 = n by omega,
        Macaulay.up_choose (by omega : 1 ≤ 2) n,
        show n + 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1),
        show (2 : ℕ) + 2 = 4 by rfl, show n - 1 + 3 - 1 + 1 = n - 1 + 4 - 1 by omega,
        ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1),
        show n + 3 + 1 = n + 5 - 1 by omega, show (4 : ℕ) + 1 = 5 by rfl,
        ← N_binom_eq_choose (by omega : 1 ≤ 5) n] at hb
      have hpas4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
      rw [show (3 : ℕ) + 1 = 4 by rfl] at hpas4
      have heq_sub : N_binom 4 (n - 1) + N_binom 3 (n - 1) = N_binom 4 n - N_binom 2 n := by omega
      rw [heq_sub] at hb
      exact Nat.eq_sub_of_add_eq hb

theorem Phi_4_sub_T3n_sub_n_add_one {n : ℕ} (hn3 : 3 ≤ n) :
    Macaulay.Phi 4 (N_binom 4 n - (N_binom 3 n - n + 1)) =
      N_binom 5 n - (N_binom 4 n - N_binom 2 n + 1) := by
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · decide
  · have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl (by omega)
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) (by omega)
    rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
    have hp3' := N_binom_pascal (j := 2) (n := n - 1) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl, show n - 1 - 1 = n - 2 by omega] at hp3'
    have h32 : 2 ≤ N_binom 3 (n - 2) := by
      have := N_binom_mono 3 (by omega : 2 ≤ n - 2)
      have hval : N_binom 3 2 = 4 := by decide
      omega
    have hpos2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
    have h1 : Nat.choose (n + 3 - 1) 4 < N_binom 4 n - (N_binom 3 n - n + 1) := by
      rw [show n + 3 - 1 = n - 1 + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1)]
      omega
    have h2 : N_binom 4 n - (N_binom 3 n - n + 1) ≤ Nat.choose (n + 3) 4 := by
      rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n]
      exact Nat.sub_le _ _
    have hb := Macaulay.Phi_band (D := 4) (by omega) (b := n + 3)
      (x := N_binom 4 n - (N_binom 3 n - n + 1)) (by simpa [Nat.add_sub_cancel] using h1) h2
    have hdiff : Nat.choose (n + 3) 4 - (N_binom 4 n - (N_binom 3 n - n + 1)) =
        Nat.choose (n + 1) 3 + (N_binom 2 (n - 1) + 1) := by
      rw [show n + 3 = n + 4 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 4) n,
        show n + 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
      omega
    have hlt : N_binom 2 (n - 1) + 1 < Nat.choose (n + 1) 2 := by
      rw [← N_binom_two n]
      have hp2' := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hp2'
      omega
    have hlt_up : (1 : ℕ) < Nat.choose n 1 := by
      rw [Nat.choose_one_right]; omega
    have hup2 : Macaulay.up 2 (N_binom 2 (n - 1) + 1) = N_binom 3 (n - 1) + 1 := by
      rw [N_binom_two (n - 1), show n - 1 + 1 = n by omega,
        Macaulay.up_split (D := 1) (a := n) (r := 1) hlt_up,
        Macaulay.up_one, show (1 : ℕ) + 2 = 3 by rfl, show n + 1 = n - 1 + 3 - 1 by omega,
        ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
      have : Nat.choose (1 + 1) 2 = 1 := by decide
      omega
    rw [show (4 : ℕ) - 1 = 3 by rfl, hdiff,
      Macaulay.up_split (D := 2) (a := n + 1) (r := N_binom 2 (n - 1) + 1) hlt,
      hup2, show (2 : ℕ) + 2 = 4 by rfl, show n + 1 + 1 = n - 1 + 4 - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ 4) (n - 1),
      show n + 3 + 1 = n + 5 - 1 by omega, show (4 : ℕ) + 1 = 5 by rfl,
      ← N_binom_eq_choose (by omega : 1 ≤ 5) n] at hb
    have heq_sub : N_binom 4 (n - 1) + (N_binom 3 (n - 1) + 1) = N_binom 4 n - N_binom 2 n + 1 := by
      omega
    rw [heq_sub] at hb
    exact Nat.eq_sub_of_add_eq hb

theorem Phi_4_sub_T3n_sub_one {n : ℕ} (hn2 : 2 ≤ n) :
    Macaulay.Phi 4 (N_binom 4 n - (N_binom 3 n - 1)) = N_binom 5 n - (N_binom 4 n - n) := by
  have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
  have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) (by omega)
  rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
  have hpos3 := N_binom_pos (by omega : 1 ≤ n) (j := 3)
  have hle4 : n ≤ N_binom 4 n := by
    have := N_binom_mono 4 hn2
    have h42 : N_binom 4 2 = 5 := by decide
    have hpas := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hpas
    have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl (by omega)
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    have hm3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
    have hm4 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 4)
    have hm2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
    omega
  have heq : N_binom 4 n - (N_binom 3 n - 1) = N_binom 4 (n - 1) + 1 := by omega
  rw [heq, Phi_N_add_one (j := 4) (k := n - 1) (by omega) (by omega), show (4 : ℕ) + 1 = 5 by rfl]
  omega

private def IsCanonE4Word (u : EntryWord) : Prop :=
  (∃ t, 1 ≤ t ∧ u = List.replicate t 1) ∨
  (∃ a b, 1 ≤ a ∧ u = List.replicate a 1 ++ [2] ++ List.replicate b 1) ∨
  (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ u = List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ∨
  (∃ a b, 1 ≤ a ∧ 2 ≤ b ∧ u = List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ∨
  (∃ m, u = [1, 3] ++ List.replicate m 1) ∨
  (∃ m, u = [1, 3] ++ List.replicate m 1 ++ [2]) ∨
  (∃ m, u = [1, 4] ++ List.replicate m 1) ∨
  (u = [1, 1, 3]) ∨
  (u = [1, 2, 3])

private theorem isCanonE4Word_valid {u : EntryWord} (h : IsCanonE4Word u) : ValidWord 4 u := by
  rcases h with ⟨t, ht, rfl⟩ | ⟨a, b, ha, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ |
      ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl | rfl
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    rw [List.mem_replicate] at hg
    omega
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl <;> omega
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨by simp [List.replicate_succ], fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega
  · refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with (rfl | rfl) | ⟨_, rfl⟩ <;> omega
  · refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with ((rfl | rfl) | ⟨_, rfl⟩) | rfl <;> omega
  · refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with (rfl | rfl) | ⟨_, rfl⟩ <;> omega
  · refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> omega
  · refine ⟨by simp, fun g hg => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> omega

private theorem N_binom_four_ge_add {k n c : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    (hc : c ≤ N_binom 3 n) : N_binom 3 k + c ≤ N_binom 4 (n + 1) := by
  have := N_binom_mono 3 hk
  have hp4 := N_binom_pascal (j := 3) (n := n + 1) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl, Nat.add_sub_cancel] at hp4
  have hp4' := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4'
  have := N_binom_mono 3 (by omega : n ≤ n + 1)
  omega

private theorem N_binom_four_ge_add_n {k n c : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    (hc : c ≤ N_binom 2 n + 1) : N_binom 3 k + n + c ≤ N_binom 4 (n + 1) := by
  have := N_binom_mono 3 hk
  have hp4 := N_binom_pascal (j := 3) (n := n + 1) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl, Nat.add_sub_cancel] at hp4
  have hp4' := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4'
  have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
  rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
  have hp2 := N_binom_pascal (j := 1) (n := n + 1) le_rfl (by omega)
  rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, Nat.add_sub_cancel] at hp2
  omega

private theorem Phi3_mono {a b : ℕ} (hab : a ≤ b) :
    Macaulay.Phi 3 a ≤ Macaulay.Phi 3 b :=
  (Macaulay.Phi_strictMono (by omega : 1 ≤ 3)).monotone hab

private theorem shape4_g1_contra {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [1]) 4 <
      Macaulay.Phi 3
        (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [1]) 3 + 1)) :
    False := by
  obtain ⟨hw1, hw2, hw3, hw4, -⟩ := evalFun_threeTwos ha hb
  set n := a + b + 1
  set k := b + 1
  have hk3 : 3 ≤ k := by omega
  have hkn : k < n := by omega
  have hn4 : 4 ≤ n := by omega
  have h1' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [1]) 1 =
      n - 1 := by
    rw [evalFun_succ, if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl]
    omega
  have h2' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [1]) 2 +
      (k + 4) = N_binom 2 (n + 1) := by
    rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl]
    have hp2n := N_binom_succ_n (j := 1) (n := n) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2n
    omega
  have h3' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [1]) 3 +
      (N_binom 2 (k + 1) + 6) = N_binom 3 (n + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
    have hp3 := N_binom_succ_n (j := 2) (n := n) (by omega)
    have hp2n := N_binom_succ_n (j := 1) (n := n) le_rfl
    have hp2k := N_binom_succ_n (j := 1) (n := k) le_rfl
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2n hp2k
    omega
  have h4' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [1]) 4 +
      (N_binom 3 (k + 1) + 10) = N_binom 4 (n + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
    have hp4 := N_binom_succ_n (j := 3) (n := n) (by omega)
    have hp3k := N_binom_succ_n (j := 2) (n := k) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3k
    omega
  rcases eq_or_lt_of_le (by omega : 4 ≤ k + 1) with hk4_eq | hk5
  · have ha1_or : a = 1 ∨ 2 ≤ a := by omega
    rcases ha1_or with rfl | ha2
    · have hb2 : b = 2 := by omega
      subst hb2
      exact absurd hstep (by decide)
    · have hn5 : 5 ≤ n := by omega
      have hk3' : k = 3 := by omega
      have hdiff_lt : N_binom 2 (k + 1) + 5 < N_binom 2 (n + 1) := by
        have hm := N_binom_mono 2 (by omega : k + 1 ≤ n - 1)
        have hp1 := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
        have hp2 := N_binom_succ_n (j := 1) (n := n) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hp1
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
        omega
      have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
      have hb1 : Nat.choose (n + 1 + 2 - 1) 3 < N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5) := by
        rw [show n + 1 + 2 - 1 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
        omega
      have hb2' : N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5) ≤ Nat.choose (n + 1 + 2) 3 := by
        rw [show n + 1 + 2 = n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
        exact Nat.sub_le _ _
      have hband := Macaulay.Phi_band (D := 3) (by omega) (b := n + 1 + 2)
        (x := N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5))
        (by simpa [Nat.add_sub_cancel] using hb1) hb2'
      have hdiff : Nat.choose (n + 1 + 2) 3 - (N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5)) =
          Nat.choose (k + 2) 2 + 5 := by
        rw [show n + 1 + 2 = n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
        have hch : Nat.choose (k + 2) 2 = N_binom 2 (k + 1) := by rw [N_binom_two (k + 1)]
        rw [hch]
        omega
      have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [1]) 3 + 1 =
          N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5) := by
        have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
        omega
      rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff,
        show n + 1 + 2 + 1 = n + 1 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
        ← N_binom_eq_choose (by omega : 1 ≤ 4) (n + 1)] at hband
      have hup15 : Macaulay.up 2 (Nat.choose (3 + 2) 2 + 5) = N_binom 3 4 + 15 := by decide
      rw [hk3', hup15] at hband
      have hle_bd : N_binom 3 4 + 15 ≤ N_binom 4 (n + 1) := by
        refine N_binom_four_ge_add (by omega : 4 ≤ n) (by omega) ?_
        have hm := N_binom_mono 3 (by omega : 5 ≤ n)
        have h35 : N_binom 3 5 = 35 := by decide
        omega
      rw [h3_eq] at hstep
      rw [hk3'] at hstep h4'
      rw [show (3 : ℕ) + 1 = 4 by rfl] at h4'
      omega
  · have hn5 : 5 ≤ n := by omega
    have hk4 : 4 ≤ k := by omega
    have hdiff_lt : N_binom 2 (k + 1) + 5 < N_binom 2 (n + 1) := by
      have hm := N_binom_mono 2 (by omega : k + 1 ≤ n)
      have hp2 := N_binom_succ_n (j := 1) (n := n) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
      omega
    have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
    have hb1 : Nat.choose (n + 1 + 2 - 1) 3 < N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5) := by
      rw [show n + 1 + 2 - 1 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
      omega
    have hb2' : N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5) ≤ Nat.choose (n + 1 + 2) 3 := by
      rw [show n + 1 + 2 = n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
      exact Nat.sub_le _ _
    have hband := Macaulay.Phi_band (D := 3) (by omega) (b := n + 1 + 2)
      (x := N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5))
      (by simpa [Nat.add_sub_cancel] using hb1) hb2'
    have hdiff : Nat.choose (n + 1 + 2) 3 - (N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5)) =
        Nat.choose (k + 2) 2 + 5 := by
      rw [show n + 1 + 2 = n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
      have hch : Nat.choose (k + 2) 2 = N_binom 2 (k + 1) := by rw [N_binom_two (k + 1)]
      rw [hch]
      omega
    have hlt5 : 5 < Nat.choose (k + 2) 1 := by
      rw [Nat.choose_one_right]; omega
    have hus := Macaulay.up_split (D := 1) (a := k + 2) (r := 5) hlt5
    rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hus
    have hup5 : Macaulay.up 1 5 = 15 := by decide
    rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus, hup5,
      show k + 2 + 1 = k + 1 + 3 - 1 by omega,
      ← N_binom_eq_choose (by omega : 1 ≤ 3) (k + 1),
      show n + 1 + 2 + 1 = n + 1 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
      ← N_binom_eq_choose (by omega : 1 ≤ 4) (n + 1)] at hband
    have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
        [1]) 3 + 1 =
        N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 5) := by
      have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
      omega
    have hle_bd : N_binom 3 (k + 1) + 15 ≤ N_binom 4 (n + 1) := by
      refine N_binom_four_ge_add (by omega : k + 1 ≤ n) (by omega) ?_
      have hm := N_binom_mono 3 (by omega : 5 ≤ n)
      have h35 : N_binom 3 5 = 35 := by decide
      omega
    rw [h3_eq] at hstep
    omega

private theorem shape4_g2_contra {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [2]) 4 <
      Macaulay.Phi 3
        (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [2]) 3 + 1)) :
    False := by
  obtain ⟨hw1, hw2, hw3, hw4, -⟩ := evalFun_threeTwos ha hb
  set n := a + b + 1
  set k := b + 1
  have hk3 : 3 ≤ k := by omega
  have hkn : k < n := by omega
  have hn4 : 4 ≤ n := by omega
  have h1' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [2]) 1 =
      n - 2 := by
    rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
    omega
  have h2' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [2]) 2 +
      (k + 5) = N_binom 2 (n + 1) := by
    rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl]
    have hp2n := N_binom_succ_n (j := 1) (n := n) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2n
    omega
  have h3' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [2]) 3 +
      (N_binom 2 (k + 1) + 7) = N_binom 3 (n + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
    have hp3 := N_binom_succ_n (j := 2) (n := n) (by omega)
    have hp2n := N_binom_succ_n (j := 1) (n := n) le_rfl
    have hp2k := N_binom_succ_n (j := 1) (n := k) le_rfl
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2n hp2k
    omega
  have h4' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [2]) 4 +
      (N_binom 3 (k + 1) + 11) = N_binom 4 (n + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
    have hp4 := N_binom_succ_n (j := 3) (n := n) (by omega)
    have hp3k := N_binom_succ_n (j := 2) (n := k) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3k
    omega
  rcases eq_or_lt_of_le ha with ha1 | ha2
  · have ha1' : a = 1 := ha1.symm
    subst ha1'
    rcases eq_or_lt_of_le hb with hb2 | hb3
    · have hb2' : b = 2 := hb2.symm
      subst hb2'
      exact absurd hstep (by decide)
    · rcases eq_or_lt_of_le (by omega : 3 ≤ b) with hb3_eq | hb4
      · have hb3' : b = 3 := hb3_eq.symm
        subst hb3'
        exact absurd hstep (by decide)
      · have hk5 : 5 ≤ k := by omega
        have hn6 : 6 ≤ n := by omega
        have hdiff_lt : N_binom 2 (k + 1) + 6 < N_binom 2 (n + 1) := by
          have hk_eq : k + 1 = n := by omega
          have hp := N_binom_succ_n (j := 1) (n := n) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
          rw [hk_eq]
          omega
        have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
        have hb1 : Nat.choose (n + 1 + 2 - 1) 3 < N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6) := by
          rw [show n + 1 + 2 - 1 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
          omega
        have hb2' : N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6) ≤ Nat.choose (n + 1 + 2) 3 := by
          rw [show n + 1 + 2 =
            n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
          exact Nat.sub_le _ _
        have hband := Macaulay.Phi_band (D := 3) (by omega) (b := n + 1 + 2)
          (x := N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6))
          (by simpa [Nat.add_sub_cancel] using hb1) hb2'
        have hdiff : Nat.choose (n + 1 + 2) 3 - (N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6)) =
            Nat.choose (k + 2) 2 + 6 := by
          rw [show n + 1 + 2 =
            n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
          have hch : Nat.choose (k + 2) 2 = N_binom 2 (k + 1) := by rw [N_binom_two (k + 1)]
          rw [hch]
          omega
        have hlt6 : 6 < Nat.choose (k + 2) 1 := by
          rw [Nat.choose_one_right]; omega
        have hus := Macaulay.up_split (D := 1) (a := k + 2) (r := 6) hlt6
        rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hus
        have hup6 : Macaulay.up 1 6 = 21 := by decide
        rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus, hup6,
          show k + 2 + 1 = k + 1 + 3 - 1 by omega,
          ← N_binom_eq_choose (by omega : 1 ≤ 3) (k + 1),
          show n + 1 + 2 + 1 = n + 1 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
          ← N_binom_eq_choose (by omega : 1 ≤ 4) (n + 1)] at hband
        have h3_eq : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
            [2]) 3 + 1 =
            N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6) := by
          have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
          omega
        have hle_bd : N_binom 3 (k + 1) + 21 ≤ N_binom 4 (n + 1) := by
          refine N_binom_four_ge_add (by omega : k + 1 ≤ n) (by omega) ?_
          have hm := N_binom_mono 3 (by omega : 6 ≤ n)
          have h36 : N_binom 3 6 = 56 := by decide
          omega
        rw [h3_eq] at hstep
        omega
  · have hn5 : 5 ≤ n := by omega
    have hdiff_lt : N_binom 2 (k + 1) + 6 < N_binom 2 (n + 1) := by
      have hm := N_binom_mono 2 (by omega : k + 1 ≤ n - 1)
      have hp1 := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
      have hp2 := N_binom_succ_n (j := 1) (n := n) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hp1
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
      omega
    have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
    have hb1 : Nat.choose (n + 1 + 2 - 1) 3 < N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6) := by
      rw [show n + 1 + 2 - 1 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
      omega
    have hb2' : N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6) ≤ Nat.choose (n + 1 + 2) 3 := by
      rw [show n + 1 + 2 = n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
      exact Nat.sub_le _ _
    have hband := Macaulay.Phi_band (D := 3) (by omega) (b := n + 1 + 2)
      (x := N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6))
      (by simpa [Nat.add_sub_cancel] using hb1) hb2'
    have hdiff : Nat.choose (n + 1 + 2) 3 - (N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6)) =
        Nat.choose (k + 2) 2 + 6 := by
      rw [show n + 1 + 2 = n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
      have hch : Nat.choose (k + 2) 2 = N_binom 2 (k + 1) := by rw [N_binom_two (k + 1)]
      rw [hch]
      omega
    have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
        [2]) 3 + 1 =
        N_binom 3 (n + 1) - (N_binom 2 (k + 1) + 6) := by
      have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
      omega
    rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff,
      show n + 1 + 2 + 1 = n + 1 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
      ← N_binom_eq_choose (by omega : 1 ≤ 4) (n + 1)] at hband
    rcases eq_or_lt_of_le hk3 with hk3_eq | hk4
    · have hk3' : k = 3 := hk3_eq.symm
      have hup16 : Macaulay.up 2 (Nat.choose (3 + 2) 2 + 6) = N_binom 3 4 + 16 := by decide
      rw [hk3', hup16] at hband
      have hle_bd : N_binom 3 4 + 16 ≤ N_binom 4 (n + 1) := by
        refine N_binom_four_ge_add (by omega : 4 ≤ n) (by omega) ?_
        have hm := N_binom_mono 3 (by omega : 5 ≤ n)
        have h35 : N_binom 3 5 = 35 := by decide
        omega
      rw [h3_eq] at hstep
      rw [hk3'] at hstep h4'
      rw [show (3 : ℕ) + 1 = 4 by rfl] at h4'
      omega
    · rcases eq_or_lt_of_le (by omega : 4 ≤ k) with hk4_eq | hk5
      · have hk4' : k = 4 := hk4_eq.symm
        have hup21 : Macaulay.up 2 (Nat.choose (4 + 2) 2 + 6) = N_binom 3 5 + 21 := by decide
        rw [hk4', hup21] at hband
        have hle_bd : N_binom 3 5 + 21 ≤ N_binom 4 (n + 1) := by
          refine N_binom_four_ge_add (by omega : 5 ≤ n) (by omega) ?_
          have hm := N_binom_mono 3 (by omega : 6 ≤ n)
          have h36 : N_binom 3 6 = 56 := by decide
          omega
        rw [h3_eq] at hstep
        rw [hk4'] at hstep h4'
        rw [show (4 : ℕ) + 1 = 5 by rfl] at h4'
        omega
      · have hlt6 : 6 < Nat.choose (k + 2) 1 := by
          rw [Nat.choose_one_right]; omega
        have hus := Macaulay.up_split (D := 1) (a := k + 2) (r := 6) hlt6
        rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hus
        have hup6 : Macaulay.up 1 6 = 21 := by decide
        rw [hus, hup6, show k + 2 + 1 = k + 1 + 3 - 1 by omega,
          ← N_binom_eq_choose (by omega : 1 ≤ 3) (k + 1)] at hband
        have hle_bd : N_binom 3 (k + 1) + 21 ≤ N_binom 4 (n + 1) := by
          refine N_binom_four_ge_add (by omega : k + 1 ≤ n) (by omega) ?_
          have hm := N_binom_mono 3 (by omega : 6 ≤ n)
          have h36 : N_binom 3 6 = 56 := by decide
          omega
        rw [h3_eq] at hstep
        omega

private theorem isCanonE4Word_step_1 {t g : ℕ} (ht : 1 ≤ t)
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun (List.replicate t 1 ++ [g]) 4 <
      Macaulay.Phi 3 (evalFun (List.replicate t 1 ++ [g]) 3 + 1)) :
    IsCanonE4Word (List.replicate t 1 ++ [g]) := by
    rcases hg_cases with rfl | rfl | rfl | rfl
    · left; refine ⟨t + 1, by omega, ?_⟩; simp [List.replicate_succ']
    · right; left; refine ⟨t, 0, ht, ?_⟩; simp
    · rcases eq_or_lt_of_le ht with rfl | ht2
      · right; right; right; right; left; refine ⟨0, ?_⟩; rfl
      · rcases eq_or_lt_of_le (by omega : 2 ≤ t) with rfl | ht3
        · right; right; right; right; right; right; right; left; rfl
        · exfalso
          have h1 : evalFun (List.replicate t 1 ++ [3]) 1 = t := by
            rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one t 1 le_rfl, N_binom_one_left]
          have h2 : evalFun (List.replicate t 1 ++ [3]) 2 = N_binom 2 t := by
            rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one t 2 (by omega)]
          have h3 : evalFun (List.replicate t 1 ++ [3]) 3 = N_binom 3 t + N_binom 2 t := by
            rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one t 3 (by omega), h2]
          have h4 : evalFun (List.replicate t 1 ++ [3]) 4 =
              N_binom 4 t + N_binom 3 t + N_binom 2 t := by
            rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one t 4 (by omega), h3]
            omega
          have hp3 := N_binom_pascal (j := 2) (n := t + 1) (by omega) (by omega)
          have hp2 := N_binom_pascal (j := 1) (n := t + 1) le_rfl (by omega)
          have hp4 := N_binom_pascal (j := 3) (n := t + 1) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, Nat.add_sub_cancel] at hp2
          rw [show (3 : ℕ) + 1 = 4 by rfl, Nat.add_sub_cancel] at hp4
          have htN2 : t < N_binom 2 (t + 1) := by
            have := N_binom_mono 2 (by omega : 4 ≤ t + 1)
            have h24 : N_binom 2 4 = 10 := by decide
            have hab := choose_absorption (t + 1) 1
            rw [Nat.choose_one_right, ← N_binom_two (t + 1)] at hab
            nlinarith
          have h3sub : evalFun (List.replicate t 1 ++ [3]) 3 + 1 = N_binom 3 (t + 1) - t := by omega
          have h4sub : evalFun (List.replicate t 1 ++ [3]) 4 + (t + 1) = N_binom 4 (t + 1) := by
              omega
          have hb1 : Nat.choose (t + 1 + 2 - 1) 3 < N_binom 3 (t + 1) - t := by
            rw [show t + 1 + 2 - 1 = t + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) t]
            omega
          have hb2 : N_binom 3 (t + 1) - t ≤ Nat.choose (t + 1 + 2) 3 := by
            rw [show t + 1 + 2 =
              t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
            exact Nat.sub_le _ _
          have hband := Macaulay.Phi_band (D := 3) (by omega) (b := t + 1 + 2)
            (x := N_binom 3 (t + 1) - t) (by simpa [Nat.add_sub_cancel] using hb1) hb2
          have hdiff : Nat.choose (t + 1 + 2) 3 - (N_binom 3 (t + 1) - t) = t := by
            rw [show t + 1 + 2 =
              t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
            omega
          rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show t + 1 + 2 + 1 = t + 1 + 4 - 1 by omega,
            show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (t + 1)] at hband
          have hgap := up_two_gap_3 (by omega : 3 ≤ t)
          rw [h3sub] at hstep
          omega
    · rcases eq_or_lt_of_le ht with rfl | ht2
      · right; right; right; right; right; right; left; refine ⟨0, ?_⟩; rfl
      · exfalso
        have h3 : evalFun (List.replicate t 1 ++ [4]) 3 = N_binom 3 t := by
          rw [evalFun_succ, if_pos (by omega), evalFun_replicate_one t 3 (by omega)]
        have h4 : evalFun (List.replicate t 1 ++ [4]) 4 = N_binom 4 t + N_binom 3 t := by
          rw [evalFun_succ, if_neg (by omega), evalFun_replicate_one t 4 (by omega), h3]
        have hphi := Phi_N_add_one (j := 3) (k := t) (by omega) ht
        rw [show (3 : ℕ) + 1 = 4 by rfl] at hphi
        have hle3 : t + 1 ≤ N_binom 3 t := by
          have hp := N_binom_pascal (j := 2) (n := t) (by omega) ht
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          have hm2 := N_binom_mono 2 ht2
          have h22 : N_binom 2 2 = 3 := by decide
          have hab := choose_absorption t 1
          rw [Nat.choose_one_right, ← N_binom_two t] at hab
          have hpos3 := N_binom_pos (by omega : 1 ≤ t - 1) (j := 3)
          nlinarith
        rw [h3, h4, hphi] at hstep
        omega
private theorem isCanonE4Word_step_2_g3_a1 {b : ℕ} (hb_pos : 0 < b)
    (hstep : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [3]) 4 <
      Macaulay.Phi 3 (evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 + 1)) :
    False := by
  set t := 1 + b + 1
  have ht_ge : 2 ≤ t := by omega
  have h2 := evalFun_singleTwo le_rfl b (i := 2) (by omega)
  have h3 := evalFun_singleTwo le_rfl b (i := 3) (by omega)
  have h4 := evalFun_singleTwo le_rfl b (i := 4) (by omega)
  rw [show (2 : ℕ) - 1 = 1 by rfl, N_binom_one_left, show 1 + 1 + b = t by omega] at h2
  rw [show (3 : ℕ) - 1 = 2 by rfl, show 1 + 1 + b = t by omega] at h3
  rw [show (4 : ℕ) - 1 = 3 by rfl, show 1 + 1 + b = t by omega] at h4
  have h_len : 3 ≤ t := by omega
  have hw2 : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [3]) 2 + (b + 1) =
      N_binom 2 t := by
    rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
    exact h2
  have hw3 : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 +
      (N_binom 2 (b + 2) + t) = N_binom 3 (t + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
    have hp3 := N_binom_succ_n (j := 2) (n := t) (by omega)
    have hp2t := N_binom_succ_n (j := 1) (n := t) le_rfl
    have hp2b := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2t hp2b
    rw [show b + 1 + 1 = b + 2 by omega] at hp2b
    omega
  have hw4 : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [3]) 4 +
      (N_binom 3 (b + 2) + t) = N_binom 4 (t + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
    have hp4 := N_binom_succ_n (j := 3) (n := t) (by omega)
    have hp3b := N_binom_succ_n (j := 2) (n := b + 1) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 1 + 1 = b + 2 by omega] at hp3b
    omega
  have ht_eq : t = b + 2 := by omega
  rw [ht_eq, show b + 2 + 1 = b + 3 by omega] at hw3 hw4
  have hp3 := N_binom_pascal (j := 2) (n := b + 3) (by omega) (by omega)
  have hp2 := N_binom_pascal (j := 1) (n := b + 3) le_rfl (by omega)
  rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 3 - 1 = b + 2 by omega] at hp3
  rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 3 - 1 = b + 2 by omega] at hp2
  have h3_lt : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 + 1 =
      N_binom 3 (b + 2) + 2 := by
    omega
  have hb1 : Nat.choose (b + 5 - 1) 3 < N_binom 3 (b + 2) + 2 := by
    rw [show b + 5 - 1 = b + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2)]
    omega
  have hb2 : N_binom 3 (b + 2) + 2 ≤ Nat.choose (b + 5) 3 := by
    rw [show b + 5 = b + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 3)]
    have hpos := N_binom_pos (by omega : 1 ≤ b + 2) (j := 2)
    omega
  have hband := Macaulay.Phi_band (D := 3) (by omega) (b := b + 5)
    (x := N_binom 3 (b + 2) + 2) hb1 hb2
  have hdiff : Nat.choose (b + 5) 3 - (N_binom 3 (b + 2) + 2) =
      Nat.choose (b + 3) 2 + (b + 1) := by
    rw [show b + 5 = b + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 3),
      ← N_binom_two (b + 2)]
    omega
  have hlt_sp : b + 1 < Nat.choose (b + 3) 1 := by
    rw [Nat.choose_one_right]; omega
  have hus := Macaulay.up_split (D := 1) (a := b + 3) (r := b + 1) hlt_sp
  rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, Macaulay.up_one] at hus
  rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus,
    show b + 3 + 1 = b + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2),
    ← N_binom_two (b + 1),
    show b + 5 + 1 = b + 3 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
    ← N_binom_eq_choose (by omega : 1 ≤ 4) (b + 3)] at hband
  have hle_b2 : b + 2 ≤ N_binom 2 (b + 1) := by
    have hab := choose_absorption (b + 1) 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ← N_binom_two (b + 1),
      show b + 1 + 1 = b + 2 by omega] at hab
    nlinarith
  have hle_bd : N_binom 3 (b + 2) + N_binom 2 (b + 1) ≤ N_binom 4 (b + 3) := by
    refine N_binom_four_ge_add le_rfl (by omega) ?_
    have hp3' := N_binom_pascal (j := 2) (n := b + 2) (by omega) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 - 1 = b + 1 by omega] at hp3'
    have hm2 := N_binom_mono 2 (by omega : b + 1 ≤ b + 2)
    omega
  rw [h3_lt] at hstep
  omega

private theorem isCanonE4Word_step_2_g3_ge2 {a b : ℕ} (ha2 : 1 < a)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 4 <
      Macaulay.Phi 3 (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 + 1)) :
    False := by
  have ha : 1 ≤ a := by omega
  set t := a + b + 1
  have ht3 : 3 ≤ t := by omega
  have h2 := evalFun_singleTwo ha b (i := 2) (by omega)
  have h3 := evalFun_singleTwo ha b (i := 3) (by omega)
  have h4 := evalFun_singleTwo ha b (i := 4) (by omega)
  rw [show (2 : ℕ) - 1 = 1 by rfl, N_binom_one_left, show a + 1 + b = t by omega] at h2
  rw [show (3 : ℕ) - 1 = 2 by rfl, show a + 1 + b = t by omega] at h3
  rw [show (4 : ℕ) - 1 = 3 by rfl, show a + 1 + b = t by omega] at h4
  have hw2 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 2 + (b + 1) =
      N_binom 2 t := by
    rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
    exact h2
  have hw3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 +
      (N_binom 2 (b + 2) + t) = N_binom 3 (t + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
    have hp3 := N_binom_succ_n (j := 2) (n := t) (by omega)
    have hp2t := N_binom_succ_n (j := 1) (n := t) le_rfl
    have hp2b := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2t hp2b
    rw [show b + 1 + 1 = b + 2 by omega] at hp2b
    omega
  have hw4 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 4 +
      (N_binom 3 (b + 2) + t) = N_binom 4 (t + 1) := by
    rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
    have hp4 := N_binom_succ_n (j := 3) (n := t) (by omega)
    have hp3b := N_binom_succ_n (j := 2) (n := b + 1) (by omega)
    rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
    rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 1 + 1 = b + 2 by omega] at hp3b
    omega
  have hlt_n2 : N_binom 2 (b + 2) + (t - 1) < N_binom 2 (t + 1) := by
    have hm := N_binom_mono 2 (by omega : b + 3 ≤ t)
    have hp1 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
    have hp2 := N_binom_succ_n (j := 1) (n := t) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp1
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
    omega
  have hp3 := N_binom_pascal (j := 2) (n := t + 1) (by omega) (by omega)
  rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
  have hb1 : Nat.choose (t + 1 + 2 - 1) 3 < N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t - 1)) := by
    rw [show t + 1 + 2 - 1 = t + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) t]
    omega
  have hb2 : N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t - 1)) ≤ Nat.choose (t + 1 + 2) 3 := by
    rw [show t + 1 + 2 = t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
    exact Nat.sub_le _ _
  have hband := Macaulay.Phi_band (D := 3) (by omega) (b := t + 1 + 2)
    (x := N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t - 1)))
    (by simpa [Nat.add_sub_cancel] using hb1) hb2
  have hdiff : Nat.choose (t + 1 + 2) 3 -
      (N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t - 1))) = N_binom 2 (b + 2) + (t - 1) := by
    rw [show t + 1 + 2 = t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
    omega
  rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show t + 1 + 2 + 1 = t + 1 + 4 - 1 by omega,
    show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (t + 1)] at hband
  have hup_ge : N_binom 3 (b + 2) + t ≤ Macaulay.up 2 (N_binom 2 (b + 2) + (t - 1)) := by
    rcases lt_or_ge (t - 1) (Nat.choose (b + 3) 1) with hspl | hsup
    · have hus := Macaulay.up_split (D := 1) (a := b + 3) (r := t - 1) hspl
      rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, Macaulay.up_one] at hus
      rw [N_binom_two (b + 2), show b + 2 + 1 = b + 3 by omega, hus,
        show b + 3 + 1 = b + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2),
        show t - 1 + 1 = t by omega]
      have hab := choose_absorption (t - 1) 1
      rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, show t - 1 + 1 = t by omega] at hab
      have htm2 : 2 ≤ t - 1 := by omega
      nlinarith [hab, htm2]
    · rw [Nat.choose_one_right] at hsup
      have hsu := CbsLean.MacaulayDeficits.up_add (D := 2) (by omega) (N_binom 2 (b + 2)) (t - 1)
      have hlhs : Macaulay.up 2 (N_binom 2 (b + 2)) = N_binom 3 (b + 2) := by
        rw [N_binom_two (b + 2), Macaulay.up_choose (by omega : 1 ≤ 2) (b + 2 + 1),
          show (2 : ℕ) + 1 = 3 by rfl, show b + 2 + 1 + 1 = b + 2 + 3 - 1 by omega,
          ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2)]
      rw [hlhs] at hsu
      have hgap := up_two_gap_3 (by omega : 3 ≤ t - 1)
      omega
  have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [3]) 3 + 1 =
      N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t - 1)) := by
    have hpos2 := N_binom_pos (by omega : 1 ≤ b + 2) (j := 2)
    omega
  have hle4_bd : N_binom 3 (b + 2) + t ≤ N_binom 4 (t + 1) := by
    have h4g := N_binom_four_ge_add_n (c := 0) (by omega : b + 2 ≤ t) (by omega) (by omega)
    omega
  rw [h3_eq] at hstep
  omega

private theorem isCanonE4Word_step_2_g4 {a b : ℕ} (ha : 1 ≤ a)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [4]) 4 <
      Macaulay.Phi 3 (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [4]) 3 + 1)) :
    False := by
  set t := a + b + 1
  have ht_ge : 2 ≤ t := by omega
  have h3 := evalFun_singleTwo ha b (i := 3) (by omega)
  have h4 := evalFun_singleTwo ha b (i := 4) (by omega)
  rw [show (3 : ℕ) - 1 = 2 by rfl, show a + 1 + b = t by omega] at h3
  rw [show (4 : ℕ) - 1 = 3 by rfl, show a + 1 + b = t by omega] at h4
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · exact absurd hstep (by decide)
    · have ht_eq : t = b + 2 := by omega
      rw [ht_eq] at h3 h4
      have hw3 : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [4]) 3 +
          N_binom 2 (b + 1) = N_binom 3 (b + 2) := by
        rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        omega
      have hw4 : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [4]) 4 +
          N_binom 3 (b + 1) = N_binom 4 (b + 2) + (N_binom 3 (b + 2) - N_binom 2 (b + 1)) := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
        have hle3 : N_binom 2 (b + 1) ≤ N_binom 3 (b + 2) := by
          have := N_binom_mono 2 (by omega : b + 1 ≤ b + 2)
          have hp3 := N_binom_pascal (j := 2) (n := b + 2) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          omega
        omega
      have hle3_bd : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate b 1) ++ [4]) 3 + 1 ≤
          N_binom 3 (b + 2) := by
        have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
        omega
      have hphi := Phi3_mono hle3_bd
      rw [Phi_N_binom (by omega) (b + 2), show (3 : ℕ) + 1 = 4 by rfl] at hphi
      have hcmp : N_binom 3 (b + 1) + N_binom 2 (b + 1) ≤ N_binom 3 (b + 2) := by
        have hp := N_binom_pascal (j := 2) (n := b + 2) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 - 1 = b + 1 by omega] at hp
        have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
        omega
      omega
  · have hw3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [4]) 3 +
        N_binom 2 (b + 1) = N_binom 3 t := by
      rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl]
      omega
    have hw4 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [4]) 4 +
        N_binom 3 (b + 1) = N_binom 4 t + (N_binom 3 t - N_binom 2 (b + 1)) := by
      rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
      have hle3 : N_binom 2 (b + 1) ≤ N_binom 3 t := by
        have := N_binom_mono 2 (by omega : b + 1 ≤ t)
        have hp3 := N_binom_pascal (j := 2) (n := t) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
        omega
      omega
    have hle3_bd : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [4]) 3 + 1 ≤
        N_binom 3 t := by
      have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
      omega
    have hphi := Phi3_mono hle3_bd
    rw [Phi_N_binom (by omega) t, show (3 : ℕ) + 1 = 4 by rfl] at hphi
    have hcmp : N_binom 3 (b + 1) + N_binom 2 (b + 1) ≤ N_binom 3 t := by
      have hp := N_binom_pascal (j := 2) (n := b + 2) (by omega) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 - 1 = b + 1 by omega] at hp
      have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
      have hm := N_binom_mono 3 (by omega : b + 2 ≤ t)
      omega
    omega

private theorem isCanonE4Word_step_2 {a b g : ℕ} (ha : 1 ≤ a)
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [g]) 4 <
      Macaulay.Phi 3 (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [g]) 3 + 1)) :
    IsCanonE4Word ((List.replicate a 1 ++ [2] ++ List.replicate b 1) ++ [g]) := by
  rcases hg_cases with rfl | rfl | rfl | rfl
  · right; left; refine ⟨a, b + 1, ha, ?_⟩
    simp [List.replicate_succ', List.append_assoc]
  · right; right; left; refine ⟨a, b + 1, ha, by omega, ?_⟩
    simp [show b + 1 - 1 = b by omega]
  · rcases eq_or_lt_of_le ha with rfl | ha2
    · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · right; right; right; right; right; right; right; right; rfl
      · exact False.elim (isCanonE4Word_step_2_g3_a1 hb_pos hstep)
    · exact False.elim (isCanonE4Word_step_2_g3_ge2 ha2 hstep)
  · exact False.elim (isCanonE4Word_step_2_g4 ha hstep)
private theorem isCanonE4Word_step_3 {a b g : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [g]) 4 <
      Macaulay.Phi 3
        (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [g]) 3 + 1)) :
    IsCanonE4Word ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [g]) := by
    set t := a + b + 1
    obtain ⟨hw1, hw2, hw3, hw4⟩ := evalFun_twoTwosEnd ha hb
    rw [show a + b + 1 = t by rfl] at hw2 hw3 hw4
    rcases hg_cases with rfl | rfl | rfl | rfl
    · right; right; right; left
      refine ⟨a, b + 1, ha, by omega, ?_⟩
      simp [show b + 1 - 2 = b - 1 by omega, List.append_assoc]
    · exfalso
      rcases eq_or_lt_of_le ha with ha1 | ha2
      · have ha1' : a = 1 := ha1.symm
        subst ha1'
        rcases eq_or_lt_of_le hb with hb1 | hb2
        · subst hb1; exact absurd hstep (by decide)
        · have ht_eq : t = b + 2 := by omega
          rw [ht_eq] at hw2 hw3 hw4
          have h1' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [2]) 1 = b := by
            rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
            omega
          have h2' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [2]) 2 +
              (b + 5) = N_binom 2 (b + 3) := by
            rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl]
            have hp2 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show b + 2 + 1 = b + 3 by omega] at hp2
            omega
          have h3' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [2]) 3 +
              (N_binom 2 (b + 2) + 4) = N_binom 3 (b + 3) := by
            rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
            have hp3 := N_binom_succ_n (j := 2) (n := b + 2) (by omega)
            have hp2b := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
            rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 + 1 = b + 3 by omega] at hp3
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show b + 1 + 1 = b + 2 by omega] at hp2b
            omega
          have h4' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [2]) 4 +
              (N_binom 3 (b + 2) + 5) = N_binom 4 (b + 3) := by
            rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
            have hp4 := N_binom_succ_n (j := 3) (n := b + 2) (by omega)
            have hp3b := N_binom_succ_n (j := 2) (n := b + 1) (by omega)
            rw [show (3 : ℕ) + 1 = 4 by rfl, show b + 2 + 1 = b + 3 by omega] at hp4
            rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 1 + 1 = b + 2 by omega] at hp3b
            omega
          have h3_eq : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [2]) 3 + 1 =
              N_binom 3 (b + 3) - (N_binom 2 (b + 2) + 3) := by
            have hp := N_binom_pascal (j := 2) (n := b + 3) (by omega) (by omega)
            rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 3 - 1 = b + 2 by omega] at hp
            have hp2 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show b + 2 + 1 = b + 3 by omega] at hp2
            omega
          have hdiff_lt : N_binom 2 (b + 2) + 3 < N_binom 2 (b + 3) := by
            have hp2 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show b + 2 + 1 = b + 3 by omega] at hp2
            omega
          have hp3'' := N_binom_pascal (j := 2) (n := b + 3) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 3 - 1 = b + 2 by omega] at hp3''
          have hb1 : Nat.choose (b + 3 + 2 - 1) 3 < N_binom 3 (b + 3) - (N_binom 2 (b + 2) + 3) :=
              by
            rw [show b + 3 + 2 - 1 =
              b + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2)]
            omega
          have hb2' : N_binom 3 (b + 3) - (N_binom 2 (b + 2) + 3) ≤ Nat.choose (b + 3 + 2) 3 := by
            rw [show b + 3 + 2 =
              b + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 3)]
            exact Nat.sub_le _ _
          have hband := Macaulay.Phi_band (D := 3) (by omega) (b := b + 3 + 2)
            (x := N_binom 3 (b + 3) - (N_binom 2 (b + 2) + 3))
            (by simpa [Nat.add_sub_cancel] using hb1) hb2'
          have hdiff : Nat.choose (b + 3 + 2) 3 -
              (N_binom 3 (b + 3) - (N_binom 2 (b + 2) + 3)) = Nat.choose (b + 3) 2 + 3 := by
            rw [show b + 3 + 2 =
              b + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 3)]
            have hch : Nat.choose (b + 3) 2 = N_binom 2 (b + 2) := by rw [N_binom_two (b + 2)]
            rw [hch]
            omega
          have hlt3 : 3 < Nat.choose (b + 3) 1 := by
            rw [Nat.choose_one_right]; omega
          have hus := Macaulay.up_split (D := 1) (a := b + 3) (r := 3) hlt3
          rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hus
          have hup3 : Macaulay.up 1 3 = 6 := by decide
          rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus, hup3,
            show b + 3 + 1 = b + 2 + 3 - 1 by omega,
            ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2),
            show b + 3 + 2 + 1 = b + 3 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
            ← N_binom_eq_choose (by omega : 1 ≤ 4) (b + 3)] at hband
          have hle_bd : N_binom 3 (b + 2) + 6 ≤ N_binom 4 (b + 3) := by
            refine N_binom_four_ge_add le_rfl (by omega) ?_
            have := N_binom_mono 3 (by omega : 4 ≤ b + 2)
            have h34 : N_binom 3 4 = 20 := by decide
            omega
          rw [h3_eq] at hstep
          omega
      · have h1' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
          [2]) 1 =
            a + b - 1 := by
          rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
          exact hw1
        have h2' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [2]) 2 +
            (b + 5) = N_binom 2 (t + 1) := by
          rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl]
          have hp2t := N_binom_succ_n (j := 1) (n := t) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2t
          omega
        have h3' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [2]) 3 +
            (N_binom 2 (b + 2) + 4) = N_binom 3 (t + 1) := by
          rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
          have hp3 := N_binom_succ_n (j := 2) (n := t) (by omega)
          have hp2b := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
          have hp2t := N_binom_succ_n (j := 1) (n := t) le_rfl
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2t
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
            show b + 1 + 1 = b + 2 by omega] at hp2b
          omega
        have h4' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [2]) 4 +
            (N_binom 3 (b + 2) + 5) = N_binom 4 (t + 1) := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
          have hp4 := N_binom_succ_n (j := 3) (n := t) (by omega)
          have hp3b := N_binom_succ_n (j := 2) (n := b + 1) (by omega)
          rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
          rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 1 + 1 = b + 2 by omega] at hp3b
          omega
        have hdiff_lt : N_binom 2 (b + 2) + 3 < N_binom 2 (t + 1) := by
          have hm := N_binom_mono 2 (by omega : b + 3 ≤ t)
          have hp1 := N_binom_succ_n (j := 1) (n := b + 2) le_rfl
          have hp2 := N_binom_succ_n (j := 1) (n := t) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 + 1 = b + 3 by omega] at hp1
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
          omega
        have hp3 := N_binom_pascal (j := 2) (n := t + 1) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
        have hb1 : Nat.choose (t + 1 + 2 - 1) 3 < N_binom 3 (t + 1) - (N_binom 2 (b + 2) + 3) := by
          rw [show t + 1 + 2 - 1 = t + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) t]
          omega
        have hb2 : N_binom 3 (t + 1) - (N_binom 2 (b + 2) + 3) ≤ Nat.choose (t + 1 + 2) 3 := by
          rw [show t + 1 + 2 =
            t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
          exact Nat.sub_le _ _
        have hband := Macaulay.Phi_band (D := 3) (by omega) (b := t + 1 + 2)
          (x := N_binom 3 (t + 1) - (N_binom 2 (b + 2) + 3))
          (by simpa [Nat.add_sub_cancel] using hb1) hb2
        have hdiff : Nat.choose (t + 1 + 2) 3 -
            (N_binom 3 (t + 1) - (N_binom 2 (b + 2) + 3)) = Nat.choose (b + 3) 2 + 3 := by
          rw [show t + 1 + 2 =
            t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
          have hch : Nat.choose (b + 3) 2 = N_binom 2 (b + 2) := by rw [N_binom_two (b + 2)]
          rw [hch]
          omega
        have hlt3 : 3 < Nat.choose (b + 3) 1 := by
          rw [Nat.choose_one_right]; omega
        have hus := Macaulay.up_split (D := 1) (a := b + 3) (r := 3) hlt3
        rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hus
        have hup3 : Macaulay.up 1 3 = 6 := by decide
        rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus, hup3,
          show b + 3 + 1 = b + 2 + 3 - 1 by omega,
          ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2),
          show t + 1 + 2 + 1 = t + 1 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
          ← N_binom_eq_choose (by omega : 1 ≤ 4) (t + 1)] at hband
        have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [2]) 3 + 1 =
            N_binom 3 (t + 1) - (N_binom 2 (b + 2) + 3) := by
          have hpos2 := N_binom_pos (by omega : 1 ≤ b + 2) (j := 2)
          omega
        have hle_bd : N_binom 3 (b + 2) + 6 ≤ N_binom 4 (t + 1) := by
          refine N_binom_four_ge_add (by omega : b + 2 ≤ t) (by omega) ?_
          have := N_binom_mono 3 (by omega : 4 ≤ t)
          have h34 : N_binom 3 4 = 20 := by decide
          omega
        rw [h3_eq] at hstep
        omega
    · exfalso
      rcases eq_or_lt_of_le ha with ha1 | ha2
      · have ha1' : a = 1 := ha1.symm
        subst ha1'
        rcases eq_or_lt_of_le hb with hb1 | hb2
        · subst hb1; exact absurd hstep (by decide)
        · have ht_eq : t = b + 2 := by omega
          rw [ht_eq] at hw2 hw3 hw4
          have h2' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [3]) 2 =
              N_binom 2 (b + 2) - (b + 2) := by
            rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
            have hle := N_binom_mono 2 (by omega : 3 ≤ b + 2)
            have h23 : N_binom 2 3 = 6 := by decide
            omega
          have hp2 := N_binom_pascal (j := 1) (n := b + 2) le_rfl (by omega)
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 2 - 1 = b + 1 by omega] at hp2
          have hp3 := N_binom_pascal (j := 2) (n := b + 2) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 - 1 = b + 1 by omega] at hp3
          have h3' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [3]) 3 =
              N_binom 3 (b + 2) - 1 := by
            rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl, h2']
            have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
            omega
          have h4' : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [3]) 4 +
              (N_binom 3 (b + 1) + 2) = N_binom 4 (b + 2) + N_binom 3 (b + 2) := by
            rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, h3']
            have hm3 := N_binom_mono 3 (by omega : 2 ≤ b + 2)
            have h32 : N_binom 3 2 = 4 := by decide
            omega
          have h3_eq : evalFun ((List.replicate 1 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
              [3]) 3 + 1 =
              N_binom 3 (b + 2) := by
            have hm3 := N_binom_mono 3 (by omega : 2 ≤ b + 2)
            have h32 : N_binom 3 2 = 4 := by decide
            omega
          have hm2 : 3 ≤ N_binom 2 (b + 2) := by
            have := N_binom_mono 2 (by omega : 2 ≤ b + 2)
            have h22 : N_binom 2 2 = 3 := by decide
            omega
          rw [h3_eq, Phi_N_binom (by omega) (b + 2), show (3 : ℕ) + 1 = 4 by rfl] at hstep
          omega
      · have h2' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
          [3]) 2 +
            (b + 2) = N_binom 2 t := by
          rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
          omega
        have h3' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [3]) 3 +
            (N_binom 2 (b + 2) + t + 2) = N_binom 3 (t + 1) := by
          rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
          have hp3 := N_binom_succ_n (j := 2) (n := t) (by omega)
          have hp2t := N_binom_succ_n (j := 1) (n := t) le_rfl
          have hp2b := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2t
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
            show b + 1 + 1 = b + 2 by omega] at hp2b
          omega
        have h4' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [3]) 4 +
            (N_binom 3 (b + 2) + t + 3) = N_binom 4 (t + 1) := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
          have hp4 := N_binom_succ_n (j := 3) (n := t) (by omega)
          have hp3b := N_binom_succ_n (j := 2) (n := b + 1) (by omega)
          rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
          rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 1 + 1 = b + 2 by omega] at hp3b
          omega
        have ht4 : 4 ≤ t := by omega
        have hlt_n2 : N_binom 2 (b + 2) + (t + 1) < N_binom 2 (t + 1) := by
          have hm := N_binom_mono 2 (by omega : b + 2 ≤ t - 1)
          have hp1 := N_binom_succ_n (j := 1) (n := t - 1) le_rfl
          have hp2 := N_binom_succ_n (j := 1) (n := t) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show t - 1 + 1 = t by omega] at hp1
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
          omega
        have hp3 := N_binom_pascal (j := 2) (n := t + 1) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
        have hb1 :
            Nat.choose (t + 1 + 2 - 1) 3 < N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t + 1)) := by
          rw [show t + 1 + 2 - 1 = t + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) t]
          omega
        have hb2 : N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t + 1)) ≤ Nat.choose (t + 1 + 2) 3 :=
            by
          rw [show t + 1 + 2 =
            t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
          exact Nat.sub_le _ _
        have hband := Macaulay.Phi_band (D := 3) (by omega) (b := t + 1 + 2)
          (x := N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t + 1)))
          (by simpa [Nat.add_sub_cancel] using hb1) hb2
        have hdiff : Nat.choose (t + 1 + 2) 3 -
            (N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t + 1))) = N_binom 2 (b + 2) + (t + 1) := by
          rw [show t + 1 + 2 =
            t + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (t + 1)]
          omega
        rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show t + 1 + 2 + 1 = t + 1 + 4 - 1 by omega,
          show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (t + 1)] at hband
        have hsu := CbsLean.MacaulayDeficits.up_add (D := 2) (by omega) (N_binom 2 (b + 2)) (t + 1)
        have hlhs : Macaulay.up 2 (N_binom 2 (b + 2)) = N_binom 3 (b + 2) := by
          rw [N_binom_two (b + 2), Macaulay.up_choose (by omega : 1 ≤ 2) (b + 2 + 1),
            show (2 : ℕ) + 1 = 3 by rfl, show b + 2 + 1 + 1 = b + 2 + 3 - 1 by omega,
            ← N_binom_eq_choose (by omega : 1 ≤ 3) (b + 2)]
        rw [hlhs] at hsu
        have hgap := up_two_gap_5 (by omega : 5 ≤ t + 1)
        have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
            [3]) 3 + 1 =
            N_binom 3 (t + 1) - (N_binom 2 (b + 2) + (t + 1)) := by
          have hpos2 := N_binom_pos (by omega : 1 ≤ b + 2) (j := 2)
          omega
        have hle_bd : N_binom 3 (b + 2) + t + 3 ≤ N_binom 4 (t + 1) := by
          have hm2 := N_binom_mono 2 (by omega : 4 ≤ t)
          have h24 : N_binom 2 4 = 10 := by decide
          simpa [Nat.add_assoc] using N_binom_four_ge_add_n (c :=
            3) (by omega : b + 2 ≤ t) (by omega) (by omega)
        rw [h3_eq] at hstep
        omega
    · exfalso
      have hw3 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [4]) 3 +
          (N_binom 2 (b + 1) + 1) = N_binom 3 t := by
        rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        exact hw3
      have hw4 : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++ [4]) 4 +
          (N_binom 3 (b + 1) + 1) = N_binom 4 t + (N_binom 3 t - (N_binom 2 (b + 1) + 1)) := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
        have hle3 : N_binom 2 (b + 1) + 1 ≤ N_binom 3 t := by
          have := N_binom_mono 2 (by omega : b + 2 ≤ t)
          have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
          have hp3 := N_binom_pascal (j := 2) (n := t) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          omega
        omega
      have hle3_bd : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 1) 1 ++ [2]) ++
          [4]) 3 + 1 ≤
          N_binom 3 t := by
        have hpos := N_binom_pos (by omega : 1 ≤ b + 1) (j := 2)
        omega
      have hphi := Phi3_mono hle3_bd
      rw [Phi_N_binom (by omega) t, show (3 : ℕ) + 1 = 4 by rfl] at hphi
      have hcmp : N_binom 3 (b + 1) + N_binom 2 (b + 1) + 2 ≤ N_binom 3 t := by
        have hp3 := N_binom_pascal (j := 2) (n := b + 2) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, show b + 2 - 1 = b + 1 by omega] at hp3
        have hp2 := N_binom_succ_n (j := 1) (n := b + 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show b + 1 + 1 = b + 2 by omega] at hp2
        have hm := N_binom_mono 3 (by omega : b + 2 ≤ t)
        omega
      omega
private theorem isCanonE4Word_step_4 {a b g : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++ [g]) 4 <
      Macaulay.Phi 3
        (evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [g]) 3 + 1)) :
    False := by
    set n := a + b + 1
    set k := b + 1
    have hk3 : 3 ≤ k := by omega
    have hkn : k < n := by omega
    have hn4 : 4 ≤ n := by omega
    obtain ⟨hw1, hw2, hw3, hw4, -⟩ := evalFun_threeTwos ha hb
    rw [show a + b + 1 = n by rfl] at hw2 hw3 hw4
    rw [show b + 1 = k by rfl] at hw3 hw4
    rcases hg_cases with rfl | rfl | rfl | rfl
    · exact shape4_g1_contra ha hb hstep
    · exact shape4_g2_contra ha hb hstep
    · have h3' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
        [3]) 3 +
          (N_binom 2 (k + 1) + n + 5) = N_binom 3 (n + 1) := by
        rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        have hp3 := N_binom_succ_n (j := 2) (n := n) (by omega)
        have hp2n := N_binom_succ_n (j := 1) (n := n) le_rfl
        have hp2k := N_binom_succ_n (j := 1) (n := k) le_rfl
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2n hp2k
        have h2' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
            [3]) 2 +
            (k + 2) = N_binom 2 n := by
          rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
          omega
        omega
      have h4' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [3]) 4 +
          (N_binom 3 (k + 1) + n + 9) = N_binom 4 (n + 1) := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
        have hp4 := N_binom_succ_n (j := 3) (n := n) (by omega)
        have hp3k := N_binom_succ_n (j := 2) (n := k) (by omega)
        rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3k
        omega
      rcases eq_or_lt_of_le (by omega : k ≤ n - 1) with hkn_eq | hkn_lt
      · have hle3_bd : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2,
          1]) ++ [3]) 3 + 1 ≤
            N_binom 3 n := by
          have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
          have hp2 := N_binom_pascal (j := 1) (n := n + 1) le_rfl (by omega)
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, Nat.add_sub_cancel] at hp2
          rw [hkn_eq, show n - 1 + 1 = n by omega] at h3'
          omega
        have hphi := Phi3_mono hle3_bd
        rw [Phi_N_binom (by omega) n, show (3 : ℕ) + 1 = 4 by rfl] at hphi
        have hp4 := N_binom_pascal (j := 3) (n := n + 1) (by omega) (by omega)
        rw [show (3 : ℕ) + 1 = 4 by rfl, Nat.add_sub_cancel] at hp4
        have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
        have hp2 := N_binom_pascal (j := 1) (n := n + 1) le_rfl (by omega)
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, Nat.add_sub_cancel] at hp2
        have h24 : 10 ≤ N_binom 2 n := by
          have := N_binom_mono 2 hn4
          have hval : N_binom 2 4 = 10 := by decide
          omega
        rw [hkn_eq, show n - 1 + 1 = n by omega] at h4'
        omega
      · have hdiff_lt : N_binom 2 (k + 1) + n + 4 < N_binom 2 (n + 1) := by
          have hm := N_binom_mono 2 (by omega : k + 1 ≤ n - 1)
          have hp1 := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
          have hp2 := N_binom_succ_n (j := 1) (n := n) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hp1
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
          omega
        have hp3 := N_binom_pascal (j := 2) (n := n + 1) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3
        have hb1 : Nat.choose (n + 1 + 2 - 1) 3 <
            N_binom 3 (n + 1) - (N_binom 2 (k + 1) + n + 4) := by
          rw [show n + 1 + 2 - 1 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
          omega
        have hb2' : N_binom 3 (n + 1) - (N_binom 2 (k + 1) + n + 4) ≤ Nat.choose (n + 1 + 2) 3 := by
          rw [show n + 1 + 2 =
            n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
          exact Nat.sub_le _ _
        have hband := Macaulay.Phi_band (D := 3) (by omega) (b := n + 1 + 2)
          (x := N_binom 3 (n + 1) - (N_binom 2 (k + 1) + n + 4))
          (by simpa [Nat.add_sub_cancel] using hb1) hb2'
        have hdiff : Nat.choose (n + 1 + 2) 3 -
            (N_binom 3 (n + 1) - (N_binom 2 (k + 1) + n + 4)) = N_binom 2 (k + 1) + (n + 4) := by
          rw [show n + 1 + 2 =
            n + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n + 1)]
          omega
        have hband_rhs : Nat.choose (n + 1 + 2 + 1) (3 + 1) = N_binom 4 (n + 1) := by
          rw [show n + 1 + 2 + 1 = n + 1 + 4 - 1 by omega,
            show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (n + 1)]
        rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hband_rhs] at hband
        have hsu := CbsLean.MacaulayDeficits.up_add (D := 2) (by omega) (N_binom 2 (k + 1)) (n + 4)
        have hlhs : Macaulay.up 2 (N_binom 2 (k + 1)) = N_binom 3 (k + 1) := by
          rw [N_binom_two (k + 1), Macaulay.up_choose (by omega : 1 ≤ 2) (k + 1 + 1),
            show (2 : ℕ) + 1 = 3 by rfl, show k + 1 + 1 + 1 = k + 1 + 3 - 1 by omega,
            ← N_binom_eq_choose (by omega : 1 ≤ 3) (k + 1)]
        rw [hlhs] at hsu
        have hgap := up_two_gap_8 (by omega : 8 ≤ n + 4)
        have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
            [3]) 3 + 1 =
            N_binom 3 (n + 1) - (N_binom 2 (k + 1) + n + 4) := by
          have hpos2 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 2)
          omega
        have hle_bd : N_binom 3 (k + 1) + n + 9 ≤ N_binom 4 (n + 1) := by
          have hm2 := N_binom_mono 2 (by omega : 4 ≤ n)
          have h24 : N_binom 2 4 = 10 := by decide
          simpa [Nat.add_assoc] using N_binom_four_ge_add_n (c :=
            9) (by omega : k + 1 ≤ n) (by omega) (by omega)
        rw [h3_eq] at hstep
        omega
    · have hw3' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
        [4]) 3 +
          (N_binom 2 k + 3) = N_binom 3 n := by
        rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        exact hw3
      have hw4' : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [4]) 4 +
          (N_binom 3 k + 4) = N_binom 4 n + (N_binom 3 n - (N_binom 2 k + 3)) := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
        have hle3 : N_binom 2 k + 3 ≤ N_binom 3 n := by
          have := N_binom_mono 2 (by omega : k ≤ n)
          have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          have hm2 := N_binom_mono 2 (by omega : 4 ≤ n)
          have h24 : N_binom 2 4 = 10 := by decide
          omega
        omega
      have h3_eq : evalFun ((List.replicate a 1 ++ [2] ++ List.replicate (b - 2) 1 ++ [2, 1]) ++
          [4]) 3 + 1 =
          N_binom 3 n - (N_binom 2 k + 2) := by
        have hm2 := N_binom_mono 2 (by omega : 3 ≤ k)
        have h23 : N_binom 2 3 = 6 := by decide
        have hle3 : N_binom 2 k + 3 ≤ N_binom 3 n := by
          have := N_binom_mono 2 (by omega : k ≤ n)
          have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          omega
        omega
      have hdiff_lt : N_binom 2 k + 2 < N_binom 2 n := by
        have := N_binom_mono 2 (by omega : k ≤ n - 1)
        have hp2 := N_binom_succ_n (j := 1) (n := n - 1) le_rfl
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show n - 1 + 1 = n by omega] at hp2
        omega
      have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
      have hb1 : Nat.choose (n + 2 - 1) 3 < N_binom 3 n - (N_binom 2 k + 2) := by
        rw [show n + 2 - 1 = n - 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (n - 1)]
        omega
      have hb2' : N_binom 3 n - (N_binom 2 k + 2) ≤ Nat.choose (n + 2) 3 := by
        rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n]
        exact Nat.sub_le _ _
      have hband := Macaulay.Phi_band (D := 3) (by omega) (b := n + 2)
        (x := N_binom 3 n - (N_binom 2 k + 2)) (by simpa [Nat.add_sub_cancel] using hb1) hb2'
      have hdiff : Nat.choose (n + 2) 3 - (N_binom 3 n - (N_binom 2 k + 2)) =
          Nat.choose (k + 1) 2 + 2 := by
        rw [show n + 2 = n + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) n,
          ← N_binom_two k]
        omega
      have hlt2 : 2 < Nat.choose (k + 1) 1 := by
        rw [Nat.choose_one_right]; omega
      have hus := Macaulay.up_split (D := 1) (a := k + 1) (r := 2) hlt2
      rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hus
      have hup2 : Macaulay.up 1 2 = 3 := by decide
      rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus, hup2,
        show k + 1 + 1 = k + 3 - 1 by omega,
        ← N_binom_eq_choose (by omega : 1 ≤ 3) k,
        show n + 2 + 1 = n + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
        ← N_binom_eq_choose (by omega : 1 ≤ 4) n] at hband
      have hle_diff : N_binom 3 k + 4 ≤ N_binom 4 n + (N_binom 3 n - (N_binom 2 k + 3)) := by
        have := N_binom_mono 3 (by omega : k + 1 ≤ n)
        have hp3' := N_binom_pascal (j := 2) (n := k + 1) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, Nat.add_sub_cancel] at hp3'
        have hm2 := N_binom_mono 2 (by omega : 4 ≤ k + 1)
        have h24 : N_binom 2 4 = 10 := by decide
        have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) (by omega)
        rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
        omega
      have hgap3 : 1 ≤ N_binom 3 n - (N_binom 2 k + 3) := by
        have hp := N_binom_pascal (j := 2) (n := n) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
        have hm3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
        omega
      rw [h3_eq] at hstep
      omega

private theorem isCanonE4Word_step_5 {m g : ℕ}
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun (([1, 3] ++ List.replicate m 1) ++ [g]) 4 <
      Macaulay.Phi 3 (evalFun (([1, 3] ++ List.replicate m 1) ++ [g]) 3 + 1)) :
    IsCanonE4Word (([1, 3] ++ List.replicate m 1) ++ [g]) := by
    obtain ⟨hi1, hi2, hi3, hi4⟩ := evalFun_initThree m
    rcases hg_cases with rfl | rfl | rfl | rfl
    · right; right; right; right; left
      refine ⟨m + 1, ?_⟩
      simp [List.replicate_succ']
    · right; right; right; right; right; left
      exact ⟨m, rfl⟩
    · exfalso
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd hstep (by decide)
      · have h2' : evalFun (([1, 3] ++ List.replicate m 1) ++ [3]) 2 = N_binom 2 (m + 1) := by
          rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl, hi2]
        have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
        have hp2 := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
        have hp4 := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp2
        rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp4
        have h3' : evalFun (([1, 3] ++ List.replicate m 1) ++ [3]) 3 + (m + 1) =
            N_binom 3 (m + 2) := by
          rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl, h2', hi3]
          omega
        have h4' : evalFun (([1, 3] ++ List.replicate m 1) ++ [3]) 4 = N_binom 4 (m + 2) + 1 := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, hi4]
          omega
        have h3_eq : evalFun (([1, 3] ++ List.replicate m 1) ++ [3]) 3 + 1 =
            N_binom 3 (m + 2) - m := by
          omega
        have hle_phi : Macaulay.Phi 3 (N_binom 3 (m + 2) - m) ≤ N_binom 4 (m + 2) := by
          have := Phi3_mono (Nat.sub_le (N_binom 3 (m + 2)) m)
          rwa [Phi_N_binom (by omega) (m + 2), show (3 : ℕ) + 1 = 4 by rfl] at this
        rw [h3_eq] at hstep
        omega
    · exfalso
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd hstep (by decide)
      · have h3' : evalFun (([1, 3] ++ List.replicate m 1) ++ [4]) 3 = N_binom 3 (m + 1) + 1 := by
          rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl, hi3]
        have h4' : evalFun (([1, 3] ++ List.replicate m 1) ++ [4]) 4 =
            N_binom 4 (m + 1) + N_binom 3 (m + 1) + m + 3 := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, h3', hi4]
          omega
        have hb1 : Nat.choose (m + 4 - 1) 3 < N_binom 3 (m + 1) + 2 := by
          rw [show m + 4 - 1 =
            m + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 1)]
          omega
        have hb2 : N_binom 3 (m + 1) + 2 ≤ Nat.choose (m + 4) 3 := by
          rw [show m + 4 = m + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 2)]
          have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
          have hm2 := N_binom_mono 2 (by omega : 3 ≤ m + 2)
          have h23 : N_binom 2 3 = 6 := by decide
          omega
        have hband := Macaulay.Phi_band (D := 3) (by omega) (b := m + 4)
          (x := N_binom 3 (m + 1) + 2) hb1 hb2
        have hdiff : Nat.choose (m + 4) 3 - (N_binom 3 (m + 1) + 2) =
            Nat.choose (m + 2) 2 + m := by
          rw [show m + 4 = m + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 2)]
          have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
          have hp2 := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
          rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp2
          have hch : Nat.choose (m + 2) 2 = N_binom 2 (m + 1) := by
            rw [N_binom_two (m + 1)]
          omega
        have hltm : m < Nat.choose (m + 2) 1 := by
          rw [Nat.choose_one_right]; omega
        have hus := Macaulay.up_split (D := 1) (a := m + 2) (r := m) hltm
        rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, Macaulay.up_one] at hus
        rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hus,
          show m + 2 + 1 = m + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 1),
          ← N_binom_two m, show m + 4 + 1 = m + 2 + 4 - 1 by omega, show (3 : ℕ) + 1 = 4 by rfl,
          ← N_binom_eq_choose (by omega : 1 ≤ 4) (m + 2)] at hband
        have hp4 := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
        have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
        have hp2a := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
        have hp2b := N_binom_succ_n (j := 1) (n := m) le_rfl
        rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp4
        rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp2a
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2b
        have hm_le : m ≤ N_binom 3 (m + 1) := by
          have hp3' := N_binom_succ_n (j := 2) (n := m) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3'
          omega
        rw [h3', show N_binom 3 (m + 1) + 1 + 1 = N_binom 3 (m + 1) + 2 by omega] at hstep
        omega

private theorem isCanonE4Word_step_6 {m g : ℕ}
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [g]) 4 <
      Macaulay.Phi 3 (evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [g]) 3 + 1)) :
    False := by
    obtain ⟨hi1, hi2, hi3, hi4, -⟩ := evalFun_initThree_endTwo m
    rcases hg_cases with rfl | rfl | rfl | rfl
    · have h3' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [1]) 3 + 2 =
        N_binom 3 (m + 3) := by
        rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        have h1' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [1]) 1 = m + 2 := by
          rw [evalFun_succ, if_neg (by omega), evalFun_zero, show (0 : ℕ) + 1 = 1 by rfl]
          omega
        have h2' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [1]) 2 + 2 =
            N_binom 2 (m + 3) := by
          rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl]
          have hp2 := N_binom_succ_n (j := 1) (n := m + 2) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 2 + 1 = m + 3 by omega] at hp2
          omega
        have hp3 := N_binom_succ_n (j := 2) (n := m + 2) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 2 + 1 = m + 3 by omega] at hp3
        omega
      have h4' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [1]) 4 =
          N_binom 4 (m + 3) + m := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
        have hp4 := N_binom_succ_n (j := 3) (n := m + 2) (by omega)
        rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 2 + 1 = m + 3 by omega] at hp4
        have h3_le : 2 ≤ N_binom 3 (m + 3) := by
          have := N_binom_mono 3 (by omega : 3 ≤ m + 3)
          have h33 : N_binom 3 3 = 10 := by decide
          omega
        omega
      have h3_eq : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [1]) 3 + 1 =
          N_binom 3 (m + 3) - 1 := by
        have := N_binom_mono 3 (by omega : 3 ≤ m + 3)
        have h33 : N_binom 3 3 = 10 := by decide
        omega
      have hband := Macaulay.Phi_band (D := 3) (by omega) (b := m + 3 + 2) (x :=
          N_binom 3 (m + 3) - 1)
        (by
          rw [show m + 3 + 2 - 1 =
            m + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 2)]
          have hp := N_binom_pascal (j := 2) (n := m + 3) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 3 - 1 = m + 2 by omega] at hp
          have hm2 := N_binom_mono 2 (by omega : 3 ≤ m + 3)
          have h23 : N_binom 2 3 = 6 := by decide
          omega)
        (by
          rw [show m + 3 + 2 =
            m + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 3)]
          exact Nat.sub_le _ _)
      have hdiff : Nat.choose (m + 3 + 2) 3 - (N_binom 3 (m + 3) - 1) = 1 := by
        rw [show m + 3 + 2 = m + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 3)]
        have h33 := N_binom_pos (by omega : 1 ≤ m + 3) (j := 3)
        omega
      have hup1 : Macaulay.up 2 1 = 1 := by decide
      rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, hup1, show m + 3 + 2 + 1 = m + 3 + 4 - 1 by omega,
        show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (m + 3)] at hband
      have hpos4 := N_binom_pos (by omega : 1 ≤ m + 3) (j := 4)
      rw [h3_eq] at hstep
      omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd hstep (by decide)
      · have h3' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [2]) 3 + 3 =
          N_binom 3 (m + 3) := by
          rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
          have h1' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [2]) 1 = m + 1 := by
            rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]
            exact hi1
          have h2' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [2]) 2 + 3 =
              N_binom 2 (m + 3) := by
            rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl]
            have hp2 := N_binom_succ_n (j := 1) (n := m + 2) le_rfl
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show m + 2 + 1 = m + 3 by omega] at hp2
            omega
          have hp3 := N_binom_succ_n (j := 2) (n := m + 2) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 2 + 1 = m + 3 by omega] at hp3
          omega
        have h4' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [2]) 4 + 1 =
            N_binom 4 (m + 3) + m := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl]
          have hp4 := N_binom_succ_n (j := 3) (n := m + 2) (by omega)
          rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 2 + 1 = m + 3 by omega] at hp4
          have h3_le : 3 ≤ N_binom 3 (m + 3) := by
            have := N_binom_mono 3 (by omega : 4 ≤ m + 3)
            have h34 : N_binom 3 4 = 20 := by decide
            omega
          omega
        have h3_eq : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [2]) 3 + 1 =
            N_binom 3 (m + 3) - 2 := by
          have := N_binom_mono 3 (by omega : 4 ≤ m + 3)
          have h34 : N_binom 3 4 = 20 := by decide
          omega
        have hphi := Phi3_mono (Nat.sub_le (N_binom 3 (m + 3)) 2)
        rw [Phi_N_binom (by omega) (m + 3), show (3 : ℕ) + 1 = 4 by rfl] at hphi
        rw [h3_eq] at hstep
        omega
    · have h2' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [3]) 2 + 1 =
        N_binom 2 (m + 2) := by
        rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]
        exact hi2
      have hp3 := N_binom_succ_n (j := 2) (n := m + 2) (by omega)
      have hp2 := N_binom_succ_n (j := 1) (n := m + 2) le_rfl
      have hp4 := N_binom_succ_n (j := 3) (n := m + 2) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 2 + 1 = m + 3 by omega] at hp3
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 2 + 1 = m + 3 by omega] at hp2
      rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 2 + 1 = m + 3 by omega] at hp4
      have h3' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [3]) 3 + (m + 4) =
          N_binom 3 (m + 3) := by
        rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        have h2p : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [3]) 2 =
            N_binom 2 (m + 2) - 1 := by
          have := N_binom_pos (by omega : 1 ≤ m + 2) (j := 2)
          omega
        rw [h2p, hi3]
        have := N_binom_pos (by omega : 1 ≤ m + 2) (j := 2)
        omega
      have h4' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [3]) 4 + 2 =
          N_binom 4 (m + 3) := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, hi4]
        have hle : m + 4 ≤ N_binom 3 (m + 3) := by
          have := N_binom_mono 3 (by omega : 3 ≤ m + 3)
          have h33 : N_binom 3 3 = 10 := by decide
          have hp := N_binom_pascal (j := 2) (n := m + 3) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          have hm2 := N_binom_mono 2 (by omega : 3 ≤ m + 3)
          have h23 : N_binom 2 3 = 6 := by decide
          have hab := choose_absorption (m + 3) 1
          rw [Nat.choose_one_right, ← N_binom_two (m + 3)] at hab
          have hpos3 := N_binom_pos (by omega : 1 ≤ m + 2) (j := 3)
          nlinarith
        omega
      have hm_lt : m + 3 < N_binom 2 (m + 3) := by
        have hm2 := N_binom_mono 2 (by omega : 3 ≤ m + 3)
        have h23 : N_binom 2 3 = 6 := by decide
        have hab := choose_absorption (m + 3) 1
        rw [Nat.choose_one_right, ← N_binom_two (m + 3)] at hab
        nlinarith
      have h3_eq : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [3]) 3 + 1 =
          N_binom 3 (m + 3) - (m + 3) := by
        have := N_binom_mono 2 (by omega : 3 ≤ m + 3)
        omega
      have hband := Macaulay.Phi_band (D := 3) (by omega) (b := m + 3 + 2)
        (x := N_binom 3 (m + 3) - (m + 3))
        (by
          rw [show m + 3 + 2 - 1 =
            m + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 2)]
          omega)
        (by
          rw [show m + 3 + 2 =
            m + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 3)]
          exact Nat.sub_le _ _)
      have hdiff : Nat.choose (m + 3 + 2) 3 - (N_binom 3 (m + 3) - (m + 3)) = m + 3 := by
        rw [show m + 3 + 2 = m + 3 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 3)]
        omega
      rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show m + 3 + 2 + 1 = m + 3 + 4 - 1 by omega,
        show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (m + 3)] at hband
      have hgap := up_two_gap_3 (by omega : 3 ≤ m + 3)
      rw [h3_eq] at hstep
      omega
    · have h3' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [4]) 3 = N_binom 3 (m + 2) := by
        rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl]
        exact hi3
      have h4' : evalFun (([1, 3] ++ List.replicate m 1 ++ [2]) ++ [4]) 4 =
          N_binom 4 (m + 2) + m + 2 + N_binom 3 (m + 2) := by
        rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, h3', hi4]
      have hphi := Phi_N_add_one (j := 3) (k := m + 2) (by omega) (by omega)
      rw [show (3 : ℕ) + 1 = 4 by rfl] at hphi
      have hm_le : m + 3 ≤ N_binom 3 (m + 2) := by
        have := N_binom_mono 3 (by omega : 2 ≤ m + 2)
        have h32 : N_binom 3 2 = 4 := by decide
        have hab := choose_absorption (m + 3) 2
        have hp := N_binom_pascal (j := 2) (n := m + 2) (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
        have hm2 := N_binom_mono 2 (by omega : 2 ≤ m + 2)
        have hab2 := choose_absorption (m + 2) 1
        rw [Nat.choose_one_right, ← N_binom_two (m + 2)] at hab2
        have hpos3 := N_binom_pos (by omega : 1 ≤ m + 1) (j := 3)
        nlinarith
      rw [h3', hphi] at hstep
      omega

private theorem isCanonE4Word_step_7 {m g : ℕ}
    (hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4)
    (hstep : evalFun (([1, 4] ++ List.replicate m 1) ++ [g]) 4 <
      Macaulay.Phi 3 (evalFun (([1, 4] ++ List.replicate m 1) ++ [g]) 3 + 1)) :
    IsCanonE4Word (([1, 4] ++ List.replicate m 1) ++ [g]) := by
    obtain ⟨hi1, hi2, hi3, hi4, -⟩ := evalFun_initFour m
    rcases hg_cases with rfl | rfl | rfl | rfl
    · right; right; right; right; right; right; left
      refine ⟨m + 1, ?_⟩
      simp [List.replicate_succ']
    · exfalso
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd hstep (by decide)
      · have h1' : evalFun (([1, 4] ++ List.replicate m 1) ++ [2]) 1 = m + 1 := by
          rw [evalFun_succ, if_pos (by omega), show (0 : ℕ) + 1 = 1 by rfl]; exact hi1
        have h2' : evalFun (([1, 4] ++ List.replicate m 1) ++ [2]) 2 + 1 = N_binom 2 (m + 2) := by
          rw [evalFun_succ, if_neg (by omega), h1', show (1 : ℕ) + 1 = 2 by rfl, hi2]
          have hp2 := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp2
          omega
        have h3' : evalFun (([1, 4] ++ List.replicate m 1) ++ [2]) 3 + 1 = N_binom 3 (m + 2) := by
          rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl, hi3]
          have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
          have hpos2 := N_binom_pos (by omega : 1 ≤ m + 2) (j := 2)
          omega
        have h4' : evalFun (([1, 4] ++ List.replicate m 1) ++ [2]) 4 = N_binom 4 (m + 2) := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, hi4]
          have hp4 := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
          rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp4
          have hpos3 := N_binom_pos (by omega : 1 ≤ m + 2) (j := 3)
          omega
        rw [h3', Phi_N_binom (by omega) (m + 2), show (3 : ℕ) + 1 = 4 by rfl] at hstep
        omega
    · exfalso
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd hstep (by decide)
      · have h2' : evalFun (([1, 4] ++ List.replicate m 1) ++ [3]) 2 = N_binom 2 (m + 1) := by
          rw [evalFun_succ, if_pos (by omega), show (1 : ℕ) + 1 = 2 by rfl]; exact hi2
        have hp3 := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
        have hp2 := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
        have hp4 := N_binom_succ_n (j := 3) (n := m + 1) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left, show m + 1 + 1 = m + 2 by omega] at hp2
        rw [show (3 : ℕ) + 1 = 4 by rfl, show m + 1 + 1 = m + 2 by omega] at hp4
        have h3' : evalFun (([1, 4] ++ List.replicate m 1) ++ [3]) 3 + (m + 2) =
            N_binom 3 (m + 2) := by
          rw [evalFun_succ, if_neg (by omega), show (2 : ℕ) + 1 = 3 by rfl, h2', hi3]
          omega
        have h4' : evalFun (([1, 4] ++ List.replicate m 1) ++ [3]) 4 + (m + 1) =
            N_binom 4 (m + 2) := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, hi4]
          have hle_m : m + 2 ≤ N_binom 3 (m + 2) := by
            have hp3' := N_binom_succ_n (j := 2) (n := m + 1) (by omega)
            have hp2' := N_binom_succ_n (j := 1) (n := m + 1) le_rfl
            rw [show (2 : ℕ) + 1 = 3 by rfl, show m + 1 + 1 = m + 2 by omega] at hp3'
            rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left,
              show m + 1 + 1 = m + 2 by omega] at hp2'
            omega
          omega
        have hm_lt : m + 1 < N_binom 2 (m + 2) := by
          have hm2 := N_binom_mono 2 (by omega : 3 ≤ m + 2)
          have h23 : N_binom 2 3 = 6 := by decide
          have hab := choose_absorption (m + 2) 1
          rw [Nat.choose_one_right, ← N_binom_two (m + 2)] at hab
          nlinarith
        have h3_eq : evalFun (([1, 4] ++ List.replicate m 1) ++ [3]) 3 + 1 =
            N_binom 3 (m + 2) - (m + 1) := by
          have hm2 := N_binom_mono 2 (by omega : 3 ≤ m + 2)
          omega
        have hband := Macaulay.Phi_band (D := 3) (by omega) (b := m + 2 + 2)
          (x := N_binom 3 (m + 2) - (m + 1))
          (by
            rw [show m + 2 + 2 - 1 =
              m + 1 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 1)]
            omega)
          (by
            rw [show m + 2 + 2 =
              m + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 2)]
            exact Nat.sub_le _ _)
        have hdiff : Nat.choose (m + 2 + 2) 3 - (N_binom 3 (m + 2) - (m + 1)) = m + 1 := by
          rw [show m + 2 + 2 =
            m + 2 + 3 - 1 by omega, ← N_binom_eq_choose (by omega : 1 ≤ 3) (m + 2)]
          omega
        rw [show (3 : ℕ) - 1 = 2 by rfl, hdiff, show m + 2 + 2 + 1 = m + 2 + 4 - 1 by omega,
          show (3 : ℕ) + 1 = 4 by rfl, ← N_binom_eq_choose (by omega : 1 ≤ 4) (m + 2)] at hband
        have hle_up := Macaulay.le_up (D := 2) (by omega) (m + 1)
        rw [h3_eq] at hstep
        omega
    · exfalso
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact absurd hstep (by decide)
      · have h3' : evalFun (([1, 4] ++ List.replicate m 1) ++ [4]) 3 = N_binom 3 (m + 1) := by
          rw [evalFun_succ, if_pos (by omega), show (2 : ℕ) + 1 = 3 by rfl]; exact hi3
        have h4' : evalFun (([1, 4] ++ List.replicate m 1) ++ [4]) 4 =
            N_binom 4 (m + 1) + 1 + N_binom 3 (m + 1) := by
          rw [evalFun_succ, if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, h3', hi4]
        have hphi := Phi_N_add_one (j := 3) (k := m + 1) (by omega) (by omega)
        rw [show (3 : ℕ) + 1 = 4 by rfl] at hphi
        have hm_le : m + 1 ≤ N_binom 3 (m + 1) := by
          have hp := N_binom_pascal (j := 2) (n := m + 1) (by omega) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp
          have hab := choose_absorption (m + 1) 1
          rw [Nat.choose_one_right, ← N_binom_two (m + 1)] at hab
          have hm2 := N_binom_mono 2 (by omega : 2 ≤ m + 1)
          have h22 : N_binom 2 2 = 3 := by decide
          have hpos3 := N_binom_pos (by omega : 1 ≤ m) (j := 3)
          nlinarith
        rw [h3', hphi] at hstep
        omega

private theorem isCanonE4Word_step {u : EntryWord} (hu : IsCanonE4Word u) {g : ℕ}
    (hg : 1 ≤ g ∧ g ≤ 4)
    (hstep : evalFun (u ++ [g]) 4 < Macaulay.Phi 3 (evalFun (u ++ [g]) 3 + 1)) :
    IsCanonE4Word (u ++ [g]) := by
  have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
  rcases hu with ⟨t, ht, hu_eq⟩ | ⟨a, b, ha, hu_eq⟩ | ⟨a, b, ha, hb, hu_eq⟩ |
      ⟨a, b, ha, hb, hu_eq⟩ | ⟨m, hu_eq⟩ | ⟨m, hu_eq⟩ | ⟨m, hu_eq⟩ | hu_eq | hu_eq
  · rw [hu_eq] at hstep ⊢; exact isCanonE4Word_step_1 ht hg_cases hstep
  · rw [hu_eq] at hstep ⊢; exact isCanonE4Word_step_2 ha hg_cases hstep
  · rw [hu_eq] at hstep ⊢; exact isCanonE4Word_step_3 ha hb hg_cases hstep
  · rw [hu_eq] at hstep; exact False.elim (isCanonE4Word_step_4 ha hb hg_cases hstep)
  · rw [hu_eq] at hstep ⊢; exact isCanonE4Word_step_5 hg_cases hstep
  · rw [hu_eq] at hstep; exact False.elim (isCanonE4Word_step_6 hg_cases hstep)
  · rw [hu_eq] at hstep ⊢; exact isCanonE4Word_step_7 hg_cases hstep
  · -- Shape 8: u = [1, 1, 3]
    exfalso
    rw [hu_eq] at hstep
    rcases hg_cases with rfl | rfl | rfl | rfl <;> exact absurd hstep (by decide)
  · -- Shape 9: u = [1, 2, 3]
    exfalso
    rw [hu_eq] at hstep
    rcases hg_cases with rfl | rfl | rfl | rfl <;> exact absurd hstep (by decide)

private theorem canonical_prefix_exact_D4 {w : EntryWord} (hw : ValidWord 4 w)
    (heq : hD1 4 w = Macaulay.Phi 4 (hD 4 w)) :
    ∀ t, 1 ≤ t → t ≤ w.length → IsCanonE4Word (w.take t) := by
  obtain ⟨hlen, hcan⟩ := (evalWord_eq_Phi_iff_canonical (by omega : 2 ≤ 4) hw).mp heq
  intro t ht1 ht2
  induction t, ht1 using Nat.le_induction with
  | base =>
    rw [take_one_of_head hw.1]
    left; exact ⟨1, le_rfl, rfl⟩
  | succ t ht1 ih =>
    have hu := ih (by omega)
    have hlt : t < w.length := by omega
    rw [take_succ_append hlt]
    have hpeel := hcan (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hpeel
    have hL : Lmax 4 (hD 4 (w.take (t + 1))) = hD 3 (w.take (t + 1)) := by
      have hw_t := validWord_take hw (by omega : 1 ≤ t + 1)
      have hg := (hw.2 w[t] (List.getElem_mem hlt)).2
      have htake_sum : hD 4 (w.take (t + 1)) = hD 4 (w.take t) + hD 3 (w.take (t + 1)) := by
        have hstep := evalFun_succ (w.take t) w[t] 3
        rw [if_neg (by omega), show (3 : ℕ) + 1 = 4 by rfl, ← take_succ_append hlt] at hstep
        rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega), hD_eq_evalFun (by omega)]
        exact hstep
      have hLle := Macaulay.Lmax_le 4 (hD 4 (w.take (t + 1)))
      unfold P_peel Lmax at hpeel
      unfold Lmax
      omega
    have hstep : evalFun (w.take t ++ [w[t]]) 4 <
        Macaulay.Phi 3 (evalFun (w.take t ++ [w[t]]) 3 + 1) := by
      have hlt_step : hD 4 (w.take (t + 1)) < Macaulay.Phi 3 (hD 3 (w.take (t + 1)) + 1) := by
        by_contra hle
        push_neg at hle
        have := Macaulay.le_Lmax (D := 4) (by omega) hle
        unfold Lmax at hL
        omega
      rw [hD_eq_evalFun (by omega), hD_eq_evalFun (by omega), take_succ_append hlt] at hlt_step
      exact hlt_step
    have hg14 : 1 ≤ w[t] ∧ w[t] ≤ 4 := hw.2 w[t] (List.getElem_mem hlt)
    exact isCanonE4Word_step hu hg14 hstep

/-- **Theorem 2b (`E_4` Exactness Characterization):**
For `1 ≤ n` and `0 ≤ c < N_3(n)`, `N_4(n) - c ∈ E_4 ↔ c ∈ e4Complements n`. -/
theorem E4_iff {n c : ℕ} (hn : 1 ≤ n) (hc : c < N_binom 3 n) :
    isExact 4 (N_binom 4 n - c) ↔ c ∈ e4Complements n := by
  have hp4 := N_binom_pascal (j := 3) (n := n) (by omega) hn
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4
  constructor
  · rintro ⟨w, hw, hDw, hD1w⟩
    have hD1w' : hD1 4 w = Macaulay.Phi 4 (hD 4 w) := hDw ▸ hD1w
    have hlen : w.length = n := by
      have hband : band 4 (hD 4 w) = n := by
        rw [hDw]
        exact band_eq_of (by omega) (by omega) (Nat.sub_le _ _)
      obtain ⟨hl, _⟩ := (evalWord_eq_Phi_iff_canonical (by omega : 2 ≤ 4) hw).mp hD1w'
      omega
    have hcan := canonical_prefix_exact_D4 hw hD1w' n hn (by omega)
    rw [← hlen, List.take_length] at hcan
    have hc_eq : c = N_binom 4 n - evalFun w 4 := by
      rw [← hD_eq_evalFun (by omega) w] at ⊢
      omega
    rcases hcan with ⟨t, _, hw_eq⟩ | ⟨a, b, ha, hw_eq⟩ | ⟨a, b, ha, hb, hw_eq⟩ |
        ⟨a, b, ha, hb, hw_eq⟩ | ⟨m, hw_eq⟩ | ⟨m, hw_eq⟩ | ⟨m, hw_eq⟩ | hw_eq | hw_eq
    · have ht_eq : t = n := by rw [← hlen, hw_eq, List.length_replicate]
      have h4 := evalFun_replicate_one t 4 (by omega)
      rw [← hw_eq, ht_eq] at h4
      have hc0 : c = 0 := by omega
      subst hc0
      rcases eq_or_lt_of_le hn with rfl | hn2
      · unfold e4Complements; simp
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · unfold e4Complements; simp
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · unfold e4Complements; simp
          · unfold e4Complements
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp
    · have hlen_eq : a + 1 + b = n := by
        rw [← hlen, hw_eq]
        simp only [List.length_append, List.length_singleton, List.length_replicate]
      have h4 := evalFun_singleTwo ha b (i := 4) (by omega)
      rw [show (4 : ℕ) - 1 = 3 by rfl, hlen_eq, ← hw_eq] at h4
      have hc_eq' : c = N_binom 3 (b + 1) := by omega
      rcases eq_or_lt_of_le hn with rfl | hn2
      · omega
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · have hb0 : b = 0 := by omega
          subst hb0; rw [hc_eq']
          have : N_binom 3 1 = 1 := N_binom_one_right 3
          rw [this]; unfold e4Complements; simp
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · have hb_le : b = 0 ∨ b = 1 := by omega
            rcases hb_le with rfl | rfl <;>
              (rw [hc_eq']; unfold e4Complements;
                simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
                  Nat.succ_ne_self, Nat.reduceAdd, mem_insert, mem_singleton];
                try decide)
          · unfold e4Complements
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc_eq']
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
            left; left; left; right
            exact ⟨b + 1, ⟨by omega, by omega⟩, rfl⟩
    · have hlen_eq : a + b + 1 = n := by
        rw [← hlen, hw_eq]
        simp only [List.length_append, List.length_singleton, List.length_replicate]
        omega
      obtain ⟨_, _, _, h4⟩ := evalFun_twoTwosEnd ha hb
      rw [hlen_eq, ← hw_eq] at h4
      have hc_eq' : c = N_binom 3 (b + 1) + 1 := by omega
      rcases eq_or_lt_of_le hn with rfl | hn2
      · omega
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · omega
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · have hb1 : b = 1 := by omega
            subst hb1; rw [hc_eq']
            have h32 : N_binom 3 2 = 4 := by decide
            rw [h32]; unfold e4Complements; simp
          · unfold e4Complements
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc_eq']
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
            left; left; right
            exact ⟨b + 1, ⟨by omega, by omega⟩, rfl⟩
    · have hlen_eq : a + b + 1 = n := by
        rw [← hlen, hw_eq]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
        omega
      obtain ⟨_, _, _, h4, -⟩ := evalFun_threeTwos ha hb
      rw [hlen_eq, ← hw_eq] at h4
      have hc_eq' : c = N_binom 3 (b + 1) + 4 := by omega
      have hn4 : 4 ≤ n := by omega
      unfold e4Complements
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc_eq']
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      left; right
      exact ⟨b + 1, ⟨by omega, by omega⟩, rfl⟩
    · have hm_eq : m + 2 = n := by
        rw [← hlen, hw_eq]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
        omega
      obtain ⟨_, _, _, h4⟩ := evalFun_initThree m
      rw [show m + 1 = n - 1 by omega, ← hw_eq] at h4
      have hc_eq' : c = N_binom 3 n - n := by omega
      rcases eq_or_lt_of_le hn with rfl | hn2
      · omega
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · rw [hc_eq']; unfold e4Complements
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
            mem_insert, mem_singleton]
          decide
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · rw [hc_eq']; unfold e4Complements
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
              Nat.succ_ne_self, mem_insert, mem_singleton]
            decide
          · unfold e4Complements
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc_eq']
            simp
    · have hm_eq : m + 3 = n := by
        rw [← hlen, hw_eq]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
        omega
      obtain ⟨_, _, _, h4, -⟩ := evalFun_initThree_endTwo m
      rw [show m + 2 = n - 1 by omega, ← hw_eq] at h4
      have hc_eq' : c = N_binom 3 n - n + 1 := by
        have hle_n : n ≤ N_binom 3 n := by
          have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
          have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl hn
          rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
          have hm3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
          have hm2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
          omega
        omega
      rcases eq_or_lt_of_le hn with rfl | hn2
      · omega
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · omega
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · rw [hc_eq']; unfold e4Complements
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
              Nat.succ_ne_self, mem_insert, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, Nat.add_eq_right, Nat.reduceEqDiff, mem_singleton, false_or]
            decide
          · unfold e4Complements
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc_eq']
            simp
    · have hm_eq : m + 2 = n := by
        rw [← hlen, hw_eq]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
        omega
      obtain ⟨_, _, _, h4, -⟩ := evalFun_initFour m
      rw [show m + 1 = n - 1 by omega, ← hw_eq] at h4
      have hc_eq' : c = N_binom 3 n - 1 := by omega
      rcases eq_or_lt_of_le hn with rfl | hn2
      · omega
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · rw [hc_eq']; unfold e4Complements
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
            mem_insert, Nat.pred_eq_succ_iff, zero_add, Nat.reduceAdd, mem_singleton]
          decide
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · rw [hc_eq']; unfold e4Complements
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
              Nat.succ_ne_self, mem_insert, Nat.pred_eq_succ_iff, zero_add,
              Nat.reduceAdd, mem_singleton]
            decide
          · unfold e4Complements
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc_eq']
            simp
    · have hn_eq : n = 3 := by rw [← hlen, hw_eq]; simp
      subst hn_eq
      have hval : evalFun [1, 1, 3] 4 = 12 := by decide
      rw [hw_eq, hval] at hc_eq
      have : N_binom 4 3 = 15 := by decide
      have hc3 : c = 3 := by omega
      subst hc3; unfold e4Complements; simp
    · have hn_eq : n = 3 := by rw [← hlen, hw_eq]; simp
      subst hn_eq
      have hval : evalFun [1, 2, 3] 4 = 9 := by decide
      rw [hw_eq, hval] at hc_eq
      have : N_binom 4 3 = 15 := by decide
      have hc6 : c = 6 := by omega
      subst hc6; unfold e4Complements; simp
  · intro hmem
    rcases eq_or_lt_of_le hn with rfl | hn2
    · unfold e4Complements at hmem
      rw [if_neg (by omega), if_pos rfl, Finset.mem_singleton] at hmem
      subst hmem
      refine ⟨[1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
    · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
      · unfold e4Complements at hmem
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨[1, 1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
        · refine ⟨[1, 2], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
        · refine ⟨[1, 3], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
        · refine ⟨[1, 4], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
      · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
        · unfold e4Complements at hmem
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · refine ⟨[1, 1, 1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 1, 2], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 1, 3], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 2, 1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 2, 2], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 2, 3], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 3, 1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 3, 2], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
          · refine ⟨[1, 4, 1], ⟨by simp, fun g hg => by simp at hg; omega⟩, by decide, by decide⟩
        · unfold e4Complements at hmem
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hmem
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_Icc] at hmem
          rcases hmem with ((((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
              rfl | rfl | rfl)
          · refine ⟨List.replicate n 1, isCanonE4Word_valid (Or.inl ⟨n, by omega, rfl⟩), ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega), evalFun_replicate_one n 4 (by omega), Nat.sub_zero]
            · rw [hD1_eq_evalFun (by omega) (fun g hg => by rw [List.mem_replicate] at hg; omega),
                evalFun_replicate_one n 5 (by omega), Nat.sub_zero, Phi_N_binom (by omega) n]
          · let w := List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 1) 1
            have hshape : IsCanonE4Word w :=
              Or.inr (Or.inl ⟨n - k, k - 1, by omega, rfl⟩)
            have h4 := evalFun_singleTwo (a := n - k) (by omega) (k - 1) (i := 4) (by omega)
            have h5 := evalFun_singleTwo (a := n - k) (by omega) (k - 1) (i := 5) (by omega)
            rw [show (4 : ℕ) - 1 = 3 by rfl, show k - 1 + 1 = k by omega,
              show n - k + 1 + (k - 1) = n by omega] at h4
            rw [show (5 : ℕ) - 1 = 4 by rfl, show k - 1 + 1 = k by omega,
              show n - k + 1 + (k - 1) = n by omega] at h5
            have hle3 : N_binom 3 k ≤ N_binom 4 n := by
              have := N_binom_mono 3 hk.2; omega
            have hle5 : N_binom 4 k ≤ N_binom 5 n := by
              have := N_binom_mono 4 hk.2
              have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
              rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
              omega
            refine ⟨w, isCanonE4Word_valid hshape, ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
            · have hle4 : ∀ g ∈ w, g ≤ 4 := fun g hg => ((isCanonE4Word_valid hshape).2 g hg).2
              rw [hD1_eq_evalFun (by omega) hle4, Phi_4_sub_T3k hk.1 (by omega : k < n)]
              dsimp only [w]
              change evalFun (List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 1) 1) 5 = _
              omega
          · let w := List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 2) 1 ++ [2]
            have hshape : IsCanonE4Word w :=
              Or.inr (Or.inr (Or.inl ⟨n - k, k - 1, by omega, by omega,
                by simp [w, show k - 1 - 1 = k - 2 by omega]⟩))
            obtain ⟨-, -, -, h4⟩ := evalFun_twoTwosEnd (a := n - k) (b :=
              k - 1) (by omega) (by omega)
            have h5 := evalFun_twoTwosEnd_five (a := n - k) (b := k - 1) (by omega) (by omega)
            rw [show k - 1 + 1 = k by omega, show n - k + (k - 1) + 1 = n by omega,
              show k - 1 - 1 = k - 2 by omega] at h4 h5
            have hle3 : N_binom 3 k + 1 ≤ N_binom 4 n := by omega
            have hle5 : N_binom 4 k + 1 ≤ N_binom 5 n := by
              have := N_binom_mono 4 (by omega : k + 1 ≤ n)
              have hp4 := N_binom_pascal (j := 3) (n := k + 1) (by omega) (by omega)
              rw [show (3 : ℕ) + 1 = 4 by rfl, Nat.add_sub_cancel] at hp4
              have hpos3 := N_binom_pos (by omega : 1 ≤ k + 1) (j := 3)
              have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
              rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
              omega
            refine ⟨w, isCanonE4Word_valid hshape, ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
            · have hle4 : ∀ g ∈ w, g ≤ 4 := fun g hg => ((isCanonE4Word_valid hshape).2 g hg).2
              rw [hD1_eq_evalFun (by omega) hle4, Phi_4_sub_T3k_add_one hk.1 (by omega : k < n)]
              dsimp only [w]
              change evalFun (List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 2) 1 ++
                [2]) 5 = _
              omega
          · let w := List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 3) 1 ++ [2, 1]
            have hshape : IsCanonE4Word w :=
              Or.inr (Or.inr (Or.inr (Or.inl ⟨n - k, k - 1, by omega, by omega,
                by simp [w, show k - 1 - 2 = k - 3 by omega]⟩)))
            obtain ⟨-, -, -, h4, h5⟩ := evalFun_threeTwos (a := n - k) (b :=
              k - 1) (by omega) (by omega)
            rw [show k - 1 + 1 = k by omega, show n - k + (k - 1) + 1 = n by omega,
              show k - 1 - 2 = k - 3 by omega] at h4 h5
            have hle3 : N_binom 3 k + 4 ≤ N_binom 4 n := by
              have := N_binom_mono 3 hk.2
              have hm2 := N_binom_mono 2 (by omega : 4 ≤ n)
              have h24 : N_binom 2 4 = 10 := by decide
              have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
              rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
              omega
            have hle5 : N_binom 4 k + 5 ≤ N_binom 5 n := by
              have := N_binom_mono 4 (by omega : k + 1 ≤ n)
              have hp4 := N_binom_pascal (j := 3) (n := k + 1) (by omega) (by omega)
              rw [show (3 : ℕ) + 1 = 4 by rfl, Nat.add_sub_cancel] at hp4
              have h33 : 5 ≤ N_binom 3 (k + 1) := by
                have := N_binom_mono 3 (by omega : 3 ≤ k + 1)
                have h33' : N_binom 3 3 = 10 := by decide
                omega
              have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
              rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
              omega
            refine ⟨w, isCanonE4Word_valid hshape, ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
            · have hle4 : ∀ g ∈ w, g ≤ 4 := fun g hg => ((isCanonE4Word_valid hshape).2 g hg).2
              rw [hD1_eq_evalFun (by omega) hle4, Phi_4_sub_T3k_add_four hk.1 (by omega : k < n)]
              dsimp only [w]
              change evalFun (List.replicate (n - k) 1 ++ [2] ++ List.replicate (k - 3) 1 ++
                [2, 1]) 5 = _
              omega
          · let w := [1, 3] ++ List.replicate (n - 2) 1
            have hshape : IsCanonE4Word w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 2, rfl⟩))))
            obtain ⟨-, -, -, h4⟩ := evalFun_initThree (n - 2)
            have h5 := evalFun_initThree_five (n - 2)
            rw [show n - 2 + 1 = n - 1 by omega] at h4 h5
            rw [show n - 2 + 2 = n by omega] at h5
            have hle_n3 : n ≤ N_binom 3 n := by
              have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
              have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl hn
              rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
              rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
              have hm3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
              have hm2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
              omega
            have hle3 : N_binom 3 n - n ≤ N_binom 4 n := by
              have := N_binom_mono 3 (by omega : 4 ≤ n); omega
            have hle24 : N_binom 2 n ≤ N_binom 4 n := by
              have hp4' := N_binom_pascal (j := 3) (n := n) (by omega) hn
              have hp3' := N_binom_pascal (j := 2) (n := n) (by omega) hn
              rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4'
              rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3'
              omega
            have hle5 : N_binom 4 n - N_binom 2 n ≤ N_binom 5 n := by
              have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
              rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
              omega
            have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
            rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
            refine ⟨w, isCanonE4Word_valid hshape, ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
            · have hle4 : ∀ g ∈ w, g ≤ 4 := fun g hg => ((isCanonE4Word_valid hshape).2 g hg).2
              rw [hD1_eq_evalFun (by omega) hle4, Phi_4_sub_T3n_sub_n (by omega : 2 ≤ n)]
              dsimp only [w]
              change evalFun ([1, 3] ++ List.replicate (n - 2) 1) 5 = _
              omega
          · let w := [1, 3] ++ List.replicate (n - 3) 1 ++ [2]
            have hshape : IsCanonE4Word w :=
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 3, rfl⟩)))))
            obtain ⟨-, -, -, h4, h5⟩ := evalFun_initThree_endTwo (n - 3)
            rw [show n - 3 + 2 = n - 1 by omega] at h4 h5
            rw [show n - 3 + 3 = n by omega] at h5
            have hle_n3 : n ≤ N_binom 3 n := by
              have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
              have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl hn
              rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
              rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
              have hm3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
              have hm2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
              omega
            have hle3 : N_binom 3 n - n + 1 ≤ N_binom 4 n := by omega
            have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
            rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
            have hle24 : N_binom 2 n ≤ N_binom 4 n := by
              have hp4' := N_binom_pascal (j := 3) (n := n) (by omega) hn
              have hp3' := N_binom_pascal (j := 2) (n := n) (by omega) hn
              rw [show (3 : ℕ) + 1 = 4 by rfl] at hp4'
              rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3'
              omega
            refine ⟨w, isCanonE4Word_valid hshape, ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
            · have hle4 : ∀ g ∈ w, g ≤ 4 := fun g hg => ((isCanonE4Word_valid hshape).2 g hg).2
              rw [hD1_eq_evalFun (by omega) hle4, Phi_4_sub_T3n_sub_n_add_one (by omega : 3 ≤ n)]
              dsimp only [w]
              change evalFun ([1, 3] ++ List.replicate (n - 3) 1 ++ [2]) 5 = _
              omega
          · let w := [1, 4] ++ List.replicate (n - 2) 1
            have hshape : IsCanonE4Word w :=
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n - 2, rfl⟩))))))
            obtain ⟨-, -, -, h4, h5⟩ := evalFun_initFour (n - 2)
            rw [show n - 2 + 1 = n - 1 by omega] at h4 h5
            have hpos3 := N_binom_pos hn (j := 3)
            have hle3 : N_binom 3 n - 1 ≤ N_binom 4 n := by omega
            have hp5 := N_binom_pascal (j := 4) (n := n) (by omega) hn
            rw [show (4 : ℕ) + 1 = 5 by rfl] at hp5
            have hle_n4 : n ≤ N_binom 4 n := by
              have := N_binom_mono 4 hn4
              have h44 : N_binom 4 4 = 35 := by decide
              have hp := N_binom_pascal (j := 3) (n := n) (by omega) hn
              rw [show (3 : ℕ) + 1 = 4 by rfl] at hp
              have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
              rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
              have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl hn
              rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
              have hm := N_binom_pos (by omega : 1 ≤ n - 1) (j := 4)
              have hm3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
              have hm2 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 2)
              omega
            refine ⟨w, isCanonE4Word_valid hshape, ?_, ?_⟩
            · rw [hD_eq_evalFun (by omega)]; dsimp only [w]; omega
            · have hle4 : ∀ g ∈ w, g ≤ 4 := fun g hg => ((isCanonE4Word_valid hshape).2 g hg).2
              rw [hD1_eq_evalFun (by omega) hle4, Phi_4_sub_T3n_sub_one (by omega : 2 ≤ n)]
              dsimp only [w]
              change evalFun ([1, 4] ++ List.replicate (n - 2) 1) 5 = _
              omega

/-- **Theorem 2b (`E_4` band count):**
Band counts are `1, 4, 9` for `n = 1, 2, 3`, and `3n - 2` for every `n ≥ 4`. -/
theorem E4_band_card {n : ℕ} (hn : 1 ≤ n) :
    let bandSet := Finset.Icc (N_binom 4 (n - 1) + 1) (N_binom 4 n)
    haveI := Classical.decPred (isExact 4)
    (bandSet.filter (isExact 4)).card =
      if n = 1 then 1 else if n = 2 then 4 else if n = 3 then 9 else 3 * n - 2 := by
  intro bandSet
  classical
  have hp := N_binom_pascal (j := 3) (n := n) (by omega) hn
  rw [show (3 : ℕ) + 1 = 4 by rfl] at hp
  have hbij : (bandSet.filter (isExact 4)).card = (e4Complements n).card := by
    refine Finset.card_bij (fun x _ => N_binom 4 n - x) ?_ ?_ ?_
    · intro x hx
      dsimp only
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      have hsub : N_binom 4 n - (N_binom 4 n - x) = x := by omega
      have hex : isExact 4 (N_binom 4 n - (N_binom 4 n - x)) := by
        rw [hsub]
        exact hx.2
      exact (E4_iff hn (by omega)).mp hex
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
      omega
    · intro c hc
      have hc_lt := mem_e4Complements_lt hn hc
      refine ⟨N_binom 4 n - c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩,
        (E4_iff hn hc_lt).mpr hc⟩, by dsimp only; omega⟩
  rw [hbij]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [if_pos rfl]; decide
  · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
    · rw [if_neg (by omega), if_pos rfl]; decide
    · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
      · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; decide
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        unfold e4Complements
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hp3 := N_binom_pascal (j := 2) (n := n) (by omega) hn
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hp3
        have hp2 := N_binom_pascal (j := 1) (n := n) le_rfl hn
        rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp2
        have hpos3 := N_binom_pos (by omega : 1 ≤ n - 1) (j := 3)
        have h23 : 6 ≤ N_binom 2 (n - 1) := by
          have := N_binom_mono 2 (by omega : 3 ≤ n - 1)
          have hval : N_binom 2 3 = 6 := by decide
          omega
        have hstep_gap : ∀ k, 1 ≤ k → N_binom 3 k + 1 < N_binom 3 (k + 1) := by
          intro k hk
          have hpk := N_binom_succ_n (j := 2) (n := k) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hpk
          have hm2 := N_binom_mono 2 (by omega : 2 ≤ k + 1)
          have h22 : N_binom 2 2 = 3 := by decide
          omega
        have hstep_gap4 : ∀ k, 3 ≤ k → N_binom 3 k + 4 < N_binom 3 (k + 1) := by
          intro k hk
          have hpk := N_binom_succ_n (j := 2) (n := k) (by omega)
          rw [show (2 : ℕ) + 1 = 3 by rfl] at hpk
          have hm2 := N_binom_mono 2 (by omega : 4 ≤ k + 1)
          have h24 : N_binom 2 4 = 10 := by decide
          omega
        set A := ({0} : Finset ℕ)
        set B := (Finset.Icc 1 (n - 1)).image (fun k => N_binom 3 k)
        set C := (Finset.Icc 2 (n - 1)).image (fun k => N_binom 3 k + 1)
        set Dset := (Finset.Icc 3 (n - 1)).image (fun k => N_binom 3 k + 4)
        set E := ({N_binom 3 n - n, N_binom 3 n - n + 1, N_binom 3 n - 1} : Finset ℕ)
        have hdisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          rw [Finset.mem_singleton] at hxA
          rw [Finset.mem_image] at hxB
          obtain ⟨k, hk, rfl⟩ := hxB
          have := (Finset.mem_Icc.mp hk).1
          have := N_binom_pos (by omega : 1 ≤ k) (j := 3)
          omega
        have hdisjABC : Disjoint (A ∪ B) C := by
          rw [Finset.disjoint_left]
          intro x hxAB hxC
          rw [Finset.mem_image] at hxC
          obtain ⟨k, hk, rfl⟩ := hxC
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hposk := N_binom_pos (by omega : 1 ≤ k) (j := 3)
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · rw [Finset.mem_singleton] at hxA; omega
          · rw [Finset.mem_image] at hxB
            obtain ⟨j, hj, heq⟩ := hxB
            rcases lt_trichotomy j k with hlt | rfl | hgt
            · have := hstep_gap j (Finset.mem_Icc.mp hj).1
              have hm := N_binom_mono 3 (by omega : j + 1 ≤ k)
              omega
            · omega
            · have := hstep_gap k (by omega)
              have hm := N_binom_mono 3 (by omega : k + 1 ≤ j)
              omega
        have hdisjABCD : Disjoint (A ∪ B ∪ C) Dset := by
          rw [Finset.disjoint_left]
          intro x hxABC hxD
          rw [Finset.mem_image] at hxD
          obtain ⟨k, hk, rfl⟩ := hxD
          have hk3 := (Finset.mem_Icc.mp hk).1
          have hposk := N_binom_pos (by omega : 1 ≤ k) (j := 3)
          rcases Finset.mem_union.mp hxABC with hxAB | hxC
          · rcases Finset.mem_union.mp hxAB with hxA | hxB
            · rw [Finset.mem_singleton] at hxA; omega
            · rw [Finset.mem_image] at hxB
              obtain ⟨j, hj, heq⟩ := hxB
              rcases lt_trichotomy j k with hlt | rfl | hgt
              · have := hstep_gap j (Finset.mem_Icc.mp hj).1
                have hm := N_binom_mono 3 (by omega : j + 1 ≤ k)
                omega
              · omega
              · have := hstep_gap4 k hk3
                have hm := N_binom_mono 3 (by omega : k + 1 ≤ j)
                omega
          · rw [Finset.mem_image] at hxC
            obtain ⟨j, hj, heq⟩ := hxC
            rcases lt_trichotomy j k with hlt | rfl | hgt
            · have := hstep_gap j (by have := (Finset.mem_Icc.mp hj).1; omega)
              have hm := N_binom_mono 3 (by omega : j + 1 ≤ k)
              omega
            · omega
            · have := hstep_gap4 k hk3
              have hm := N_binom_mono 3 (by omega : k + 1 ≤ j)
              omega
        have hdisjABCDE : Disjoint (A ∪ B ∪ C ∪ Dset) E := by
          rw [Finset.disjoint_left]
          intro x hxABCD hxE
          have hlo : N_binom 3 (n - 1) + 4 < x := by
            rcases (by simpa [E] using hxE :
                x = N_binom 3 n - n ∨ x = N_binom 3 n - n + 1 ∨ x = N_binom 3 n - 1) with
                rfl | rfl | rfl <;> omega
          have hhi : x ≤ N_binom 3 (n - 1) + 4 := by
            rcases Finset.mem_union.mp hxABCD with hxABC | hxD
            · rcases Finset.mem_union.mp hxABC with hxAB | hxC
              · rcases Finset.mem_union.mp hxAB with hxA | hxB
                · rw [Finset.mem_singleton] at hxA; subst hxA; omega
                · rw [Finset.mem_image] at hxB
                  obtain ⟨j, hj, rfl⟩ := hxB
                  have := N_binom_mono 3 (Finset.mem_Icc.mp hj).2
                  omega
              · rw [Finset.mem_image] at hxC
                obtain ⟨j, hj, rfl⟩ := hxC
                have := N_binom_mono 3 (Finset.mem_Icc.mp hj).2
                omega
            · rw [Finset.mem_image] at hxD
              obtain ⟨j, hj, rfl⟩ := hxD
              have := N_binom_mono 3 (Finset.mem_Icc.mp hj).2
              omega
          omega
        rw [Finset.card_union_of_disjoint hdisjABCDE, Finset.card_union_of_disjoint hdisjABCD,
          Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB]
        have hcA : A.card = 1 := Finset.card_singleton 0
        have hcB : B.card = n - 1 := by
          rw [Finset.card_image_of_injective _ (N_binom_strictMono (by omega : 1 ≤ 3)).injective,
            Nat.card_Icc]
          omega
        have hcC : C.card = n - 2 := by
          rw [Finset.card_image_of_injective _ (fun x y h =>
            (N_binom_strictMono (by omega : 1 ≤ 3)).injective (by omega)), Nat.card_Icc]
          omega
        have hcD : Dset.card = n - 3 := by
          rw [Finset.card_image_of_injective _ (fun x y h =>
            (N_binom_strictMono (by omega : 1 ≤ 3)).injective (by omega)), Nat.card_Icc]
          omega
        have hcE : E.card = 3 := by
          have hne1 : N_binom 3 n - n ≠ N_binom 3 n - n + 1 := by omega
          have hne2 : N_binom 3 n - n ≠ N_binom 3 n - 1 := by omega
          have hne3 : N_binom 3 n - n + 1 ≠ N_binom 3 n - 1 := by omega
          rw [Finset.card_insert_of_notMem (by simp [hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        omega

/-- **Theorem 2b (`E_4` cumulative count):**
For all `n ≥ 3`, `2 * |E_4 ∩ [1..N_4(n)]| = n * (3n - 1) + 4`. -/
theorem E4_cum_card {n : ℕ} (hn3 : 3 ≤ n) :
    haveI := Classical.decPred (isExact 4)
    2 * ((Finset.Icc 1 (N_binom 4 n)).filter (isExact 4)).card = n * (3 * n - 1) + 4 := by
  classical
  induction n, hn3 using Nat.le_induction with
  | base =>
    have h40 : N_binom 4 0 = 0 := N_binom_zero_right 4
    have h41 : N_binom 4 1 = 1 := N_binom_one_right 4
    have h42 : N_binom 4 2 = 5 := by decide
    have h43 : N_binom 4 3 = 15 := by decide
    have hsplit : Finset.Icc 1 15 =
        Finset.Icc (N_binom 4 0 + 1) (N_binom 4 1) ∪
        Finset.Icc (N_binom 4 1 + 1) (N_binom 4 2) ∪
        Finset.Icc (N_binom 4 2 + 1) (N_binom 4 3) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, h40, h41, h42, h43]; omega
    have h1 := E4_band_card (n := 1) le_rfl
    have h2 := E4_band_card (n := 2) (by omega)
    have h3 := E4_band_card (n := 3) (by omega)
    rw [Nat.sub_self, if_pos rfl] at h1
    rw [show (2 : ℕ) - 1 = 1 by rfl, if_neg (by decide), if_pos rfl] at h2
    rw [show (3 : ℕ) - 1 = 2 by rfl, if_neg (by decide), if_neg (by decide), if_pos rfl] at h3
    have h1' : ((Finset.Icc (N_binom 4 0 + 1) (N_binom 4 1)).filter (isExact 4)).card = 1 := by
      convert h1 using 2
    have h2' : ((Finset.Icc (N_binom 4 1 + 1) (N_binom 4 2)).filter (isExact 4)).card = 4 := by
      convert h2 using 2
    have h3' : ((Finset.Icc (N_binom 4 2 + 1) (N_binom 4 3)).filter (isExact 4)).card = 9 := by
      convert h3 using 2
    rw [h43, hsplit, Finset.filter_union]
    have hd1 : Disjoint (Finset.Icc (N_binom 4 0 + 1) (N_binom 4 1))
        (Finset.Icc (N_binom 4 1 + 1) (N_binom 4 2)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, h40, h41, h42] at hx1 hx2; omega
    have hd2 : Disjoint (Finset.Icc (N_binom 4 0 + 1) (N_binom 4 1) ∪
          Finset.Icc (N_binom 4 1 + 1) (N_binom 4 2))
        (Finset.Icc (N_binom 4 2 + 1) (N_binom 4 3)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc, h40, h41, h42, h43] at hx1 hx2; omega
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2), Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
      h1', h2', h3']
  | succ n hn ih =>
    have hlt := N_binom_strictMono (by omega : 1 ≤ 4) (Nat.lt_succ_self n)
    rw [Nat.succ_eq_add_one] at hlt
    have hpos := N_binom_pos (by omega : 1 ≤ n) (j := 4)
    have hsplit : Finset.Icc 1 (N_binom 4 (n + 1)) =
        Finset.Icc 1 (N_binom 4 n) ∪ Finset.Icc (N_binom 4 n + 1) (N_binom 4 (n + 1)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N_binom 4 n))
        (Finset.Icc (N_binom 4 n + 1) (N_binom 4 (n + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hband := E4_band_card (n := n + 1) (by omega)
    rw [Nat.add_sub_cancel, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hband
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hband_eq : ((Finset.Icc (N_binom 4 n + 1) (N_binom 4 (n + 1))).filter
        (isExact 4)).card = 3 * (n + 1) - 2 := by
      convert hband using 2
    rw [mul_add, hband_eq]
    have heq_ih : 2 * ((Finset.Icc 1 (N_binom 4 n)).filter (isExact 4)).card =
        n * (3 * n - 1) + 4 := by
      convert ih using 2
    rw [heq_ih]
    have hsub1 : 3 * n - 1 + 1 = 3 * n := by omega
    have hsub2 : 3 * (n + 1) - 2 = 3 * n + 1 := by omega
    have hsub3 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
    rw [hsub2, hsub3]
    set u := 3 * n - 1
    have hu : 3 * n = u + 1 := by omega
    rw [hu]
    nlinarith

/-- Non-vacuous `decide` verification of `E_4` bands `n = 1..4` (`1, 4, 9, 10`). -/
theorem E4_sanity_decide :
    e4Complements 1 = {0} ∧
    e4Complements 2 = {0, 1, 2, 3} ∧
    e4Complements 3 = {0, 1, 3, 4, 5, 6, 7, 8, 9} ∧
    (e4Complements 4).card = 10 := by
  decide

end OpenProb1
end CbsLean
