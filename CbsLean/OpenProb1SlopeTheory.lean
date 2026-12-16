import CbsLean.OpenProb1Bridge

/-!
# Exact Slope & Intercept Structure Theory (Open Problem 6.1, Theorems 6.1A, 6.1B, 6.1D)

This module formalizes the exact algebraic structure of the dimension-free offset recurrence
(`offMatch`, `offV`, `suffixRuleParams_eq_V` from `CbsLean.OpenProb1Bridge`):

* **Lemma 1.1:** Order invariance of `rawMatch` / `offMatch` (`rawMatch_perm_invariant`,
  `offMatch_perm_invariant`) and the exact binomial-moment recurrence
  (`rawMatch_binomMoment_rec`, `offMatch_binomMoment_rec`).
* **Theorem 6.1A:** Queue-free alternating binomial recurrence in `ℤ` (`evalD_altBinom_rec`,
  `evalD_altBinom_rec_one`), exact low-length closed forms (`evalC_nil`, `evalC_false`,
  `evalC_true`), exact wrap-around identity (`wrapAround_exact`), and exact twin identity
  (`twin_a2_eq_a1`).
* **Theorem 6.1B:** Exact shortlex bijection `wordOfNat` / `natOfWord`, strict monotonicity of
  jump dimensions (`jumpDim_strictMono`), exact slope characterization (`slope_le_iff`,
  `slope_eq_iff`), plateau length identity (`plateauLen_eq_sub`), and closed-form plateau laws
  (`plateau_len_odd_eq_one`, `plateau_len_pow2_eq_one`, `plateau_len_mod4_eq`,
  `plateau_len_mod8_eq`, recovering `L(12) = 17`, `L(20) = 59`, `L(28) = 323`).
* **Theorem 6.1D(1)–(2):** Exact closed-form intercept `b_D` (`intercept_exact_formula`) and
  exact first-difference step law `b_{D+1} - b_D` (`intercept_step_law`,
  `intercept_step_plateau_ge_three`) directly from `suffixRuleParams_eq_V`.
-/

open Finset
open scoped BigOperators

namespace CbsLean.OpenProb1SlopeTheory

open CbsLean.OpenProb1
open CbsLean.OpenProb1Bridge
open CbsLean.Macaulay hiding Phi Lmax

/-! ### Section 1: Unbounded Offset Transition and Order Invariance (Lemma 1.1) -/

/-- Unbounded offset-form greedy matching step (removing the upper cutoff `d`). -/
def rawMatch (c : ℕ) : List ℕ → List ℕ → ℕ × List ℕ
  | [], acc => (c, sortAsc acc)
  | x :: xs, acc => rawMatch (c + 1) xs (offRangeDown c (c - x) ++ acc)

/-- Branch `1` (`false`) transition on an offset state `(c, q)`. -/
def rawStep1 (st : ℕ × List ℕ) : ℕ × List ℕ := rawMatch st.1 st.2 []

/-- Branch `2` (`true`) transition on an offset state `(c, q)`. -/
def rawStep2 (st : ℕ × List ℕ) : ℕ × List ℕ := rawMatch st.1 (st.2 ++ [0]) []

/-- Evaluate a boolean tail `u : List Bool` from offset state `st`
(`false` = letter `1`, `true` = letter `2`). -/
def rawEval : ℕ × List ℕ → List Bool → ℕ × List ℕ
  | st, [] => st
  | st, b :: bs => rawEval (if b then rawStep2 st else rawStep1 st) bs

/-- Offset state `(c_a(2u), q_a(2u))` starting from initial index `a` and taking letter `2`
followed by boolean tail `u`. -/
def evalState (a : ℕ) (u : List Bool) : ℕ × List ℕ :=
  rawEval (rawStep2 (a, [])) u

/-- Final counter `c_a(2u)`. -/
def evalC (a : ℕ) (u : List Bool) : ℕ := (evalState a u).1

/-- Final queue `q_a(2u)`. -/
def evalQ (a : ℕ) (u : List Bool) : List ℕ := (evalState a u).2

/-- Entry dimension `D_r(a, 2u) = c_a(2u) + 1`. -/
def evalDAt (a : ℕ) (u : List Bool) : ℕ := evalC a u + 1

/-- Entry dimension `D(2u) = c_1(2u) + 1` into the slope `s_D`. -/
def evalD (u : List Bool) : ℕ := evalDAt 1 u

/-- Half-open ascending integer interval `[a, b)` as a list. -/
def intv (a b : ℕ) : List ℕ :=
  (List.range (b - a)).map (fun i => a + i)

/-- The `k`-th binomial moment `M_k(q) = ∑_{x ∈ q} C(x, k)`. -/
def binomMoment (k : ℕ) (q : List ℕ) : ℕ :=
  (q.map (fun x => Nat.choose x k)).sum

private theorem mem_insertAsc_iff {x e : ℕ} {xs : List ℕ} :
    e ∈ insertAsc x xs ↔ e = x ∨ e ∈ xs := by
  induction xs with
  | nil => simp [insertAsc]
  | cons y ys ih =>
    rw [insertAsc]
    split_ifs <;> simp [ih]
    tauto

private theorem mem_sortAsc_iff {e : ℕ} {xs : List ℕ} :
    e ∈ sortAsc xs ↔ e ∈ xs := by
  induction xs with
  | nil => simp [sortAsc]
  | cons x xs ih => simp [sortAsc, mem_insertAsc_iff, ih]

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

private theorem insertAsc_pairwise (x : ℕ) :
    ∀ {xs : List ℕ}, List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) (insertAsc x xs)
  | [], _ => by simp [insertAsc]
  | y :: ys, hpx => by
    rw [insertAsc]
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hpx⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact hxy.trans ((List.pairwise_cons.mp hpx).1 z hz')
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, insertAsc_pairwise x (List.pairwise_cons.mp hpx).2⟩
      rcases mem_insertAsc_iff.mp hz with rfl | hz'
      · omega
      · exact (List.pairwise_cons.mp hpx).1 z hz'

private theorem sortAsc_pairwise : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortAsc xs)
  | [] => by simp [sortAsc]
  | x :: xs => insertAsc_pairwise x (sortAsc_pairwise xs)

private theorem sorted_eq_of_perm :
    ∀ {xs ys : List ℕ}, List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) ys →
      List.Perm xs ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => absurd hp.length_eq (by simp)
  | _ :: _, [], _, _, hp => absurd hp.length_eq (by simp)
  | x :: xs, y :: ys, hpx, hpy, hp => by
    have hx_mem : x ∈ y :: ys := hp.subset List.mem_cons_self
    have hy_mem : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
    have hxy : x ≤ y := by
      rcases List.mem_cons.mp hy_mem with rfl | hy'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpx).1 y hy'
    have hyx : y ≤ x := by
      rcases List.mem_cons.mp hx_mem with rfl | hx'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpy).1 x hx'
    have hEq : x = y := Nat.le_antisymm hxy hyx
    subst hEq
    congr 1
    exact sorted_eq_of_perm (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2 hp.cons_inv

theorem sortAsc_perm_eq {xs ys : List ℕ} (hp : List.Perm xs ys) :
    sortAsc xs = sortAsc ys :=
  sorted_eq_of_perm (sortAsc_pairwise xs) (sortAsc_pairwise ys)
    ((sortAsc_perm xs).trans (hp.trans (sortAsc_perm ys).symm))

theorem rawMatch_fst (c : ℕ) :
    ∀ q acc : List ℕ, (rawMatch c q acc).1 = c + q.length
  | [], acc => by simp [rawMatch]
  | x :: xs, acc => by
    rw [rawMatch, rawMatch_fst]
    simp only [List.length_cons]
    omega

private theorem offRangeDown_lt :
    ∀ k c : ℕ, k ≤ c → ∀ x ∈ offRangeDown c k, x < c
  | 0, _, _, _, hx => by simp [offRangeDown] at hx
  | k + 1, c, hkc, x, hx => by
    simp only [offRangeDown, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · have := offRangeDown_lt k (c - 1) (by omega) x hx'
      omega

theorem rawMatch_lt_bounds :
    ∀ (q acc : List ℕ) (c : ℕ), (∀ x ∈ q, x ≤ c) → (∀ y ∈ acc, y < c) →
      ∀ z ∈ (rawMatch c q acc).2, z < c + q.length
  | [], acc, c, _, hacc, z, hz => by
    rw [rawMatch] at hz
    simp only [List.length_nil, Nat.add_zero]
    exact hacc z (mem_sortAsc_iff.mp hz)
  | x :: xs, acc, c, hq, hacc, z, hz => by
    rw [rawMatch] at hz
    have hx : x ≤ c := hq x List.mem_cons_self
    have hxs : ∀ w ∈ xs, w ≤ c + 1 := fun w hw => by
      have := hq w (List.mem_cons_of_mem x hw); omega
    have hacc' : ∀ y ∈ offRangeDown c (c - x) ++ acc, y < c + 1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · have := offRangeDown_lt (c - x) c (by omega) y hy1; omega
      · have := hacc y hy2; omega
    have hz' := rawMatch_lt_bounds xs (offRangeDown c (c - x) ++ acc) (c + 1) hxs hacc' z hz
    simp only [List.length_cons]
    omega

private theorem rawMatch_lt_bounds_strict :
    ∀ (q acc : List ℕ) (c : ℕ), q ≠ [] → (∀ x ∈ q, x ≤ c) → (∀ y ∈ acc, y + 1 < c + q.length) →
      ∀ z ∈ (rawMatch c q acc).2, z + 1 < c + q.length
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | [x], acc, c, _, hq, hacc, z, hz => by
    rw [rawMatch, rawMatch] at hz
    have hx : x ≤ c := hq x List.mem_cons_self
    have hz' := mem_sortAsc_iff.mp hz
    rcases List.mem_append.mp hz' with hz1 | hz2
    · have := offRangeDown_lt (c - x) c (by omega) z hz1
      simp only [List.length_singleton]; omega
    · exact hacc z hz2
  | x :: y :: xs, acc, c, _, hq, hacc, z, hz => by
    rw [rawMatch] at hz
    have hx : x ≤ c := hq x List.mem_cons_self
    have hxs : ∀ w ∈ y :: xs, w ≤ c + 1 := fun w hw => by
      have := hq w (List.mem_cons_of_mem x hw); omega
    have hacc' : ∀ u ∈ offRangeDown c (c - x) ++ acc, u + 1 < (c + 1) + (y :: xs).length := by
      intro u hu
      rcases List.mem_append.mp hu with hu1 | hu2
      · have := offRangeDown_lt (c - x) c (by omega) u hu1
        simp only [List.length_cons]; omega
      · have := hacc u hu2
        simp only [List.length_cons] at this ⊢; omega
    have hz' := rawMatch_lt_bounds_strict (y :: xs) (offRangeDown c (c - x) ++ acc) (c + 1)
      (List.cons_ne_nil y xs) hxs hacc' z hz
    simp only [List.length_cons] at hz' ⊢
    omega

theorem intv_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intv a c = intv a b ++ intv b c := by
  unfold intv
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_def]
  omega

private theorem offRangeDown_perm_intv :
    ∀ (k c : ℕ), k ≤ c → List.Perm (offRangeDown c k) (intv (c - k) c)
  | 0, c, _ => by simp [offRangeDown, intv]
  | k + 1, c, hk => by
    have ih := offRangeDown_perm_intv k (c - 1) (by omega)
    rw [offRangeDown]
    have hsplit : intv (c - (k + 1)) c = intv (c - 1 - k) (c - 1) ++ [c - 1] := by
      have hs := intv_split (a := c - (k + 1)) (b := c - 1) (c := c) (by omega) (by omega)
      rw [hs, show c - (k + 1) = c - 1 - k by omega]
      congr 1
      simp only [intv, show c - (c - 1) = 1 by omega, List.range_one, List.map_cons,
        List.map_nil, Nat.add_zero]
    rw [hsplit]
    have h1 : List.Perm ((c - 1) :: offRangeDown (c - 1) k) ((c - 1) :: intv (c - 1 - k) (c - 1)) :=
      List.Perm.cons (c - 1) ih
    have h2 : List.Perm ([c - 1] ++ intv (c - 1 - k) (c - 1))
        (intv (c - 1 - k) (c - 1) ++ [c - 1]) := List.perm_append_comm
    exact h1.trans h2

private theorem rawMatch_perm_decomp_aux :
    ∀ (q acc : List ℕ) (c0 k : ℕ), c0 ≤ k → (∀ x ∈ q, x ≤ c0) →
      List.Perm (rawMatch k q acc).2
        (acc ++ q.flatMap (fun x => intv x c0) ++
          (List.range q.length).flatMap (fun i => intv c0 (k + i)))
  | [], acc, _, _, _, _ => by
    simp only [rawMatch, List.flatMap_nil, List.append_nil, List.length_nil, List.range_zero]
    exact sortAsc_perm acc
  | x :: xs, acc, c0, k, hck, hq => by
    have hx : x ≤ c0 := hq x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z ≤ c0 := fun z hz => hq z (List.mem_cons_of_mem x hz)
    rw [rawMatch]
    have ih := rawMatch_perm_decomp_aux xs (offRangeDown k (k - x) ++ acc) c0 (k + 1)
      (by omega) hxs
    have hord : List.Perm (offRangeDown k (k - x)) (intv x c0 ++ intv c0 k) := by
      have hp := offRangeDown_perm_intv (k - x) k (by omega)
      rw [show k - (k - x) = x by omega, intv_split hx hck] at hp
      exact hp
    have hflat_r :
        (List.range (x :: xs).length).flatMap (fun i => intv c0 (k + i)) =
          intv c0 k ++ (List.range xs.length).flatMap (fun i => intv c0 (k + 1 + i)) := by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        Nat.add_zero]
      congr 1
      refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
      simp only [Nat.succ_eq_add_one]
      congr 1; omega
    rw [List.flatMap_cons, hflat_r]
    set A := intv x c0
    set B := intv c0 k
    set F := xs.flatMap (fun z => intv z c0)
    set G := (List.range xs.length).flatMap (fun i => intv c0 (k + 1 + i))
    have hstep1 : List.Perm ((offRangeDown k (k - x) ++ acc) ++ F ++ G)
        (((A ++ B) ++ acc) ++ F ++ G) :=
      (hord.append_right acc).append_right F |>.append_right G
    have hstep2 : List.Perm (((A ++ B) ++ acc) ++ F ++ G) (acc ++ (A ++ F) ++ (B ++ G)) := by
      have p1 : List.Perm ((A ++ B) ++ acc) (acc ++ (A ++ B)) := List.perm_append_comm
      have p2 : List.Perm ((acc ++ (A ++ B)) ++ F ++ G) (acc ++ (A ++ (B ++ F)) ++ G) := by
        simp only [List.append_assoc]; exact List.Perm.refl _
      have p3 : List.Perm (B ++ F) (F ++ B) := List.perm_append_comm
      have p4 : List.Perm (acc ++ (A ++ (B ++ F)) ++ G) (acc ++ (A ++ (F ++ B)) ++ G) :=
        ((p3.append_left A).append_left acc).append_right G
      have p5 : acc ++ (A ++ (F ++ B)) ++ G = acc ++ (A ++ F) ++ (B ++ G) := by
        simp only [List.append_assoc]
      exact ((p1.append_right F).append_right G).trans (p2.trans (p4.trans (p5 ▸ List.Perm.refl _)))
    exact ih.trans (hstep1.trans hstep2)

/-- **Lemma 1.1(1a) — Multiset Decomposition of `rawMatch`:** -/
theorem rawMatch_perm_decomp {c : ℕ} {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    List.Perm (rawMatch c q []).2
      (q.flatMap (fun x => intv x c) ++
        (List.range q.length).flatMap (fun i => intv c (c + i))) := by
  simpa using rawMatch_perm_decomp_aux q [] c c le_rfl hq

/-- **Lemma 1.1(1b) — Order Invariance of `rawMatch`:**
Permuting the queue `q` leaves both the output counter and sorted output queue identical. -/
theorem rawMatch_perm_invariant {c : ℕ} {q₁ q₂ : List ℕ}
    (hp : List.Perm q₁ q₂) (hq : ∀ x ∈ q₁, x ≤ c) :
    rawMatch c q₁ [] = rawMatch c q₂ [] := by
  have hq₂ : ∀ x ∈ q₂, x ≤ c := fun x hx => hq x (hp.symm.subset hx)
  have hfst : (rawMatch c q₁ []).1 = (rawMatch c q₂ []).1 := by
    rw [rawMatch_fst, rawMatch_fst, hp.length_eq]
  have hperm2 : List.Perm (rawMatch c q₁ []).2 (rawMatch c q₂ []).2 := by
    have hd1 := rawMatch_perm_decomp hq
    have hd2 := rawMatch_perm_decomp hq₂
    rw [hp.length_eq] at hd1
    have hfm : List.Perm (q₁.flatMap (fun x => intv x c)) (q₂.flatMap (fun x => intv x c)) :=
      (hp.map (fun x => intv x c)).flatten
    exact hd1.trans ((hfm.append_right _).trans hd2.symm)
  have hpw : ∀ (q acc : List ℕ) (k : ℕ), List.Pairwise (· ≤ ·) (rawMatch k q acc).2 := by
    intro q
    induction q with
    | nil => intro acc k; exact sortAsc_pairwise acc
    | cons x xs ih => intro acc k; exact ih _ _
  have hsnd : (rawMatch c q₁ []).2 = (rawMatch c q₂ []).2 :=
    sorted_eq_of_perm (hpw q₁ [] c) (hpw q₂ [] c) hperm2
  exact Prod.ext hfst hsnd

theorem offMatch_eq_if_rawMatch {d : ℕ} :
    ∀ (q acc : List ℕ) (c : ℕ), c ≤ d → (∀ x ∈ q, x ≤ c) →
      offMatch d c q acc =
        if c + q.length ≤ d then some (rawMatch c q acc) else none
  | [], acc, c, hcd, _ => by simp [offMatch, rawMatch, hcd]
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

/-- **Lemma 1.1(1c) — Order Invariance of `offMatch`:** -/
theorem offMatch_perm_invariant {d c : ℕ} {q₁ q₂ : List ℕ}
    (hcd : c ≤ d) (hp : List.Perm q₁ q₂) (hq : ∀ x ∈ q₁, x ≤ c) :
    offMatch d c q₁ [] = offMatch d c q₂ [] := by
  have hq₂ : ∀ x ∈ q₂, x ≤ c := fun x hx => hq x (hp.symm.subset hx)
  rw [offMatch_eq_if_rawMatch q₁ [] c hcd hq, offMatch_eq_if_rawMatch q₂ [] c hcd hq₂,
    hp.length_eq, rawMatch_perm_invariant hp hq]

/-! ### Section 2: Binomial-Moment Calculus (Lemma 1.1(2)–(3)) -/

@[simp] theorem binomMoment_nil (k : ℕ) : binomMoment k [] = 0 := rfl

@[simp] theorem binomMoment_cons (k x : ℕ) (xs : List ℕ) :
    binomMoment k (x :: xs) = Nat.choose x k + binomMoment k xs := rfl

theorem binomMoment_append (k : ℕ) (xs ys : List ℕ) :
    binomMoment k (xs ++ ys) = binomMoment k xs + binomMoment k ys := by
  simp [binomMoment]

theorem binomMoment_zero (q : List ℕ) : binomMoment 0 q = q.length := by
  induction q with
  | nil => rfl
  | cons x xs _ => simp [binomMoment]; omega

theorem binomMoment_perm {k : ℕ} {q₁ q₂ : List ℕ} (hp : List.Perm q₁ q₂) :
    binomMoment k q₁ = binomMoment k q₂ :=
  (hp.map (fun x => Nat.choose x k)).sum_eq

theorem binomMoment_append_zero (k : ℕ) (q : List ℕ) :
    binomMoment k (q ++ [0]) = binomMoment k q + if k = 0 then 1 else 0 := by
  rw [binomMoment_append]
  cases k <;> simp [binomMoment]

private theorem binomMoment_offRangeDown (k : ℕ) :
    ∀ (m c : ℕ), m ≤ c →
      binomMoment k (offRangeDown c m) + Nat.choose (c - m) (k + 1) = Nat.choose c (k + 1)
  | 0, c, _ => by simp [offRangeDown, binomMoment]
  | m + 1, c, hm => by
    have ih := binomMoment_offRangeDown k m (c - 1) (by omega)
    rw [offRangeDown, binomMoment_cons, show c - (m + 1) = c - 1 - m by omega]
    have hpas : Nat.choose c (k + 1) = Nat.choose (c - 1) k + Nat.choose (c - 1) (k + 1) := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega]
      rw [Nat.choose_succ_succ (c - 1) k, Nat.add_comm]
    omega

private theorem rawMatch_binomMoment_rec_aux (k : ℕ) :
    ∀ (q acc : List ℕ) (c : ℕ), (∀ x ∈ q, x ≤ c) →
      binomMoment k (rawMatch c q acc).2 + binomMoment (k + 1) q + Nat.choose c (k + 2) =
        binomMoment k acc + Nat.choose (c + q.length) (k + 2)
  | [], acc, c, _ => by
    simp only [rawMatch, binomMoment_nil, List.length_nil, Nat.add_zero]
    rw [binomMoment_perm (sortAsc_perm acc)]
  | x :: xs, acc, c, hq => by
    have hx : x ≤ c := hq x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z ≤ c + 1 := fun z hz => by
      have := hq z (List.mem_cons_of_mem x hz); omega
    rw [rawMatch]
    have ih := rawMatch_binomMoment_rec_aux k xs (offRangeDown c (c - x) ++ acc) (c + 1) hxs
    rw [binomMoment_append] at ih
    have hhs := binomMoment_offRangeDown k (c - x) c (by omega)
    rw [show c - (c - x) = x by omega] at hhs
    have hpas : Nat.choose (c + 1) (k + 2) = Nat.choose c (k + 1) + Nat.choose c (k + 2) := by
      rw [Nat.choose_succ_succ c (k + 1), Nat.add_comm]
    simp only [binomMoment_cons, List.length_cons]
    rw [show c + 1 + xs.length = c + (xs.length + 1) by omega] at ih
    omega

/-- **Lemma 1.1(2a) — Binomial-Moment Recurrence for `rawMatch`:** -/
theorem rawMatch_binomMoment_rec (k c : ℕ) {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    binomMoment k (rawMatch c q []).2 + binomMoment (k + 1) q + Nat.choose c (k + 2) =
      Nat.choose (c + q.length) (k + 2) := by
  simpa using rawMatch_binomMoment_rec_aux k q [] c hq

/-- **Lemma 1.1(2b) — Binomial-Moment Recurrence for `offMatch`:** -/
theorem offMatch_binomMoment_rec {d c c' : ℕ} {q q' : List ℕ}
    (hcd : c ≤ d) (hq : ∀ x ∈ q, x ≤ c) (hm : offMatch d c q [] = some (c', q')) (k : ℕ) :
    c' = c + binomMoment 0 q ∧
    binomMoment k q' + binomMoment (k + 1) q + Nat.choose c (k + 2) = Nat.choose c' (k + 2) := by
  rw [offMatch_eq_if_rawMatch q [] c hcd hq] at hm
  split_ifs at hm with hle
  simp only [Option.some.injEq] at hm
  have hc' : c' = c + q.length := by
    have h1 := congrArg Prod.fst hm
    dsimp only at h1
    rw [← h1, rawMatch_fst]
  have hq' : q' = (rawMatch c q []).2 := (congrArg Prod.snd hm).symm
  refine ⟨by rw [hc', binomMoment_zero], ?_⟩
  rw [hq', hc']
  exact rawMatch_binomMoment_rec k c hq

/-! ### Section 3: Theorem 6.1A — Alternating Binomial Recurrence, Wrap-Around, Twin Identity -/

theorem rawEval_append (st : ℕ × List ℕ) (u v : List Bool) :
    rawEval st (u ++ v) = rawEval (rawEval st u) v := by
  induction u generalizing st with
  | nil => rfl
  | cons b bs ih => simp [rawEval, ih]

theorem evalState_append_singleton (a : ℕ) (u : List Bool) (b : Bool) :
    evalState a (u ++ [b]) = if b then rawStep2 (evalState a u) else rawStep1 (evalState a u) := by
  simp [evalState, rawEval_append, rawEval]

theorem evalState_bounds (a : ℕ) (u : List Bool) :
    ∀ x ∈ evalQ a u, x < evalC a u := by
  induction u using List.reverseRecOn with
  | nil =>
    intro x hx
    unfold evalQ evalState rawEval rawStep2 at hx
    unfold evalC evalState rawEval rawStep2
    simp only [List.nil_append] at hx ⊢
    rw [rawMatch_fst]
    exact rawMatch_lt_bounds [0] [] a (fun z hz => by rw [List.mem_singleton.mp hz]; omega)
      (fun _ h => by simp at h) x hx
  | append_singleton u b ih =>
    intro x hx
    unfold evalQ at ih hx
    unfold evalC at ih ⊢
    rw [evalState_append_singleton] at hx ⊢
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, rawStep1] at hx ⊢
      rw [rawMatch_fst]
      exact rawMatch_lt_bounds (evalState a u).2 [] (evalState a u).1
        (fun z hz => (ih z hz).le) (fun _ h => by simp at h) x hx
    · simp only [↓reduceIte, rawStep2] at hx ⊢
      rw [rawMatch_fst]
      have hq0 : ∀ z ∈ (evalState a u).2 ++ [0], z ≤ (evalState a u).1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact (ih z hz1).le
        · rw [List.mem_singleton.mp hz2]; omega
      exact rawMatch_lt_bounds ((evalState a u).2 ++ [0]) [] (evalState a u).1
        hq0 (fun _ h => by simp at h) x hx

theorem evalC_nil (a : ℕ) : evalC a [] = a + 1 := by
  simp [evalC, evalState, rawEval, rawStep2, rawMatch_fst]

theorem evalD_nil : evalD [] = 3 := by
  simp [evalD, evalDAt, evalC_nil]

private theorem binomMoment_evalQ_eq (a : ℕ) (u : List Bool) :
    ∀ k : ℕ,
      (binomMoment k (evalQ a u) : ℤ) =
        (Nat.choose (evalC a u) (k + 2) : ℤ) +
        (∑ j ∈ Finset.range u.length,
          (-1 : ℤ) ^ (u.length - j) *
            (Nat.choose (evalDAt a (u.take j)) (k + (u.length - j) + 2) : ℤ)) +
        (-1 : ℤ) ^ (u.length + 1) * (Nat.choose a (k + u.length + 2) : ℤ) := by
  induction u using List.reverseRecOn with
  | nil =>
    intro k
    simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    have hrec := rawMatch_binomMoment_rec k a (q := [0])
      (fun z hz => by rw [List.mem_singleton.mp hz]; omega)
    have hm0 : binomMoment (k + 1) [0] = 0 := by simp [binomMoment]
    have hc : evalC a [] = a + 1 := evalC_nil a
    have hq : evalQ a [] = (rawMatch a [0] []).2 := rfl
    rw [hm0, List.length_singleton, Nat.add_zero] at hrec
    rw [hq, hc]
    omega
  | append_singleton u b ih =>
    intro k
    have hrec_step :
        (binomMoment k (evalQ a (u ++ [b])) : ℤ) =
          (Nat.choose (evalC a (u ++ [b])) (k + 2) : ℤ) -
          (Nat.choose (evalC a u) (k + 2) : ℤ) -
          (binomMoment (k + 1) (evalQ a u) : ℤ) := by
      have hq_le : ∀ x ∈ evalQ a u, x ≤ evalC a u := fun x hx => (evalState_bounds a u x hx).le
      unfold evalQ evalC at hq_le ⊢
      rw [evalState_append_singleton]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, rawStep1]
        have hr := rawMatch_binomMoment_rec k (evalState a u).1 hq_le
        rw [rawMatch_fst]
        omega
      · simp only [↓reduceIte, rawStep2]
        have hq0 : ∀ x ∈ (evalState a u).2 ++ [0], x ≤ (evalState a u).1 := by
          intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hq_le x hx1
          · rw [List.mem_singleton.mp hx2]; omega
        have hr := rawMatch_binomMoment_rec k (evalState a u).1 hq0
        rw [binomMoment_append_zero (k + 1), if_neg (Nat.succ_ne_zero k), Nat.add_zero] at hr
        rw [rawMatch_fst]
        omega
    have ihk := ih (k + 1)
    have hlen : (u ++ [b]).length = u.length + 1 := by simp
    rw [hlen, Finset.sum_range_succ, hrec_step, ihk]
    have htake_end : (u ++ [b]).take u.length = u := by
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    have hsum_eq :
        ∑ j ∈ Finset.range u.length,
          (-1 : ℤ) ^ (u.length + 1 - j) *
            (Nat.choose (evalDAt a ((u ++ [b]).take j)) (k + (u.length + 1 - j) + 2) : ℤ) =
        -(∑ j ∈ Finset.range u.length,
          (-1 : ℤ) ^ (u.length - j) *
            (Nat.choose (evalDAt a (u.take j)) (k + 1 + (u.length - j) + 2) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < u.length := Finset.mem_range.mp hj
      rw [List.take_append_of_le_length (by omega : j ≤ u.length)]
      have hexp : u.length + 1 - j = (u.length - j) + 1 := by omega
      have harg : k + (u.length + 1 - j) + 2 = k + 1 + (u.length - j) + 2 := by omega
      rw [harg, hexp, pow_succ]
      ring
    have hpas :
        (Nat.choose (evalDAt a u) (k + 3) : ℤ) =
          (Nat.choose (evalC a u) (k + 2) : ℤ) + (Nat.choose (evalC a u) (k + 3) : ℤ) := by
      unfold evalDAt
      have hp : Nat.choose (evalC a u + 1) (k + 3) =
          Nat.choose (evalC a u) (k + 2) + Nat.choose (evalC a u) (k + 3) := by
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.choose_succ_succ', Nat.add_comm]
      exact_mod_cast hp
    have hlast_exp : u.length + 1 - u.length = 1 := by omega
    have hpow_a : (-1 : ℤ) ^ (u.length + 1 + 1) = -((-1 : ℤ) ^ (u.length + 1)) := by
      rw [pow_succ]; ring
    have ha_arg : k + (u.length + 1) + 2 = k + 1 + u.length + 2 := by omega
    rw [hsum_eq, htake_end, hlast_exp, hpow_a, ha_arg]
    have hk12 : k + 1 + 2 = k + 3 := by omega
    rw [hk12]
    linarith [hpas]

/-- **Theorem 6.1A(1) — Exact Queue-Free Alternating Binomial Recurrence (General `a`):**
For every `a : ℕ`, prefix tail `u : List Bool`, and next bit `b : Bool`,
`D_{t+1}(a, 2ub) = w_{t+1} + ∑_{j=0}^{|u|} (-1)^{|u|-j} C(D_{j+1}(a, 2u_{≤j}), |u|-j+2)
  + (-1)^{|u|+1} C(a, |u|+2)`. -/
theorem evalD_altBinom_rec (a : ℕ) (u : List Bool) (b : Bool) :
    (evalDAt a (u ++ [b]) : ℤ) =
      (if b then (2 : ℤ) else 1) +
      (∑ j ∈ Finset.range (u.length + 1),
        (-1 : ℤ) ^ (u.length - j) *
          (Nat.choose (evalDAt a (u.take j)) (u.length - j + 2) : ℤ)) +
      (-1 : ℤ) ^ (u.length + 1) * (Nat.choose a (u.length + 2) : ℤ) := by
  have hm0 := binomMoment_evalQ_eq a u 0
  simp only [Nat.zero_add] at hm0
  have hlen_q : (evalQ a u).length = binomMoment 0 (evalQ a u) := (binomMoment_zero _).symm
  have hstep_c : evalC a (u ++ [b]) = evalC a u + (evalQ a u).length + if b then 1 else 0 := by
    unfold evalC evalQ
    rw [evalState_append_singleton]
    cases b
    · simp [rawStep1, rawMatch_fst]
    · simp [rawStep2, rawMatch_fst]; omega
  have hD_step : (evalDAt a (u ++ [b]) : ℤ) =
      (evalC a u : ℤ) + (binomMoment 0 (evalQ a u) : ℤ) + (if b then (2 : ℤ) else 1) := by
    unfold evalDAt
    rw [hstep_c, hlen_q]
    cases b
    · simp
    · simp; omega
  have hpas : (Nat.choose (evalDAt a u) 2 : ℤ) =
      (evalC a u : ℤ) + (Nat.choose (evalC a u) 2 : ℤ) := by
    unfold evalDAt
    have hp : Nat.choose (evalC a u + 1) 2 = evalC a u + Nat.choose (evalC a u) 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]
    exact_mod_cast hp
  rw [Finset.sum_range_succ, Nat.sub_self, List.take_length, pow_zero, one_mul, Nat.zero_add,
    hD_step, hm0]
  linarith [hpas]

/-- **Theorem 6.1A(1) at `a = 1`:** Since `C(1, |u| + 2) = 0`, the initial `a`-term vanishes. -/
theorem evalD_altBinom_rec_one (u : List Bool) (b : Bool) :
    (evalD (u ++ [b]) : ℤ) =
      (if b then (2 : ℤ) else 1) +
      ∑ j ∈ Finset.range (u.length + 1),
        (-1 : ℤ) ^ (u.length - j) *
          (Nat.choose (evalD (u.take j)) (u.length - j + 2) : ℤ) := by
  have h := evalD_altBinom_rec 1 u b
  have hch : Nat.choose 1 (u.length + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [hch, Nat.cast_zero, mul_zero, add_zero] at h
  exact h

/-- Sibling words `2u1` and `2u2` differ by exactly `1`. -/
theorem evalD_append_true_eq_false_add_one (u : List Bool) :
    evalD (u ++ [true]) = evalD (u ++ [false]) + 1 := by
  have h1 := evalD_altBinom_rec_one u false
  have h2 := evalD_altBinom_rec_one u true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  omega

/-- Exact closed forms for length-2 words `21` and `22` (`Theorem 6.1A(2)` base cases). -/
theorem evalC_false (a : ℕ) : evalC a [false] = 2 * a + 1 := by
  have h := evalD_altBinom_rec a [] false
  simp only [List.nil_append, List.length_nil, Finset.range_one, Finset.sum_singleton,
    Nat.sub_self, pow_zero, one_mul, List.take_nil, Nat.zero_add, pow_one, neg_one_mul,
    Bool.false_eq_true, ↓reduceIte] at h
  have hD0 : evalDAt a [] = a + 2 := by simp [evalDAt, evalC_nil]
  rw [hD0] at h
  have hpas : Nat.choose (a + 2) 2 = Nat.choose a 2 + 2 * a + 1 := by
    have p1 : Nat.choose (a + 2) 2 = Nat.choose (a + 1) 2 + (a + 1) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, show a + 2 = (a + 1) + 1 by omega,
        Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]
    have p2 : Nat.choose (a + 1) 2 = Nat.choose a 2 + a := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]
    omega
  unfold evalDAt at h
  omega

theorem evalC_true (a : ℕ) : evalC a [true] = 2 * a + 2 := by
  have h1 := evalD_altBinom_rec a [] false
  have h2 := evalD_altBinom_rec a [] true
  simp only [List.nil_append, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hf := evalC_false a
  unfold evalDAt at h1 h2
  omega

/-! ### Wrap-Around Identity (`Theorem 6.1A(3)`) and Twin Identity (`Theorem 6.1A(4)`) -/

private theorem insertAsc_map_succ (x : ℕ) :
    ∀ xs : List ℕ, insertAsc (x + 1) (xs.map (· + 1)) = (insertAsc x xs).map (· + 1)
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, insertAsc]
    by_cases hxy : x ≤ y
    · have h1 : x + 1 ≤ y + 1 := by omega
      simp [hxy, h1]
    · have h1 : ¬ x + 1 ≤ y + 1 := by omega
      simp [hxy, h1, insertAsc_map_succ x ys]

private theorem sortAsc_map_succ :
    ∀ xs : List ℕ, sortAsc (xs.map (· + 1)) = (sortAsc xs).map (· + 1)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, sortAsc, sortAsc_map_succ xs, insertAsc_map_succ]

private theorem insertAsc_zero_map_succ (xs : List ℕ) :
    insertAsc 0 (xs.map (· + 1)) = 0 :: xs.map (· + 1) := by
  cases xs <;> simp [insertAsc]

private theorem offRangeDown_succ_map :
    ∀ (k c : ℕ), k ≤ c → offRangeDown (c + 1) k = (offRangeDown c k).map (· + 1)
  | 0, _, _ => rfl
  | k + 1, c, hk => by
    rw [offRangeDown, offRangeDown, List.map_cons, Nat.add_sub_cancel]
    have h1 : c - 1 + 1 = c := by omega
    congr 1
    · exact h1.symm
    · have ih := offRangeDown_succ_map k (c - 1) (by omega)
      rwa [h1] at ih

private theorem offRangeDown_succ_self (c : ℕ) :
    offRangeDown (c + 1) (c + 1) = (offRangeDown c c).map (· + 1) ++ [0] := by
  induction c with
  | zero => rfl
  | succ c ih =>
    conv_lhs => rw [offRangeDown, Nat.add_sub_cancel, ih]
    conv_rhs => rw [offRangeDown, Nat.add_sub_cancel]
    rfl

private theorem rawMatch_shift_step :
    ∀ (q acc : List ℕ) (k : ℕ), (∀ x ∈ q, x ≤ k) →
      (rawMatch (k + 1) (q.map (· + 1)) (acc.map (· + 1) ++ [0])).1 = (rawMatch k q acc).1 + 1 ∧
      (rawMatch (k + 1) (q.map (· + 1)) (acc.map (· + 1) ++ [0])).2 =
        0 :: (rawMatch k q acc).2.map (· + 1)
  | [], acc, k, _ => by
    simp only [List.map_nil, rawMatch]
    refine ⟨trivial, ?_⟩
    have hperm : List.Perm (acc.map (· + 1) ++ [0]) (0 :: acc.map (· + 1)) := by
      rw [← List.singleton_append]
      exact List.perm_append_comm
    rw [sortAsc_perm_eq hperm, sortAsc, sortAsc_map_succ, insertAsc_zero_map_succ]
  | x :: xs, acc, k, hq => by
    have hx : x ≤ k := hq x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z ≤ k + 1 := fun z hz => by
      have := hq z (List.mem_cons_of_mem x hz); omega
    simp only [List.map_cons, rawMatch]
    have hsub : k + 1 - (x + 1) = k - x := by omega
    rw [hsub, offRangeDown_succ_map (k - x) k (by omega)]
    have happ : (offRangeDown k (k - x)).map (· + 1) ++ (acc.map (· + 1) ++ [0]) =
        (offRangeDown k (k - x) ++ acc).map (· + 1) ++ [0] := by
      simp [List.map_append, List.append_assoc]
    rw [happ]
    exact rawMatch_shift_step xs (offRangeDown k (k - x) ++ acc) (k + 1) hxs

private theorem rawStep1_shift_eq_rawStep2 {c : ℕ} {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    (rawStep1 (c + 1, 0 :: q.map (· + 1))).1 = (rawStep2 (c, q)).1 + 1 ∧
    (rawStep1 (c + 1, 0 :: q.map (· + 1))).2 = 0 :: (rawStep2 (c, q)).2.map (· + 1) := by
  have hperm : List.Perm (q ++ [0]) (0 :: q) := by
    rw [← List.singleton_append]
    exact List.perm_append_comm
  have hq0 : ∀ x ∈ q ++ [0], x ≤ c := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hq x hx1
    · rw [List.mem_singleton.mp hx2]; omega
  rw [rawStep2, rawMatch_perm_invariant hperm hq0]
  simp only [rawStep1, rawMatch, Nat.sub_zero, List.append_nil]
  rw [offRangeDown_succ_self c]
  exact rawMatch_shift_step q (offRangeDown c c) (c + 1) (fun x hx => by have := hq x hx; omega)

/-- **Theorem 6.1A(3) — Exact Wrap-Around Identity:**
For every `k ≥ 1`, `c_1(2 1^k) = c_1(2 2^{k-1}) + 1` and
`q_1(2 1^k) = 0 :: q_1(2 2^{k-1}).map (· + 1)`. -/
theorem wrapAround_exact {k : ℕ} (hk : 1 ≤ k) :
    evalC 1 (List.replicate k false) = evalC 1 (List.replicate (k - 1) true) + 1 ∧
    evalQ 1 (List.replicate k false) =
      0 :: (evalQ 1 (List.replicate (k - 1) true)).map (· + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction n with
  | zero =>
    decide
  | succ n ih =>
    have hrep_f : List.replicate (n + 1 + 1) false = List.replicate (n + 1) false ++ [false] :=
      List.replicate_succ'
    have hrep_t : List.replicate (n + 1) true = List.replicate n true ++ [true] :=
      List.replicate_succ'
    rw [hrep_f, hrep_t]
    unfold evalC evalQ
    rw [evalState_append_singleton, evalState_append_singleton]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hq_le : ∀ x ∈ evalQ 1 (List.replicate n true), x ≤ evalC 1 (List.replicate n true) :=
      fun x hx => (evalState_bounds 1 (List.replicate n true) x hx).le
    have hst : evalState 1 (List.replicate (n + 1) false) =
        (evalC 1 (List.replicate n true) + 1, 0 :: (evalQ 1 (List.replicate n true)).map (· + 1)) :=
      Prod.ext ih.1 ih.2
    rw [hst]
    exact rawStep1_shift_eq_rawStep2 hq_le

/-- **Theorem 6.1A(4) — Exact Twin Identity:**
For every boolean tail `u : List Bool`, `(c_2(2u), q_2(2u)) = (c_1(21u), q_1(21u))`. -/
theorem twin_a2_eq_a1 (u : List Bool) :
    evalState 2 u = evalState 1 (false :: u) := by
  rfl

theorem twin_a2_eq_a1_components (u : List Bool) :
    evalC 2 u = evalC 1 (false :: u) ∧ evalQ 2 u = evalQ 1 (false :: u) :=
  ⟨rfl, rfl⟩

/-! ### Section 4: Strict Shortlex Monotonicity and Exact Slope Bijection (Theorem 6.1B) -/

/-- Shortlex enumeration of boolean tails `List Bool` for `m ≥ 1`:
`wordOfNat 1 = []` (word `2`), `wordOfNat (2*m) = wordOfNat m ++ [false]`,
`wordOfNat (2*m + 1) = wordOfNat m ++ [true]`. -/
def wordOfNat (m : ℕ) : List Bool :=
  if m ≤ 1 then []
  else wordOfNat (m / 2) ++ [decide (m % 2 = 1)]
termination_by m
decreasing_by omega

/-- Inverse of `wordOfNat`: binary integer with leading `1` followed by the bits of `u`. -/
def natOfWord (u : List Bool) : ℕ :=
  u.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1

/-- Jump dimension `D(w(m))` (`jumpDim 0 = 2`, `jumpDim m = evalD (wordOfNat m)` for `m ≥ 1`). -/
def jumpDim (m : ℕ) : ℕ :=
  if m = 0 then 2 else evalD (wordOfNat m)

theorem wordOfNat_one : wordOfNat 1 = [] := by
  rw [wordOfNat]; simp

theorem wordOfNat_two_mul {q : ℕ} (hq : 1 ≤ q) :
    wordOfNat (2 * q) = wordOfNat q ++ [false] := by
  rw [wordOfNat, if_neg (by omega)]
  simp [Nat.mul_div_right q (by omega : 0 < 2)]

theorem wordOfNat_two_mul_add_one {q : ℕ} (hq : 1 ≤ q) :
    wordOfNat (2 * q + 1) = wordOfNat q ++ [true] := by
  rw [wordOfNat, if_neg (by omega)]
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

theorem wordOfNat_pow_two : ∀ k : ℕ, wordOfNat (2 ^ k) = List.replicate k false
  | 0 => wordOfNat_one
  | k + 1 => by
    rw [pow_succ', wordOfNat_two_mul (Nat.one_le_pow k 2 (by omega)),
      wordOfNat_pow_two k, List.replicate_succ']

theorem wordOfNat_pow_two_sub_one :
    ∀ k : ℕ, 1 ≤ k → wordOfNat (2 ^ k - 1) = List.replicate (k - 1) true
  | 0, hk => by omega
  | 1, _ => by simpa using wordOfNat_one
  | k + 2, _ => by
    have hpow : 2 ^ (k + 2) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
      rw [pow_succ']
      omega
    have hq : 1 ≤ 2 ^ (k + 1) - 1 := by
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        rw [pow_succ']
        have := Nat.one_le_pow k 2 (by omega)
        omega
      omega
    rw [hpow, wordOfNat_two_mul_add_one hq, wordOfNat_pow_two_sub_one (k + 1) (by omega),
      show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega, List.replicate_succ']

@[simp] theorem natOfWord_nil : natOfWord [] = 1 := rfl

theorem natOfWord_append_singleton (u : List Bool) (b : Bool) :
    natOfWord (u ++ [b]) = 2 * natOfWord u + if b then 1 else 0 := by
  simp [natOfWord, List.foldl_append]

theorem natOfWord_pos (u : List Bool) : 1 ≤ natOfWord u := by
  induction u using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton u b ih =>
    rw [natOfWord_append_singleton]
    omega

theorem natOfWord_bounds (u : List Bool) :
    2 ^ u.length ≤ natOfWord u ∧ natOfWord u < 2 ^ (u.length + 1) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [natOfWord_append_singleton, List.length_append, List.length_singleton, pow_succ', pow_succ']
    cases b <;> simp <;> omega

theorem natOfWord_wordOfNat {m : ℕ} (hm : 1 ≤ m) : natOfWord (wordOfNat m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m = 1
    · subst h1; simp [wordOfNat_one]
    · rw [wordOfNat, if_neg (by omega), natOfWord_append_singleton,
        ih (m / 2) (by omega) (by omega)]
      by_cases hmod : m % 2 = 1 <;> simp [hmod] <;> omega

theorem wordOfNat_natOfWord (u : List Bool) : wordOfNat (natOfWord u) = u := by
  induction u using List.reverseRecOn with
  | nil => exact wordOfNat_one
  | append_singleton u b ih =>
    rw [natOfWord_append_singleton]
    have hpos := natOfWord_pos u
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [wordOfNat_two_mul hpos, ih]
    · simp only [↓reduceIte]
      rw [wordOfNat_two_mul_add_one hpos, ih]

/-! #### Strict Shortlex Monotonicity of `evalD` via Dual `h`-State Domination -/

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
  simp only [Function.comp_def]; omega

private theorem hRangeLen_succ (a n : ℕ) :
    hRangeLen a (n + 1) = hRangeLen a n ++ [a + n] := by
  rw [hRangeLen_add]; rfl

private theorem triBlock_step (r : ℕ) :
    triBlock (r + 1) = triBlock r ++ List.replicate r (r + 1) := by
  cases r <;> simp [triBlock]

private theorem intv_map_sub (M : ℕ) {a b : ℕ} (hab : a ≤ b) (hbM : b ≤ M) :
    List.Perm ((intv a b).map (M - ·)) (hRangeLen (M - b + 1) (b - a)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => simp [intv, hRangeLen]
  | succ k ih =>
    have hsp := intv_split (a := a) (b := a + k) (c := a + k + 1) (by omega) (by omega)
    rw [show a + (k + 1) = a + k + 1 by omega, hsp, List.map_append]
    have hlast : intv (a + k) (a + k + 1) = [a + k] := by simp [intv]
    rw [hlast, List.map_singleton]
    have hp1 := (ih (by omega) (by omega)).append_right [M - (a + k)]
    have hrot : List.Perm (hRangeLen (M - (a + k) + 1) (a + k - a) ++ [M - (a + k)])
        ([M - (a + k)] ++ hRangeLen (M - (a + k) + 1) k) := by
      rw [Nat.add_sub_cancel_left]
      exact List.perm_append_comm
    have hshift : [M - (a + k)] ++ hRangeLen (M - (a + k) + 1) k =
        hRangeLen (M - (a + k + 1) + 1) (k + 1) := by
      simp only [hRangeLen, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.singleton_append, Nat.add_zero]
      refine congrArg₂ List.cons (by omega) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_def]; omega
    rw [show a + k + 1 - a = k + 1 by omega, ← hshift]
    exact hp1.trans hrot

private theorem flatMap_intv_tri (M c : ℕ) (r : ℕ) (hc : c + r = M) :
    List.Perm (((List.range r).flatMap (fun i => intv c (c + i))).map (M - ·)) (triBlock r) := by
  induction r generalizing M with
  | zero => simp [triBlock]
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      triBlock_step]
    have hlast : List.Perm ((intv c (c + r)).map (M - ·)) (hRangeLen 2 r) := by
      have h := intv_map_sub M (a := c) (b := c + r) (by omega) (by omega)
      simpa [show M - (c + r) + 1 = 2 by omega, Nat.add_sub_cancel_left] using h
    -- Relate the prefix mapped by `(M - ·)` to `((·) + 1)` of `(M - 1 - ·)`.
    have hstep_map :
        (((List.range r).flatMap (fun i => intv c (c + i))).map (M - ·)) =
        (((List.range r).flatMap (fun i => intv c (c + i))).map ((M - 1) - ·)).map (· + 1) := by
      rw [List.map_map]
      refine List.map_congr_left fun y hy => ?_
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨i, hi, hyi⟩
      have hi' : i < r := List.mem_range.mp hi
      simp only [intv, List.mem_map, List.mem_range] at hyi
      rcases hyi with ⟨j, hj, rfl⟩
      simp only [Function.comp_def]
      omega
    have htri_shift : ∀ m : ℕ,
        List.Perm ((triBlock m).map (· + 1) ++ hRangeLen 2 m)
          (triBlock m ++ List.replicate m (m + 1)) := by
      intro m
      induction m with
      | zero => simp [triBlock, hRangeLen]
      | succ m ihm =>
        rw [triBlock_step, List.map_append, List.map_replicate, hRangeLen_succ,
          show 2 + m = m + 2 by omega]
        set A := (triBlock m).map (· + 1)
        set B := List.replicate m (m + 2)
        set C := hRangeLen 2 m
        set D := [m + 2]
        have p1 : List.Perm ((A ++ B) ++ (C ++ D)) ((A ++ C) ++ (B ++ D)) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left A ?_
          rw [← List.append_assoc B C D]
          exact (List.Perm.append_right D List.perm_append_comm).trans (by simp [List.append_assoc])
        have hBD : B ++ D = List.replicate (m + 1) (m + 2) := by
          simp [B, D, List.replicate_succ']
        rw [hBD] at p1
        exact p1.trans (ihm.append_right _)
    rw [hstep_map]
    exact (((ih (M - 1) (by omega)).map (· + 1)).append hlast).trans (htri_shift r)

private theorem flatMap_intv_map_sub (M c : ℕ) (hcM : c ≤ M) :
    ∀ q : List ℕ, (∀ x ∈ q, x ≤ c) →
      List.Perm ((q.flatMap (fun x => intv x c)).map (M - ·))
        ((q.map (c - ·)).flatMap (hRangeLen (M - c + 1)))
  | [], _ => by simp
  | x :: xs, hq => by
    have hx : x ≤ c := hq x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z ≤ c := fun z hz => hq z (List.mem_cons_of_mem x hz)
    simp only [List.flatMap_cons, List.map_append, List.map_cons]
    exact (intv_map_sub M hx hcM).append (flatMap_intv_map_sub M c hcM xs hxs)

private theorem toH_rawStep1_perm {c : ℕ} {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    (toH (rawStep1 (c, q))).1 = (hStep1 (toH (c, q))).1 ∧
    List.Perm (toH (rawStep1 (c, q))).2 (hStep1 (toH (c, q))).2 := by
  simp only [toH, rawStep1, rawMatch_fst, hStep1, List.length_map]
  refine ⟨trivial, ?_⟩
  have hd := (rawMatch_perm_decomp hq).map ((c + q.length) - ·)
  rw [List.map_append] at hd
  have h1 := flatMap_intv_map_sub (c + q.length) c (Nat.le_add_right c q.length) q hq
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := flatMap_intv_tri (c + q.length) c q.length rfl
  exact hd.trans ((h1.append h2).trans List.perm_append_comm)

private theorem toH_rawStep2_perm {c : ℕ} {q : List ℕ} (hq : ∀ x ∈ q, x ≤ c) :
    (toH (rawStep2 (c, q))).1 = (hStep2 (toH (c, q))).1 ∧
    List.Perm (toH (rawStep2 (c, q))).2 (hStep2 (toH (c, q))).2 := by
  have hq0 : ∀ x ∈ q ++ [0], x ≤ c := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hq x hx1
    · rw [List.mem_singleton.mp hx2]; omega
  have h1 := toH_rawStep1_perm (c := c) (q := q ++ [0]) hq0
  have hmap : (toH (c, q ++ [0])).2 = (toH (c, q)).2 ++ [c] := by simp [toH]
  simpa [rawStep2, rawStep1, hStep2, hmap, toH] using h1

private theorem hStep1_perm {S₁ S₂ : ℕ × List ℕ} (hc : S₁.1 = S₂.1) (hp : List.Perm S₁.2 S₂.2) :
    (hStep1 S₁).1 = (hStep1 S₂).1 ∧ List.Perm (hStep1 S₁).2 (hStep1 S₂).2 := by
  simp only [hStep1, hp.length_eq, hc]
  exact ⟨trivial, List.Perm.append_left _ ((hp.map (hRangeLen (S₂.2.length + 1))).flatten)⟩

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
      rw [rawEval_fst_eq_hEval bs _ _ hq1, (hEval_perm bs hc1 hp1).1]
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
      rw [rawEval_fst_eq_hEval bs _ _ hq2, (hEval_perm bs hc2 hp2).1]

private def ListDom (H₁ H₂ : List ℕ) : Prop :=
  ∃ Hsub rest : List ℕ, List.Perm (Hsub ++ rest) H₂ ∧ List.Forall₂ (· ≤ ·) H₁ Hsub

private def StateDom (S₁ S₂ : ℕ × List ℕ) : Prop :=
  S₁.1 ≤ S₂.1 ∧ ListDom S₁.2 S₂.2

private theorem forall₂_le_refl : ∀ xs : List ℕ, List.Forall₂ (· ≤ ·) xs xs
  | [] => List.Forall₂.nil
  | _ :: xs => List.Forall₂.cons le_rfl (forall₂_le_refl xs)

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
  | _, _, _, List.Perm.cons _ hp, List.Forall₂.cons hxy hrel => by
    obtain ⟨Y', hpy, hrel'⟩ := forall₂_perm hp hrel
    exact ⟨_ :: Y', List.Perm.cons _ hpy, List.Forall₂.cons hxy hrel'⟩
  | _, _, _, List.Perm.swap _ _ _, List.Forall₂.cons h1 (List.Forall₂.cons h2 hrel) =>
    ⟨_ :: _ :: _, List.Perm.swap _ _ _, List.Forall₂.cons h2 (List.Forall₂.cons h1 hrel)⟩
  | _, _, _, List.Perm.trans hp1 hp2, hrel => by
    obtain ⟨Y₁, hpy1, hrel1⟩ := forall₂_perm hp2 hrel
    obtain ⟨Y₂, hpy2, hrel2⟩ := forall₂_perm hp1 hrel1
    exact ⟨Y₂, hpy2.trans hpy1, hrel2⟩

private theorem forall₂_le_trans :
    ∀ {A B C : List ℕ},
      List.Forall₂ (· ≤ ·) A B → List.Forall₂ (· ≤ ·) B C → List.Forall₂ (· ≤ ·) A C
  | [], [], [], List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _ :: _, _ :: _, _ :: _, List.Forall₂.cons h1 hr1, List.Forall₂.cons h2 hr2 =>
    List.Forall₂.cons (Nat.le_trans h1 h2) (forall₂_le_trans hr1 hr2)

private theorem ListDom_refl (H : List ℕ) : ListDom H H :=
  ⟨H, [], by simp, forall₂_le_refl H⟩

private theorem ListDom_perm_right {H₁ H₂ H₃ : List ℕ} (hd : ListDom H₁ H₂)
    (hp : List.Perm H₂ H₃) : ListDom H₁ H₃ := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  exact ⟨Hsub, rest, hperm.trans hp, hrel⟩

private theorem ListDom_perm_left {H₁ H₂ H₃ : List ℕ} (hp : List.Perm H₁ H₂)
    (hd : ListDom H₂ H₃) : ListDom H₁ H₃ := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  obtain ⟨Hsub', hps, hrel'⟩ := forall₂_perm hp hrel
  exact ⟨Hsub', rest, (List.Perm.append_right rest hps).trans hperm, hrel'⟩

private theorem ListDom_trans {H₁ H₂ H₃ : List ℕ}
    (h12 : ListDom H₁ H₂) (h23 : ListDom H₂ H₃) : ListDom H₁ H₃ := by
  rcases h12 with ⟨Hsub1, rest1, hp1, hr1⟩
  rcases h23 with ⟨Hsub2, rest2, hp2, hr2⟩
  obtain ⟨Hsub2', hp_sub2, hr2'⟩ := forall₂_perm hp1 hr2
  have hlen : Hsub1.length ≤ Hsub2'.length := by
    have := hr2'.length_eq; simp only [List.length_append] at this; omega
  have htake_drop : Hsub2' = Hsub2'.take Hsub1.length ++ Hsub2'.drop Hsub1.length :=
    (List.take_append_drop _ _).symm
  have hr_split := List.forall₂_iff_get.mp hr2'
  have hr_left : List.Forall₂ (· ≤ ·) Hsub1 (Hsub2'.take Hsub1.length) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    have hi_a : i < (Hsub1 ++ rest1).length := by simp at hi1 ⊢; omega
    have hi_b : i < Hsub2'.length := by omega
    simpa [List.getElem_take, List.getElem_append_left hi1] using hr_split.2 i hi_a hi_b
  refine ⟨Hsub2'.take Hsub1.length, Hsub2'.drop Hsub1.length ++ rest2, ?_,
    forall₂_le_trans hr1 hr_left⟩
  have h1 : Hsub2'.take Hsub1.length ++ (Hsub2'.drop Hsub1.length ++ rest2) = Hsub2' ++ rest2 := by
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
    exact List.Perm.append_left Sa (by
      rw [← List.append_assoc Sb ra rb]
      exact (List.Perm.append_right rb List.perm_append_comm).trans (by simp [List.append_assoc]))
  exact hm.trans (hpa.append hpb)

private theorem ListDom_cons {a₁ a₂ : ℕ} {B₁ B₂ : List ℕ}
    (ha : a₁ ≤ a₂) (hb : ListDom B₁ B₂) : ListDom (a₁ :: B₁) (a₂ :: B₂) := by
  rcases hb with ⟨Sb, rb, hpb, hrb⟩
  exact ⟨a₂ :: Sb, rb, List.Perm.cons a₂ hpb, List.Forall₂.cons ha hrb⟩

private theorem ListDom_length_le {H₁ H₂ : List ℕ} (hd : ListDom H₁ H₂) :
    H₁.length ≤ H₂.length := by
  rcases hd with ⟨Hsub, rest, hperm, hrel⟩
  have hp := hperm.length_eq; rw [List.length_append] at hp
  have hr := hrel.length_eq; omega

private theorem StateDom_refl (S : ℕ × List ℕ) : StateDom S S := ⟨le_rfl, ListDom_refl S.2⟩

private theorem StateDom_trans {S₁ S₂ S₃ : ℕ × List ℕ}
    (h12 : StateDom S₁ S₂) (h23 : StateDom S₂ S₃) : StateDom S₁ S₃ :=
  ⟨Nat.le_trans h12.1 h23.1, ListDom_trans h12.2 h23.2⟩

private theorem StateDom_perm_left {S₁ S₂ S₃ : ℕ × List ℕ}
    (hc : S₁.1 = S₂.1) (hp : List.Perm S₁.2 S₂.2) (hd : StateDom S₂ S₃) : StateDom S₁ S₃ :=
  ⟨hc ▸ hd.1, ListDom_perm_left hp hd.2⟩

private theorem StateDom_hT_self (S : ℕ × List ℕ) : StateDom S (hT S) :=
  ⟨Nat.le_succ _, ⟨S.2, [S.1 + 1], by simp [hT], forall₂_le_refl S.2⟩⟩

private theorem StateDom_hT_mono {S₁ S₂ : ℕ × List ℕ} (hd : StateDom S₁ S₂) :
    StateDom (hT S₁) (hT S₂) :=
  ⟨by have := hd.1; simp only [hT]; omega, ListDom_cons (Nat.add_le_add_right hd.1 1) hd.2⟩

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
  rw [hRangeLen, hRangeLen, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_iff_get]
  refine ⟨rfl, fun i hi1 hi2 => by omega⟩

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
  exact ListDom_append (ListDom_triBlock hr) (ListDom_flatMap_hRangeLen (by omega) hd.2)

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
  have q2 : List.Perm (C ++ (A ++ B)) ((C ++ A) ++ B) := by rw [← List.append_assoc]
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
  simpa [show S.1 + (r + 1) + 1 = S.1 + r + 2 by omega, List.append_assoc] using hp1.trans hp2

private theorem StateDom_hT_hStep1_hStep2 {S : ℕ × List ℕ} (hc : 1 ≤ S.1) :
    StateDom (hT (hStep1 S)) (hStep2 S) := by
  simp only [StateDom, hT, hStep1, hStep2, List.length_append, List.length_singleton,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨by omega, ?_⟩
  set r := S.2.length
  have hlen_c : hRangeLen (r + 2) S.1 = hRangeLen (r + 2) (S.1 - 1) ++ [S.1 + r + 1] := by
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
          [S.1 + r + 1]) := List.perm_append_comm
    simpa [List.append_assoc] using hrot
  exact ListDom_trans hd_all hd_wrap

private theorem StateDom_hStep1_hStep2 {S : ℕ × List ℕ} (hc : 1 ≤ S.1) :
    StateDom (hStep1 S) (hStep2 S) :=
  StateDom_trans (StateDom_hT_self (hStep1 S)) (StateDom_hT_hStep1_hStep2 hc)

private theorem StateDom_hEval_mono :
    ∀ (w : List Bool) {S₁ S₂ : ℕ × List ℕ}, StateDom S₁ S₂ → StateDom (hEval S₁ w) (hEval S₂ w)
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
    exact StateDom_trans
      (StateDom_hEval_replicate_true m bs (hStep1 S) (by simp at hlen; omega) hc1)
      (StateDom_hEval_mono _ (StateDom_hStep1_hStep2 hc))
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
    exact StateDom_trans (StateDom_hEval_mono _ (StateDom_hStep1_hStep2 hc))
      (StateDom_hEval_replicate_false m bs (hStep2 S) (by simp at hlen; omega) hc2)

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
    exact StateDom_perm_left hc.symm hp.symm (StateDom_hStep1 (StateDom_hT_hEval_replicate m S))

private theorem hEval_fst_le : ∀ (w : List Bool) (S : ℕ × List ℕ), S.1 ≤ (hEval S w).1
  | [], _ => le_rfl
  | false :: bs, S => le_trans (by simp [hStep1]) (hEval_fst_le bs (hStep1 S))
  | true :: bs, S => le_trans (by simp [hStep2, hStep1]) (hEval_fst_le bs (hStep2 S))

private def BoolLexLt : List Bool → List Bool → Prop
  | [], [] => False
  | [], _ :: _ => False
  | _ :: _, [] => False
  | b₁ :: u, b₂ :: v => (b₁ = false ∧ b₂ = true) ∨ (b₁ = b₂ ∧ BoolLexLt u v)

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
      have h1 := StateDom_hT_mono (StateDom_hEval_replicate_true us.length us (hStep1 S) rfl hc1)
      have h2 := StateDom_hT_hEval_replicate us.length (hStep1 S)
      have h3 := StateDom_hEval_mono (List.replicate us.length false) (StateDom_hT_hStep1_hStep2 hc)
      have h4 := StateDom_hEval_replicate_false vs.length vs (hStep2 S) (by omega)
        (by simp [hStep2, hStep1]; omega)
      rw [show us.length = vs.length by omega] at h1 h2 h3
      exact StateDom_trans (StateDom_trans h1 h2) (StateDom_trans h3 h4)
    · rw [hEval, hEval]
      cases b₁
      · exact StateDom_hEval_boolLexLt us vs (hStep1 S) (by simp [hStep1]; omega) (by omega) hlex'
      · exact StateDom_hEval_boolLexLt us vs (hStep2 S) (by simp [hStep2, hStep1]; omega)
          (by omega) hlex'

private theorem natOfWord_lt_iff_shortlex :
    ∀ u v : List Bool,
      natOfWord u < natOfWord v →
        u.length < v.length ∨ (u.length = v.length ∧ BoolLexLt u v) := by
  intro u v hlt
  rcases lt_trichotomy u.length v.length with hl | hlen | hg
  · exact Or.inl hl
  · right
    refine ⟨hlen, ?_⟩
    have aux : ∀ (n : ℕ) (u v : List Bool) (a b : ℕ),
        u.length = n → v.length = n → a = b →
        u.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) a <
        v.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) b →
        BoolLexLt u v := by
      intro n
      induction n with
      | zero =>
        intro u v a b hu hv hab hlt'
        cases u <;> cases v <;> simp at hu hv hab hlt'
        omega
      | succ n ih =>
        intro u v a b hu hv hab hlt'
        cases u with
        | nil => simp at hu
        | cons b₁ us =>
          cases v with
          | nil => simp at hv
          | cons b₂ vs =>
            subst hab
            have hbound : ∀ (w : List Bool) (c : ℕ),
                c * 2 ^ w.length ≤ w.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) c ∧
                w.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) c <
                  (c + 1) * 2 ^ w.length := by
              intro w
              induction w with
              | nil => intro c; simp
              | cons b ws ihw =>
                intro c
                simp only [List.foldl_cons, List.length_cons, pow_succ']
                have h1 := ihw (2 * c + if b then 1 else 0)
                have hp := Nat.one_le_pow ws.length 2 (by omega)
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
                  exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
                · simp only [↓reduceIte] at h1 ⊢
                  exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
            simp only [List.foldl_cons] at hlt'
            have hu' : us.length = n := by simp at hu; omega
            have hv' : vs.length = n := by simp at hv; omega
            cases b₁ <;> cases b₂
            · right; exact ⟨rfl, ih us vs _ _ hu' hv' rfl hlt'⟩
            · left; exact ⟨rfl, rfl⟩
            · exfalso
              have hlo := (hbound us (2 * a + 1)).1
              have hhi := (hbound vs (2 * a)).2
              rw [hu'] at hlo; rw [hv'] at hhi
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlt'
              omega
            · right; exact ⟨rfl, ih us vs _ _ hu' hv' rfl hlt'⟩
    exact aux u.length u v 1 1 rfl hlen.symm rfl hlt
  · exfalso
    have bu := natOfWord_bounds u
    have bv := natOfWord_bounds v
    have hpow : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Theorem 6.1B(1a) — Strict Shortlex Monotonicity of Jump Dimensions
(`jumpDim_strictMono`):** -/
theorem jumpDim_strictMono : StrictMono jumpDim := by
  intro m₁ m₂ hlt
  by_cases h0 : m₁ = 0
  · subst h0
    have hm₂ : 1 ≤ m₂ := by omega
    simp only [jumpDim, ↓reduceIte, Nat.ne_of_gt hm₂]
    unfold evalD evalDAt evalC evalState
    have hge : 2 ≤ (rawEval (rawStep2 (1, [])) (wordOfNat m₂)).1 := by
      have h0' : rawStep2 (1, []) = (2, [0]) := by decide
      rw [h0', rawEval_fst_eq_hEval _ 2 [0] (fun x hx => by rw [List.mem_singleton.mp hx]; omega)]
      have hf := hEval_fst_le (wordOfNat m₂) (toH (2, [0]))
      simpa [toH] using hf
    omega
  · have hm₁ : 1 ≤ m₁ := by omega
    have hm₂ : 1 ≤ m₂ := by omega
    simp only [jumpDim, Nat.ne_of_gt hm₁, Nat.ne_of_gt hm₂, ↓reduceIte]
    set u := wordOfNat m₁
    set v := wordOfNat m₂
    have hnat : natOfWord u < natOfWord v := by
      rw [natOfWord_wordOfNat hm₁, natOfWord_wordOfNat hm₂]; exact hlt
    have hq0 : ∀ x ∈ ([0] : List ℕ), x ≤ 2 := fun x hx => by rw [List.mem_singleton.mp hx]; omega
    have hbase : rawStep2 (1, []) = (2, [0]) := by decide
    have hu_eq : evalC 1 u = (hEval (2, [2]) u).1 := by
      unfold evalC evalState; rw [hbase, rawEval_fst_eq_hEval u 2 [0] hq0]; rfl
    have hv_eq : evalC 1 v = (hEval (2, [2]) v).1 := by
      unfold evalC evalState; rw [hbase, rawEval_fst_eq_hEval v 2 [0] hq0]; rfl
    unfold evalD evalDAt
    rw [hu_eq, hv_eq]
    rcases natOfWord_lt_iff_shortlex u v hnat with hlen_lt | ⟨hlen_eq, hlex⟩
    · set m := u.length
      have hsplit : v = v.take (m + 1) ++ v.drop (m + 1) := (List.take_append_drop (m + 1) v).symm
      have htk : (v.take (m + 1)).length = m + 1 := List.length_take_of_le hlen_lt
      have h1 := StateDom_hT_mono (StateDom_hEval_replicate_true m u (2, [2]) rfl (by omega))
      have h2 := StateDom_hT_hEval_replicate m (2, [2])
      have hbp : (hT (2, [2])).1 = (hStep1 (2, [2])).1 ∧
          List.Perm (hT (2, [2])).2 (hStep1 (2, [2])).2 :=
        ⟨rfl, List.Perm.swap 2 3 []⟩
      obtain ⟨hc0, hp0⟩ := hEval_perm (List.replicate m false) hbp.1 hbp.2
      have h3 := StateDom_hEval_replicate_false (m + 1) (v.take (m + 1)) (2, [2]) htk (by omega)
      rw [List.replicate_succ, hEval] at h3
      have hdom := StateDom_trans (StateDom_trans h1 h2) (StateDom_perm_left hc0 hp0 h3)
      have hle1 : (hEval (2, [2]) u).1 + 1 ≤ (hEval (2, [2]) (v.take (m + 1))).1 := by
        simpa [hT] using hdom.1
      have hle2 : (hEval (2, [2]) (v.take (m + 1))).1 ≤ (hEval (2, [2]) v).1 := by
        conv_rhs => rw [hsplit, hEval_append]
        exact hEval_fst_le _ _
      omega
    · have hdom := StateDom_hEval_boolLexLt u v (2, [2]) (by omega) hlen_eq hlex
      have hle := hdom.1
      simp only [hT] at hle
      omega

theorem jumpDim_ge_add_two (m : ℕ) : m + 2 ≤ jumpDim m := by
  induction m with
  | zero => simp [jumpDim]
  | succ m ih =>
    have hlt := jumpDim_strictMono (show m < m + 1 by omega)
    omega

/-! #### Exact Enumeration of `offV` and Slope Characterization -/

/-- Canonical list of all `2^n` boolean tails of length `n`. -/
def boolWordsList : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolWordsList n).map (false :: ·) ++ (boolWordsList n).map (true :: ·)

theorem mem_boolWordsList {n : ℕ} {w : List Bool} :
    w ∈ boolWordsList n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [boolWordsList]
  | succ n ih =>
    simp only [boolWordsList, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs ∈ boolWordsList n := ih.mpr (by simp at hlen; omega)
        cases b
        · left; exact ⟨bs, hbs, rfl⟩
        · right; exact ⟨bs, hbs, rfl⟩

theorem boolWordsList_nodup : ∀ n : ℕ, (boolWordsList n).Nodup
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

private theorem zero_mem_offRangeDown :
    ∀ (k c : ℕ), 1 ≤ k → k ≤ c → c - k ∈ offRangeDown c k
  | 0, _, hk, _ => by omega
  | 1, _, _, _ => by rw [offRangeDown]; exact List.mem_cons_self
  | k + 2, c, _, hc => by
    rw [offRangeDown]
    apply List.mem_cons_of_mem
    rw [show c - (k + 2) = (c - 1) - (k + 1) by omega]
    exact zero_mem_offRangeDown (k + 1) (c - 1) (by omega) (by omega)

private theorem rawMatch_zero_mem :
    ∀ (q acc : List ℕ) (c : ℕ), 1 ≤ c → (0 ∈ q ∨ 0 ∈ acc) → 0 ∈ (rawMatch c q acc).2
  | [], acc, _, _, h0 => by
    rw [rawMatch, mem_sortAsc_iff]
    rcases h0 with h | h
    · simp at h
    · exact h
  | x :: xs, acc, c, hc, h0 => by
    rw [rawMatch]
    apply rawMatch_zero_mem xs _ (c + 1) (by omega)
    rcases h0 with hq | hacc
    · rcases List.mem_cons.mp hq with rfl | hxs
      · right; apply List.mem_append_left
        simpa [Nat.sub_zero] using zero_mem_offRangeDown c c hc le_rfl
      · left; exact hxs
    · right; exact List.mem_append_right _ hacc

private theorem rawEval_fst_mono :
    ∀ (u : List Bool) (st : ℕ × List ℕ), st.1 ≤ (rawEval st u).1
  | [], _ => le_rfl
  | b :: bs, st => by
    rw [rawEval]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_trans (by simp [rawStep1, rawMatch_fst]) (rawEval_fst_mono bs _)
    · simp only [↓reduceIte]
      exact le_trans (by simp [rawStep2, rawMatch_fst]) (rawEval_fst_mono bs _)

theorem rawEval_length_lb :
    ∀ (u : List Bool) (c : ℕ) (q : List ℕ), 1 ≤ c → 0 ∈ q →
      c + u.length ≤ (rawEval (c, q) u).1
  | [], _, _, _, _ => by simp [rawEval]
  | b :: bs, c, q, hc, h0 => by
    rw [rawEval]
    have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem h0)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : c + 1 ≤ (rawStep1 (c, q)).1 := by simp [rawStep1, rawMatch_fst]; omega
      have h0' : 0 ∈ (rawStep1 (c, q)).2 := rawMatch_zero_mem q [] c hc (Or.inl h0)
      have ih := rawEval_length_lb bs (rawStep1 (c, q)).1 (rawStep1 (c, q)).2 (by omega) h0'
      rw [Prod.mk.eta] at ih; simp only [List.length_cons]; omega
    · simp only [↓reduceIte]
      have h2 : c + 1 ≤ (rawStep2 (c, q)).1 := by simp [rawStep2, rawMatch_fst]
      have h0' : 0 ∈ (rawStep2 (c, q)).2 :=
        rawMatch_zero_mem (q ++ [0]) [] c hc (Or.inl (List.mem_append_left _ h0))
      have ih := rawEval_length_lb bs (rawStep2 (c, q)).1 (rawStep2 (c, q)).2 (by omega) h0'
      rw [Prod.mk.eta] at ih; simp only [List.length_cons]; omega

theorem evalC_len_lb {a : ℕ} (ha : 1 ≤ a) (u : List Bool) :
    a + 1 + u.length ≤ evalC a u := by
  have h0 : 0 ∈ (rawStep2 (a, [])).2 :=
    rawMatch_zero_mem [0] [] a ha (Or.inl List.mem_cons_self)
  have hfst : (rawStep2 (a, [])).1 = a + 1 := by simp [rawStep2, rawMatch_fst]
  have hlb := rawEval_length_lb u (rawStep2 (a, [])).1 (rawStep2 (a, [])).2 (by omega) h0
  rw [Prod.mk.eta, hfst] at hlb
  exact hlb

private theorem filter_boolWords_eq_zero_of_lt (d : ℕ) (st : ℕ × List ℕ) (hgt : d < st.1) (j : ℕ) :
    ((boolWordsList j).filter (fun u => decide ((rawEval st u).1 ≤ d))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro u _
  have := rawEval_fst_mono u st
  simp only [decide_eq_true_eq]
  omega

private theorem offGrow_eq_boolSums (d : ℕ) :
    ∀ (fuel c : ℕ) (q : List ℕ) (cur : EntryWord), c ≤ d → (∀ x ∈ q, x < c) →
      (offGrow d c q cur fuel).length =
        ∑ j ∈ Finset.range fuel,
          ((boolWordsList j).filter (fun u => decide ((rawEval (c, q) u).1 ≤ d))).length ∧
      ((offGrow d c q cur fuel).map List.length).sum =
        ∑ j ∈ Finset.range fuel,
          ((boolWordsList j).filter (fun u => decide ((rawEval (c, q) u).1 ≤ d))).length *
            (cur.length + j)
  | 0, _, _, _, _, _ => by simp [offGrow]
  | fuel + 1, c, q, cur, hcd, hq => by
    rw [offGrow, if_pos hcd]
    have hq_le : ∀ x ∈ q, x ≤ c := fun x hx => (hq x hx).le
    have hq0 : ∀ x ∈ q ++ [0], x ≤ c := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hq_le x hx1
      · rw [List.mem_singleton.mp hx2]; omega
    have hm1 := offMatch_eq_if_rawMatch (d := d) q [] c hcd hq_le
    have hm2 := offMatch_eq_if_rawMatch (d := d) (q ++ [0]) [] c hcd hq0
    set b1 : List EntryWord := match offMatch d c q [] with
      | none => []
      | some (c1, q1) => offGrow d c1 q1 (cur ++ [1]) fuel
    set b2 : List EntryWord := match offMatch d c (q ++ [0]) [] with
      | none => []
      | some (c2, q2) => offGrow d c2 q2 (cur ++ [2]) fuel
    have hb1 :
        b1.length =
          ∑ j ∈ Finset.range fuel,
            ((boolWordsList j).filter
              (fun u => decide ((rawEval (rawStep1 (c, q)) u).1 ≤ d))).length ∧
        (b1.map List.length).sum =
          ∑ j ∈ Finset.range fuel,
            ((boolWordsList j).filter
              (fun u => decide ((rawEval (rawStep1 (c, q)) u).1 ≤ d))).length *
              (cur.length + 1 + j) := by
      dsimp only [b1]
      rw [hm1]
      by_cases h1 : c + q.length ≤ d
      · rw [if_pos h1]
        have hc1 : (rawMatch c q []).1 ≤ d := by rw [rawMatch_fst]; exact h1
        have hq1 : ∀ z ∈ (rawMatch c q []).2, z < (rawMatch c q []).1 := by
          intro z hz; rw [rawMatch_fst]
          exact rawMatch_lt_bounds q [] c hq_le (fun _ h => by simp at h) z hz
        have ih := offGrow_eq_boolSums d fuel (rawMatch c q []).1 (rawMatch c q []).2
          (cur ++ [1]) hc1 hq1
        simp only [List.length_append, List.length_singleton] at ih
        exact ih
      · rw [if_neg h1]
        have hgt : d < (rawStep1 (c, q)).1 := by simp [rawStep1, rawMatch_fst]; omega
        simp [filter_boolWords_eq_zero_of_lt d _ hgt]
    have hb2 :
        b2.length =
          ∑ j ∈ Finset.range fuel,
            ((boolWordsList j).filter
              (fun u => decide ((rawEval (rawStep2 (c, q)) u).1 ≤ d))).length ∧
        (b2.map List.length).sum =
          ∑ j ∈ Finset.range fuel,
            ((boolWordsList j).filter
              (fun u => decide ((rawEval (rawStep2 (c, q)) u).1 ≤ d))).length *
              (cur.length + 1 + j) := by
      dsimp only [b2]
      rw [hm2]
      by_cases h2 : c + (q ++ [0]).length ≤ d
      · rw [if_pos h2]
        have hc2 : (rawMatch c (q ++ [0]) []).1 ≤ d := by rw [rawMatch_fst]; exact h2
        have hq2 : ∀ z ∈ (rawMatch c (q ++ [0]) []).2, z < (rawMatch c (q ++ [0]) []).1 := by
          intro z hz; rw [rawMatch_fst]
          exact rawMatch_lt_bounds (q ++ [0]) [] c hq0 (fun _ h => by simp at h) z hz
        have ih := offGrow_eq_boolSums d fuel (rawMatch c (q ++ [0]) []).1
          (rawMatch c (q ++ [0]) []).2 (cur ++ [2]) hc2 hq2
        simp only [List.length_append, List.length_singleton] at ih
        exact ih
      · rw [if_neg h2]
        have hgt : d < (rawStep2 (c, q)).1 := by simp [rawStep2, rawMatch_fst] at h2 ⊢; omega
        simp [filter_boolWords_eq_zero_of_lt d _ hgt]
    have hsplit : ∀ j : ℕ,
        ((boolWordsList (j + 1)).filter (fun u => decide ((rawEval (c, q) u).1 ≤ d))).length =
        ((boolWordsList j).filter
          (fun u => decide ((rawEval (rawStep1 (c, q)) u).1 ≤ d))).length +
        ((boolWordsList j).filter
          (fun u => decide ((rawEval (rawStep2 (c, q)) u).1 ≤ d))).length := by
      intro j
      rw [boolWordsList, List.filter_append, List.length_append, List.filter_map, List.length_map,
        List.filter_map, List.length_map]
      rfl
    have hzero :
        ((boolWordsList 0).filter (fun u => decide ((rawEval (c, q) u).1 ≤ d))).length = 1 := by
      simp [boolWordsList, rawEval, hcd]
    refine ⟨?_, ?_⟩
    · change (cur :: (b1 ++ b2)).length = _
      simp only [List.length_cons, List.length_append]
      rw [hb1.1, hb2.1, Finset.sum_range_succ', hzero, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => (hsplit j).symm
    · change ((cur :: (b1 ++ b2)).map List.length).sum = _
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      rw [hb1.2, hb2.2, Finset.sum_range_succ', hzero, Nat.one_mul, Nat.add_zero cur.length,
        Nat.add_comm _ cur.length, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsplit j, Nat.add_mul]
      congr 1 <;> congr 1 <;> omega

theorem offV_eq_boolSums {d a N : ℕ} (ha : 1 ≤ a) (had : a ≤ d) (hN : d ≤ N) :
    (offV d a).length =
      1 + ∑ j ∈ Finset.range N,
        ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length ∧
    ((offV d a).map List.length).sum =
      ∑ j ∈ Finset.range N,
        ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length * (j + 1) := by
  have hzero_tail : ∀ j : ℕ, d - a ≤ j →
      ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length = 0 := by
    intro j hj
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u hu
    have hlen := mem_boolWordsList.mp hu
    have hlb := evalC_len_lb ha u
    simp only [decide_eq_true_eq]
    omega
  have htrunc_len :
      ∑ j ∈ Finset.range N, ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length =
      ∑ j ∈ Finset.range (d - a),
        ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length := by
    rw [show N = (d - a) + (N - (d - a)) by omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range (N - (d - a)),
        ((boolWordsList (d - a + x)).filter (fun u => decide (evalC a u ≤ d))).length = 0 :=
      Finset.sum_eq_zero fun x _ => hzero_tail (d - a + x) (Nat.le_add_right _ _)
    omega
  have htrunc_sum :
      ∑ j ∈ Finset.range N,
        ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length * (j + 1) =
      ∑ j ∈ Finset.range (d - a),
        ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length * (j + 1) := by
    rw [show N = (d - a) + (N - (d - a)) by omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range (N - (d - a)),
        ((boolWordsList (d - a + x)).filter (fun u => decide (evalC a u ≤ d))).length *
          (d - a + x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [hzero_tail (d - a + x) (Nat.le_add_right _ _), Nat.zero_mul]
    omega
  rw [htrunc_len, htrunc_sum, offV, if_pos had]
  have hm := offMatch_eq_if_rawMatch (d := d) [0] [] a had
    (fun x hx => by rw [List.mem_singleton.mp hx]; omega)
  rw [hm]
  by_cases hlt : a + 1 ≤ d
  · simp only [List.length_singleton, hlt, ↓reduceIte]
    have hc2 : (rawMatch a [0] []).1 ≤ d := by rw [rawMatch_fst]; simpa using hlt
    have hq2 : ∀ z ∈ (rawMatch a [0] []).2, z < (rawMatch a [0] []).1 := by
      intro z hz; rw [rawMatch_fst]
      exact rawMatch_lt_bounds [0] [] a (fun x hx => by rw [List.mem_singleton.mp hx]; omega)
        (fun _ h => by simp at h) z hz
    have hg := offGrow_eq_boolSums d (d - a) (rawMatch a [0] []).1 (rawMatch a [0] []).2 [2] hc2 hq2
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_nil, Nat.zero_add]
    refine ⟨?_, ?_⟩
    · rw [hg.1, Nat.add_comm]; rfl
    · rw [hg.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [evalC, evalState, rawStep2, List.nil_append, List.length_singleton,
        Nat.add_comm 1 j]
  · have heq : a = d := by omega
    subst heq
    simp

/-- **Theorem 6.1B(1b) — Exact Slope Bijection (`s_D` Characterization):**
For every `D ≥ 3` and every `m ≥ 1`, `m ≤ (suffixRuleParams D).1 ↔ jumpDim (m - 1) ≤ D`. -/
theorem slope_le_iff {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    m ≤ (suffixRuleParams D).1 ↔ jumpDim (m - 1) ≤ D := by
  have hv := suffixRuleParams_eq_V hD
  have hs_eq : (suffixRuleParams D).1 = (offV (D - 1) 1).length := by
    rw [hv]
  have hoff := (offV_eq_boolSums (d := D - 1) (a := 1) (N := D) le_rfl (by omega) (by omega)).1
  have hsum_eq :
      (suffixRuleParams D).1 =
        1 + ((Finset.Icc 1 D).filter (fun k => jumpDim k ≤ D)).card := by
    rw [hs_eq, hoff]
    congr 1
    have hflat_len :
        ∑ j ∈ Finset.range D,
          ((boolWordsList j).filter (fun u => decide (evalC 1 u ≤ D - 1))).length =
        (((List.range D).flatMap boolWordsList).filter (fun u => decide (evalD u ≤ D))).length := by
      have aux : ∀ n : ℕ,
          ∑ j ∈ Finset.range n,
            ((boolWordsList j).filter (fun u => decide (evalC 1 u ≤ D - 1))).length =
          (((List.range n).flatMap boolWordsList).filter
            (fun u => decide (evalD u ≤ D))).length := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.filter_append, List.length_append, ih]
          congr 1
          have hf : (fun u => decide (evalC 1 u ≤ D - 1)) = (fun u => decide (evalD u ≤ D)) := by
            funext u; unfold evalD evalDAt; simp only [decide_eq_decide]; omega
          rw [hf]
      exact aux D
    rw [hflat_len]
    set L := ((List.range D).flatMap boolWordsList).filter (fun u => decide (evalD u ≤ D))
    have hnd : L.Nodup := by
      have hnd_all : ∀ n : ℕ, ((List.range n).flatMap boolWordsList).Nodup := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          refine List.nodup_append.mpr ⟨ih, boolWordsList_nodup n, ?_⟩
          intro a ha b hb heq
          rw [List.mem_flatMap] at ha
          obtain ⟨j, hj, hwj⟩ := ha
          have := List.mem_range.mp hj
          have h1 := mem_boolWordsList.mp hwj
          have h2 := mem_boolWordsList.mp hb
          rw [heq] at h1; omega
      exact (hnd_all D).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun u _ => natOfWord u) ?_ ?_ ?_
    · intro u hu
      simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
      have hpos := natOfWord_pos u
      have hjd : jumpDim (natOfWord u) = evalD u := by
        simp [jumpDim, Nat.ne_of_gt hpos, wordOfNat_natOfWord]
      have hge := jumpDim_ge_add_two (natOfWord u)
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpos, by omega⟩, by omega⟩
    · intro u₁ _ u₂ _ heq
      dsimp only at heq
      have h1 := wordOfNat_natOfWord u₁
      have h2 := wordOfNat_natOfWord u₂
      rw [heq] at h1; rw [← h1, h2]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨wordOfNat k, ?_, natOfWord_wordOfNat hk.1.1⟩
      have hjd : evalD (wordOfNat k) = jumpDim k := by
        simp [jumpDim, Nat.ne_of_gt hk.1.1]
      have hlb := evalC_len_lb (a := 1) le_rfl (wordOfNat k)
      have hlen_lt : (wordOfNat k).length < D := by
        unfold evalD evalDAt at hjd; omega
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_range,
        decide_eq_true_eq]
      exact ⟨⟨(wordOfNat k).length, hlen_lt, mem_boolWordsList.mpr rfl⟩, by omega⟩
  have hcard_range :
      1 + ((Finset.Icc 1 D).filter (fun k => jumpDim k ≤ D)).card =
        ((Finset.range (D + 1)).filter (fun k => jumpDim k ≤ D)).card := by
    have hsplit : (Finset.range (D + 1)).filter (fun k => jumpDim k ≤ D) =
        insert 0 ((Finset.Icc 1 D).filter (fun k => jumpDim k ≤ D)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · intro ⟨hk1, hk2⟩
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · left; rfl
        · right; exact ⟨⟨hpos, by omega⟩, hk2⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hk2⟩)
        · exact ⟨by omega, by simp [jumpDim]; omega⟩
        · exact ⟨by omega, hk2⟩
    have hnot : 0 ∉ (Finset.Icc 1 D).filter (fun k => jumpDim k ≤ D) := by simp
    rw [hsplit, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  rw [hsum_eq, hcard_range]
  set S := (Finset.range (D + 1)).filter (fun k => jumpDim k ≤ D)
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, (jumpDim_strictMono.monotone hab).trans hb.2⟩
  have hS_eq : S = Finset.range S.card := by
    have hsub_all : ∀ k, k ∈ S ↔ k < S.card := by
      intro k
      by_cases hk : k ∈ S
      · constructor
        · intro _
          have hsub : Finset.range (k + 1) ⊆ S := fun j hj =>
            hdown j k (by have := Finset.mem_range.mp hj; omega) hk
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range] at hc
          omega
        · intro _; exact hk
      · constructor
        · intro h; exact absurd h hk
        · intro hlt
          exfalso
          have hsub : S ⊆ Finset.range k := by
            intro j hj
            rw [Finset.mem_range]
            by_contra hge
            exact hk (hdown k j (by omega) hj)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range] at hc
          omega
    ext k; rw [hsub_all, Finset.mem_range]
  constructor
  · intro hle
    have hmem : m - 1 ∈ S := by rw [hS_eq, Finset.mem_range]; omega
    exact (Finset.mem_filter.mp hmem).2
  · intro hjd
    have hltD : m - 1 < D + 1 := by
      have := jumpDim_ge_add_two (m - 1); omega
    have hmem : m - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltD, hjd⟩
    rw [hS_eq, Finset.mem_range] at hmem
    omega

/-- Exact jump-interval characterization of the asymptotic band slope `s_D`. -/
theorem slope_eq_iff {D m : ℕ} (hD : 3 ≤ D) (hm : 2 ≤ m) :
    (suffixRuleParams D).1 = m ↔ jumpDim (m - 1) ≤ D ∧ D < jumpDim m := by
  have h1 := slope_le_iff (D := D) (m := m) hD (by omega)
  have h2 := slope_le_iff (D := D) (m := m + 1) hD (by omega)
  simp only [Nat.add_sub_cancel] at h2
  omega

/-- Plateau length `L(m) := #{D ≥ 3 : s_D = m}` (bounded above by `jumpDim m`). -/
def plateauLen (m : ℕ) : ℕ :=
  ((Finset.Icc 3 (jumpDim m)).filter (fun D => (suffixRuleParams D).1 = m)).card

/-- **Theorem 6.1B(1c) — Exact Plateau Length Formula (`L(m) = D(w(m)) - D(w(m - 1))`):** -/
theorem plateauLen_eq_sub {m : ℕ} (hm : 2 ≤ m) :
    plateauLen m = jumpDim m - jumpDim (m - 1) := by
  unfold plateauLen
  have hlow : 3 ≤ jumpDim (m - 1) := by
    have := jumpDim_ge_add_two (m - 1); omega
  have hstrict : jumpDim (m - 1) < jumpDim m := jumpDim_strictMono (by omega)
  have hset : (Finset.Icc 3 (jumpDim m)).filter (fun D => (suffixRuleParams D).1 = m) =
      Finset.Ico (jumpDim (m - 1)) (jumpDim m) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hD3, _⟩, hs⟩
      exact (slope_eq_iff hD3 hm).mp hs
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, by omega⟩, (slope_eq_iff (by omega) hm).mpr ⟨h1, h2⟩⟩
  rw [hset, Nat.card_Ico]

/-- **Theorem 6.1B(2a) — Odd Plateau Lengths (`L(m) = 1` for all odd `m ≥ 3`):** -/
theorem plateau_len_odd_eq_one {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    plateauLen m = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  have hq : 1 ≤ q := by omega
  rw [plateauLen_eq_sub (by omega)]
  simp only [Nat.add_sub_cancel, jumpDim, show 2 * q + 1 ≠ 0 by omega,
    show 2 * q ≠ 0 by omega, ↓reduceIte]
  rw [wordOfNat_two_mul hq, wordOfNat_two_mul_add_one hq, evalD_append_true_eq_false_add_one]
  omega

/-- **Theorem 6.1B(2b) — Power-of-Two Plateau Lengths (`L(2^k) = 1` for all `k ≥ 1`):** -/
theorem plateau_len_pow2_eq_one {k : ℕ} (hk : 1 ≤ k) :
    plateauLen (2 ^ k) = 1 := by
  have hpow2 : 2 ≤ 2 ^ k := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ']
    have := Nat.one_le_pow n 2 (by omega)
    omega
  rw [plateauLen_eq_sub hpow2]
  simp only [jumpDim, show 2 ^ k ≠ 0 by omega, show 2 ^ k - 1 ≠ 0 by omega, ↓reduceIte]
  rw [wordOfNat_pow_two k, wordOfNat_pow_two_sub_one k hk]
  have hw := (wrapAround_exact hk).1
  unfold evalD evalDAt
  omega

private theorem evalD_mod4_diff (u : List Bool) :
    evalD (u ++ [true, false]) = evalD (u ++ [false, true]) + evalD (u ++ [false]) - 1 := by
  have h1 := evalD_altBinom_rec_one (u ++ [false]) true
  have h2 := evalD_altBinom_rec_one (u ++ [true]) false
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_singleton, ↓reduceIte, Bool.false_eq_true] at h1 h2
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.zero_add,
    show (u ++ [false]).take (u.length + 1) = u ++ [false] by
      rw [← show (u ++ [false]).length = u.length + 1 by simp, List.take_length]] at h1
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.zero_add,
    show (u ++ [true]).take (u.length + 1) = u ++ [true] by
      rw [← show (u ++ [true]).length = u.length + 1 by simp, List.take_length]] at h2
  have hsum_eq :
      ∑ j ∈ Finset.range (u.length + 1),
        (-1 : ℤ) ^ (u.length + 1 - j) *
          (Nat.choose (evalD ((u ++ [true]).take j)) (u.length + 1 - j + 2) : ℤ) =
      ∑ j ∈ Finset.range (u.length + 1),
        (-1 : ℤ) ^ (u.length + 1 - j) *
          (Nat.choose (evalD ((u ++ [false]).take j)) (u.length + 1 - j + 2) : ℤ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ u.length := by have := Finset.mem_range.mp hj; omega
    rw [List.take_append_of_le_length hj', List.take_append_of_le_length hj']
  rw [hsum_eq, evalD_append_true_eq_false_add_one u] at h2
  have hpas : (Nat.choose (evalD (u ++ [false]) + 1) 2 : ℤ) =
      (Nat.choose (evalD (u ++ [false])) 2 : ℤ) + (evalD (u ++ [false]) : ℤ) := by
    have hp := Nat.choose_succ_succ (evalD (u ++ [false])) 1
    rw [Nat.choose_one_right, Nat.add_comm] at hp
    exact_mod_cast hp
  have hx_pos : 1 ≤ evalD (u ++ [false]) := by unfold evalD evalDAt; omega
  omega

/-- **Theorem 6.1B(2c) — `4q + 2` Plateau Lengths (`L(4q + 2) = D(w(2q)) - 1`):** -/
theorem plateau_len_mod4_eq {q : ℕ} (hq : 1 ≤ q) :
    plateauLen (4 * q + 2) = jumpDim (2 * q) - 1 := by
  rw [plateauLen_eq_sub (by omega)]
  simp only [show 4 * q + 2 - 1 = 4 * q + 1 by omega, jumpDim,
    show 4 * q + 2 ≠ 0 by omega, show 4 * q + 1 ≠ 0 by omega, show 2 * q ≠ 0 by omega, ↓reduceIte]
  have hw1 : wordOfNat (4 * q + 2) = wordOfNat q ++ [true, false] := by
    rw [show 4 * q + 2 = 2 * (2 * q + 1) by omega, wordOfNat_two_mul (by omega),
      wordOfNat_two_mul_add_one hq, List.append_assoc]; rfl
  have hw2 : wordOfNat (4 * q + 1) = wordOfNat q ++ [false, true] := by
    rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, wordOfNat_two_mul_add_one (by omega),
      wordOfNat_two_mul hq, List.append_assoc]; rfl
  rw [hw1, hw2, wordOfNat_two_mul hq, evalD_mod4_diff]
  have hx_pos : 1 ≤ evalD (wordOfNat q ++ [false]) := by unfold evalD evalDAt; omega
  omega

private theorem two_mul_choose_two_int (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  cases n with
  | zero => simp
  | succ n =>
    have h' : (2 * Nat.choose (n + 1) 2 : ℤ) = ((n + 1) * n : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith

/-- **Theorem 6.1B(2d) — `8q + 4` Plateau Lengths (`L(8q + 4) = (x - 1) * y - x`):**
With `x = D(w(2q))` and `y = D(w(4q + 1))`, `plateauLen (8q + 4) = (x - 1) * y - x`. -/
theorem plateau_len_mod8_eq {q : ℕ} (hq : 1 ≤ q) :
    let x := jumpDim (2 * q)
    let y := jumpDim (4 * q + 1)
    plateauLen (8 * q + 4) = (x - 1) * y - x := by
  intro x y
  rw [plateauLen_eq_sub (by omega)]
  set u := wordOfNat q
  have hx_eq : x = evalD (u ++ [false]) := by
    simp [x, jumpDim, show 2 * q ≠ 0 by omega, wordOfNat_two_mul hq, u]
  have hy_eq : y = evalD (u ++ [false, true]) := by
    simp only [y, jumpDim, show 4 * q + 1 ≠ 0 by omega, ↓reduceIte]
    rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, wordOfNat_two_mul_add_one (by omega),
      wordOfNat_two_mul hq, List.append_assoc]; rfl
  have hw_hi : wordOfNat (8 * q + 4) = u ++ [true, false, false] := by
    rw [show 8 * q + 4 = 2 * (4 * q + 2) by omega, wordOfNat_two_mul (by omega),
      show 4 * q + 2 = 2 * (2 * q + 1) by omega, wordOfNat_two_mul (by omega),
      wordOfNat_two_mul_add_one hq, List.append_assoc, List.append_assoc]; rfl
  have hw_lo : wordOfNat (8 * q + 3) = u ++ [false, true, true] := by
    rw [show 8 * q + 3 = 2 * (4 * q + 1) + 1 by omega, wordOfNat_two_mul_add_one (by omega),
      show 4 * q + 1 = 2 * (2 * q) + 1 by omega, wordOfNat_two_mul_add_one (by omega),
      wordOfNat_two_mul hq, List.append_assoc, List.append_assoc]; rfl
  have h1 := evalD_altBinom_rec_one (u ++ [false, true]) true
  have h2 := evalD_altBinom_rec_one (u ++ [true, false]) false
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true] at h1 h2
  have htk1_a : (u ++ [false, true]).take (u.length + 2) = u ++ [false, true] := by
    rw [← show (u ++ [false, true]).length = u.length + 2 by simp, List.take_length]
  have htk1_b : (u ++ [false, true]).take (u.length + 1) = u ++ [false] := by
    rw [show u ++ [false, true] = (u ++ [false]) ++ [true] by simp,
      List.take_append_of_le_length (by simp),
      ← show (u ++ [false]).length = u.length + 1 by simp, List.take_length]
  have htk2_a : (u ++ [true, false]).take (u.length + 2) = u ++ [true, false] := by
    rw [← show (u ++ [true, false]).length = u.length + 2 by simp, List.take_length]
  have htk2_b : (u ++ [true, false]).take (u.length + 1) = u ++ [true] := by
    rw [show u ++ [true, false] = (u ++ [true]) ++ [false] by simp,
      List.take_append_of_le_length (by simp),
      ← show (u ++ [true]).length = u.length + 1 by simp, List.take_length]
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1 h2
  rw [htk1_a, htk1_b] at h1
  rw [htk2_a, htk2_b] at h2
  have hsum_eq :
      ∑ j ∈ Finset.range (u.length + 1),
        (-1 : ℤ) ^ (u.length + 2 - j) *
          (Nat.choose (evalD ((u ++ [true, false]).take j)) (u.length + 2 - j + 2) : ℤ) =
      ∑ j ∈ Finset.range (u.length + 1),
        (-1 : ℤ) ^ (u.length + 2 - j) *
          (Nat.choose (evalD ((u ++ [false, true]).take j)) (u.length + 2 - j + 2) : ℤ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ u.length := by have := Finset.mem_range.mp hj; omega
    rw [List.take_append_of_le_length hj', List.take_append_of_le_length hj']
  rw [hsum_eq] at h2
  have hsub21 : u.length + 2 - (u.length + 1) = 1 := by omega
  have hsub22 : u.length + 2 - (u.length + 2) = 0 := by omega
  simp only [hsub21, hsub22, pow_zero, pow_one, one_mul, neg_one_mul, Nat.zero_add] at h1 h2
  have htf : evalD (u ++ [true, false]) = y + x - 1 := by
    rw [evalD_mod4_diff u, ← hx_eq, ← hy_eq]
  have ht1 : evalD (u ++ [true]) = x + 1 := by
    rw [evalD_append_true_eq_false_add_one u, ← hx_eq]
  rw [← hx_eq, ← hy_eq] at h1
  rw [htf, ht1] at h2
  have hpas3 : (Nat.choose (x + 1) 3 : ℤ) = (Nat.choose x 3 : ℤ) + (Nat.choose x 2 : ℤ) := by
    have hp := Nat.choose_succ_succ x 2
    rw [Nat.add_comm] at hp
    exact_mod_cast hp
  have hx_ge : 4 ≤ x := by have := jumpDim_ge_add_two (2 * q); omega
  have hy_ge : 7 ≤ y := by have := jumpDim_ge_add_two (4 * q + 1); omega
  have hdiff_int :
      (evalD (u ++ [true, false, false]) : ℤ) - (evalD (u ++ [false, true, true]) : ℤ) =
        (Nat.choose (y + x - 1) 2 : ℤ) - (Nat.choose y 2 : ℤ) - (Nat.choose x 2 : ℤ) - 1 := by
    linarith [h1, h2, hpas3]
  have hc1 := two_mul_choose_two_int (y + x - 1)
  have hc2 := two_mul_choose_two_int y
  have hc3 := two_mul_choose_two_int x
  have hcast_yx : ((y + x - 1 : ℕ) : ℤ) = (y : ℤ) + (x : ℤ) - 1 := by omega
  rw [hcast_yx] at hc1
  have h2_eq :
      2 * ((evalD (u ++ [true, false, false]) : ℤ) - (evalD (u ++ [false, true, true]) : ℤ)) =
        2 * (((x : ℤ) - 1) * (y : ℤ) - (x : ℤ)) := by
    linear_combination 2 * hdiff_int + hc1 - hc2 - hc3
  have hdiff_exact :
      (evalD (u ++ [true, false, false]) : ℤ) - (evalD (u ++ [false, true, true]) : ℤ) =
        ((x : ℤ) - 1) * (y : ℤ) - (x : ℤ) := by
    omega
  simp only [show 8 * q + 4 - 1 = 8 * q + 3 by omega, jumpDim,
    show 8 * q + 4 ≠ 0 by omega, show 8 * q + 3 ≠ 0 by omega, ↓reduceIte, hw_hi, hw_lo]
  have hprod : x ≤ (x - 1) * y := by
    calc x ≤ (x - 1) * 7 := by omega
      _ ≤ (x - 1) * y := Nat.mul_le_mul_left _ hy_ge
  have hcast_prod : (((x - 1) * y - x : ℕ) : ℤ) = ((x : ℤ) - 1) * (y : ℤ) - (x : ℤ) := by
    have h1 : (((x - 1) * y : ℕ) : ℤ) = ((x : ℤ) - 1) * (y : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    rw [Nat.cast_sub hprod, h1]
  omega

/-- Concrete recovery of CBS-7 plateau lengths `L(12) = 17`, `L(20) = 59`, `L(28) = 323`. -/
theorem plateau_len_examples :
    plateauLen 12 = 17 ∧ plateauLen 20 = 59 ∧ plateauLen 28 = 323 := by
  have h12 : plateauLen 12 = (jumpDim 2 - 1) * jumpDim 5 - jumpDim 2 :=
    plateau_len_mod8_eq (q := 1) le_rfl
  have h20 : plateauLen 20 = (jumpDim 4 - 1) * jumpDim 9 - jumpDim 4 :=
    plateau_len_mod8_eq (q := 2) (by omega)
  have h28 : plateauLen 28 = (jumpDim 6 - 1) * jumpDim 13 - jumpDim 6 :=
    plateau_len_mod8_eq (q := 3) (by omega)
  have hw2 : wordOfNat 2 = [false] := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, wordOfNat_two_mul le_rfl, wordOfNat_one]; rfl
  have hw3 : wordOfNat 3 = [true] := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, wordOfNat_two_mul_add_one le_rfl, wordOfNat_one]; rfl
  have hw4 : wordOfNat 4 = [false, false] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, wordOfNat_two_mul (by omega), hw2]; rfl
  have hw5 : wordOfNat 5 = [false, true] := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, wordOfNat_two_mul_add_one (by omega), hw2]; rfl
  have hw6 : wordOfNat 6 = [true, false] := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, wordOfNat_two_mul (by omega), hw3]; rfl
  have hw9 : wordOfNat 9 = [false, false, true] := by
    rw [show (9 : ℕ) = 2 * 4 + 1 by rfl, wordOfNat_two_mul_add_one (by omega), hw4]; rfl
  have hw13 : wordOfNat 13 = [true, false, true] := by
    rw [show (13 : ℕ) = 2 * 6 + 1 by rfl, wordOfNat_two_mul_add_one (by omega), hw6]; rfl
  have hj2 : jumpDim 2 = 4 := by simp only [jumpDim, OfNat.ofNat_ne_zero, ↓reduceIte, hw2]; decide
  have hj4 : jumpDim 4 = 6 := by simp only [jumpDim, OfNat.ofNat_ne_zero, ↓reduceIte, hw4]; decide
  have hj5 : jumpDim 5 = 7 := by simp only [jumpDim, OfNat.ofNat_ne_zero, ↓reduceIte, hw5]; decide
  have hj6 : jumpDim 6 = 10 := by simp only [jumpDim, OfNat.ofNat_ne_zero, ↓reduceIte, hw6]; decide
  have hj9 : jumpDim 9 = 13 := by simp only [jumpDim, OfNat.ofNat_ne_zero, ↓reduceIte, hw9]; decide
  have hj13 : jumpDim 13 = 37 := by
    simp only [jumpDim, OfNat.ofNat_ne_zero, ↓reduceIte, hw13]; decide
  rw [hj2, hj5] at h12
  rw [hj4, hj9] at h20
  rw [hj6, hj13] at h28
  exact ⟨h12, h20, h28⟩

/-! ### Section 5: Theorem 6.1D(1)–(2) — Exact Intercept `b_D` Formula and Step Law -/

/-- Count of accepted pairs `(a, u)` with `a ≥ 2`, word length `|2u| ≥ 3` (`u.length ≥ 2`),
and `evalC a u ≤ d`. -/
def tailGCount (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
    ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length

/-- Exact hit count `#{(a, u) : a ≥ 2, |2u| ≥ 3, evalC a u = D}` contributing to `b_{D+1} - b_D`. -/
def tailGHits (D : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 2 D, ∑ j ∈ Finset.Icc 2 D,
    ((boolWordsList j).filter (fun u => decide (evalC a u = D))).length

/-- Total word length `T_{D-1} = ∑_{D(w) ≤ D} |w|` of all words in `V_1(D - 1)`. -/
def totalWordLen (D : ℕ) : ℕ :=
  ∑ j ∈ Finset.range D,
    ((boolWordsList j).filter (fun u => decide (evalD u ≤ D))).length * (j + 1)

private theorem sum_Icc_two_evalC_nil {d : ℕ} (hd : 2 ≤ d) :
    ∑ a ∈ Finset.Icc 2 d, ((boolWordsList 0).filter (fun u => decide (evalC a u ≤ d))).length =
      d - 2 := by
  have hpt : ∀ a ∈ Finset.Icc 2 d,
      ((boolWordsList 0).filter (fun u => decide (evalC a u ≤ d))).length =
        if a ≤ d - 1 then 1 else 0 := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simp only [boolWordsList, List.filter_cons, List.filter_nil, evalC_nil]
    by_cases h : a ≤ d - 1
    · have h1 : a + 1 ≤ d := by omega
      simp [h, h1]
    · have h1 : ¬ a + 1 ≤ d := by omega
      simp [h, h1]
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero,
    Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hfil : (Finset.Icc 2 d).filter (fun a => a ≤ d - 1) = Finset.Icc 2 (d - 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfil, Nat.card_Icc]
  omega

private theorem sum_Icc_two_evalC_len1 {d : ℕ} (hd : 4 ≤ d) :
    ∑ a ∈ Finset.Icc 2 d, ((boolWordsList 1).filter (fun u => decide (evalC a u ≤ d))).length =
      d - 4 := by
  have hpt : ∀ a ∈ Finset.Icc 2 d,
      ((boolWordsList 1).filter (fun u => decide (evalC a u ≤ d))).length =
        (if 2 * a + 1 ≤ d then 1 else 0) + (if 2 * a + 2 ≤ d then 1 else 0) := by
    intro a _
    simp only [boolWordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, evalC_false, evalC_true]
    by_cases h1 : 2 * a + 1 ≤ d <;> by_cases h2 : 2 * a + 2 ≤ d <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, Nat.add_zero, Nat.add_zero,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_one, Nat.mul_one]
  have hf1 : (Finset.Icc 2 d).filter (fun a => 2 * a + 1 ≤ d) = Finset.Icc 2 ((d - 1) / 2) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hf2 : (Finset.Icc 2 d).filter (fun a => 2 * a + 2 ≤ d) = Finset.Icc 2 ((d - 2) / 2) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hf1, hf2, Nat.card_Icc, Nat.card_Icc]
  omega

/-- **Theorem 6.1D(1) — Exact Closed-Form Formula for Intercept `b_D` (`D ≥ 5`):**
Directly from `suffixRuleParams_eq_V`:
`b_D = 3 D - 9 + tailGCount (D - 1) - s_D - totalWordLen D`. -/
theorem intercept_exact_formula {D : ℕ} (hD : 5 ≤ D) :
    (suffixRuleParams D).2 =
      (3 * (D : ℤ) - 9) + (tailGCount (D - 1) : ℤ) -
        ((suffixRuleParams D).1 : ℤ) - (totalWordLen D : ℤ) := by
  set d := D - 1
  have hd : 4 ≤ d := by omega
  have hv := suffixRuleParams_eq_V (by omega : 3 ≤ D)
  have hb_eq : (suffixRuleParams D).2 =
      Int.subNatNat (1 + ∑ a ∈ Finset.Icc 2 d, (offV d a).length)
        ((offV d 1).length + ((offV d 1).map List.length).sum) := by
    rw [hv]
  have hs_eq : (suffixRuleParams D).1 = (offV d 1).length := by rw [hv]
  have hT_eq : ((offV d 1).map List.length).sum = totalWordLen D := by
    have h := (offV_eq_boolSums (d := d) (a := 1) (N := D) le_rfl (by omega) (by omega)).2
    rw [h]
    unfold totalWordLen
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hf : (fun u => decide (evalC 1 u ≤ d)) = (fun u => decide (evalD u ≤ D)) := by
      funext u; unfold evalD evalDAt; simp only [decide_eq_decide]; omega
    rw [hf]
  have hG_eq : ∑ a ∈ Finset.Icc 2 d, (offV d a).length =
      (d - 1) + (d - 2) + (d - 4) + tailGCount d := by
    have hpt : ∀ a ∈ Finset.Icc 2 d,
        (offV d a).length =
          1 + ((boolWordsList 0).filter (fun u => decide (evalC a u ≤ d))).length +
              ((boolWordsList 1).filter (fun u => decide (evalC a u ≤ d))).length +
              ∑ j ∈ Finset.Icc 2 d,
                ((boolWordsList j).filter (fun u => decide (evalC a u ≤ d))).length := by
      intro a ha
      have ha' := Finset.mem_Icc.mp ha
      rw [(offV_eq_boolSums (d := d) (a := a) (N := d + 1) (by omega) ha'.2 (by omega)).1]
      have hsplit : Finset.range (d + 1) = {0, 1} ∪ Finset.Icc 2 d := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 d) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
        simp only [Finset.mem_Icc] at hj2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega : 0 ≠ 1)]
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.mul_one,
      sum_Icc_two_evalC_nil (by omega), sum_Icc_two_evalC_len1 hd]
    rfl
  rw [hb_eq, ← hs_eq, hT_eq, hG_eq, Int.subNatNat_eq_coe]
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
      have h3 : ¬ f x = d + 1 := by omega
      simp [h1, h2, h3, ih]; omega
    · by_cases h3 : f x = d + 1
      · simp [h3, ih]; omega
      · have h2 : ¬ f x ≤ d + 1 := by omega
        simp [h1, h2, h3, ih]

private theorem tailGCount_succ {D : ℕ} (hD : 5 ≤ D) :
    tailGCount D = tailGCount (D - 1) + tailGHits D := by
  unfold tailGCount tailGHits
  have hzero_a : ∀ j ∈ Finset.Icc 2 D,
      ((boolWordsList j).filter (fun u => decide (evalC D u ≤ D))).length = 0 ∧
      ((boolWordsList j).filter (fun u => decide (evalC D u ≤ D - 1))).length = 0 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    constructor <;>
    · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u hu
      have := mem_boolWordsList.mp hu
      have := evalC_len_lb (a := D) (by omega) u
      simp only [decide_eq_true_eq]; omega
  have hzero_j : ∀ a ∈ Finset.Icc 2 D,
      ((boolWordsList D).filter (fun u => decide (evalC a u ≤ D))).length = 0 ∧
      ((boolWordsList D).filter (fun u => decide (evalC a u ≤ D - 1))).length = 0 := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    constructor <;>
    · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u hu
      have := mem_boolWordsList.mp hu
      have := evalC_len_lb (a := a) (by omega) u
      simp only [decide_eq_true_eq]; omega
  have hpad : tailGCount (D - 1) =
      ∑ a ∈ Finset.Icc 2 D, ∑ j ∈ Finset.Icc 2 D,
        ((boolWordsList j).filter (fun u => decide (evalC a u ≤ D - 1))).length := by
    unfold tailGCount
    have hIcc_a : Finset.Icc 2 D = insert D (Finset.Icc 2 (D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_a : D ∉ Finset.Icc 2 (D - 1) := by simp; omega
    conv_rhs => rw [hIcc_a, Finset.sum_insert hnot_a]
    have hD_zero : ∑ j ∈ insert D (Finset.Icc 2 (D - 1)),
        ((boolWordsList j).filter (fun u => decide (evalC D u ≤ D - 1))).length = 0 := by
      rw [← hIcc_a]
      exact Finset.sum_eq_zero fun j hj => (hzero_a j hj).2
    rw [hD_zero, Nat.zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_insert hnot_a, (hzero_j a (by
      have := Finset.mem_Icc.mp ha; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)).2, Nat.zero_add]
  change ∑ a ∈ Finset.Icc 2 D, ∑ j ∈ Finset.Icc 2 D,
      ((boolWordsList j).filter (fun u => decide (evalC a u ≤ D))).length =
    tailGCount (D - 1) +
    ∑ a ∈ Finset.Icc 2 D, ∑ j ∈ Finset.Icc 2 D,
      ((boolWordsList j).filter (fun u => decide (evalC a u = D))).length
  rw [hpad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hstep := list_filter_succ_len (evalC a) (D - 1) (boolWordsList j)
  simpa [show D - 1 + 1 = D by omega] using hstep

private theorem totalWordLen_succ {D : ℕ} (hD : 5 ≤ D) :
    totalWordLen (D + 1) =
      totalWordLen D +
        if (suffixRuleParams (D + 1)).1 = (suffixRuleParams D).1 + 1 then
          (wordOfNat (suffixRuleParams D).1).length + 1
        else 0 := by
  set s := (suffixRuleParams D).1
  have hs2 : 2 ≤ s := by
    have hjd1 : jumpDim 1 = 3 := by simp [jumpDim, wordOfNat_one, evalD_nil]
    have := (slope_le_iff (D := D) (m := 2) (by omega) (by omega)).mpr (by rw [hjd1]; omega)
    omega
  obtain ⟨hlo, hhi⟩ := (slope_eq_iff (D := D) (m := s) (by omega) hs2).mp rfl
  have hpad : totalWordLen D =
      ∑ j ∈ Finset.range (D + 1),
        ((boolWordsList j).filter (fun u => decide (evalD u ≤ D))).length * (j + 1) := by
    unfold totalWordLen
    rw [Finset.sum_range_succ]
    have h0 : ((boolWordsList D).filter (fun u => decide (evalD u ≤ D))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u hu
      have := mem_boolWordsList.mp hu
      have := evalC_len_lb (a := 1) le_rfl u
      unfold evalD evalDAt
      simp only [decide_eq_true_eq]; omega
    rw [h0, Nat.zero_mul, Nat.add_zero]
  have hdiff : totalWordLen (D + 1) =
      totalWordLen D +
      ∑ j ∈ Finset.range (D + 1),
        ((boolWordsList j).filter (fun u => decide (evalD u = D + 1))).length * (j + 1) := by
    rw [hpad]
    unfold totalWordLen
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [list_filter_succ_len evalD D (boolWordsList j), Nat.add_mul]
  rw [hdiff]
  congr 1
  by_cases hhit : jumpDim s = D + 1
  · have hs_succ : (suffixRuleParams (D + 1)).1 = s + 1 := by
      refine (slope_eq_iff (D := D + 1) (m := s + 1) (by omega) (by omega)).mpr ?_
      simp only [Nat.add_sub_cancel]
      exact ⟨by omega, by have := jumpDim_strictMono (show s < s + 1 by omega); omega⟩
    rw [if_pos hs_succ]
    set u0 := wordOfNat s
    have hu0_eval : evalD u0 = D + 1 := by
      have : jumpDim s = evalD u0 := by simp [jumpDim, show s ≠ 0 by omega, u0]
      omega
    have hu0_len : u0.length < D + 1 := by
      have := evalC_len_lb (a := 1) le_rfl u0
      unfold evalD evalDAt at hu0_eval; omega
    have huniq : ∀ u : List Bool, evalD u = D + 1 → u = u0 := by
      intro u hu
      have hpos := natOfWord_pos u
      have hjd : jumpDim (natOfWord u) = jumpDim s := by
        rw [hhit]
        simp [jumpDim, Nat.ne_of_gt hpos, wordOfNat_natOfWord, hu]
      have hnat : natOfWord u = s := jumpDim_strictMono.injective hjd
      rw [← wordOfNat_natOfWord u, hnat]
    rw [Finset.sum_eq_single u0.length]
    · have hmem : u0 ∈ (boolWordsList u0.length).filter (fun u => decide (evalD u = D + 1)) := by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_boolWordsList.mpr rfl, hu0_eval⟩
      have hnd : ((boolWordsList u0.length).filter (fun u => decide (evalD u = D + 1))).Nodup :=
        (boolWordsList_nodup u0.length).filter _
      have hall : ∀ u ∈ (boolWordsList u0.length).filter (fun u => decide (evalD u = D + 1)),
          u = u0 := by
        intro u hu
        simp only [List.mem_filter, decide_eq_true_eq] at hu
        exact huniq u hu.2
      have hlen1 :
          ((boolWordsList u0.length).filter (fun u => decide (evalD u = D + 1))).length = 1 := by
        cases hL : (boolWordsList u0.length).filter (fun u => decide (evalD u = D + 1)) with
        | nil => rw [hL] at hmem; simp at hmem
        | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b bs =>
            exfalso
            have ha := hall a (by rw [hL]; exact List.mem_cons_self)
            have hb := hall b (by rw [hL]; exact List.mem_cons_of_mem a List.mem_cons_self)
            rw [hL, ha, hb, List.nodup_cons] at hnd
            exact hnd.1 List.mem_cons_self
      rw [hlen1, Nat.one_mul]
    · intro j _ hne
      have h0 : ((boolWordsList j).filter (fun u => decide (evalD u = D + 1))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu
        simp only [decide_eq_true_eq]
        intro hev
        have := huniq u hev
        have hlen := mem_boolWordsList.mp hu
        rw [this] at hlen
        exact hne hlen.symm
      rw [h0, Nat.zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr hu0_len) hnot
  · have hs_same : (suffixRuleParams (D + 1)).1 = s := by
      exact (slope_eq_iff (D := D + 1) (m := s) (by omega) hs2).mpr ⟨by omega, by omega⟩
    rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : ((boolWordsList j).filter (fun u => decide (evalD u = D + 1))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u _
      simp only [decide_eq_true_eq]
      intro hev
      have hpos := natOfWord_pos u
      have hjd : jumpDim (natOfWord u) = D + 1 := by
        simp [jumpDim, Nat.ne_of_gt hpos, wordOfNat_natOfWord, hev]
      rcases lt_or_ge (natOfWord u) s with hlt | hge
      · have := jumpDim_strictMono.monotone (show natOfWord u ≤ s - 1 by omega)
        omega
      · have := jumpDim_strictMono.monotone hge
        omega
    rw [h0, Nat.zero_mul]

/-- **Theorem 6.1D(2) — Exact Intercept Difference Step Law (`b_{D+1} - b_D` for `D ≥ 5`):** -/
theorem intercept_step_law {D : ℕ} (hD : 5 ≤ D) :
    (suffixRuleParams (D + 1)).2 - (suffixRuleParams D).2 =
      3 + (tailGHits D : ℤ) -
        if (suffixRuleParams (D + 1)).1 = (suffixRuleParams D).1 + 1 then
          ((wordOfNat (suffixRuleParams D).1).length + 2 : ℤ)
        else 0 := by
  have h1 := intercept_exact_formula hD
  have h2 := intercept_exact_formula (by omega : 5 ≤ D + 1)
  have hG := tailGCount_succ hD
  have hT := totalWordLen_succ hD
  have hstep := suffix_slope_step (by omega : 3 ≤ D)
  simp only [Nat.add_sub_cancel] at h2
  rcases hstep with hsame | hinc
  · rw [if_neg (by omega : ¬ (suffixRuleParams (D + 1)).1 = (suffixRuleParams D).1 + 1)] at hT ⊢
    rw [h1, h2, hG, hT, hsame]
    push_cast
    ring
  · rw [if_pos hinc] at hT ⊢
    rw [h1, h2, hG, hT, hinc]
    push_cast
    ring

/-- Along any slope plateau (`s_{D+1} = s_D`, `D ≥ 5`), `b_{D+1} - b_D = 3 + tailGHits D ≥ 3`. -/
theorem intercept_step_plateau_ge_three {D : ℕ} (hD : 5 ≤ D)
    (hplat : (suffixRuleParams (D + 1)).1 = (suffixRuleParams D).1) :
    (suffixRuleParams (D + 1)).2 - (suffixRuleParams D).2 = 3 + (tailGHits D : ℤ) ∧
    3 ≤ (suffixRuleParams (D + 1)).2 - (suffixRuleParams D).2 := by
  have h := intercept_step_law hD
  rw [if_neg (by omega)] at h
  omega

end CbsLean.OpenProb1SlopeTheory

