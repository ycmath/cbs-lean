import CbsLean.OpenProb1Asymp
import CbsLean.OpenProb1Bridge

/-!
# Sharp Exact Cutoff `n₀(D)` and Uniqueness at `N_D(n) - 2` (`CBS-O04`)

This module extends `CbsLean.OpenProb1Asymp` with the exact sharp threshold
`n₀(D)` for ALL `D ≥ 4`, closing the finite gap `n < max (2D + 2) (3D - 6)`
without per-dimension DP axioms:

* **Two-degree prefix rigidity (`k = n - 2`):** `Phi_initial_segment` (Eq. 11),
  `Phi_initial_triangular` (Eq. 12), `Phi_initial_secant` (Eq. 13),
  `rigidity_margin`, `cheap_prefix_D2_exact`, and `cheap_prefix_shape`.
* **Exact suffix & mixed-prefix classification (Eqs. 19–21):** pure-`D` excess
  formula, `R_word` (`R_{D,n,t}`) nonnegative gap (Eq. 21), and `alt_gap_factor`.
* **Sharp release theorems (`D ≥ 4`):** `n0_exact`, `sharp_classification`,
  `top_minus_two_optimal_sharp`, `top_minus_two_sharp_counterexample`,
  `top_minus_two_sharp_threshold`, and `top_minus_two_unique_normalized`.
-/

open Finset
open scoped BigOperators

namespace CbsLean.OpenProb1Sharp

open CbsLean.OpenProb1
open CbsLean.OpenProb1Asymp
open CbsLean.Macaulay hiding Phi Lmax

/-! ### Section 1: Threshold Definitions, Certificates, and `F_nest` API -/

/-- Exact sharp cutoff `n₀(D)` for `W_{D,n}` optimality (`D ≥ 4`):
`D` for `4 ≤ D ≤ 7` and `⌊(4D + 1) / 3⌋` for `D ≥ 8`. -/
def n0_exact (D : Nat) : Nat :=
  if D <= 7 then D else (4 * D + 1) / 3

/-- Mixed-prefix candidate family `R_{D,n,t}` (`0 ≤ t ≤ (D - 4) / 2`). -/
def R_word (D n t : ℕ) : EntryWord :=
  [1] ++ List.replicate (D - 4 - 2 * t) D ++ [D - 1] ++
    List.replicate t D ++ List.replicate (n - 3) 1 ++ [2, 3]

/-- Predicate for normalized words realizing `N_D(n) - 2` at cost `≤ hD1 D (W_Dn D n)`. -/
def Cheap (D n : ℕ) (w : EntryWord) : Prop :=
  ValidWord D w ∧ hD D w = N_binom D n - 2 ∧ hD1 D w ≤ hD1 D (W_Dn D n)

/-- Optimality of `W_{D,n}` in `F_nest` at `N_D(n) - 2`. -/
def Optimal (D n : ℕ) : Prop :=
  F_nest D (N_binom D n - 2) = hD1 D (W_Dn D n)

/-- Exact classification of all competitive words at `N_D(n) - 2` (`n ≥ D ≥ 4`). -/
def SharpClassification (D n : ℕ) : Prop :=
  ∀ w : EntryWord, Cheap D n w ↔
    w = W_Dn D n ∨
      ∃ a : ℕ, n = D + 2 + a ∧ 3 * a + 8 ≤ D ∧ w = V_Da D a

/-- Least-threshold optimality predicate for `n0_exact D`. -/
def SharpThreshold (D : ℕ) : Prop :=
  IsLeast {t : ℕ | 3 ≤ t ∧ ∀ n, t ≤ n → Optimal D n} (n0_exact D)

/-- General helper converting a proven minimizer into a literal `F_nest` equality. -/
theorem F_nest_eq_of_min {D x : ℕ} {v : EntryWord}
    (hv : ValidWord D v) (hx : hD D v = x)
    (hmin : ∀ w : EntryWord, ValidWord D w →
      hD D w = x → hD1 D v ≤ hD1 D w) :
    F_nest D x = hD1 D v :=
  le_antisymm (F_nest_le_of_word hv hx) (le_F_nest_of_forall ⟨v, hv, hx⟩ hmin)

/-- Exact polynomial identity driving the `D ≥ 8` secant margin at `k = n - 2`. -/
theorem rigidity_margin (D n : ℤ) :
    (n + 1) * (D - 2) * (D - 1) - 3 * (D - 2) * (2 * n + D - 5) =
      (D - 2) * (D - 7) * (n - 2) := by
  ring

/-- Exact polynomial certificate separating `V_{D,a}` from `W_{D, D + 2 + a}`. -/
theorem alt_gap_factor (D a : ℤ) :
    (a + 1) * (2 * D + 6 + 3 * a) - D ^ 2 + 5 * D =
      (3 * a + 7 - D) * (D + a) + 2 * a + 6 := by
  ring

/-! ### Section 2: Initial-Segment Macaulay Identities (Eqs. 11–13) -/

private theorem N_binom_deg_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (m : ℕ) :
    N_binom a m ≤ N_binom b m := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hp := N_binom_pascal (j := b) (n := m) (by omega) hm
      omega

private theorem N_binom_two_mul_local (n : ℕ) : 2 * N_binom 2 n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := N_binom_succ_n (j := 1) (n := n) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hp
    nlinarith

private theorem N_binom_three_mul_local (n : ℕ) :
    6 * N_binom 3 n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := N_binom_succ_n (j := 2) (n := n) (by omega)
    have h2 := N_binom_two_mul_local (n + 1)
    nlinarith

private theorem up_step_sub {m k s : ℕ} (hm : 2 ≤ m) (hs_pos : 0 < s)
    (hs_le : s ≤ N_binom (m - 1) (k + 1)) :
    Macaulay.up m (N_binom m (k + 1) - s) =
      N_binom (m + 1) k + Macaulay.up (m - 1) (N_binom (m - 1) (k + 1) - s) := by
  have hp := N_binom_succ_n (j := m - 1) (n := k) (by omega)
  rw [show m - 1 + 1 = m by omega] at hp
  have hsub : N_binom m (k + 1) - s =
      N_binom m k + (N_binom (m - 1) (k + 1) - s) := by omega
  have hch : Nat.choose (k + m - 1) (m - 1) = N_binom (m - 1) (k + 1) := by
    rw [N_binom_eq_choose (by omega)]
    congr 1; omega
  have hlt : N_binom (m - 1) (k + 1) - s < Nat.choose (k + m - 1) (m - 1) := by
    omega
  have hmk : N_binom m k = Nat.choose (k + m - 1) m := by
    rw [N_binom_eq_choose (by omega)]
  have hm1k : N_binom (m + 1) k = Nat.choose (k + m - 1 + 1) (m + 1) := by
    rw [N_binom_eq_choose (by omega)]
    congr 1; omega
  have hsp := Macaulay.up_split (D := m - 1) (a := k + m - 1)
    (r := N_binom (m - 1) (k + 1) - s) hlt
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hsp
  rw [hsub, hmk, hsp, hm1k]

/-- **Equation (11):** Exact initial-segment Macaulay identity at the start of band `k + 1`. -/
theorem Phi_initial_segment {d q k s : ℕ} (hd : 2 ≤ d) (hq1 : 1 ≤ q) (hqd : q < d)
    (hs : s ≤ N_binom q (k + 1)) :
    Macaulay.Phi d (N_binom d k + s) + Macaulay.up q (N_binom q (k + 1) - s) =
      N_binom (d + 1) k + N_binom (q + 1) (k + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [Nat.add_zero, Nat.sub_zero, Phi_N_binom (by omega) k]
    have hch : N_binom q (k + 1) = Nat.choose (k + q) q := by
      rw [N_binom_eq_choose hq1]
      congr 1; omega
    have hch1 : N_binom (q + 1) (k + 1) = Nat.choose (k + q + 1) (q + 1) := by
      rw [N_binom_eq_choose (by omega)]
      congr 1; omega
    rw [hch, Macaulay.up_choose hq1 (k + q), ← hch1]
  · have hstep_down : ∀ m, q ≤ m → m ≤ d - 1 →
        Macaulay.Phi d (N_binom d k + s) + Macaulay.up m (N_binom m (k + 1) - s) =
          N_binom (d + 1) k + N_binom (m + 1) (k + 1) := by
      intro m hqm hmd
      have hs_m : s ≤ N_binom m (k + 1) :=
        hs.trans (N_binom_deg_mono hq1 hqm (k + 1))
      induction hmd' : (d - 1 - m) generalizing m with
      | zero =>
        obtain rfl : m = d - 1 := by omega
        have hlt1 : Nat.choose (k + d - 1) d < N_binom d k + s := by
          have hdk : Nat.choose (k + d - 1) d = N_binom d k := by
            rw [N_binom_eq_choose (by omega)]
          omega
        have hle2 : N_binom d k + s ≤ Nat.choose (k + d) d := by
          have hd1 : Nat.choose (k + d) d = N_binom d (k + 1) := by
            rw [N_binom_eq_choose (by omega)]
            congr 1; omega
          have hp := N_binom_succ_n (j := d - 1) (n := k) (by omega)
          rw [show d - 1 + 1 = d by omega] at hp
          omega
        have hband := Macaulay.Phi_band hd (b := k + d) (x := N_binom d k + s)
          (by simpa [Nat.add_sub_cancel] using hlt1) hle2
        have hdiff : Nat.choose (k + d) d - (N_binom d k + s) = N_binom (d - 1) (k + 1) - s := by
          have hd1 : Nat.choose (k + d) d = N_binom d (k + 1) := by
            rw [N_binom_eq_choose (by omega)]
            congr 1; omega
          have hp := N_binom_succ_n (j := d - 1) (n := k) (by omega)
          rw [show d - 1 + 1 = d by omega] at hp
          omega
        have hd1k1 : Nat.choose (k + d + 1) (d + 1) = N_binom (d + 1) (k + 1) := by
          rw [N_binom_eq_choose (by omega)]
          congr 1; omega
        have hp_top := N_binom_succ_n (j := d) (n := k) (by omega)
        rw [hdiff, hd1k1] at hband
        rw [show d - 1 + 1 = d by omega]
        omega
      | succ t ih =>
        have hmd1 : m + 1 ≤ d - 1 := by omega
        have ih' := ih (m + 1) (by omega) hmd1 (hs.trans (N_binom_deg_mono hq1 (by omega) (k + 1)))
          (by omega)
        have hup := up_step_sub (m := m + 1) (k := k) (s := s) (by omega) hs_pos
          (by simpa [Nat.add_sub_cancel] using hs_m)
        rw [Nat.add_sub_cancel] at hup
        have hp := N_binom_succ_n (j := m + 1) (n := k) (by omega)
        rw [hup] at ih'
        omega
    exact hstep_down q le_rfl (by omega)

/-- **Equation (12):** Triangular initial-segment identity (`q = 1`). -/
theorem Phi_initial_triangular {d k s : ℕ} (hd : 2 ≤ d) (hs : s ≤ k + 1) :
    Macaulay.Phi d (N_binom d k + s) + N_binom 2 (k + 1 - s) =
      N_binom (d + 1) k + N_binom 2 (k + 1) := by
  have h := Phi_initial_segment hd le_rfl (by omega : 1 < d) (by simpa [N_binom_one_left] using hs)
  rw [N_binom_one_left, Macaulay.up_one, ← N_binom_two] at h
  exact h

/-- **Equation (13):** Secant lower bound `3 G_d(k, s) ≥ (k + 3) s` (`d ≥ 3`). -/
theorem Phi_initial_secant {d k s : ℕ} (hd : 3 ≤ d) (hs : s ≤ N_binom 2 (k + 1)) :
    3 * N_binom (d + 1) k + (k + 3) * s ≤ 3 * Macaulay.Phi d (N_binom d k + s) := by
  have h11 := Phi_initial_segment (by omega : 2 ≤ d) (by omega : 1 ≤ 2) (by omega : 2 < d) hs
  rw [show (2 : ℕ) + 1 = 3 by rfl] at h11
  have hsec := (binomial_lift_secant (m := 2) (u := k + 1)
    (y := N_binom 2 (k + 1) - s) (by omega) (by omega) (Nat.sub_le _ _)).1
  rw [show (2 : ℕ) + 1 = 3 by rfl, show k + 1 + 2 = k + 3 by omega] at hsec
  have h2 := N_binom_two_mul_local (k + 1)
  have h3 := N_binom_three_mul_local (k + 1)
  have hrel : 3 * N_binom 3 (k + 1) = (k + 3) * N_binom 2 (k + 1) := by
    have : 2 * (3 * N_binom 3 (k + 1)) = 2 * ((k + 3) * N_binom 2 (k + 1)) := by
      nlinarith
    omega
  have hmul : (k + 3) * (N_binom 2 (k + 1) - s) + (k + 3) * s =
      (k + 3) * N_binom 2 (k + 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hs]
  omega

/-! ### Section 3: Two-Degree Prefix Rigidity at `k = n - 2` -/

/-- Signed offset `H_d(p) - N_d(k)` in `ℤ`. -/
def signedOffset (p : EntryWord) (d k : ℕ) : ℤ :=
  (evalFun p d : ℤ) - (N_binom d k : ℤ)

/-- Prefix rigidity target `H_{D-2}(P) = N_{D-2}(n - 2)` at `P = w_{\le |w|-2}`. -/
def PrefixRigidity (D n : ℕ) : Prop :=
  ∀ w : EntryWord, Cheap D n w →
    evalFun (w.take (w.length - 2)) (D - 2) = N_binom (D - 2) (n - 2)

/-- Restricted prefix shape `1 Z 1 D^q 1^{n-4}` (`Z ∈ {D - 1, D}^*`). -/
def PrefixShape (D n : ℕ) (p : EntryWord) : Prop :=
  ∃ z : EntryWord, ∃ q : ℕ,
    (∀ g ∈ z, g = D - 1 ∨ g = D) ∧
    p = [1] ++ z ++ [1] ++ List.replicate q D ++ List.replicate (n - 4) 1

private theorem hD1_two_step_decomp {D : ℕ} (hD_pos : 1 ≤ D) {w : EntryWord}
    (hw : ValidWord D w) (hlen : 3 ≤ w.length) :
    hD1 D w = evalFun (w.take (w.length - 2)) (D + 1) +
      hD D (w.take (w.length - 1)) + hD D w := by
  set m := w.length
  have hw_eq1 : w = w.take (m - 1) ++ [w[m - 1]] := by
    have ht := List.take_add_one (l := w) (i := m - 1)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some,
      show m - 1 + 1 = m by omega, List.take_length] at ht
    exact ht
  have hw_eq2 : w.take (m - 1) = w.take (m - 2) ++ [w[m - 2]] := by
    have ht := List.take_add_one (l := w) (i := m - 2)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some,
      show m - 2 + 1 = m - 1 by omega] at ht
    exact ht
  have h1 := (evalWord_append_singleton D (w.take (m - 1)) w[m - 1]).2
  rw [← hw_eq1] at h1
  have h2 := (evalWord_append_singleton D (w.take (m - 2)) w[m - 2]).2
  rw [← hw_eq2] at h2
  have hw2 : ValidWord D (w.take (m - 2)) := validWord_take hw (by omega)
  have hev := hD1_eq_evalFun hD_pos (fun g hg => (hw2.2 g hg).2)
  omega

private theorem cheap_prefix_decomp {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    {w : EntryWord} (hc : Cheap D n w) :
    let P := w.take (w.length - 2)
    let P1 := w.take (w.length - 1)
    n + 1 ≤ w.length ∧ ValidWord D P ∧
    N_binom D (n - 2) ≤ evalFun P D ∧
    N_binom (D + 1) (n - 2) ≤ evalFun P (D + 1) ∧
    D - 3 ≤ hD D P1 - N_binom D (n - 1) ∧
    2 * (evalFun P (D + 1) - N_binom (D + 1) (n - 2)) ≤
      (D - 2) * (2 * n + D - 5) := by
  rcases hc with ⟨hw, hx, hle⟩
  have hn3 : 3 ≤ n := by omega
  have hlen : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two (by omega) hn3 hw hx
  set P := w.take (w.length - 2)
  set P1 := w.take (w.length - 1)
  have hP_valid : ValidWord D P := validWord_take hw (by omega)
  have he : w.length - 2 = (w.length - n) + (n - 2) := by omega
  have he1 : w.length - 1 = (w.length - n) + (n - 1) := by omega
  have hsum := hD1_two_step_decomp (by omega : 1 ≤ D) hw (by omega)
  have hend := endgame_offset_ge hD4 hnD hw hx
  rw [← he1] at hend
  have hP_D_ge : N_binom D (n - 2) ≤ evalFun P D := by
    have hpeel := P_peel_take_le (by omega : 2 ≤ D) hw (t := w.length - 1) (by omega) (by omega)
    rw [show w.length - 1 - 1 = w.length - 2 by omega] at hpeel
    have ha_ge : N_binom D (n - 1) ≤ hD D P1 := by
      have hp := P_peel_take_le (by omega : 2 ≤ D) hw (t := w.length) (by omega) le_rfl
      rw [List.take_length, hx, P_peel_N_sub_two (by omega) hn3] at hp
      exact hp
    have hpn := P_peel_N_add (D := D) (k := n - 1) (s := 0) (by omega) (by omega) (Nat.zero_le _)
    rw [Nat.add_zero, show n - 1 - 1 = n - 2 by omega] at hpn
    have hm := P_peel_mono (by omega : 2 ≤ D) ha_ge
    rw [hpn] at hm
    rw [← hD_eq_evalFun (by omega : 1 ≤ D) P]
    exact hm.trans hpeel
  have hP_D1_ge : N_binom (D + 1) (n - 2) ≤ evalFun P (D + 1) := by
    have hlen_P : P.length = (w.length - n) + (n - 2) := by
      simp [P]; omega
    have h_step : ∀ j, j ≤ n - 2 →
        N_binom D (n - 2 - j) ≤ hD D (P.take (P.length - j)) := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.sub_zero, List.take_length, hD_eq_evalFun (by omega : 1 ≤ D)]
        exact hP_D_ge
      | succ j ih =>
        have ih' := ih (by omega)
        have hp := P_peel_take_le (by omega : 2 ≤ D) hP_valid
          (t := P.length - j) (by omega) (by omega)
        have hm := P_peel_mono (by omega : 2 ≤ D) ih'
        have hpn := P_peel_N_add (D := D) (k := n - 2 - j) (s := 0)
          (by omega) (by omega) (Nat.zero_le _)
        simp only [Nat.add_zero] at hpn
        rw [hpn] at hm
        rw [show n - 2 - (j + 1) = n - 2 - j - 1 by omega,
          show P.length - (j + 1) = P.length - j - 1 by omega]
        exact hm.trans hp
    have hsum_P := hD1_eq_sum_take (by omega : 1 ≤ D) P
    have hD1_P : hD1 D P = evalFun P (D + 1) :=
      hD1_eq_evalFun (by omega) (fun g hg => (hP_valid.2 g hg).2)
    have hIcc_sub : (Finset.range (n - 2)).image (fun j => P.length - j) ⊆
        Finset.Icc 1 P.length := by
      intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
    have hsum_le : ∑ t ∈ (Finset.range (n - 2)).image (fun j => P.length - j),
          hD D (P.take t) ≤ hD1 D P := by
      rw [hsum_P]
      exact Finset.sum_le_sum_of_subset hIcc_sub
    have hinj : Set.InjOn (fun j => P.length - j) (Finset.range (n - 2)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    rw [Finset.sum_image hinj] at hsum_le
    have hsum_N : ∑ j ∈ Finset.range (n - 2), N_binom D (n - 2 - j) =
        N_binom (D + 1) (n - 2) := by
      have hbij : ∑ j ∈ Finset.range (n - 2), N_binom D (n - 2 - j) =
          ∑ r ∈ Finset.Icc 1 (n - 2), N_binom D r := by
        refine Finset.sum_bij (fun j _ => n - 2 - j) ?_ ?_ ?_ ?_
        · intro j hj; dsimp only; rw [Finset.mem_range] at hj
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; dsimp only at hab; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          exact ⟨n - 2 - r, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij]
      clear hbij
      induction n - 2 with
      | zero => simp
      | succ m ihm =>
        have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ihm, N_binom_succ_n (by omega), Nat.add_comm]
    have hsum_ge : N_binom (D + 1) (n - 2) ≤
        ∑ j ∈ Finset.range (n - 2), hD D (P.take (P.length - j)) := by
      rw [← hsum_N]
      exact Finset.sum_le_sum fun j hj => h_step j (Finset.mem_range.mp hj).le
    omega
  have hW := W_Dn_eval (by omega : 3 ≤ D) hn3
  have hphi := Phi_N_sub_two (by omega : 3 ≤ D) hn3
  have hN2D : 2 * N_binom 2 (D - 1) = (D - 1) * D := by
    have h := N_binom_two_mul_local (D - 1)
    rwa [show D - 1 + 1 = D by omega] at h
  have hpas1 := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
  have hpas2 := N_binom_pascal (j := D) (n := n - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hpas2
  have hpos_N : 2 ≤ N_binom D n := by
    have h1 := N_binom_mono D (by omega : 2 ≤ n)
    have h2 : 2 ≤ N_binom D 2 := by
      have hp := N_binom_pascal (j := D - 1) (n := 2) (by omega) (by omega)
      rw [show D - 1 + 1 = D by omega, N_binom_one_right] at hp
      have hpos := N_binom_pos (j := D - 1) (n := 2) (by omega)
      omega
    omega
  have hpos_N1 : 2 ≤ N_binom (D + 1) n := by
    have hp := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
    have hpos := N_binom_pos (j := D + 1) (n := n - 1) (by omega)
    omega
  have ha_ge : N_binom D (n - 1) ≤ hD D P1 := by
    have hp := P_peel_take_le (by omega : 2 ≤ D) hw (t := w.length) (by omega) le_rfl
    rw [List.take_length, hx, P_peel_N_sub_two (by omega) hn3] at hp
    exact hp
  have hbound2 : 2 * (evalFun P (D + 1) - N_binom (D + 1) (n - 2)) ≤
      (D - 2) * (2 * n + D - 5) := by
    have hsum' : hD1 D w = evalFun P (D + 1) + hD D P1 + hD D w := hsum
    have hend' : D - 3 ≤ hD D P1 - N_binom D (n - 1) := hend
    have h_diff : evalFun P (D + 1) - N_binom (D + 1) (n - 2) + (D - 3) + (D + 2) ≤
        (D - 2) * (n - 1) + N_binom 2 (D - 1) + 2 := by
      omega
    have h_alg : (D - 2) * (2 * n + D - 5) + 2 * (D - 3) + 2 * (D + 2) =
        2 * ((D - 2) * (n - 1)) + (D - 1) * D + 4 := by
      have h3 : 3 ≤ D := by omega
      have h1n : 1 ≤ n := by omega
      have h5 : 5 ≤ 2 * n + D := by omega
      zify [h3, h1n, h5, show 2 ≤ D by omega, show 1 ≤ D by omega]
      ring
    omega
  exact ⟨hlen, hP_valid, hP_D_ge, hP_D1_ge, hend, hbound2⟩

private theorem N_binom_two_diff {a s : ℕ} (hs : s ≤ a) :
    2 * N_binom 2 a = 2 * N_binom 2 (a - s) + s * (2 * a + 1 - s) := by
  have h1 := N_binom_two_mul_local a
  have h2 := N_binom_two_mul_local (a - s)
  have h2a : s ≤ 2 * a + 1 := by omega
  zify [hs, h2a] at h1 h2 ⊢
  nlinarith

private theorem small_D_alpha_beta {D n E0 a0 : ℕ} {b0 : ℤ}
    (hD4 : 4 ≤ D) (hD7 : D ≤ 7) (hnD : D ≤ n)
    (hE : 2 * E0 ≤ (D - 2) * (2 * n + D - 5))
    (ha_phi : Macaulay.Phi D (N_binom D (n - 2) + a0) ≤ N_binom (D + 1) (n - 2) + E0)
    (hb_phi : b0 ≤ 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ b0 = (k : ℤ) ∧
      Macaulay.Phi (D - 1) (N_binom (D - 1) (n - 2) + k) ≤ N_binom D (n - 2) + a0) :
    (b0 < (n - 2 : ℤ) ∧ b0 < (D - 1 : ℤ) ∧ a0 < N_binom (D - 1) 3) ∧
      ((a0 : ℤ) + 2 * b0 < (N_binom 2 D : ℤ) - 5 ∨
        (D = 4 ∧ n = 4 ∧ a0 = 3 ∧ b0 = 1)) := by
  have ha_ub : (D = 7 → a0 ≤ 15) ∧ (D = 6 → a0 ≤ 11) ∧
      (D = 5 → a0 ≤ 6) ∧ (D = 4 → 6 ≤ n → a0 ≤ 2) ∧ (D = 4 → n ≤ 5 → a0 ≤ 3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      by_contra hlt
      push_neg at hlt
      have hs : 16 ≤ N_binom 2 (n - 2 + 1) := by
        have h1 : N_binom 2 6 = 21 := by decide
        have h2 := N_binom_mono 2 (by omega : 6 ≤ n - 2 + 1)
        omega
      have hsec := Phi_initial_secant (d := 7) (k := n - 2) (s := 16) (by omega) hs
      have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 7)).monotone
        (by omega : N_binom 7 (n - 2) + 16 ≤ N_binom 7 (n - 2) + a0)
      omega
    · rintro rfl
      by_contra hlt
      push_neg at hlt
      have hs : 12 ≤ N_binom 2 (n - 2 + 1) := by
        have h1 : N_binom 2 5 = 15 := by decide
        have h2 := N_binom_mono 2 (by omega : 5 ≤ n - 2 + 1)
        omega
      have hsec := Phi_initial_secant (d := 6) (k := n - 2) (s := 12) (by omega) hs
      have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 6)).monotone
        (by omega : N_binom 6 (n - 2) + 12 ≤ N_binom 6 (n - 2) + a0)
      omega
    · rintro rfl
      by_contra hlt
      push_neg at hlt
      have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 5)).monotone
        (by omega : N_binom 5 (n - 2) + 7 ≤ N_binom 5 (n - 2) + a0)
      rcases lt_or_ge n 8 with hn8 | hn8
      · have hup3 : Macaulay.up 2 3 = 4 := by decide
        have hup8 : Macaulay.up 2 8 = 13 := by decide
        have hup14 : Macaulay.up 2 14 = 30 := by decide
        interval_cases n
        · have h11 := Phi_initial_segment (d := 5) (q := 2) (k := 3) (s := 7)
            (by omega) (by omega) (by omega) (by decide)
          have h24 : N_binom 2 4 = 10 := by decide
          have h34 : N_binom 3 4 = 20 := by decide
          rw [show (5 : ℕ) + 1 = 6 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
            show (3 : ℕ) + 1 = 4 by rfl, h24, h34, show 10 - 7 = 3 by rfl, hup3] at h11
          rw [show (5 : ℕ) - 2 = 3 by rfl] at ha_phi hmono
          rw [show (5 : ℕ) + 1 = 6 by rfl] at ha_phi
          omega
        · have h11 := Phi_initial_segment (d := 5) (q := 2) (k := 4) (s := 7)
            (by omega) (by omega) (by omega) (by decide)
          have h25 : N_binom 2 5 = 15 := by decide
          have h35 : N_binom 3 5 = 35 := by decide
          rw [show (5 : ℕ) + 1 = 6 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
            show (4 : ℕ) + 1 = 5 by rfl, h25, h35, show 15 - 7 = 8 by rfl, hup8] at h11
          rw [show (6 : ℕ) - 2 = 4 by rfl] at ha_phi hmono
          rw [show (5 : ℕ) + 1 = 6 by rfl] at ha_phi
          omega
        · have h11 := Phi_initial_segment (d := 5) (q := 2) (k := 5) (s := 7)
            (by omega) (by omega) (by omega) (by decide)
          have h26 : N_binom 2 6 = 21 := by decide
          have h36 : N_binom 3 6 = 56 := by decide
          rw [show (5 : ℕ) + 1 = 6 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
            h26, h36, show 21 - 7 = 14 by rfl, hup14] at h11
          rw [show (7 : ℕ) - 2 = 5 by rfl] at ha_phi hmono
          rw [show (5 : ℕ) + 1 = 6 by rfl] at ha_phi
          omega
      · have htri := Phi_initial_triangular (d := 5) (k := n - 2) (s := 7) (by omega) (by omega)
        have hdiff := N_binom_two_diff (a := n - 1) (s := 7) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega] at htri
        rw [show n - 1 - 7 = n - 8 by omega] at htri hdiff
        rw [show 2 * (n - 1) + 1 - 7 = 2 * n - 8 by omega] at hdiff
        rw [show 7 * (2 * n - 8) = 14 * n - 56 by omega] at hdiff
        omega
    · rintro rfl hn6
      by_contra hlt
      push_neg at hlt
      have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 4)).monotone
        (by omega : N_binom 4 (n - 2) + 3 ≤ N_binom 4 (n - 2) + a0)
      have htri := Phi_initial_triangular (d := 4) (k := n - 2) (s := 3) (by omega) (by omega)
      have hdiff := N_binom_two_diff (a := n - 1) (s := 3) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega] at htri
      rw [show n - 1 - 3 = n - 4 by omega] at htri hdiff
      rw [show 2 * (n - 1) + 1 - 3 = 2 * n - 4 by omega] at hdiff
      rw [show 3 * (2 * n - 4) = 6 * n - 12 by omega] at hdiff
      omega
    · rintro rfl hn5
      by_contra hlt
      push_neg at hlt
      have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 4)).monotone
        (by omega : N_binom 4 (n - 2) + 4 ≤ N_binom 4 (n - 2) + a0)
      interval_cases n
      · have hup2 : Macaulay.up 2 2 = 2 := by decide
        have h11 := Phi_initial_segment (d := 4) (q := 2) (k := 2) (s := 4)
          (by omega) (by omega) (by omega) (by decide)
        have h23 : N_binom 2 3 = 6 := by decide
        have h33 : N_binom 3 3 = 10 := by decide
        rw [show (4 : ℕ) + 1 = 5 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
          h23, h33, show 6 - 4 = 2 by rfl, hup2] at h11
        rw [show (4 : ℕ) - 2 = 2 by rfl] at ha_phi hmono
        rw [show (4 : ℕ) + 1 = 5 by rfl] at ha_phi
        omega
      · have htri := Phi_initial_triangular (d := 4) (k := 3) (s := 4) (by omega) (by omega)
        have h24 : N_binom 2 4 = 10 := by decide
        have h20 : N_binom 2 0 = 0 := by decide
        rw [show (4 : ℕ) + 1 = 5 by rfl, show (3 : ℕ) + 1 = 4 by rfl,
          show (4 : ℕ) - 4 = 0 by rfl] at htri
        rw [show (5 : ℕ) - 2 = 3 by rfl] at ha_phi hmono
        rw [show (4 : ℕ) + 1 = 5 by rfl] at ha_phi
        omega
  have hb_ub : (D = 7 → b0 ≤ 3) ∧ (D = 6 → b0 ≤ 2) ∧
      (D = 5 → b0 ≤ 1) ∧ (D = 4 → 5 ≤ n → b0 ≤ 0) ∧ (D = 4 → n = 4 → b0 ≤ 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      rcases hb_phi with hb0 | ⟨k, hk1, rfl, hkp⟩
      · omega
      · by_contra hk4
        have hk4' : 4 ≤ k := by omega
        have ha15 := ha_ub.1 rfl
        have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 6)).monotone
          (by omega : N_binom 6 (n - 2) + 4 ≤ N_binom 6 (n - 2) + k)
        have htri := Phi_initial_triangular (d := 6) (k := n - 2) (s := 4) (by omega) (by omega)
        have hdiff := N_binom_two_diff (a := n - 1) (s := 4) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega] at htri
        rw [show n - 1 - 4 = n - 5 by omega] at htri hdiff
        rw [show 2 * (n - 1) + 1 - 4 = 2 * n - 5 by omega] at hdiff
        rw [show 4 * (2 * n - 5) = 8 * n - 20 by omega] at hdiff
        rw [show (6 : ℕ) + 1 = 7 by rfl] at htri
        rw [show (7 : ℕ) - 1 = 6 by rfl] at hkp
        omega
    · rintro rfl
      rcases hb_phi with hb0 | ⟨k, hk1, rfl, hkp⟩
      · omega
      · by_contra hk3
        have hk3' : 3 ≤ k := by omega
        have ha11 := ha_ub.2.1 rfl
        have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 5)).monotone
          (by omega : N_binom 5 (n - 2) + 3 ≤ N_binom 5 (n - 2) + k)
        have htri := Phi_initial_triangular (d := 5) (k := n - 2) (s := 3) (by omega) (by omega)
        have hdiff := N_binom_two_diff (a := n - 1) (s := 3) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega] at htri
        rw [show n - 1 - 3 = n - 4 by omega] at htri hdiff
        rw [show 2 * (n - 1) + 1 - 3 = 2 * n - 4 by omega] at hdiff
        rw [show 3 * (2 * n - 4) = 6 * n - 12 by omega] at hdiff
        rw [show (5 : ℕ) + 1 = 6 by rfl] at htri
        rw [show (6 : ℕ) - 1 = 5 by rfl] at hkp
        omega
    · rintro rfl
      rcases hb_phi with hb0 | ⟨k, hk1, rfl, hkp⟩
      · omega
      · by_contra hk2
        have hk2' : 2 ≤ k := by omega
        have ha6 := ha_ub.2.2.1 rfl
        have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 4)).monotone
          (by omega : N_binom 4 (n - 2) + 2 ≤ N_binom 4 (n - 2) + k)
        have htri := Phi_initial_triangular (d := 4) (k := n - 2) (s := 2) (by omega) (by omega)
        have hdiff := N_binom_two_diff (a := n - 1) (s := 2) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega] at htri
        rw [show n - 1 - 2 = n - 3 by omega] at htri hdiff
        rw [show 2 * (n - 1) + 1 - 2 = 2 * n - 3 by omega] at hdiff
        rw [show 2 * (2 * n - 3) = 4 * n - 6 by omega] at hdiff
        rw [show (4 : ℕ) + 1 = 5 by rfl] at htri
        rw [show (5 : ℕ) - 1 = 4 by rfl] at hkp
        omega
    · rintro rfl hn5
      rcases hb_phi with hb0 | ⟨k, hk1, rfl, hkp⟩
      · exact hb0
      · exfalso
        have ha3 : a0 ≤ 3 := by
          rcases lt_or_ge n 6 with hn6 | hn6
          · exact ha_ub.2.2.2.2 rfl (by omega)
          · exact (ha_ub.2.2.2.1 rfl hn6).trans (by omega)
        have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 3)).monotone
          (by omega : N_binom 3 (n - 2) + 1 ≤ N_binom 3 (n - 2) + k)
        have htri := Phi_initial_triangular (d := 3) (k := n - 2) (s := 1) (by omega) (by omega)
        have hdiff := N_binom_two_diff (a := n - 1) (s := 1) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega] at htri
        rw [show n - 1 - 1 = n - 2 by omega] at htri hdiff
        rw [show 2 * (n - 1) + 1 - 1 = 2 * n - 2 by omega] at hdiff
        rw [show 1 * (2 * n - 2) = 2 * n - 2 by omega] at hdiff
        rw [show (3 : ℕ) + 1 = 4 by rfl] at htri
        rw [show (4 : ℕ) - 1 = 3 by rfl] at hkp
        omega
    · rintro rfl rfl
      rcases hb_phi with hb0 | ⟨k, hk1, rfl, hkp⟩
      · omega
      · by_contra hk2
        have hk2' : 2 ≤ k := by omega
        have ha3 := ha_ub.2.2.2.2 rfl (by omega)
        have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ 3)).monotone
          (by omega : N_binom 3 2 + 2 ≤ N_binom 3 2 + k)
        have htri := Phi_initial_triangular (d := 3) (k := 2) (s := 2) (by omega) (by omega)
        have h23 : N_binom 2 3 = 6 := by decide
        have h21 : N_binom 2 1 = 1 := by decide
        rw [show (3 : ℕ) + 1 = 4 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
          show (3 : ℕ) - 2 = 1 by rfl] at htri
        rw [show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl] at hkp
        omega
  interval_cases D
  · have ha3 := ha_ub.2.2.2.2 rfl
    rcases eq_or_lt_of_le hnD with rfl | hn5
    · have hb1 := hb_ub.2.2.2.2 rfl rfl
      have hN33 : N_binom 3 3 = 10 := by decide
      have hN24 : N_binom 2 4 = 10 := by decide
      have ha3' := ha3 (by omega)
      rw [show (4 : ℕ) - 1 = 3 by rfl]
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      by_cases hcase : a0 = 3 ∧ b0 = 1
      · right; exact ⟨rfl, rfl, hcase.1, hcase.2⟩
      · left; omega
    · have hb0 := hb_ub.2.2.2.1 rfl (by omega)
      have ha3' : a0 ≤ 3 := by
        rcases lt_or_ge n 6 with hn6 | hn6
        · exact ha_ub.2.2.2.2 rfl (by omega)
        · exact (ha_ub.2.2.2.1 rfl hn6).trans (by omega)
      have hN33 : N_binom 3 3 = 10 := by decide
      have hN24 : N_binom 2 4 = 10 := by decide
      rw [show (4 : ℕ) - 1 = 3 by rfl]
      exact ⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩
  · have ha6 := ha_ub.2.2.1 rfl
    have hb1 := hb_ub.2.2.1 rfl
    have hN43 : N_binom 4 3 = 15 := by decide
    have hN25 : N_binom 2 5 = 15 := by decide
    rw [show (5 : ℕ) - 1 = 4 by rfl]
    exact ⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩
  · have ha11 := ha_ub.2.1 rfl
    have hb2 := hb_ub.2.1 rfl
    have hN53 : N_binom 5 3 = 21 := by decide
    have hN26 : N_binom 2 6 = 21 := by decide
    rw [show (6 : ℕ) - 1 = 5 by rfl]
    exact ⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩
  · have ha15 := ha_ub.1 rfl
    have hb3 := hb_ub.1 rfl
    have hN63 : N_binom 6 3 = 28 := by decide
    have hN27 : N_binom 2 7 = 28 := by decide
    rw [show (7 : ℕ) - 1 = 6 by rfl]
    exact ⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩

private theorem large_D_alpha_beta {D n E0 a0 : ℕ} {b0 : ℤ}
    (hD8 : 8 ≤ D) (hnD : D ≤ n)
    (hE : 2 * E0 ≤ (D - 2) * (2 * n + D - 5))
    (ha_phi : Macaulay.Phi D (N_binom D (n - 2) + a0) ≤ N_binom (D + 1) (n - 2) + E0)
    (hb_phi : b0 ≤ 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ b0 = (k : ℤ) ∧
      Macaulay.Phi (D - 1) (N_binom (D - 1) (n - 2) + k) ≤ N_binom D (n - 2) + a0) :
    a0 < N_binom 2 (D - 2) ∧ b0 ≤ (D - 3 : ℤ) ∧
      (a0 : ℤ) + 2 * b0 < (N_binom 2 D : ℤ) - 5 := by
  have ha_lt : a0 < N_binom 2 (D - 2) := by
    by_contra hge
    push_neg at hge
    have hs : N_binom 2 (D - 2) ≤ N_binom 2 (n - 2 + 1) :=
      N_binom_mono 2 (by omega)
    have hsec := Phi_initial_secant (d := D) (k := n - 2) (s := N_binom 2 (D - 2))
      (by omega) hs
    have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ D)).monotone
      (by omega : N_binom D (n - 2) + N_binom 2 (D - 2) ≤ N_binom D (n - 2) + a0)
    have hsec' : (n + 1) * N_binom 2 (D - 2) ≤ 3 * E0 := by
      rw [show n - 2 + 3 = n + 1 by omega] at hsec
      omega
    have h2 : 2 * N_binom 2 (D - 2) = (D - 2) * (D - 1) := by
      have h := N_binom_two_mul_local (D - 2)
      rwa [show D - 2 + 1 = D - 1 by omega] at h
    have hmul2 : (n + 1) * ((D - 2) * (D - 1)) ≤ 3 * ((D - 2) * (2 * n + D - 5)) := by
      have : 2 * ((n + 1) * N_binom 2 (D - 2)) ≤ 2 * (3 * E0) := Nat.mul_le_mul_left 2 hsec'
      nlinarith
    have hm_int := rigidity_margin (D : ℤ) (n : ℤ)
    have hpos : (0 : ℤ) < ((D : ℤ) - 2) * ((D : ℤ) - 7) * ((n : ℤ) - 2) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have hle_z : ((n : ℤ) + 1) * ((D : ℤ) - 2) * ((D : ℤ) - 1) ≤
        3 * ((D : ℤ) - 2) * (2 * (n : ℤ) + (D : ℤ) - 5) := by
      have hcast : (((n + 1) * ((D - 2) * (D - 1)) : ℕ) : ℤ) ≤
          ((3 * ((D - 2) * (2 * n + D - 5)) : ℕ) : ℤ) := Int.ofNat_le.mpr hmul2
      have hd2 : ((D - 2 : ℕ) : ℤ) = (D : ℤ) - 2 := by omega
      have hd1 : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
      have hd5 : ((2 * n + D - 5 : ℕ) : ℤ) = 2 * (n : ℤ) + (D : ℤ) - 5 := by omega
      push_cast at hcast
      rw [hd2, hd1, hd5] at hcast
      have hassoc : ((n : ℤ) + 1) * ((D : ℤ) - 2) * ((D : ℤ) - 1) =
          ((n : ℤ) + 1) * (((D : ℤ) - 2) * ((D : ℤ) - 1)) := by ring
      rw [hassoc] at hm_int
      linarith
    linarith
  have hb_le : b0 ≤ (D - 3 : ℤ) := by
    rcases hb_phi with hb0 | ⟨k, hk1, rfl, hkp⟩
    · omega
    · by_contra hk_gt
      have hk_ge : D - 2 ≤ k := by omega
      have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ D - 1)).monotone
        (by omega : N_binom (D - 1) (n - 2) + (D - 2) ≤ N_binom (D - 1) (n - 2) + k)
      have htri := Phi_initial_triangular (d := D - 1) (k := n - 2) (s := D - 2)
        (by omega) (by omega)
      have hle_a0 : N_binom 2 (n - 1) - N_binom 2 (n - D + 1) ≤ a0 := by
        rw [show D - 1 + 1 = D by omega, show n - 2 + 1 = n - 1 by omega,
          show n - 1 - (D - 2) = n - D + 1 by omega] at htri
        omega
      have h2a := N_binom_two_mul_local (n - 1)
      have h2b := N_binom_two_mul_local (n - D + 1)
      have h2c := N_binom_two_mul_local (D - 2)
      rw [show D - 2 + 1 = D - 1 by omega] at h2c
      have hgap : N_binom 2 (D - 2) ≤ N_binom 2 (n - 1) - N_binom 2 (n - D + 1) := by
        have halg : (D - 2) * (D - 1) + (n - D + 1) * (n - D + 2) +
            2 * (D - 2) * (n - D + 1) = (n - 1) * n := by
          have h1d : 1 ≤ D := by omega
          have h2d : 2 ≤ D := by omega
          have h1n : 1 ≤ n := by omega
          zify [h1d, h2d, h1n, hnD]
          ring
        rw [show n - 1 + 1 = n by omega] at h2a
        rw [show n - D + 1 + 1 = n - D + 2 by omega] at h2b
        omega
      omega
  have h2D := N_binom_two_mul_local D
  have h2Dm2 := N_binom_two_mul_local (D - 2)
  rw [show D - 2 + 1 = D - 1 by omega] at h2Dm2
  have halg : N_binom 2 (D - 2) + 2 * (D - 3) + 5 = N_binom 2 D := by
    have : 2 * (N_binom 2 (D - 2) + 2 * (D - 3) + 5) = 2 * N_binom 2 D := by
      set d := D - 8
      have hD_eq : D = d + 8 := by omega
      rw [hD_eq] at h2D h2Dm2 ⊢
      rw [show d + 8 - 2 = d + 6 by omega, show d + 8 - 1 = d + 7 by omega] at h2Dm2
      rw [show d + 8 - 2 = d + 6 by omega, show d + 8 - 3 = d + 5 by omega]
      linarith
    omega
  refine ⟨ha_lt, hb_le, by omega⟩

private theorem D4_n4_borderline_contradiction {P : EntryWord}
    (hP : ValidWord 4 P) (hPlen : 3 ≤ P.length)
    (h3 : evalFun P 3 = 5) (h4 : evalFun P 4 = 8) :
    3 ≤ evalFun P 2 := by
  by_contra hlt2
  have hle2 : evalFun P 2 ≤ 2 := by omega
  set m := P.length
  have hP_eq1 : P = P.take (m - 1) ++ [P[m - 1]] := by
    have ht := List.take_add_one (l := P) (i := m - 1)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some,
      show m - 1 + 1 = m by omega, List.take_length] at ht
    exact ht
  have hP_eq2 : P.take (m - 1) = P.take (m - 2) ++ [P[m - 2]] := by
    have ht := List.take_add_one (l := P) (i := m - 2)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some,
      show m - 2 + 1 = m - 1 by omega] at ht
    exact ht
  have hg1 : P[m - 1] ≤ 4 := (hP.2 P[m - 1] (List.getElem_mem (by omega))).2
  have hg2 : P[m - 2] ≤ 4 := (hP.2 P[m - 2] (List.getElem_mem (by omega))).2
  have hs4_1 : evalFun P 4 = evalFun (P.take (m - 1)) 4 + evalFun P 3 := by
    conv_lhs => rw [hP_eq1, show (4 : ℕ) = 3 + 1 by rfl, evalFun_succ,
      if_neg (by omega), ← hP_eq1]
  have hs4_2 : evalFun (P.take (m - 1)) 4 =
      evalFun (P.take (m - 2)) 4 + evalFun (P.take (m - 1)) 3 := by
    conv_lhs => rw [hP_eq2, show (4 : ℕ) = 3 + 1 by rfl, evalFun_succ,
      if_neg (by omega), ← hP_eq2]
  have hs3_1 : evalFun P 3 ≤ evalFun (P.take (m - 1)) 3 + evalFun P 2 := by
    conv_lhs => rw [hP_eq1, show (3 : ℕ) = 2 + 1 by rfl, evalFun_succ, ← hP_eq1]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    split_ifs <;> omega
  have hpos_2 : 1 ≤ evalFun (P.take (m - 2)) 4 := by
    exact evalFun_pos_of_head (validWord_take hP (by omega)).1 4
  omega

private theorem append_ones_eval_sub_int (P : EntryWord) (D k : ℕ) (hD : 2 ≤ D) :
    (evalFun (P ++ [1, 1]) D : ℤ) - (N_binom D (k + 2) : ℤ) =
      signedOffset P D k + 2 * signedOffset P (D - 1) k +
        ∑ i ∈ Finset.Icc 1 (D - 2),
          signedOffset P i k * ((D - i + 1 : ℕ) : ℤ) := by
  have hp1 := asymp_evalFun_append_ones_int P 2 D
  have hp2 := asymp_evalFun_append_ones_int (List.replicate k 1) 2 D
  have hrep : List.replicate k 1 ++ List.replicate 2 1 = List.replicate (k + 2) 1 := by
    rw [← List.replicate_add]
  rw [hrep, evalFun_replicate_one (k + 2) D (by omega)] at hp2
  have h11 : ([1, 1] : EntryWord) = List.replicate 2 1 := rfl
  rw [h11, hp1, hp2, ← Finset.sum_sub_distrib]
  have hK2 : ∀ m : ℕ, K_binom_int m 2 = (m + 1 : ℤ) := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [K_binom_int_succ, N_binom_eq_choose (by omega), show 2 + (m + 1) - 1 = m + 2 by omega,
        ← Nat.choose_symm (by omega : m + 1 ≤ m + 2), show m + 2 - (m + 1) = 1 by omega,
        Nat.choose_one_right]
      push_cast; ring
  have hsplit : Finset.range (D + 1) =
      insert 0 (insert (D - 1) (insert D (Finset.Icc 1 (D - 2)))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega)]
  have h0 : evalFun P 0 = 1 := evalFun_zero P
  have h0' : evalFun (List.replicate k 1) 0 = 1 := evalFun_zero _
  have hrep_eval : ∀ i, 1 ≤ i → evalFun (List.replicate k 1) i = N_binom i k :=
    fun i hi => evalFun_replicate_one k i hi
  simp only [h0, h0', hrep_eval (D - 1) (by omega), hrep_eval D (by omega),
    Nat.sub_self, show D - (D - 1) = 1 by omega, K_binom_int_zero_left,
    K_binom_int_one_left, sub_self, zero_add]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (D - 2),
        ((evalFun P i : ℤ) * K_binom_int (D - i) 2 -
          (evalFun (List.replicate k 1) i : ℤ) * K_binom_int (D - i) 2) =
      ∑ i ∈ Finset.Icc 1 (D - 2), signedOffset P i k * ((D - i + 1 : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [hrep_eval i hi'.1, hK2 (D - i), signedOffset]
    have hdi : ((D - i + 1 : ℕ) : ℤ) = (D : ℤ) - (i : ℤ) + 1 := by omega
    have hdi0 : ((D - i : ℕ) : ℤ) = (D : ℤ) - (i : ℤ) := by omega
    rw [hdi, hdi0]
    ring
  rw [hsum_eq]
  simp only [signedOffset]
  ring

private theorem sum_Icc_D_sub_add_one (D : ℕ) (hD : 2 ≤ D) :
    ∑ i ∈ Finset.Icc 1 (D - 2), (D - i + 1) = N_binom 2 D - 3 := by
  have hbij : ∑ i ∈ Finset.Icc 1 (D - 2), (D - i + 1) = ∑ r ∈ Finset.Icc 3 D, r := by
    refine Finset.sum_bij (fun i _ => D - i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; dsimp only; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨D + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hbij]
  have h1D : ∑ r ∈ Finset.Icc 1 D, r = N_binom 2 D := by
    have h := N_binom_two_mul_local D
    have hs : ∀ m : ℕ, 2 * ∑ r ∈ Finset.Icc 1 m, r = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        nlinarith
    have hsm := hs D
    omega
  have hsp : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h1D
  omega

private theorem lower_deg_lt_of_lt {D : ℕ} {P : EntryWord} (hP : ValidWord D P)
    {j k : ℕ} (_hj1 : 1 ≤ j) (hjD : j < D) (hlt : evalFun P j < N_binom j k) :
    ∀ i, 1 ≤ i → i ≤ j → evalFun P i ≤ N_binom i k - 1 := by
  intro i hi1 hij
  suffices h : ∀ m, i ≤ m → m ≤ j → N_binom i k ≤ evalFun P i →
      N_binom m k ≤ evalFun P m by
    by_contra hge
    have h1 := h j hij le_rfl (by omega)
    omega
  intro m him hmj hi_ge
  induction m, him using Nat.le_induction with
  | base => exact hi_ge
  | succ m him ih =>
    have hphi := Phi_evalFun_le_succ (D := D) (j := m) (by omega) (by omega) hP
    have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ m)).monotone (ih (by omega))
    rw [Phi_N_binom (by omega) k] at hmono
    exact hmono.trans hphi

/-- **Equation (17):** Two-degree prefix rigidity `H_{D-2}(P) = N_{D-2}(n - 2)`
for all `D ≥ 4`, `n ≥ D`, and competitive words `w`. -/
theorem cheap_prefix_D2_exact {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n) :
    PrefixRigidity D n := by
  intro w hc
  obtain ⟨hlen, hP_valid, hP_D_ge, hP_D1_ge, _, hE⟩ := cheap_prefix_decomp hD4 hnD hc
  set P := w.take (w.length - 2)
  set a0 := evalFun P D - N_binom D (n - 2)
  set E0 := evalFun P (D + 1) - N_binom (D + 1) (n - 2)
  set b0 := signedOffset P (D - 1) (n - 2)
  have ha_eq : evalFun P D = N_binom D (n - 2) + a0 := by omega
  have hE_eq : evalFun P (D + 1) = N_binom (D + 1) (n - 2) + E0 := by omega
  have ha_phi : Macaulay.Phi D (N_binom D (n - 2) + a0) ≤
      N_binom (D + 1) (n - 2) + E0 := by
    rw [← ha_eq, ← hE_eq]
    have h1 := Phi_hD_le_hD1 (by omega : 1 ≤ D) hP_valid
    rwa [hD_eq_evalFun (by omega : 1 ≤ D),
      hD1_eq_evalFun (by omega : 1 ≤ D) (fun g hg => (hP_valid.2 g hg).2)] at h1
  have hb_phi : b0 ≤ 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ b0 = (k : ℤ) ∧
      Macaulay.Phi (D - 1) (N_binom (D - 1) (n - 2) + k) ≤ N_binom D (n - 2) + a0 := by
    by_cases hb0 : b0 ≤ 0
    · exact Or.inl hb0
    · right
      have hb_pos : 0 < b0 := by omega
      set k := evalFun P (D - 1) - N_binom (D - 1) (n - 2)
      have hk1 : 1 ≤ k := by dsimp only [k, b0, signedOffset] at hb_pos ⊢; omega
      have hbk : b0 = (k : ℤ) := by dsimp only [k, b0, signedOffset] at hb_pos ⊢; omega
      have hk_eq : evalFun P (D - 1) = N_binom (D - 1) (n - 2) + k := by omega
      have h1 := Phi_evalFun_le_succ (D := D) (j := D - 1) (by omega) (by omega) hP_valid
      rw [show D - 1 + 1 = D by omega, hk_eq, ha_eq] at h1
      exact ⟨k, hk1, hbk, h1⟩
  have hbounds : b0 < (n - 2 : ℤ) ∧
      ((a0 : ℤ) + 2 * b0 < (N_binom 2 D : ℤ) - 5 ∨
        (D = 4 ∧ n = 4 ∧ a0 = 3 ∧ b0 = 1)) := by
    rcases lt_or_ge D 8 with hD7 | hD8
    · have hs := small_D_alpha_beta hD4 (by omega) hnD hE ha_phi hb_phi
      exact ⟨hs.1.1, hs.2⟩
    · have hl := large_D_alpha_beta hD8 hnD hE ha_phi hb_phi
      exact ⟨by omega, Or.inl hl.2.2⟩
  rcases lt_trichotomy (evalFun P (D - 2)) (N_binom (D - 2) (n - 2)) with hlt | heq | hgt
  · exfalso
    rcases hbounds.2 with hgap | ⟨rfl, rfl, ha3, hb1⟩
    · have hlow := lower_deg_lt_of_lt hP_valid (by omega : 1 ≤ D - 2) (by omega) hlt
      have hP_len : P.length = w.length - 2 := by simp [P]
      have hw_split : w = P ++ w.drop (w.length - 2) := (List.take_append_drop _ _).symm
      have hdrop_len : (w.drop (w.length - 2)).length = 2 := by simp; omega
      have hdrop_ge1 : ∀ g ∈ w.drop (w.length - 2), 1 ≤ g :=
        fun g hg => (hc.1.2 g (List.mem_of_mem_drop hg)).1
      have h_le11 : evalFun w D ≤ evalFun (P ++ [1, 1]) D := by
        have h1 := evalFun_append_ones_le_of_all_ge_one (P := P) (w.drop (w.length - 2))
          hdrop_ge1 D
        rw [← hw_split, hdrop_len] at h1
        exact h1
      have hw_D : evalFun w D = N_binom D n - 2 := by
        rw [← hD_eq_evalFun (by omega : 1 ≤ D)]
        exact hc.2.1
      have hN_ge2 : 2 ≤ N_binom D n := by
        have hm := N_binom_mono D (by omega : 2 ≤ n)
        have hp := N_binom_pascal (j := D - 1) (n := 2) (by omega) (by omega)
        rw [show D - 1 + 1 = D by omega, N_binom_one_right] at hp
        have hpos := N_binom_pos (j := D - 1) (n := 2) (by omega)
        omega
      have hsub_eq := append_ones_eval_sub_int P D (n - 2) (by omega)
      rw [show n - 2 + 2 = n by omega] at hsub_eq
      have hsum_le : ∑ i ∈ Finset.Icc 1 (D - 2),
            signedOffset P i (n - 2) * ((D - i + 1 : ℕ) : ℤ) ≤
          -((N_binom 2 D - 3 : ℕ) : ℤ) := by
        have h1 : ∑ i ∈ Finset.Icc 1 (D - 2),
              signedOffset P i (n - 2) * ((D - i + 1 : ℕ) : ℤ) ≤
            ∑ i ∈ Finset.Icc 1 (D - 2), (-1 : ℤ) * ((D - i + 1 : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          have hli := hlow i hi'.1 hi'.2
          have hpos_i : 1 ≤ N_binom i (n - 2) := N_binom_pos (by omega)
          have hso : signedOffset P i (n - 2) ≤ -1 := by
            unfold signedOffset
            omega
          exact mul_le_mul_of_nonneg_right hso (by positivity)
        have h2 : ∑ i ∈ Finset.Icc 1 (D - 2), (-1 : ℤ) * ((D - i + 1 : ℕ) : ℤ) =
            -((∑ i ∈ Finset.Icc 1 (D - 2), (D - i + 1) : ℕ) : ℤ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
          ring
        rw [h2, sum_Icc_D_sub_add_one D (by omega)] at h1
        exact h1
      have ha_z : signedOffset P D (n - 2) = (a0 : ℤ) := by
        unfold signedOffset; omega
      have hT3 : 3 ≤ N_binom 2 D := by
        have := N_binom_mono 2 (by omega : 4 ≤ D)
        have h24 : N_binom 2 4 = 10 := by decide
        omega
      omega
    · have hN42 : N_binom 4 2 = 5 := by decide
      have hN32 : N_binom 3 2 = 4 := by decide
      have hN22 : N_binom 2 2 = 3 := by decide
      dsimp only [b0, signedOffset] at hb1
      rw [show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl] at hb1
      rw [show (4 : ℕ) - 2 = 2 by rfl] at ha_eq hlt
      have hev3 : evalFun P 3 = 5 := by omega
      have hev4 : evalFun P 4 = 8 := by omega
      have hPlen : 3 ≤ P.length := by simp [P]; omega
      have h3 := D4_n4_borderline_contradiction hP_valid hPlen hev3 hev4
      omega
  · exact heq
  · exfalso
    have hphi := Phi_evalFun_le_succ (D := D) (j := D - 2) (by omega) (by omega) hP_valid
    rw [show D - 2 + 1 = D - 1 by omega] at hphi
    have hmono := (Macaulay.Phi_strictMono (by omega : 1 ≤ D - 2)).monotone
      (by omega : N_binom (D - 2) (n - 2) + 1 ≤ evalFun P (D - 2))
    have htri := Phi_initial_triangular (d := D - 2) (k := n - 2) (s := 1)
      (by omega) (by omega)
    have hdiff := N_binom_two_diff (a := n - 1) (s := 1) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at htri
    rw [show n - 1 - 1 = n - 2 by omega] at htri hdiff
    rw [show 2 * (n - 1) + 1 - 1 = 2 * n - 2 by omega] at hdiff
    rw [show 1 * (2 * n - 2) = 2 * n - 2 by omega] at hdiff
    rw [show D - 2 + 1 = D - 1 by omega] at htri
    have hge_b : (n - 1 : ℤ) ≤ b0 := by
      dsimp only [b0, signedOffset]
      omega
    have hlt_b := hbounds.1
    omega

/-! ### Section 3B: Restricted Prefix Shape `1 Z 1 D^q 1^{n-4}` -/

private theorem cheap_alpha_beta_bounds {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    {w : EntryWord} (hc : Cheap D n w) :
    let P := w.take (w.length - 2)
    let a0 := evalFun P D - N_binom D (n - 2)
    let b0 := signedOffset P (D - 1) (n - 2)
    b0 < (n - 2 : ℤ) ∧ b0 < (D - 1 : ℤ) ∧ a0 < N_binom (D - 1) 3 ∧
      ((a0 : ℤ) + 2 * b0 < (N_binom 2 D : ℤ) - 5 ∨
        (D = 4 ∧ n = 4 ∧ a0 = 3 ∧ b0 = 1)) := by
  obtain ⟨_, hP_valid, hP_D_ge, hP_D1_ge, _, hE⟩ := cheap_prefix_decomp hD4 hnD hc
  set P := w.take (w.length - 2)
  set a0 := evalFun P D - N_binom D (n - 2)
  set E0 := evalFun P (D + 1) - N_binom (D + 1) (n - 2)
  set b0 := signedOffset P (D - 1) (n - 2)
  have ha_eq : evalFun P D = N_binom D (n - 2) + a0 := by omega
  have hE_eq : evalFun P (D + 1) = N_binom (D + 1) (n - 2) + E0 := by omega
  have ha_phi : Macaulay.Phi D (N_binom D (n - 2) + a0) ≤
      N_binom (D + 1) (n - 2) + E0 := by
    rw [← ha_eq, ← hE_eq]
    have h1 := Phi_hD_le_hD1 (by omega : 1 ≤ D) hP_valid
    rwa [hD_eq_evalFun (by omega : 1 ≤ D),
      hD1_eq_evalFun (by omega : 1 ≤ D) (fun g hg => (hP_valid.2 g hg).2)] at h1
  have hb_phi : b0 ≤ 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ b0 = (k : ℤ) ∧
      Macaulay.Phi (D - 1) (N_binom (D - 1) (n - 2) + k) ≤ N_binom D (n - 2) + a0 := by
    by_cases hb0 : b0 ≤ 0
    · exact Or.inl hb0
    · right
      have hb_pos : 0 < b0 := by omega
      set k := evalFun P (D - 1) - N_binom (D - 1) (n - 2)
      have hk1 : 1 ≤ k := by dsimp only [k, b0, signedOffset] at hb_pos ⊢; omega
      have hbk : b0 = (k : ℤ) := by dsimp only [k, b0, signedOffset] at hb_pos ⊢; omega
      have hk_eq : evalFun P (D - 1) = N_binom (D - 1) (n - 2) + k := by omega
      have h1 := Phi_evalFun_le_succ (D := D) (j := D - 1) (by omega) (by omega) hP_valid
      rw [show D - 1 + 1 = D by omega, hk_eq, ha_eq] at h1
      exact ⟨k, hk1, hbk, h1⟩
  rcases lt_or_ge D 8 with hD7 | hD8
  · have hs := small_D_alpha_beta hD4 (by omega) hnD hE ha_phi hb_phi
    exact ⟨hs.1.1, hs.1.2.1, hs.1.2.2, hs.2⟩
  · have hl := large_D_alpha_beta hD8 hnD hE ha_phi hb_phi
    have hmono := N_binom_mono 2 (by omega : D - 2 ≤ D)
    have hsymm : N_binom (D - 1) 3 = N_binom 2 D := by
      rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega)]
      rw [show 3 + (D - 1) - 1 = D + 1 by omega, show D + 2 - 1 = D + 1 by omega]
      rw [← Nat.choose_symm (by omega : 2 ≤ D + 1), show D + 1 - 2 = D - 1 by omega]
    refine ⟨by omega, by omega, ?_, Or.inl hl.2.2⟩
    omega

private theorem extendCoord_mono_fun {f₁ f₂ : ℕ → ℕ} (h : ∀ i, f₂ i ≤ f₁ i) (g i : ℕ) :
    extendCoord f₂ g i ≤ extendCoord f₁ g i := by
  induction i with
  | zero => simp [extendCoord]
  | succ i ih =>
    simp only [extendCoord]
    split_ifs
    · exact h (i + 1)
    · exact Nat.add_le_add (h (i + 1)) ih

private theorem le_extendCoord_self {f : ℕ → ℕ} (hf0 : f 0 = 1) (g i : ℕ) :
    f i ≤ extendCoord f g i := by
  cases i with
  | zero => simp [extendCoord, hf0]
  | succ i =>
    simp only [extendCoord]
    split_ifs <;> omega

private theorem foldl_extendCoord_mono_init {f₁ f₂ : ℕ → ℕ} (h : ∀ i, f₂ i ≤ f₁ i)
    (v : EntryWord) (i : ℕ) :
    v.foldl extendCoord f₂ i ≤ v.foldl extendCoord f₁ i := by
  induction v generalizing f₁ f₂ with
  | nil => exact h i
  | cons g gs ih =>
    exact ih (fun k => extendCoord_mono_fun h g k)

private theorem evalFun_append_le_right (u v : EntryWord) (i : ℕ) :
    evalFun u i ≤ evalFun (u ++ v) i := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v g ih =>
    rw [← List.append_assoc, evalFun_append_singleton]
    exact ih.trans (le_extendCoord_self (evalFun_zero _) g i)

private theorem evalFun_filter_le_self (p : ℕ → Bool) (w : EntryWord) (i : ℕ) :
    evalFun (w.filter p) i ≤ evalFun w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp
  | append_singleton w g ih =>
    rw [List.filter_append]
    by_cases hpg : p g = true
    · have hfg : [g].filter p = [g] := by simp [hpg]
      rw [hfg, evalFun_append_singleton, evalFun_append_singleton]
      exact extendCoord_mono_fun ih g i
    · have hpg' : p g = false := Bool.eq_false_iff.mpr hpg
      have hfg : [g].filter p = [] := by simp [hpg']
      rw [hfg, List.append_nil, evalFun_append_singleton]
      exact (ih i).trans (le_extendCoord_self (evalFun_zero _) g i)

private theorem evalFun_sublist {u w : EntryWord} (h : List.Sublist u w) (i : ℕ) :
    evalFun u i ≤ evalFun w i := by
  suffices hgen : ∀ (f₁ f₂ : ℕ → ℕ), f₁ 0 = 1 → f₂ 0 = 1 → (∀ k, f₂ k ≤ f₁ k) →
      ∀ {u w : EntryWord}, List.Sublist u w → ∀ k,
        u.foldl extendCoord f₂ k ≤ w.foldl extendCoord f₁ k by
    exact hgen _ _ rfl rfl (fun _ => le_rfl) h i
  intro f₁ f₂ hf1 hf2 hle u w hsub
  induction hsub generalizing f₁ f₂ with
  | slnil => exact fun k => hle k
  | cons a _ ih =>
    intro k
    exact ih (extendCoord f₁ a) f₂ (by simp [extendCoord]) hf2
      (fun j => (hle j).trans (le_extendCoord_self hf1 a j)) k
  | cons₂ a _ ih =>
    intro k
    exact ih (extendCoord f₁ a) (extendCoord f₂ a) (by simp [extendCoord])
      (by simp [extendCoord]) (fun j => extendCoord_mono_fun hle a j) k

private theorem extendCoord_le_one (f : ℕ → ℕ) (g i : ℕ) :
    extendCoord f g i ≤ extendCoord f 1 i := by
  induction i with
  | zero => simp [extendCoord]
  | succ i ih =>
    simp only [extendCoord]
    split_ifs with h1 h2
    · exact le_rfl
    · exact Nat.le_add_right _ _
    · omega
    · exact Nat.add_le_add_left ih _

private theorem one_le_extendCoord_one (f : ℕ → ℕ) (i : ℕ) :
    1 ≤ extendCoord f 1 i := by
  induction i with
  | zero => simp [extendCoord]
  | succ i ih =>
    have h1 : ¬ i + 1 < 1 := by omega
    simp only [extendCoord, h1, ↓reduceIte]
    omega

private theorem extendCoord_lt_one {f : ℕ → ℕ} {g : ℕ} (hg : 2 ≤ g)
    {i : ℕ} (hi : 1 ≤ i) :
    extendCoord f g i < extendCoord f 1 i := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h1g : (1 : ℕ) < g := by omega
    have h11 : ¬ (1 : ℕ) < 1 := by omega
    simp only [extendCoord, h1g, h11, ↓reduceIte]
    omega
  | succ i hi ih =>
    have h11 : ¬ i + 1 < 1 := by omega
    simp only [extendCoord, h11, ↓reduceIte]
    by_cases h1g : i + 1 < g
    · rw [if_pos h1g]
      have hpos := one_le_extendCoord_one f i
      omega
    · rw [if_neg h1g]
      omega

private theorem foldl_extendCoord_ones_lt {u : EntryWord} (hu : ∀ x ∈ u, 1 ≤ x)
    {f₁ f₂ : ℕ → ℕ} (_hf1 : f₁ 0 = 1) (_hf2 : f₂ 0 = 1) (hle : ∀ i, f₂ i ≤ f₁ i) :
    (∀ i, u.foldl extendCoord f₂ i ≤ (List.replicate u.length 1).foldl extendCoord f₁ i) ∧
      (((∀ i, 1 ≤ i → f₂ i < f₁ i) ∨ ∃ g ∈ u, 2 ≤ g) →
        ∀ i, 1 ≤ i →
          u.foldl extendCoord f₂ i < (List.replicate u.length 1).foldl extendCoord f₁ i) := by
  induction u generalizing f₁ f₂ with
  | nil =>
    refine ⟨fun i => hle i, fun h i hi => ?_⟩
    rcases h with hlt | ⟨_, hmem, _⟩
    · exact hlt i hi
    · cases hmem
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy => hu y (List.mem_cons_of_mem _ hy)
    have hf1' : extendCoord f₁ 1 0 = 1 := by simp [extendCoord]
    have hf2' : extendCoord f₂ x 0 = 1 := by simp [extendCoord]
    have hle' : ∀ i, extendCoord f₂ x i ≤ extendCoord f₁ 1 i := fun i =>
      (extendCoord_le_one f₂ x i).trans (extendCoord_mono_fun hle 1 i)
    have ih' := ih hxs hf1' hf2' hle'
    refine ⟨fun i => by simpa [List.replicate_succ] using ih'.1 i, fun h i hi => ?_⟩
    simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
    refine ih'.2 ?_ i hi
    rcases h with hlt | ⟨g, hg, hg2⟩
    · left
      intro j hj
      have h2 : ∀ m, 1 ≤ m → extendCoord f₂ 1 m < extendCoord f₁ 1 m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have h10 : ¬ (1 : ℕ) < 1 := by omega
          simp only [extendCoord, h10, ↓reduceIte]
          exact Nat.add_lt_add_right (hlt 1 le_rfl) 1
        | succ m hm1 ihm =>
          have h1m : ¬ m + 1 < 1 := by omega
          simp only [extendCoord, h1m, ↓reduceIte]
          exact Nat.add_lt_add (hlt (m + 1) (by omega)) ihm
      exact (extendCoord_le_one f₂ x j).trans_lt (h2 j hj)
    · rcases List.mem_cons.mp hg with rfl | hmem
      · left
        intro j hj
        exact (extendCoord_lt_one hg2 hj).trans_le (extendCoord_mono_fun hle 1 j)
      · right
        exact ⟨g, hmem, hg2⟩

private theorem eq_replicate_one_of_evalFun_eq {d k : ℕ} (hd : 1 ≤ d) (_hk : 1 ≤ k)
    {u : EntryWord} (hu : ValidWord d u) (hev : evalFun u d = N_binom d k)
    (hlen : u.length ≤ k) :
    u = List.replicate k 1 := by
  have hu1 : ∀ x ∈ u, 1 ≤ x := fun x hx => (hu.2 x hx).1
  let f₀ : ℕ → ℕ := fun i => if i = 0 then 1 else 0
  have h1 := foldl_extendCoord_ones_lt hu1 (f₁ := f₀) (f₂ := f₀) rfl rfl (fun _ => le_rfl)
  have hle_u : evalFun u d ≤ evalFun (List.replicate u.length 1) d := h1.1 d
  have hle_N : evalFun u d ≤ N_binom d u.length := by
    rw [← evalFun_replicate_one u.length d hd]
    exact hle_u
  have hlen_ge : k ≤ u.length := by
    by_contra hlt
    have hlt' : u.length < k := by omega
    have hs := N_binom_strictMono hd hlt'
    omega
  have hlen_eq : u.length = k := le_antisymm hlen hlen_ge
  refine List.eq_replicate_iff.mpr ⟨hlen_eq, fun g hg => ?_⟩
  by_contra hne
  have hg2 : 2 ≤ g := by
    have := hu1 g hg
    omega
  have hlt_u : evalFun u d < evalFun (List.replicate u.length 1) d :=
    h1.2 (Or.inr ⟨g, hg, hg2⟩) d hd
  rw [evalFun_replicate_one u.length d hd, hlen_eq] at hlt_u
  omega

private theorem evalFun_1_Dm1_eq {D : ℕ} (hD4 : 4 ≤ D) :
    ∀ q : EntryWord, (∀ g ∈ q, g = 1 ∨ g = D - 1) →
      (∀ i, 1 ≤ i → i < D - 1 → evalFun q i = N_binom i (q.count 1)) := by
  intro q hq
  induction q using List.reverseRecOn with
  | nil =>
    intro i hi _
    simp [evalFun_nil, Nat.ne_of_gt hi]
  | append_singleton q g ih =>
    have hq' : ∀ x ∈ q, x = 1 ∨ x = D - 1 := fun x hx => hq x (by simp [hx])
    have hg : g = 1 ∨ g = D - 1 := hq g (by simp)
    have ih' := ih hq'
    rcases hg with rfl | hgD
    · have hcn : (q ++ [1]).count 1 = q.count 1 + 1 := by simp
      intro i hi1 hiD
      rw [hcn]
      induction i, hi1 using Nat.le_induction with
      | base =>
        rw [evalFun_succ, if_neg (by omega), evalFun_zero]
        rcases Nat.eq_zero_or_pos (q.count 1) with hq0 | hqpos
        · have h1 := ih' 1 le_rfl (by omega)
          rw [hq0, N_binom_zero_right] at h1
          simp [h1, hq0]
        · have h1 := ih' 1 le_rfl (by omega)
          simp [h1, N_binom_one_left]
      | succ i hi1' ihi =>
        have hi_lt : i < D - 1 := by omega
        have hstep := N_binom_succ_n (j := i) (n := q.count 1) hi1'
        rw [evalFun_succ, if_neg (by omega), ih' (i + 1) (by omega) hiD,
          ihi hi_lt, hstep, Nat.add_comm]
    · have hcn : (q ++ [g]).count 1 = q.count 1 := by
        have hc : ([g] : EntryWord).count 1 = 0 := List.count_eq_zero.mpr (by simp; omega)
        rw [List.count_append, hc, Nat.add_zero]
      intro i hi1 hiD
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [hcn, evalFun_succ, if_pos (by omega)]
      exact ih' (m + 1) hi1 hiD

private theorem evalFun_1_Dm1_shift {D : ℕ} (hD4 : 4 ≤ D)
    {A B : EntryWord} (hA : ∀ g ∈ A, g = 1 ∨ g = D - 1)
    (hB : ∀ g ∈ B, g = 1 ∨ g = D - 1) (_hA_pos : 1 ≤ A.count 1) :
    evalFun (A ++ [D - 1] ++ B) (D - 1) =
      evalFun (A ++ B) (D - 1) + N_binom (D - 2) (A.count 1) := by
  have hlt : ∀ i, i < D - 1 → evalFun (A ++ [D - 1]) i = evalFun A i := by
    intro i hi
    cases i with
    | zero => simp [evalFun_zero]
    | succ i => rw [evalFun_succ, if_pos (by omega)]
  have hD_top : evalFun (A ++ [D - 1]) (D - 1) =
      evalFun A (D - 1) + N_binom (D - 2) (A.count 1) := by
    rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 2 + 1 = D - 1 by omega, hlt (D - 2) (by omega),
      evalFun_1_Dm1_eq hD4 A hA (D - 2) (by omega) (by omega)]
  have h_le : evalFun A (D - 1 + 1) ≤ evalFun (A ++ [D - 1]) (D - 1 + 1) :=
    evalFun_append_le_right A [D - 1] (D - 1 + 1)
  have h_sh := evalFun_shift_append (by omega : 1 ≤ D - 1) (N_binom (D - 2) (A.count 1))
    (evalFun (A ++ [D - 1]) (D - 1 + 1) - evalFun A (D - 1 + 1))
    hlt hD_top (by omega)
    B (fun g hg => by rcases hB g hg with rfl | hgD <;> omega)
  exact h_sh.2.1

private theorem evalFun_filter_Dm2_prefix {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    {w : EntryWord} (hc : Cheap D n w) :
    let P := w.take (w.length - 2)
    (P.filter (· ≤ D - 2)) = List.replicate (n - 2) 1 := by
  have hbounds := cheap_alpha_beta_bounds hD4 hnD hc
  have hD2 := cheap_prefix_D2_exact hD4 hnD w hc
  have hlen : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two (by omega) (by omega) hc.1 hc.2.1
  set P := w.take (w.length - 2)
  have hP_valid : ValidWord D P := validWord_take hc.1 (by omega)
  set u := P.filter (· ≤ D - 2)
  have hu_valid : ValidWord (D - 2) u := validWord_filter_le hP_valid (by omega)
  have hu_eval : evalFun u (D - 2) = N_binom (D - 2) (n - 2) := by
    rw [evalFun_filter_le P (D - 2) (D - 2) le_rfl]
    exact hD2
  have hu_len : u.length ≤ n - 2 := by
    by_contra hgt
    have hgt' : n - 2 < u.length := by omega
    have hov := oversized_prefix_ambient (D := D) (j := D - 2) (k := n - 2)
      (by omega) (by omega) (by omega) hP_valid hgt'
      (by rw [hD_eq_evalFun (by omega : 1 ≤ D - 2), hD2])
    have hlt_b := hbounds.1
    dsimp only [signedOffset] at hlt_b
    rw [show D - 2 + 1 = D - 1 by omega] at hov
    omega
  exact eq_replicate_one_of_evalFun_eq (by omega) (by omega) hu_valid hu_eval hu_len

private theorem count_one_filter_le_eq (k : ℕ) (hk : 1 ≤ k) (l : EntryWord) :
    (l.filter (· ≤ k)).count 1 = l.count 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 1
    · subst hx
      have hd : decide (1 ≤ k) = true := decide_eq_true hk
      simp [hd, ih]
    · by_cases hxk : x ≤ k
      · simp [decide_eq_true hxk, List.count_cons, beq_false_of_ne hx, ih]
      · simp [decide_eq_false hxk, List.count_cons, beq_false_of_ne hx, ih]

private theorem list_filter_Dm1_Dm2 (D : ℕ) (hD2 : 2 ≤ D) (l : EntryWord) :
    (l.filter (· ≤ D - 1)).filter (· ≤ D - 2) = l.filter (· ≤ D - 2) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h1 : x ≤ D - 2
    · have h2 : x ≤ D - 1 := by omega
      simp [decide_eq_true h1, decide_eq_true h2, ih]
    · by_cases h2 : x ≤ D - 1
      · simp [decide_eq_false h1, decide_eq_true h2, ih]
      · simp [decide_eq_false h1, decide_eq_false h2, ih]

private theorem list_split_at_mem (a : ℕ) :
    ∀ l : EntryWord, a ∈ l → ∃ u v : EntryWord, l = u ++ [a] ++ v := by
  intro l h
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · exact ⟨[], ys, rfl⟩
    · obtain ⟨u, v, huv⟩ := ih hy
      exact ⟨y :: u, v, by rw [huv]; rfl⟩

/-- **Prefix Structure Theorem:** Every competitive word `w` (`4 ≤ D ≤ n`) has
prefix `P = w_{\le |w|-2}` of restricted shape `1 Z 1 D^q 1^{n - 4}` (`Z ∈ {D - 1, D}^*`). -/
theorem cheap_prefix_shape {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    {w : EntryWord} (hc : Cheap D n w) :
    PrefixShape D n (w.take (w.length - 2)) := by
  have hbounds := cheap_alpha_beta_bounds hD4 hnD hc
  have hfilt := evalFun_filter_Dm2_prefix hD4 hnD hc
  have hlen : n + 1 ≤ w.length := length_ge_succ_of_N_sub_two (by omega) (by omega) hc.1 hc.2.1
  set P := w.take (w.length - 2)
  have hP_valid : ValidWord D P := validWord_take hc.1 (by omega)
  have hP_mem : ∀ g ∈ P, g = 1 ∨ g = D - 1 ∨ g = D := by
    intro g hg
    by_cases hg2 : g ≤ D - 2
    · have hmem : g ∈ P.filter (· ≤ D - 2) := List.mem_filter.mpr ⟨hg, by simpa using hg2⟩
      rw [hfilt] at hmem
      exact Or.inl (List.eq_of_mem_replicate hmem)
    · have h1D := hP_valid.2 g hg
      omega
  have hP_c1 : P.count 1 = n - 2 := by
    rw [← count_one_filter_le_eq (D - 2) (by omega) P, hfilt, List.count_replicate]
    simp
  have hDm1_bound : ∀ A B, P = A ++ [D - 1] ++ B → A.count 1 ≤ 1 := by
    intro A B hP_eq
    by_contra h2
    have hA2 : 2 ≤ A.count 1 := by omega
    set q := P.filter (· ≤ D - 1)
    set A' := A.filter (· ≤ D - 1)
    set B' := B.filter (· ≤ D - 1)
    have hq_eq : q = A' ++ [D - 1] ++ B' := by
      dsimp only [q, A', B']
      rw [hP_eq, List.filter_append, List.filter_append]
      have hf : [D - 1].filter (· ≤ D - 1) = [D - 1] := by simp
      rw [hf]
    have hA'_mem : ∀ g ∈ A', g = 1 ∨ g = D - 1 := by
      intro g hg
      have hgP : g ∈ P := by rw [hP_eq]; simp [(List.mem_filter.mp hg).1]
      rcases hP_mem g hgP with h1 | hdm1 | hd
      · exact Or.inl h1
      · exact Or.inr hdm1
      · have := List.mem_filter.mp hg
        simp at this
        omega
    have hB'_mem : ∀ g ∈ B', g = 1 ∨ g = D - 1 := by
      intro g hg
      have hgP : g ∈ P := by rw [hP_eq]; simp [(List.mem_filter.mp hg).1]
      rcases hP_mem g hgP with h1 | hdm1 | hd
      · exact Or.inl h1
      · exact Or.inr hdm1
      · have := List.mem_filter.mp hg
        simp at this
        omega
    have hA'_c1 : A'.count 1 = A.count 1 := count_one_filter_le_eq (D - 1) (by omega) A
    have hsh : evalFun q (D - 1) =
        evalFun (A' ++ B') (D - 1) + N_binom (D - 2) (A'.count 1) := by
      rw [hq_eq]
      exact evalFun_1_Dm1_shift hD4 hA'_mem hB'_mem (by omega)
    have hfilt_eq : (A' ++ B').filter (· ≤ D - 2) = List.replicate (n - 2) 1 := by
      have hsub : P.filter (· ≤ D - 2) = (A' ++ B').filter (· ≤ D - 2) := by
        rw [hP_eq, List.filter_append, List.filter_append, List.filter_append]
        have hf : [D - 1].filter (· ≤ D - 2) = [] := by simp; omega
        rw [hf, List.append_nil]
        dsimp only [A', B']
        rw [list_filter_Dm1_Dm2 D (by omega), list_filter_Dm1_Dm2 D (by omega)]
      rw [← hsub]
      exact hfilt
    have hAB_ge : N_binom (D - 1) (n - 2) ≤ evalFun (A' ++ B') (D - 1) := by
      have h1 := evalFun_filter_le_self (· ≤ D - 2) (A' ++ B') (D - 1)
      rw [hfilt_eq, evalFun_replicate_one (n - 2) (D - 1) (by omega)] at h1
      exact h1
    have hN2 : D - 1 ≤ N_binom (D - 2) (A'.count 1) := by
      have hm := N_binom_mono (D - 2) (by omega : 2 ≤ A'.count 1)
      have h2 : N_binom (D - 2) 2 = D - 1 := by
        rw [N_binom_eq_choose (by omega), show 2 + (D - 2) - 1 = D - 1 by omega,
          ← Nat.choose_symm (by omega : D - 2 ≤ D - 1),
          show D - 1 - (D - 2) = 1 by omega, Nat.choose_one_right]
      omega
    have hq_eval : evalFun q (D - 1) = evalFun P (D - 1) :=
      evalFun_filter_le P (D - 1) (D - 1) le_rfl
    have hb_lt := hbounds.2.1
    dsimp only [signedOffset] at hb_lt
    omega
  have hD_bound : ∀ A B, P = A ++ [D] ++ B → A.count 1 ≤ 2 := by
    intro A B hP_eq
    by_contra h3
    have hA3 : 3 ≤ A.count 1 := by omega
    have h_lt : ∀ i, i < D → evalFun (A ++ [D]) i = evalFun A i := by
      intro i hi
      cases i with
      | zero => simp [evalFun_zero]
      | succ i => rw [evalFun_succ, if_pos (by omega)]
    have h_D : evalFun (A ++ [D]) D = evalFun A D + evalFun A (D - 1) := by
      rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
        show D - 1 + 1 = D by omega, h_lt (D - 1) (by omega), Nat.add_comm]
    have hB_le : ∀ g ∈ B, g ≤ D := fun g hg =>
      (hP_valid.2 g (by rw [hP_eq]; simp [hg])).2
    have hle_D1 : evalFun A (D + 1) ≤ evalFun (A ++ [D]) (D + 1) :=
      evalFun_append_le_right A [D] (D + 1)
    have h_sh := evalFun_shift_append (by omega : 1 ≤ D) (evalFun A (D - 1))
      (evalFun (A ++ [D]) (D + 1) - evalFun A (D + 1)) h_lt h_D (by omega) B hB_le
    rw [← hP_eq] at h_sh
    have hAB_filt : (A ++ B).filter (· ≤ D - 2) = List.replicate (n - 2) 1 := by
      have hsub : P.filter (· ≤ D - 2) = (A ++ B).filter (· ≤ D - 2) := by
        rw [hP_eq, List.filter_append, List.filter_append, List.filter_append]
        have hf : [D].filter (· ≤ D - 2) = [] := by simp; omega
        rw [hf, List.append_nil]
      rw [← hsub]
      exact hfilt
    have hAB_ge : N_binom D (n - 2) ≤ evalFun (A ++ B) D := by
      have h1 := evalFun_filter_le_self (· ≤ D - 2) (A ++ B) D
      rw [hAB_filt, evalFun_replicate_one (n - 2) D (by omega)] at h1
      exact h1
    have hA_filt : A.filter (· ≤ D - 2) = List.replicate (A.count 1) 1 := by
      have hAmem : ∀ g ∈ A, g = 1 ∨ g = D - 1 ∨ g = D :=
        fun g hg => hP_mem g (by rw [hP_eq]; simp [hg])
      have hl : ∀ g ∈ A.filter (· ≤ D - 2), g = 1 := fun g hg => by
        have hg' := List.mem_filter.mp hg
        rcases hAmem g hg'.1 with rfl | hdm1 | hd
        · rfl
        · simp at hg'; omega
        · simp at hg'; omega
      have hlen : (A.filter (· ≤ D - 2)).length = A.count 1 := by
        calc (A.filter (· ≤ D - 2)).length
            = (A.filter (· ≤ D - 2)).count 1 := by
              rw [List.eq_replicate_iff.mpr ⟨rfl, hl⟩, List.count_replicate]
              simp
          _ = A.count 1 := count_one_filter_le_eq (D - 2) (by omega) A
      exact List.eq_replicate_iff.mpr ⟨hlen, hl⟩
    have hA_ge : N_binom (D - 1) 3 ≤ evalFun A (D - 1) := by
      have h1 := evalFun_filter_le_self (· ≤ D - 2) A (D - 1)
      rw [hA_filt, evalFun_replicate_one (A.count 1) (D - 1) (by omega)] at h1
      exact (N_binom_mono (D - 1) hA3).trans h1
    have ha_lt := hbounds.2.2.1
    omega
  have hP_head : P.head? = some 1 := hP_valid.1
  rcases hP_cons : P with _ | ⟨p0, P1⟩
  · rw [hP_cons] at hP_head; simp at hP_head
  · rw [hP_cons] at hP_head hP_c1 hP_mem hDm1_bound hD_bound
    simp only [List.head?_cons, Option.some.injEq] at hP_head
    subst p0
    have hsplit1 : ∀ l : EntryWord, 1 ∈ l →
        ∃ a b : EntryWord, (∀ x ∈ a, x ≠ 1) ∧ l = a ++ [1] ++ b := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons y ys ih =>
        by_cases hy : y = 1
        · subst hy; exact ⟨[], ys, by simp, rfl⟩
        · have hmem : 1 ∈ ys := by
            rcases List.mem_cons.mp hl with rfl | h'
            · exact absurd rfl hy
            · exact h'
          obtain ⟨a, b, ha, hys⟩ := ih hmem
          refine ⟨y :: a, b, ?_, by rw [hys]; rfl⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hy
          · exact ha x hx'
    have hP1_c1 : P1.count 1 = n - 3 := by
      rw [List.count_cons, beq_self_eq_true] at hP_c1
      simp only [↓reduceIte] at hP_c1
      omega
    have h1_P1 : 1 ∈ P1 := List.count_pos_iff.mp (by omega : 0 < P1.count 1)
    obtain ⟨z, P2, hz_ne1, hP1_eq⟩ := hsplit1 P1 h1_P1
    have hz_mem : ∀ g ∈ z, g = D - 1 ∨ g = D := by
      intro g hg
      have hgP : g ∈ 1 :: P1 := List.mem_cons_of_mem _ (by rw [hP1_eq]; simp [hg])
      rcases hP_mem g hgP with h1 | hdm1 | hd
      · exact absurd h1 (hz_ne1 g hg)
      · exact Or.inl hdm1
      · exact Or.inr hd
    have hP2_no_Dm1 : ∀ g ∈ P2, g ≠ D - 1 := by
      intro g hg hge
      rw [hge] at hg
      obtain ⟨u, v, huv⟩ := list_split_at_mem (D - 1) P2 hg
      have hP_eq : 1 :: P1 = ([1] ++ z ++ [1] ++ u) ++ [D - 1] ++ v := by
        rw [hP1_eq, huv]
        simp [List.append_assoc]
      have hcb := hDm1_bound ([1] ++ z ++ [1] ++ u) v hP_eq
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
        ↓reduceIte] at hcb
      omega
    have hsplitD : ∀ l : EntryWord,
        ∃ q : ℕ, ∃ b : EntryWord, (b = [] ∨ ∃ h t, b = h :: t ∧ h ≠ D) ∧
          l = List.replicate q D ++ b := by
      intro l
      induction l with
      | nil => exact ⟨0, [], Or.inl rfl, rfl⟩
      | cons y ys ih =>
        by_cases hy : y = D
        · obtain ⟨q, b, hb, hys⟩ := ih
          exact ⟨q + 1, b, hb, by rw [hy, List.replicate_succ, hys]; rfl⟩
        · exact ⟨0, y :: ys, Or.inr ⟨y, ys, rfl, hy⟩, rfl⟩
    obtain ⟨q, P3, hP3_hd, hP2_eq⟩ := hsplitD P2
    have hP3_all1 : ∀ g ∈ P3, g = 1 := by
      have hP2_mem : ∀ g ∈ P2, g = 1 ∨ g = D := by
        intro g hg
        have hgP : g ∈ 1 :: P1 := List.mem_cons_of_mem _ (by rw [hP1_eq]; simp [hg])
        rcases hP_mem g hgP with h1 | hdm1 | hd
        · exact Or.inl h1
        · exact absurd hdm1 (hP2_no_Dm1 g hg)
        · exact Or.inr hd
      rcases hP3_hd with rfl | ⟨h, t, hP3_eq, hhD⟩
      · intro _ hg; cases hg
      · have hh1 : h = 1 := by
          have hhP2 : h ∈ P2 := by rw [hP2_eq, hP3_eq]; simp
          rcases hP2_mem h hhP2 with h1 | hd
          · exact h1
          · exact absurd hd hhD
        rw [hP3_eq, hh1] at hP2_eq ⊢
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hgt
        · rfl
        · have hgP2 : g ∈ P2 := by rw [hP2_eq]; simp [hgt]
          rcases hP2_mem g hgP2 with h1 | hd
          · exact h1
          · exfalso
            rw [hd] at hgt
            obtain ⟨u, v, huv⟩ := list_split_at_mem D t hgt
            have hP_eq : 1 :: P1 =
                ([1] ++ z ++ [1] ++ List.replicate q D ++ [1] ++ u) ++ [D] ++ v := by
              rw [hP1_eq, hP2_eq, huv]
              simp [List.append_assoc]
            have hcb := hD_bound ([1] ++ z ++ [1] ++ List.replicate q D ++ [1] ++ u) v hP_eq
            simp only [List.count_append, List.count_cons, List.count_nil,
              beq_self_eq_true, ↓reduceIte] at hcb
            omega
    have hP3_rep : P3 = List.replicate P3.length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, hP3_all1⟩
    have hP3_len : P3.length = n - 4 := by
      have hc_P2 : P2.count 1 = n - 4 := by
        have hc1 : P1.count 1 = z.count 1 + 1 + P2.count 1 := by
          rw [hP1_eq]
          simp [List.count_append]
          omega
        have hzc : z.count 1 = 0 := List.count_eq_zero.mpr fun h => hz_ne1 1 h rfl
        omega
      have hc_P2' : P2.count 1 = P3.count 1 := by
        rw [hP2_eq, List.count_append, List.count_replicate]
        simp [Nat.ne_of_gt (by omega : 1 < D)]
      have hc_P3 : P3.count 1 = P3.length := by
        conv_lhs => rw [hP3_rep]
        simp
      omega
    refine ⟨z, q, hz_mem, ?_⟩
    rw [← List.singleton_append]
    rw [hP1_eq, hP2_eq, hP3_rep, hP3_len]
    simp only [List.append_assoc]

/-! ### Section 4: Mixed-Prefix `R_{D,n,t}` Gap, Pure-`D` Excess, and Suffix Cases -/

private theorem K_binom_one_r (a : ℕ) : OpenProb1Bridge.K_binom a 1 = 1 := by
  cases a <;> simp [OpenProb1Bridge.K_binom]

private theorem K_binom_two_r {a : ℕ} (ha : 1 ≤ a) :
    OpenProb1Bridge.K_binom a 2 = a + 1 := by
  rw [OpenProb1Bridge.K_binom_eq_N_binom ha, N_binom_eq_choose ha,
    show 2 + a - 1 = a + 1 by omega, ← Nat.choose_symm (by omega : a ≤ a + 1),
    Nat.add_sub_cancel_left, Nat.choose_one_right]

private theorem evalFun_ones_2_1 {k d : ℕ} (hd : 2 ≤ d) :
    evalFun (List.replicate k 1 ++ [2, 1]) d + d = N_binom d (k + 2) := by
  have h := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate k 1) (g := 2) (by omega) 1 (d := d) hd
  rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, evalFun_zero, Nat.one_mul, K_binom_two_r (by omega)] at h
  have hrep : List.replicate k 1 ++ List.replicate (1 + 1) 1 = List.replicate (k + 2) 1 := by
    rw [← List.replicate_add]
  rw [hrep, evalFun_replicate_one (k + 2) d (by omega), show d - 1 + 1 = d by omega] at h
  simpa [List.append_assoc] using h

private theorem evalFun_ones_1_3 {k d : ℕ} (hd : 3 ≤ d) :
    evalFun (List.replicate k 1 ++ [1, 3]) d + (k + 2) = N_binom d (k + 2) := by
  have h := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate (k + 1) 1) (g := 3) (by omega) 0 (d := d) hd
  rw [show (3 : ℕ) - 1 = 2 by rfl, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
    evalFun_zero, evalFun_replicate_one (k + 1) 1 le_rfl, N_binom_one_left,
    K_binom_one_r, K_binom_one_r] at h
  have hrep : List.replicate (k + 1) 1 ++ List.replicate (0 + 1) 1 =
      List.replicate (k + 2) 1 := by
    rw [← List.replicate_add]
  rw [hrep, evalFun_replicate_one (k + 2) d (by omega), List.replicate_succ',
    List.append_assoc] at h
  simp only [List.replicate_zero, List.append_nil, Nat.mul_one] at h
  simpa [Nat.add_assoc, show 1 + (k + 1) = k + 2 by omega] using h

private theorem N_binom_two_right {d : ℕ} (hd : 1 ≤ d) : N_binom d 2 = d + 1 := by
  rw [N_binom_eq_choose hd, show 2 + d - 1 = d + 1 by omega,
    ← Nat.choose_symm (by omega : d ≤ d + 1), show d + 1 - d = 1 by omega,
    Nat.choose_one_right]

private theorem evalFun_ones_2 {k d : ℕ} (hd : 2 ≤ d) :
    evalFun (List.replicate k 1 ++ [2]) d + 1 = N_binom d (k + 1) := by
  have hb := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate k 1) (g := 2) (by omega) 0 (d := d) hd
  rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, evalFun_zero, K_binom_one_r, Nat.one_mul] at hb
  have hrep : List.replicate k 1 ++ List.replicate (0 + 1) 1 =
      List.replicate (k + 1) 1 := by
    rw [← List.replicate_add]
  rw [hrep, evalFun_replicate_one (k + 1) d (by omega)] at hb
  simp only [List.replicate_zero, List.append_nil] at hb
  exact hb

private theorem evalFun_ones_1_2 {k d : ℕ} (hd : 2 ≤ d) :
    evalFun (List.replicate k 1 ++ [1, 2]) d + 1 = N_binom d (k + 2) := by
  have hb := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate (k + 1) 1) (g := 2) (by omega) 0 (d := d) hd
  rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, evalFun_zero, K_binom_one_r, Nat.one_mul] at hb
  have hrep : List.replicate (k + 1) 1 ++ List.replicate (0 + 1) 1 =
      List.replicate (k + 2) 1 := by
    rw [← List.replicate_add]
  rw [hrep, evalFun_replicate_one (k + 2) d (by omega), List.replicate_succ'] at hb
  simp only [List.replicate_zero, List.append_nil, List.append_assoc] at hb
  exact hb

private theorem evalFun_ones_2_2 {k d : ℕ} (hd : 2 ≤ d) :
    evalFun (List.replicate k 1 ++ [2, 2]) d + (d + 1) = N_binom d (k + 2) := by
  have h1 := evalFun_ones_2_1 (k := k) (d := d) hd
  have h2 := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate k 1 ++ [2]) (g := 2) (by omega) 0 (d := d) hd
  rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, evalFun_zero, K_binom_one_r, Nat.one_mul,
    show List.replicate (0 + 1) 1 = [1] by rfl] at h2
  simp only [List.replicate_zero, List.append_nil, List.append_assoc,
    List.singleton_append] at h2 ⊢
  omega

private theorem evalFun_ones_2_3 {k d : ℕ} (hd : 3 ≤ d) :
    evalFun (List.replicate k 1 ++ [2, 3]) d + (d + k + 1) = N_binom d (k + 2) := by
  have h1 := evalFun_ones_2_1 (k := k) (d := d) (by omega)
  have h2 := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate k 1 ++ [2]) (g := 3) (by omega) 0 (d := d) hd
  rw [show (3 : ℕ) - 1 = 2 by rfl, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
    evalFun_zero, K_binom_one_r, K_binom_one_r,
    show List.replicate (0 + 1) 1 = [1] by rfl] at h2
  simp only [Nat.mul_one] at h2
  have hev1 : evalFun (List.replicate k 1 ++ [2]) 1 = k := by
    rw [evalFun_succ, if_pos (by omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [evalFun_nil]
    · rw [evalFun_replicate_one k 1 le_rfl, N_binom_one_left]
  rw [hev1] at h2
  simp only [List.replicate_zero, List.append_nil, List.append_assoc,
    List.singleton_append] at h2 ⊢
  omega

private theorem evalFun_ones_3_1 {k d : ℕ} (hd : 3 ≤ d) :
    evalFun (List.replicate k 1 ++ [3, 1]) d + (d + k * (d - 1)) = N_binom d (k + 2) := by
  have h := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate k 1) (g := 3) (by omega) 1 (d := d) hd
  rw [show (3 : ℕ) - 1 = 2 by rfl, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
    evalFun_zero, Nat.one_mul, K_binom_two_r (by omega), K_binom_two_r (by omega),
    show d - 1 + 1 = d by omega, show d - 2 + 1 = d - 1 by omega] at h
  have hev1 : evalFun (List.replicate k 1) 1 = k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [evalFun_nil]
    · rw [evalFun_replicate_one k 1 le_rfl, N_binom_one_left]
  have hrep : List.replicate k 1 ++ List.replicate (1 + 1) 1 = List.replicate (k + 2) 1 := by
    rw [← List.replicate_add]
  rw [hev1, hrep, evalFun_replicate_one (k + 2) d (by omega)] at h
  simpa [List.append_assoc] using h

private theorem evalFun_ones_1_4 {k d : ℕ} (hd : 4 ≤ d) :
    evalFun (List.replicate k 1 ++ [1, 4]) d + N_binom 2 (k + 2) = N_binom d (k + 2) := by
  have h := OpenProb1Bridge.evalFun_append_letter_replicate_one
    (List.replicate (k + 1) 1) (g := 4) (by omega) 0 (d := d) hd
  rw [show (4 : ℕ) - 1 = 3 by rfl, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
    evalFun_zero, evalFun_replicate_one (k + 1) 1 le_rfl,
    evalFun_replicate_one (k + 1) 2 (by omega), N_binom_one_left,
    K_binom_one_r, K_binom_one_r, K_binom_one_r] at h
  have hrep : List.replicate (k + 1) 1 ++ List.replicate (0 + 1) 1 =
      List.replicate (k + 2) 1 := by
    rw [← List.replicate_add]
  have hpas := N_binom_succ_n (j := 1) (n := k + 1) le_rfl
  rw [show (1 : ℕ) + 1 = 2 by rfl, show k + 1 + 1 = k + 2 by omega,
    N_binom_one_left] at hpas
  rw [hrep, evalFun_replicate_one (k + 2) d (by omega), List.replicate_succ'] at h
  simp only [List.replicate_zero, List.append_nil, Nat.mul_one, List.append_assoc,
    List.singleton_append] at h
  omega

private theorem evalFun_shift_append_top {D : ℕ} (hD2 : 2 ≤ D) {p q : EntryWord}
    (r δ : ℕ)
    (h_lt : ∀ i, i < D - 1 → evalFun p i = evalFun q i)
    (h_Dm1 : evalFun p (D - 1) = evalFun q (D - 1) + r)
    (h_D : evalFun p D = evalFun q D + δ)
    (v : EntryWord) (hv : ∀ g ∈ v, 1 ≤ g ∧ g ≤ D) :
    (∀ i, i < D - 1 → evalFun (p ++ v) i = evalFun (q ++ v) i) ∧
    evalFun (p ++ v) (D - 1) = evalFun (q ++ v) (D - 1) + r ∧
    evalFun (p ++ v) D = evalFun (q ++ v) D + δ + r * v.length := by
  induction v using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨h_lt, h_Dm1, h_D⟩
  | append_singleton v g ih =>
    have hv' : ∀ x ∈ v, 1 ≤ x ∧ x ≤ D := fun x hx => hv x (by simp [hx])
    have hg := hv g (by simp)
    obtain ⟨ih_lt, ih_Dm1, ih_D⟩ := ih hv'
    rw [← List.append_assoc, ← List.append_assoc]
    have hlt' : ∀ i, i < D - 1 → evalFun (p ++ v ++ [g]) i = evalFun (q ++ v ++ [g]) i := by
      intro i hi
      induction i with
      | zero => simp [evalFun_zero]
      | succ i ihi =>
        rw [evalFun_succ, evalFun_succ, ih_lt (i + 1) hi, ihi (by omega)]
    have hDm1' : evalFun (p ++ v ++ [g]) (D - 1) = evalFun (q ++ v ++ [g]) (D - 1) + r := by
      rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, evalFun_succ]
      by_cases hgd : D - 2 + 1 < g
      · rw [if_pos hgd, if_pos hgd, show D - 2 + 1 = D - 1 by omega]
        exact ih_Dm1
      · rw [if_neg hgd, if_neg hgd, show D - 2 + 1 = D - 1 by omega,
          hlt' (D - 2) (by omega), ih_Dm1]
        omega
    have hD' : evalFun (p ++ v ++ [g]) D =
        evalFun (q ++ v ++ [g]) D + δ + r * (v ++ [g]).length := by
      rw [show D = (D - 1) + 1 by omega, evalFun_succ, evalFun_succ,
        if_neg (by omega), if_neg (by omega), show D - 1 + 1 = D by omega,
        ih_D, hDm1', List.length_append, List.length_singleton]
      ring
    exact ⟨hlt', hDm1', hD'⟩

private theorem evalFun_shift_append_ones_full {D : ℕ} (hD2 : 2 ≤ D) {p q : EntryWord}
    (r a E : ℕ)
    (h_lt : ∀ i, i < D - 1 → evalFun p i = evalFun q i)
    (h_Dm1 : evalFun p (D - 1) = evalFun q (D - 1) + r)
    (h_D : evalFun p D = evalFun q D + a)
    (h_D1 : evalFun p (D + 1) = evalFun q (D + 1) + E)
    (s : ℕ) :
    (∀ i, i < D - 1 →
      evalFun (p ++ List.replicate s 1) i = evalFun (q ++ List.replicate s 1) i) ∧
    evalFun (p ++ List.replicate s 1) (D - 1) =
      evalFun (q ++ List.replicate s 1) (D - 1) + r ∧
    evalFun (p ++ List.replicate s 1) D =
      evalFun (q ++ List.replicate s 1) D + a + r * s ∧
    evalFun (p ++ List.replicate s 1) (D + 1) =
      evalFun (q ++ List.replicate s 1) (D + 1) + E + s * a + r * N_binom 2 s := by
  induction s with
  | zero =>
    simp only [List.replicate_zero, List.append_nil, Nat.mul_zero, Nat.zero_mul,
      Nat.add_zero, N_binom_zero_right]
    exact ⟨h_lt, h_Dm1, h_D, h_D1⟩
  | succ s ih =>
    obtain ⟨ih_lt, ih_Dm1, ih_D, ih_D1⟩ := ih
    have htop := evalFun_shift_append_top hD2 r a h_lt h_Dm1 h_D
      (List.replicate (s + 1) 1) (fun g hg => by rw [List.eq_of_mem_replicate hg]; omega)
    rw [List.length_replicate] at htop
    refine ⟨htop.1, htop.2.1, htop.2.2, ?_⟩
    rw [List.replicate_succ', ← List.append_assoc, ← List.append_assoc,
      evalFun_succ, evalFun_succ, if_neg (by omega), if_neg (by omega)]
    rw [List.replicate_succ', ← List.append_assoc, ← List.append_assoc] at htop
    rw [ih_D1, htop.2.2]
    have hpas := N_binom_succ_n (j := 1) (n := s) le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hpas
    rw [hpas]
    ring

private theorem evalFun_append_replicate_D {u : EntryWord} (q : ℕ) {D : ℕ}
    (hD_pos : 1 ≤ D) :
    (∀ i, i < D → evalFun (u ++ List.replicate q D) i = evalFun u i) ∧
    evalFun (u ++ List.replicate q D) D = evalFun u D + q * evalFun u (D - 1) ∧
    evalFun (u ++ List.replicate q D) (D + 1) =
      evalFun u (D + 1) + q * evalFun u D + N_binom 2 q * evalFun u (D - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨ih_lt, ih_D, ih_D1⟩ := ih
    rw [List.replicate_succ', ← List.append_assoc]
    have hlt' : ∀ i, i < D → evalFun (u ++ List.replicate q D ++ [D]) i = evalFun u i := by
      intro i hi
      cases i with
      | zero => simp [evalFun_zero, ← ih_lt 0 hi]
      | succ i => rw [evalFun_succ, if_pos (by omega), ih_lt (i + 1) hi]
    have hD' : evalFun (u ++ List.replicate q D ++ [D]) D =
        evalFun u D + (q + 1) * evalFun u (D - 1) := by
      rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
        show D - 1 + 1 = D by omega, ih_D, hlt' (D - 1) (by omega)]
      ring
    have hD1' : evalFun (u ++ List.replicate q D ++ [D]) (D + 1) =
        evalFun u (D + 1) + (q + 1) * evalFun u D + N_binom 2 (q + 1) * evalFun u (D - 1) := by
      rw [evalFun_succ, if_neg (by omega), ih_D1, hD']
      have hpas := N_binom_succ_n (j := 1) (n := q) le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl, N_binom_one_left] at hpas
      rw [hpas]
      ring
    exact ⟨hlt', hD', hD1'⟩

private theorem evalFun_one_z_D_Dm1 {D : ℕ} (hD4 : 4 ≤ D) {z : EntryWord}
    (hz : ∀ g ∈ z, g = D - 1 ∨ g = D) :
    (∀ i, i < D - 1 → evalFun ([1] ++ z) i = 1) ∧
    evalFun ([1] ++ z) (D - 1) = 1 + z.count (D - 1) := by
  induction z using List.reverseRecOn with
  | nil =>
    refine ⟨fun i _ => ?_, ?_⟩
    · cases i with
      | zero => simp [evalFun_zero]
      | succ i =>
        rw [List.append_nil, ← List.replicate_one,
          evalFun_replicate_one 1 (i + 1) (by omega), N_binom_one_right]
    · rw [List.append_nil, ← List.replicate_one,
        evalFun_replicate_one 1 (D - 1) (by omega), N_binom_one_right,
        List.count_nil, Nat.add_zero]
  | append_singleton z g ih =>
    have hz' : ∀ x ∈ z, x = D - 1 ∨ x = D := fun x hx => hz x (by simp [hx])
    obtain ⟨ih_lt, ih_Dm1⟩ := ih hz'
    rw [← List.append_assoc]
    rcases hz g (by simp) with hg | hg
    · rw [hg]
      have hlt' : ∀ i, i < D - 1 → evalFun ([1] ++ z ++ [D - 1]) i = 1 := by
        intro i hi
        cases i with
        | zero => simp [evalFun_zero]
        | succ i => rw [evalFun_succ, if_pos (by omega), ih_lt (i + 1) hi]
      have hDm1' : evalFun ([1] ++ z ++ [D - 1]) (D - 1) =
          1 + (z ++ [D - 1]).count (D - 1) := by
        rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
          show D - 2 + 1 = D - 1 by omega, hlt' (D - 2) (by omega), ih_Dm1,
          List.count_append, List.count_singleton']
        simp [Nat.add_assoc]
      exact ⟨hlt', hDm1'⟩
    · rw [hg]
      have hlt' : ∀ i, i < D - 1 → evalFun ([1] ++ z ++ [D]) i = 1 := by
        intro i hi
        cases i with
        | zero => simp [evalFun_zero]
        | succ i => rw [evalFun_succ, if_pos (by omega), ih_lt (i + 1) hi]
      have hDm1' : evalFun ([1] ++ z ++ [D]) (D - 1) =
          1 + (z ++ [D]).count (D - 1) := by
        have hcd : ([D] : EntryWord).count (D - 1) = 0 :=
          List.count_eq_zero.mpr (by simp; omega)
        rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_pos (by omega),
          show D - 2 + 1 = D - 1 by omega, ih_Dm1, List.count_append, hcd, Nat.add_zero]
      exact ⟨hlt', hDm1'⟩

private theorem evalFun_append_one_after_z {D : ℕ} (hD4 : 4 ≤ D) {z : EntryWord}
    (hz : ∀ g ∈ z, g = D - 1 ∨ g = D) :
    (∀ i, i < D - 1 → evalFun ([1] ++ z ++ [1]) i = evalFun [1, 1] i) ∧
    evalFun ([1] ++ z ++ [1]) (D - 1) = N_binom (D - 1) 2 + z.count (D - 1) := by
  obtain ⟨h_lt, h_Dm1⟩ := evalFun_one_z_D_Dm1 hD4 hz
  have hlt1 : ∀ i, i < D - 1 → evalFun ([1] ++ z ++ [1]) i = evalFun [1, 1] i := by
    intro i hi
    induction i with
    | zero => simp [evalFun_zero]
    | succ i ihi =>
      have h12 : evalFun [1] (i + 1) = 1 := by
        rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
          N_binom_one_right]
      rw [evalFun_succ, if_neg (by omega), h_lt (i + 1) hi, ihi (by omega)]
      have hev : evalFun ([1, 1] : EntryWord) (i + 1) =
          1 + evalFun ([1, 1] : EntryWord) i := by
        change evalFun ([1] ++ [1]) (i + 1) = _
        rw [evalFun_succ, if_neg (by omega), h12]
        rfl
      exact hev.symm
  have hDm1 : evalFun ([1] ++ z ++ [1]) (D - 1) = N_binom (D - 1) 2 + z.count (D - 1) := by
    rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 2 + 1 = D - 1 by omega, h_Dm1, hlt1 (D - 2) (by omega)]
    have h2 : evalFun [1, 1] (D - 2) = D - 1 := by
      change evalFun (List.replicate 2 1) (D - 2) = D - 1
      rw [evalFun_replicate_one 2 (D - 2) (by omega), N_binom_two_right (by omega)]
      omega
    have hN2 : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
    rw [h2, hN2]
    omega
  exact ⟨hlt1, hDm1⟩

private theorem b0_eq_count_Dm1 {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    {z : EntryWord} (hz : ∀ g ∈ z, g = D - 1 ∨ g = D) (q : ℕ) :
    let P := [1] ++ z ++ [1] ++ List.replicate q D ++ List.replicate (n - 4) 1
    (∀ i, i < D - 1 → evalFun P i = evalFun (List.replicate (n - 2) 1) i) ∧
    evalFun P (D - 1) = N_binom (D - 1) (n - 2) + z.count (D - 1) := by
  intro P
  obtain ⟨hlt0, hDm1_0⟩ := evalFun_append_one_after_z hD4 hz
  have hDq := evalFun_append_replicate_D (u := [1] ++ z ++ [1]) q (by omega : 1 ≤ D)
  have hlt1 : ∀ i, i < D - 1 →
      evalFun ([1] ++ z ++ [1] ++ List.replicate q D) i = evalFun [1, 1] i :=
    fun i hi => by rw [hDq.1 i (by omega), hlt0 i hi]
  have hDm1_1 : evalFun ([1] ++ z ++ [1] ++ List.replicate q D) (D - 1) =
      evalFun [1, 1] (D - 1) + z.count (D - 1) := by
    rw [hDq.1 (D - 1) (by omega), hDm1_0]
    have h2 : evalFun [1, 1] (D - 1) = N_binom (D - 1) 2 := by
      change evalFun (List.replicate 2 1) (D - 1) = N_binom (D - 1) 2
      exact evalFun_replicate_one 2 (D - 1) (by omega)
    rw [h2]
  have hsub11 : List.Sublist [1, 1] ([1] ++ z ++ [1] ++ List.replicate q D) := by
    simp only [List.append_assoc]
    refine List.Sublist.cons₂ 1 ?_
    exact List.Sublist.append (List.nil_sublist z)
      (List.Sublist.cons₂ 1 (List.nil_sublist _))
  have hs := evalFun_sublist hsub11 D
  have hsh := evalFun_shift_append_top (by omega : 2 ≤ D) (z.count (D - 1))
    (evalFun ([1] ++ z ++ [1] ++ List.replicate q D) D - evalFun [1, 1] D)
    hlt1 hDm1_1 (by omega)
    (List.replicate (n - 4) 1) (fun g hg => by rw [List.eq_of_mem_replicate hg]; omega)
  have hrep : ([1, 1] : EntryWord) ++ List.replicate (n - 4) 1 = List.replicate (n - 2) 1 := by
    change List.replicate 2 1 ++ List.replicate (n - 4) 1 = List.replicate (n - 2) 1
    rw [← List.replicate_add, show 2 + (n - 4) = n - 2 by omega]
  have hD_rep : evalFun (List.replicate (n - 2) 1) (D - 1) = N_binom (D - 1) (n - 2) :=
    evalFun_replicate_one (n - 2) (D - 1) (by omega)
  refine ⟨fun i hi => by simpa [P, List.append_assoc, hrep] using hsh.1 i hi, ?_⟩
  simpa [P, List.append_assoc, hrep, hD_rep] using hsh.2.1

private theorem replicate_sublist_of_count {α : Type*} [DecidableEq α] (a : α) :
    ∀ (k : ℕ) (l : List α), k ≤ l.count a → List.Sublist (List.replicate k a) l := by
  intro k l h
  induction l generalizing k with
  | nil =>
    simp at h
    subst h
    simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hx : x = a
      · rw [hx, List.count_cons, beq_self_eq_true] at h
        simp only [↓reduceIte] at h
        rw [hx, List.replicate_succ]
        exact List.Sublist.cons₂ a (ih k (by omega))
      · rw [List.count_cons, beq_false_of_ne hx] at h
        exact List.Sublist.cons x (ih (k + 1) h)

private theorem split_singleton_of_count_eq_one {a b : ℕ} (hab : a ≠ b) :
    ∀ l : EntryWord, (∀ x ∈ l, x = a ∨ x = b) → l.count a = 1 →
      ∃ m₀ t : ℕ, l = List.replicate m₀ b ++ [a] ++ List.replicate t b := by
  intro l hm hc
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    have hx := hm x List.mem_cons_self
    have hxs := fun y hy => hm y (List.mem_cons_of_mem _ hy)
    rcases hx with hxa | hxb
    · rw [List.count_cons, beq_iff_eq.mpr hxa] at hc
      simp only [↓reduceIte] at hc
      have h0 : xs.count a = 0 := by omega
      have hall : ∀ y ∈ xs, y = b := fun y hy => by
        rcases hxs y hy with hya | hyb
        · exfalso; exact List.count_eq_zero.mp h0 (hya ▸ hy)
        · exact hyb
      refine ⟨0, xs.length, ?_⟩
      rw [hxa, List.eq_replicate_iff.mpr ⟨rfl, hall⟩]
      simp
    · have hne : (x == a) = false := beq_false_of_ne (by omega)
      rw [List.count_cons, hne] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
      obtain ⟨m₀, t, hxs_eq⟩ := ih hxs hc
      refine ⟨m₀ + 1, t, ?_⟩
      rw [hxb, List.replicate_succ, hxs_eq]
      simp [List.append_assoc]

private theorem N_binom_ge_add_sub {D k : ℕ} (hD : 2 ≤ D) (hk : 2 ≤ k) :
    D + k - 1 ≤ N_binom D k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [N_binom_two_right (by omega)]
    omega
  | succ k hk ihk =>
    have hp := N_binom_succ_n (j := D - 1) (n := k) (by omega)
    rw [show D - 1 + 1 = D by omega] at hp
    have hm := N_binom_mono (D - 1) (by omega : 2 ≤ k + 1)
    have h2k : N_binom (D - 1) 2 = D := by
      rw [N_binom_two_right (by omega)]
      omega
    omega

private theorem R_word_gap_arith
    {D n t m₀ N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 W_D1 R_P_D1 R_P2_D R_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hm₀ : m₀ + 2 * t = D - 4) (hN_n : 2 ≤ N_D_n)
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hRP : R_P_D1 = N_D1_n2 + (N_binom 2 (m₀ + 1) + m₀ + t * (m₀ + 3) +
        2 * N_binom 2 t + D + 1) + (n - 4) * (D - 1) + N_binom 2 (n - 4))
    (hRP2 : R_P2_D = N_D_n1 + (D - 1 + (n - 4)))
    (hR1 : R_D1 = R_P_D1 + R_P2_D + (N_D_n - 2)) :
    W_D1 < R_D1 := by
  have hm2 : 1 ≤ N_binom 2 (m₀ + 1) := N_binom_pos (by omega)
  have h1 := N_binom_two_mul_local (n - 4)
  rw [show n - 4 + 1 = n - 3 by omega] at h1
  have h2 := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at h2
  have h3 := N_binom_two_mul_local t
  set k := n - D
  have hnk : n = D + k := by omega
  have hDd : D = m₀ + 2 * t + 4 := by omega
  have hm2_z : (0 : ℤ) ≤ (N_binom 2 (m₀ + 1) : ℤ) - 1 := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * R_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hm2, show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 3 ≤ n by omega, show 1 ≤ n by omega]
      at hW hpas1 hpas2 hRP hRP2 hR1 hm2 h1 h2 h3 hnk hDd ⊢
    have h_lin :
        2 * (R_D1 : ℤ) - 2 * (W_D1 : ℤ) =
          2 * (N_binom 2 (m₀ + 1) : ℤ) + 2 * (m₀ : ℤ) +
            2 * ((t : ℤ) * ((m₀ : ℤ) + 3)) +
            2 * ((t : ℤ) * ((t : ℤ) + 1)) + 2 * (D : ℤ) + 2 +
            2 * (((n : ℤ) - 4) * ((D : ℤ) - 1)) + ((n : ℤ) - 4) * ((n : ℤ) - 3) +
            2 * ((D : ℤ) - 1 + ((n : ℤ) - 4)) - 4 + 2 * ((D : ℤ) + 2) -
            2 * (((D : ℤ) - 2) * ((n : ℤ) - 1)) - ((D : ℤ) - 1) * (D : ℤ) := by
      linarith
    have h_alg :
        2 * (R_D1 : ℤ) - 2 * (W_D1 : ℤ) =
          2 * ((N_binom 2 (m₀ + 1) : ℤ) - 1) + 2 + (k : ℤ) * (k : ℤ) +
            2 * (k : ℤ) * (m₀ : ℤ) + 4 * (k : ℤ) * (t : ℤ) + 5 * (k : ℤ) +
            2 * (t : ℤ) * (t : ℤ) + 2 * (t : ℤ) * (m₀ : ℤ) + 4 * (t : ℤ) := by
      rw [h_lin, hnk, hDd]
      ring
    have hpos_rhs : (0 : ℤ) <
        2 * ((N_binom 2 (m₀ + 1) : ℤ) - 1) + 2 + (k : ℤ) * (k : ℤ) +
          2 * (k : ℤ) * (m₀ : ℤ) + 4 * (k : ℤ) * (t : ℤ) + 5 * (k : ℤ) +
          2 * (t : ℤ) * (t : ℤ) + 2 * (t : ℤ) * (m₀ : ℤ) + 4 * (t : ℤ) := by
      positivity
    linarith
  omega

private theorem R_prefix_eval {D n t : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    (ht : 2 * t ≤ D - 4) :
    let m₀ := D - 4 - 2 * t
    let P := [1] ++ List.replicate m₀ D ++ [D - 1] ++ List.replicate t D ++
      [1] ++ List.replicate (n - 4) 1
    (∀ i, i < D - 1 → evalFun P i = evalFun (List.replicate (n - 2) 1) i) ∧
    evalFun P (D - 1) = N_binom (D - 1) (n - 2) + 1 ∧
    evalFun P D = N_binom D (n - 2) + (D - 1 + (n - 4)) ∧
    evalFun P (D + 1) = N_binom (D + 1) (n - 2) +
      (N_binom 2 (m₀ + 1) + m₀ + t * (m₀ + 3) + 2 * N_binom 2 t + D + 1) +
      (n - 4) * (D - 1) + N_binom 2 (n - 4) := by
  intro m₀ P
  set u₀ := [1] ++ List.replicate m₀ D
  have hu₀ := evalFun_init_D_rep D m₀ (by omega)
  have h1_lt : ∀ i, i < D → evalFun u₀ i = 1 := fun i hi => by
    rw [hu₀.1 i hi]
    cases i with
    | zero => simp [evalFun_zero]
    | succ i =>
      rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
        N_binom_one_right]
  set u₁ := u₀ ++ [D - 1]
  have hu₁_lt : ∀ i, i < D - 1 → evalFun u₁ i = 1 := fun i hi => by
    cases i with
    | zero => simp [evalFun_zero]
    | succ i => rw [evalFun_succ, if_pos (by omega), h1_lt (i + 1) (by omega)]
  have hu₁_Dm1 : evalFun u₁ (D - 1) = 2 := by
    rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 2 + 1 = D - 1 by omega, h1_lt (D - 1) (by omega), hu₁_lt (D - 2) (by omega)]
  have hu₁_D : evalFun u₁ D = m₀ + 3 := by
    rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 1 + 1 = D by omega, hu₀.2.1, hu₁_Dm1]
    omega
  have hu₁_D1 : evalFun u₁ (D + 1) = N_binom 2 (m₀ + 1) + m₀ + 3 := by
    rw [evalFun_succ, if_neg (by omega), hu₀.2.2, hu₁_D]
    omega
  set u₂ := u₁ ++ List.replicate t D
  have hDt := evalFun_append_replicate_D (u := u₁) t (by omega : 1 ≤ D)
  have hu₂_lt : ∀ i, i < D - 1 → evalFun u₂ i = 1 :=
    fun i hi => by rw [hDt.1 i (by omega), hu₁_lt i hi]
  have hu₂_Dm1 : evalFun u₂ (D - 1) = 2 := by
    rw [hDt.1 (D - 1) (by omega), hu₁_Dm1]
  have hu₂_D : evalFun u₂ D = D - 1 := by
    rw [hDt.2.1, hu₁_D, hu₁_Dm1]
    omega
  have hu₂_D1 : evalFun u₂ (D + 1) =
      N_binom 2 (m₀ + 1) + m₀ + 3 + t * (m₀ + 3) + 2 * N_binom 2 t := by
    rw [hDt.2.2, hu₁_D1, hu₁_D, hu₁_Dm1]
    ring
  set u₃ := u₂ ++ [1]
  have hu₃_lt : ∀ i, i < D - 1 → evalFun u₃ i = evalFun [1, 1] i := by
    intro i hi
    induction i with
    | zero => simp [evalFun_zero]
    | succ i ihi =>
      have h12 : evalFun [1] (i + 1) = 1 := by
        rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
          N_binom_one_right]
      rw [evalFun_succ, if_neg (by omega), hu₂_lt (i + 1) hi, ihi (by omega)]
      have hev : evalFun ([1, 1] : EntryWord) (i + 1) =
          1 + evalFun ([1, 1] : EntryWord) i := by
        change evalFun ([1] ++ [1]) (i + 1) = _
        rw [evalFun_succ, if_neg (by omega), h12]
        rfl
      exact hev.symm
  have hu₃_Dm1 : evalFun u₃ (D - 1) = N_binom (D - 1) 2 + 1 := by
    rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 2 + 1 = D - 1 by omega, hu₂_Dm1, hu₃_lt (D - 2) (by omega)]
    have h2 : evalFun [1, 1] (D - 2) = D - 1 := by
      change evalFun (List.replicate 2 1) (D - 2) = D - 1
      rw [evalFun_replicate_one 2 (D - 2) (by omega), N_binom_two_right (by omega)]
      omega
    have hN2 : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
    rw [h2, hN2]
    omega
  have hu₃_D : evalFun u₃ D = N_binom D 2 + (D - 1) := by
    rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 1 + 1 = D by omega, hu₂_D, hu₃_Dm1]
    have hN2a : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
    have hN2b : N_binom D 2 = D + 1 := N_binom_two_right (by omega)
    rw [hN2a, hN2b]
    omega
  have hu₃_D1 : evalFun u₃ (D + 1) =
      N_binom (D + 1) 2 + (N_binom 2 (m₀ + 1) + m₀ + t * (m₀ + 3) +
        2 * N_binom 2 t + D + 1) := by
    rw [evalFun_succ, if_neg (by omega), hu₂_D1, hu₃_D]
    have hN2b : N_binom D 2 = D + 1 := N_binom_two_right (by omega)
    have hN2c : N_binom (D + 1) 2 = D + 2 := N_binom_two_right (by omega)
    rw [hN2b, hN2c]
    zify [show 1 ≤ D by omega]
    ring
  have h11_Dm1 : evalFun ([1, 1] : EntryWord) (D - 1) = N_binom (D - 1) 2 := by
    change evalFun (List.replicate 2 1) (D - 1) = N_binom (D - 1) 2
    exact evalFun_replicate_one 2 (D - 1) (by omega)
  have h11_D : evalFun ([1, 1] : EntryWord) D = N_binom D 2 := by
    change evalFun (List.replicate 2 1) D = N_binom D 2
    exact evalFun_replicate_one 2 D (by omega)
  have h11_D1 : evalFun ([1, 1] : EntryWord) (D + 1) = N_binom (D + 1) 2 := by
    change evalFun (List.replicate 2 1) (D + 1) = N_binom (D + 1) 2
    exact evalFun_replicate_one 2 (D + 1) (by omega)
  have hsh := evalFun_shift_append_ones_full (D := D) (by omega) 1 (D - 1)
    (N_binom 2 (m₀ + 1) + m₀ + t * (m₀ + 3) + 2 * N_binom 2 t + D + 1)
    hu₃_lt (by rw [h11_Dm1]; exact hu₃_Dm1) (by rw [h11_D]; exact hu₃_D)
    (by rw [h11_D1]; exact hu₃_D1) (n - 4)
  have hrep_n2 : ([1, 1] : EntryWord) ++ List.replicate (n - 4) 1 =
      List.replicate (n - 2) 1 := by
    change List.replicate 2 1 ++ List.replicate (n - 4) 1 = List.replicate (n - 2) 1
    rw [← List.replicate_add, show 2 + (n - 4) = n - 2 by omega]
  have hP_u3 : P = u₃ ++ List.replicate (n - 4) 1 := by
    simp only [P, u₃, u₂, u₁, u₀, m₀, List.append_assoc]
  rw [← hP_u3, hrep_n2, evalFun_replicate_one (n - 2) (D - 1) (by omega),
    evalFun_replicate_one (n - 2) D (by omega),
    evalFun_replicate_one (n - 2) (D + 1) (by omega)] at hsh
  refine ⟨hsh.1, hsh.2.1, ?_, ?_⟩
  · rw [hsh.2.2.1, Nat.one_mul, Nat.add_assoc]
  · rw [hsh.2.2.2, Nat.one_mul]

private theorem R_word_eval_and_gap {D n t : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n)
    (ht : 2 * t ≤ D - 4) :
    hD D (R_word D n t) = N_binom D n - 2 ∧
      hD1 D (W_Dn D n) < hD1 D (R_word D n t) := by
  set m₀ := D - 4 - 2 * t
  have hm₀ : m₀ + 2 * t = D - 4 := by omega
  set P := [1] ++ List.replicate m₀ D ++ [D - 1] ++ List.replicate t D ++
    [1] ++ List.replicate (n - 4) 1
  have hP := R_prefix_eval hD4 hnD ht
  dsimp only at hP
  change (∀ i, i < D - 1 → evalFun P i = evalFun (List.replicate (n - 2) 1) i) ∧
    evalFun P (D - 1) = N_binom (D - 1) (n - 2) + 1 ∧
    evalFun P D = N_binom D (n - 2) + (D - 1 + (n - 4)) ∧
    evalFun P (D + 1) = N_binom (D + 1) (n - 2) +
      (N_binom 2 (m₀ + 1) + m₀ + t * (m₀ + 3) + 2 * N_binom 2 t + D + 1) +
      (n - 4) * (D - 1) + N_binom 2 (n - 4) at hP
  have hR_eq : R_word D n t = P ++ [2, 3] := by
    simp only [R_word, P, m₀]
    rw [show n - 3 = 1 + (n - 4) by omega, List.replicate_add, List.replicate_one]
    simp [List.append_assoc]
  rw [hR_eq]
  have htop := evalFun_shift_append_top (by omega : 2 ≤ D) 1 (D - 1 + (n - 4))
    hP.1
    (by rw [evalFun_replicate_one (n - 2) (D - 1) (by omega)]; exact hP.2.1)
    (by rw [evalFun_replicate_one (n - 2) D (by omega)]; exact hP.2.2.1)
    [2, 3] (fun g hg => by simp at hg; rcases hg with h | h <;> rw [h] <;> omega)
  have h23 := evalFun_ones_2_3 (k := n - 2) (d := D) (by omega)
  rw [show n - 2 + 2 = n by omega, show D + (n - 2) + 1 = D + n - 1 by omega] at h23
  have hDN_ge : D + n - 1 ≤ N_binom D n := N_binom_ge_add_sub (by omega) (by omega)
  have hD_R : hD D (P ++ [2, 3]) = N_binom D n - 2 := by
    rw [hD_eq_evalFun (by omega : 1 ≤ D), htop.2.2, List.length_cons, List.length_singleton]
    omega
  refine ⟨hD_R, ?_⟩
  have hP_mem : ∀ g ∈ P ++ [2, 3], g ≤ D := by
    intro g hg
    simp only [List.mem_append, P, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with (((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) | ⟨_, h⟩) | (h | h) <;>
      rw [h] <;> omega
  have hD1_R : hD1 D (P ++ [2, 3]) =
      evalFun P (D + 1) + evalFun (P ++ [2]) D + (N_binom D n - 2) := by
    rw [hD1_eq_evalFun (by omega : 1 ≤ D) hP_mem]
    rw [show P ++ [2, 3] = (P ++ [2]) ++ [3] by simp,
      evalFun_succ, if_neg (by omega), show (P ++ [2]) ++ [3] = P ++ [2, 3] by simp,
      ← hD_eq_evalFun (by omega : 1 ≤ D), hD_R, evalFun_succ, if_neg (by omega)]
  have hP2_D : evalFun (P ++ [2]) D = N_binom D (n - 1) + (D - 1 + (n - 4)) := by
    have ht2 := evalFun_shift_append_top (by omega : 2 ≤ D) 1 (D - 1 + (n - 4))
      hP.1
      (by rw [evalFun_replicate_one (n - 2) (D - 1) (by omega)]; exact hP.2.1)
      (by rw [evalFun_replicate_one (n - 2) D (by omega)]; exact hP.2.2.1)
      [2] (fun g hg => by simp at hg; rw [hg]; omega)
    rw [ht2.2.2, List.length_singleton]
    have h2_rep := evalFun_ones_2 (k := n - 2) (d := D) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at h2_rep
    have hpos1 : 1 ≤ N_binom D (n - 1) := N_binom_pos (by omega)
    omega
  have hW := W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ n)
  have hpas1 := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
  have hpas2 := N_binom_pascal (j := D) (n := n - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hpas2
  have hn2 : 2 ≤ N_binom D n := by
    have := N_binom_mono D (by omega : 2 ≤ n)
    have h2 := N_binom_two_right (d := D) (by omega)
    omega
  exact R_word_gap_arith hD4 hnD hm₀ hn2 hW.2 hpas1 hpas2 hP.2.2.2 hP2_D hD1_R

private theorem pureD_prefix_eval {D n m q : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n) :
    let P := [1] ++ List.replicate m D ++ [1] ++ List.replicate q D ++ List.replicate (n - 4) 1
    let a0 := m + q * D
    let E_base := N_binom 2 (m + 1) + m - 1 + q * (m + D + 1) + D * N_binom 2 q
    (∀ i, i < D → evalFun P i = evalFun (List.replicate (n - 2) 1) i) ∧
    evalFun P D = N_binom D (n - 2) + a0 ∧
    evalFun P (D + 1) = N_binom (D + 1) (n - 2) + E_base + a0 * (n - 4) := by
  intro P a0 E_base
  set u₀ := [1] ++ List.replicate m D
  have hu₀ := evalFun_init_D_rep D m (by omega)
  have h1_lt : ∀ i, i < D → evalFun u₀ i = 1 := fun i hi => by
    rw [hu₀.1 i hi]
    cases i with
    | zero => simp [evalFun_zero]
    | succ i =>
      rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
        N_binom_one_right]
  set u₁ := u₀ ++ [1]
  have hu₁_lt : ∀ i, i < D → evalFun u₁ i = evalFun [1, 1] i := by
    intro i hi
    induction i with
    | zero => simp [evalFun_zero]
    | succ i ihi =>
      have h12 : evalFun [1] (i + 1) = 1 := by
        rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
          N_binom_one_right]
      rw [evalFun_succ, if_neg (by omega), h1_lt (i + 1) hi, ihi (by omega)]
      have hev : evalFun ([1, 1] : EntryWord) (i + 1) =
          1 + evalFun ([1, 1] : EntryWord) i := by
        change evalFun ([1] ++ [1]) (i + 1) = _
        rw [evalFun_succ, if_neg (by omega), h12]
        rfl
      exact hev.symm
  have h11_Dm1 : evalFun [1, 1] (D - 1) = D := by
    change evalFun (List.replicate 2 1) (D - 1) = D
    rw [evalFun_replicate_one 2 (D - 1) (by omega), N_binom_two_right (by omega)]
    omega
  have h11_D : evalFun [1, 1] D = D + 1 := by
    change evalFun (List.replicate 2 1) D = D + 1
    rw [evalFun_replicate_one 2 D (by omega), N_binom_two_right (by omega)]
  have h11_D1 : evalFun [1, 1] (D + 1) = D + 2 := by
    change evalFun (List.replicate 2 1) (D + 1) = D + 2
    rw [evalFun_replicate_one 2 (D + 1) (by omega), N_binom_two_right (by omega)]
  have hu₁_D : evalFun u₁ D = evalFun [1, 1] D + m := by
    rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
      show D - 1 + 1 = D by omega, hu₀.2.1, hu₁_lt (D - 1) (by omega), h11_Dm1, h11_D]
    omega
  have hu₁_D1 : evalFun u₁ (D + 1) =
      evalFun [1, 1] (D + 1) + (N_binom 2 (m + 1) + m - 1) := by
    have hpos : 1 ≤ N_binom 2 (m + 1) := N_binom_pos (by omega)
    rw [evalFun_succ, if_neg (by omega), hu₀.2.2, hu₁_D, h11_D, h11_D1]
    omega
  set u₂ := u₁ ++ List.replicate q D
  have hDq := evalFun_append_replicate_D (u := u₁) q (by omega : 1 ≤ D)
  have hu₂_lt : ∀ i, i < D → evalFun u₂ i = evalFun [1, 1] i :=
    fun i hi => by rw [hDq.1 i hi, hu₁_lt i hi]
  have hu₂_D : evalFun u₂ D = evalFun [1, 1] D + a0 := by
    rw [hDq.2.1, hu₁_D, hu₁_lt (D - 1) (by omega), h11_Dm1, h11_D]
    dsimp only [a0]
    ring
  have hu₂_D1 : evalFun u₂ (D + 1) = evalFun [1, 1] (D + 1) + E_base := by
    have hpos : 1 ≤ N_binom 2 (m + 1) := N_binom_pos (by omega)
    have hpos' : 1 ≤ N_binom 2 (m + 1) + m := by omega
    rw [hDq.2.2, hu₁_D1, hu₁_D, hu₁_lt (D - 1) (by omega), h11_Dm1, h11_D, h11_D1]
    dsimp only [E_base]
    zify [hpos']
    ring
  have hsh := evalFun_shift_append (by omega : 1 ≤ D) a0 E_base hu₂_lt hu₂_D hu₂_D1
    (List.replicate (n - 4) 1) (fun g hg => by rw [List.eq_of_mem_replicate hg]; omega)
  have hrep_n2 : ([1, 1] : EntryWord) ++ List.replicate (n - 4) 1 =
      List.replicate (n - 2) 1 := by
    change List.replicate 2 1 ++ List.replicate (n - 4) 1 = List.replicate (n - 2) 1
    rw [← List.replicate_add, show 2 + (n - 4) = n - 2 by omega]
  have hP_eq : P = u₂ ++ List.replicate (n - 4) 1 := by
    simp [P, u₂, u₁, u₀, List.append_assoc]
  rw [← hP_eq, hrep_n2, List.length_replicate] at hsh
  refine ⟨hsh.1, ?_, ?_⟩
  · rw [evalFun_replicate_one (n - 2) D (by omega)] at hsh
    exact hsh.2.1
  · rw [evalFun_replicate_one (n - 2) (D + 1) (by omega)] at hsh
    exact hsh.2.2

private theorem V_Da_gap_exact {D a : ℕ} (hD4 : 4 ≤ D) :
    (hD1 D (V_Da D a) : ℤ) - (hD1 D (W_Dn D (D + 2 + a)) : ℤ) =
      ((3 * (a : ℤ) + 7 - (D : ℤ)) * ((D : ℤ) + (a : ℤ)) + 2 * (a : ℤ) + 6) / 2 := by
  have hV := V_Da_eval (a := a) hD4
  have hW := W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ D + 2 + a)
  have h2a := N_binom_two_mul_local (a + 1)
  have h2D := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at h2D
  have h2_diff : 2 * ((hD1 D (V_Da D a) : ℤ) - (hD1 D (W_Dn D (D + 2 + a)) : ℤ)) =
      (3 * (a : ℤ) + 7 - (D : ℤ)) * ((D : ℤ) + (a : ℤ)) + 2 * (a : ℤ) + 6 := by
    have hposV : 2 ≤ N_binom (D + 1) (D + 2 + a) + (D + a - 1) * (D + a) +
        N_binom 2 (a + 1) + 2 * D + 2 * a := by omega
    have hposW : D + 2 ≤ N_binom (D + 1) (D + 2 + a) + (D - 2) * (D + 2 + a - 1) +
        N_binom 2 (D - 1) := by omega
    zify [hposV, hposW, show 1 ≤ D + a by omega, show 2 ≤ D by omega,
      show 1 ≤ D by omega, show 1 ≤ D + 2 + a by omega] at hV hW h2a h2D ⊢
    nlinarith
  omega

private theorem forall₂_le_append_left (p : EntryWord) {u v : EntryWord}
    (huv : List.Forall₂ (· ≤ ·) u v) :
    List.Forall₂ (· ≤ ·) (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact huv
  | cons _ _ ih => exact List.Forall₂.cons le_rfl ih

private theorem x3_quad_bound {D : ℕ} (hD4 : 4 ≤ D) :
    N_binom 2 D ≤ D + (D - 2) * (D - 1) + 3 := by
  have h := N_binom_two_mul_local D
  zify [show 1 ≤ D by omega, show 2 ≤ D by omega] at h ⊢
  nlinarith

private theorem case13_q0_cost
    {D n N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 W_D1 w_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hN_n : 2 ≤ N_D_n)
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hw : w_D1 = N_D1_n2 + (N_binom 2 (n - 1) + (n - 2) - 1) + (n - 2) * (n - 4) +
        N_D_n1 + (n - 2) + (N_D_n - 2)) :
    W_D1 < w_D1 := by
  have h2a := N_binom_two_mul_local (n - 1)
  have h2D := N_binom_two_mul_local (D - 1)
  rw [show n - 1 + 1 = n by omega] at h2a
  rw [show D - 1 + 1 = D by omega] at h2D
  have hpos : 1 ≤ N_binom 2 (n - 1) := N_binom_pos (by omega)
  have hpos' : 1 ≤ N_binom 2 (n - 1) + (n - 2) := by omega
  set k := n - D
  have hnk : n = D + k := by omega
  set d := D - 4
  have hDd : D = d + 4 := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * w_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hpos', show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      at hW hpas1 hpas2 hw h2a h2D hnk hDd ⊢
    nlinarith
  omega

private theorem case13_qge2_cost
    {D n m q N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 W_D1 w_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hq2 : 2 ≤ q) (hmq : m + q * D = n - 2)
    (hN_n : 2 ≤ N_D_n) (hpos : 1 ≤ N_binom 2 (m + 1))
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hw : w_D1 = N_D1_n2 + (N_binom 2 (m + 1) + m - 1 + q * (m + D + 1) +
        D * N_binom 2 q) + (n - 2) * (n - 4) + N_D_n1 + (n - 2) + (N_D_n - 2)) :
    W_D1 < w_D1 := by
  have hn2D : 2 * D + 2 ≤ n := by
    have := Nat.mul_le_mul_right D hq2
    omega
  have h2D := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at h2D
  have hpos' : 1 ≤ N_binom 2 (m + 1) + m := by omega
  set k := n - (2 * D + 2)
  have hnk : n = 2 * D + 2 + k := by omega
  set d := D - 4
  have hDd : D = d + 4 := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * w_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hpos', show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      at hW hpas1 hpas2 hw h2D hnk hDd ⊢
    nlinarith
  omega

private theorem case22_cost
    {D n N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 u2D W_D1 w_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hN_n : 2 ≤ N_D_n) (hu2D : u2D + 1 = N_D_n1)
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hw : w_D1 = N_D1_n2 + (N_binom 2 D + (D - 1) - 1) + (D - 1) * (n - 4) +
        u2D + (D - 1) + (N_D_n - 2)) :
    W_D1 < w_D1 := by
  have hN2D := N_binom_two_mul_local D
  have hN2Dm1 := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at hN2Dm1
  have hposD : 1 ≤ N_binom 2 D := N_binom_pos (by omega)
  have hpos' : 1 ≤ N_binom 2 D + (D - 1) := by omega
  have hposN1 : 1 ≤ N_D_n1 := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * w_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hpos', hposN1, show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 1 ≤ n by omega]
      at hW hpas1 hpas2 hw hu2D hN2D hN2Dm1 ⊢
    linarith
  omega

private theorem case23_q0_cost
    {D n m N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 u2D W_D1 w_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hm_eq : m = D + n - 3)
    (hN_n : 2 ≤ N_D_n) (hu2D : u2D + 1 = N_D_n1) (hpos : 1 ≤ N_binom 2 (m + 1))
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hw : w_D1 = N_D1_n2 + (N_binom 2 (m + 1) + m - 1) + m * (n - 4) +
        u2D + m + (N_D_n - 2)) :
    W_D1 < w_D1 := by
  have h2m := N_binom_two_mul_local (m + 1)
  have h2D := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at h2D
  have hpos' : 1 ≤ N_binom 2 (m + 1) + m := by omega
  have hposN1 : 1 ≤ N_D_n1 := by omega
  set d := D - 4
  have hDd : D = d + 4 := by omega
  set k := n - D
  have hnk : n = D + k := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * w_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hpos', hposN1, show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 1 ≤ n by omega, show 3 ≤ D + n by omega]
      at hW hpas1 hpas2 hw hu2D h2m h2D hm_eq hDd hnk ⊢
    nlinarith
  omega

private theorem case23_q1_cost
    {D n m N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 u2D W_D1 w_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hm_eq : m = n - 3)
    (hN_n : 2 ≤ N_D_n) (hu2D : u2D + 1 = N_D_n1) (hpos : 1 ≤ N_binom 2 (m + 1))
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hw : w_D1 = N_D1_n2 + (N_binom 2 (m + 1) + m - 1 + (m + D + 1) + D) +
        (D + n - 3) * (n - 4) + u2D + (D + n - 3) + (N_D_n - 2)) :
    W_D1 < w_D1 := by
  have h2m := N_binom_two_mul_local (m + 1)
  have h2D := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at h2D
  have hpos' : 1 ≤ N_binom 2 (m + 1) + m := by omega
  have hposN1 : 1 ≤ N_D_n1 := by omega
  set d := D - 4
  have hDd : D = d + 4 := by omega
  set k := n - D
  have hnk : n = D + k := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * w_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hpos', hposN1, show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 1 ≤ n by omega, show 3 ≤ n by omega,
      show 3 ≤ D + n by omega]
      at hW hpas1 hpas2 hw hu2D h2m h2D hm_eq hDd hnk ⊢
    nlinarith
  omega

private theorem case23_qge2_cost
    {D n m q N_D1_n N_D1_n1 N_D1_n2 N_D_n N_D_n1 u2D W_D1 w_D1 : ℕ}
    (hD4 : 4 ≤ D) (hnD : D ≤ n) (hq2 : 2 ≤ q) (hmq : m + q * D = D + n - 3)
    (hN_n : 2 ≤ N_D_n) (hu2D : u2D + 1 = N_D_n1) (hpos : 1 ≤ N_binom 2 (m + 1))
    (hW : W_D1 + (D + 2) = N_D1_n + (D - 2) * (n - 1) + N_binom 2 (D - 1))
    (hpas1 : N_D1_n = N_D1_n1 + N_D_n)
    (hpas2 : N_D1_n1 = N_D1_n2 + N_D_n1)
    (hw : w_D1 = N_D1_n2 + (N_binom 2 (m + 1) + m - 1 + q * (m + D + 1) +
        D * N_binom 2 q) + (D + n - 3) * (n - 4) + u2D + (D + n - 3) + (N_D_n - 2)) :
    W_D1 < w_D1 := by
  have hn_D3 : D + 3 ≤ n := by
    have := Nat.mul_le_mul_right D hq2
    omega
  have h2D := N_binom_two_mul_local (D - 1)
  rw [show D - 1 + 1 = D by omega] at h2D
  have hpos' : 1 ≤ N_binom 2 (m + 1) + m := by omega
  have hposN1 : 1 ≤ N_D_n1 := by omega
  set d := D - 4
  have hDd : D = d + 4 := by omega
  set r := n - (D + 3)
  have hnr : n = D + 3 + r := by omega
  have hmul : (2 * W_D1 : ℤ) < (2 * w_D1 : ℤ) := by
    zify [hD4, hnD, hN_n, hpos', hposN1, show 1 ≤ D by omega, show 2 ≤ D by omega,
      show 4 ≤ n by omega, show 1 ≤ n by omega, show 3 ≤ D + n by omega]
      at hW hpas1 hpas2 hw hu2D h2D hDd hnr ⊢
    nlinarith
  omega

/-- **Exact Sharp Classification at `N_D(n) - 2` (`D ≥ 4, n ≥ D`):**
every competitive word is either `W_{D,n}` or `V_{D,a}` (`n = D + 2 + a, 3a + 8 ≤ D`). -/
theorem sharp_classification {D n : ℕ} (hD4 : 4 ≤ D) (hnD : D ≤ n) :
    SharpClassification D n := by
  intro w
  constructor
  · intro hc
    have hbounds := cheap_alpha_beta_bounds hD4 hnD hc
    obtain ⟨z, q, hz_mem, hP_eq⟩ := cheap_prefix_shape hD4 hnD hc
    have hlen : n + 1 ≤ w.length :=
      length_ge_succ_of_N_sub_two (by omega) (by omega) hc.1 hc.2.1
    set P := w.take (w.length - 2)
    have hw_split : w = P ++ w.drop (w.length - 2) := (List.take_append_drop _ _).symm
    have hdrop_len : (w.drop (w.length - 2)).length = 2 := by simp; omega
    obtain ⟨x, y, hxy_eq⟩ : ∃ x y, w.drop (w.length - 2) = [x, y] := by
      rcases hdl : w.drop (w.length - 2) with _ | ⟨x, _ | ⟨y, _ | ⟨z', rest⟩⟩⟩
      · rw [hdl] at hdrop_len; simp at hdrop_len
      · rw [hdl] at hdrop_len; simp at hdrop_len
      · exact ⟨x, y, rfl⟩
      · rw [hdl] at hdrop_len; simp at hdrop_len
    have hw_xy : w = P ++ [x, y] := by rw [hw_split, hxy_eq]
    have hx_valid : 1 ≤ x ∧ x ≤ D := hc.1.2 x (by rw [hw_xy]; simp)
    have hy_valid : 1 ≤ y ∧ y ≤ D := hc.1.2 y (by rw [hw_xy]; simp)
    have hb_eq := b0_eq_count_Dm1 hD4 hnD hz_mem q
    rw [← hP_eq] at hb_eq
    set r := z.count (D - 1)
    set a0 := evalFun P D - N_binom D (n - 2)
    have hP_D_ge : N_binom D (n - 2) ≤ evalFun P D :=
      (cheap_prefix_decomp hD4 hnD hc).2.2.1
    have ha_eq : evalFun P D = N_binom D (n - 2) + a0 := by omega
    have hsh_xy := evalFun_shift_append_top (by omega : 2 ≤ D) r a0
      hb_eq.1
      (by rw [evalFun_replicate_one (n - 2) (D - 1) (by omega)]; exact hb_eq.2)
      (by rw [evalFun_replicate_one (n - 2) D (by omega)]; exact ha_eq)
      [x, y] (fun g hg => by simp at hg; rcases hg with h | h <;> rw [h] <;> omega)
    rw [← hw_xy, List.length_cons, List.length_singleton,
      ← hD_eq_evalFun (by omega : 1 ≤ D), hc.2.1] at hsh_xy
    have hwD_eq : evalFun (List.replicate (n - 2) 1 ++ [x, y]) D + a0 + 2 * r =
        N_binom D n - 2 := by
      omega
    have hxy_le : x ≤ 2 ∧ y ≤ 3 := by
      have hN_ge2 : 2 ≤ N_binom D n := by
        have hm := N_binom_mono D (by omega : 2 ≤ n)
        have h2 := N_binom_two_right (d := D) (by omega)
        omega
      have hx2 : x ≤ 2 := by
        by_contra hx3
        have hfa : List.Forall₂ (· ≤ ·) [3, 1] [x, y] := by
          refine List.Forall₂.cons (by omega) (List.Forall₂.cons hy_valid.1 List.Forall₂.nil)
        have hfa' := forall₂_le_append_left (List.replicate (n - 2) 1) hfa
        have hle_31 := evalFun_le_of_forall₂ hfa' D
        have h31 := evalFun_ones_3_1 (k := n - 2) (d := D) (by omega)
        rw [show n - 2 + 2 = n by omega] at h31
        have hlow : D + (D - 2) * (D - 1) - 2 ≤ a0 + 2 * r := by
          have : (D - 2) * (D - 1) ≤ (n - 2) * (D - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hb_or := hbounds.2.2.2
        dsimp only [signedOffset] at hb_or
        have hr_z : (r : ℤ) = (evalFun P (D - 1) : ℤ) - (N_binom (D - 1) (n - 2) : ℤ) := by
          omega
        rcases hb_or with hgap | ⟨rfl, rfl, ha3, hb1⟩
        · have hqx := x3_quad_bound hD4
          have hmul_pos : 6 ≤ (D - 2) * (D - 1) := by
            have := Nat.mul_le_mul (by omega : 2 ≤ D - 2) (by omega : 3 ≤ D - 1)
            exact this
          omega
        · omega
      have hy3 : y ≤ 3 := by
        by_contra hy4
        have hfa : List.Forall₂ (· ≤ ·) [1, 4] [x, y] := by
          refine List.Forall₂.cons hx_valid.1 (List.Forall₂.cons (by omega) List.Forall₂.nil)
        have hfa' := forall₂_le_append_left (List.replicate (n - 2) 1) hfa
        have hle_14 := evalFun_le_of_forall₂ hfa' D
        have h14 := evalFun_ones_1_4 (k := n - 2) (d := D) hD4
        rw [show n - 2 + 2 = n by omega] at h14
        have hmono : N_binom 2 D ≤ N_binom 2 n := N_binom_mono 2 hnD
        have h24 : N_binom 2 4 = 10 := by decide
        have hm4 := N_binom_mono 2 hD4
        have hb_or := hbounds.2.2.2
        dsimp only [signedOffset] at hb_or
        rcases hb_or with hgap | ⟨rfl, rfl, ha3, hb1⟩
        · omega
        · omega
      exact ⟨hx2, hy3⟩
    have hr_cases : r = 0 := by
      by_contra hr_ne
      have hr1 : 1 ≤ r := by omega
      have hsum_le : a0 + 2 * r ≤ D + n - 3 := by
        have hfa : List.Forall₂ (· ≤ ·) [x, y] [2, 3] :=
          List.Forall₂.cons hxy_le.1 (List.Forall₂.cons hxy_le.2 List.Forall₂.nil)
        have hfa' := forall₂_le_append_left (List.replicate (n - 2) 1) hfa
        have hle_23 := evalFun_le_of_forall₂ hfa' D
        have h23 := evalFun_ones_2_3 (k := n - 2) (d := D) (by omega)
        rw [show n - 2 + 2 = n by omega] at h23
        omega
      rcases lt_or_ge r 2 with hr1' | hr2
      · have hr_eq1 : r = 1 := by omega
        obtain ⟨m₀, t, hz_eq⟩ := split_singleton_of_count_eq_one (by omega : D - 1 ≠ D) z
          hz_mem hr_eq1
        set u₀ := [1] ++ List.replicate m₀ D
        have hu₀ := evalFun_init_D_rep D m₀ (by omega)
        have h1_lt : ∀ i, i < D → evalFun u₀ i = 1 := fun i hi => by
          rw [hu₀.1 i hi]
          cases i with
          | zero => simp [evalFun_zero]
          | succ i =>
            rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
              N_binom_one_right]
        set u₁ := u₀ ++ [D - 1]
        have hu₁_lt : ∀ i, i < D - 1 → evalFun u₁ i = 1 := fun i hi => by
          cases i with
          | zero => simp [evalFun_zero]
          | succ i => rw [evalFun_succ, if_pos (by omega), h1_lt (i + 1) (by omega)]
        have hu₁_Dm1 : evalFun u₁ (D - 1) = 2 := by
          rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
            show D - 2 + 1 = D - 1 by omega, h1_lt (D - 1) (by omega), hu₁_lt (D - 2) (by omega)]
        have hu₁_D : evalFun u₁ D = m₀ + 3 := by
          rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
            show D - 1 + 1 = D by omega, hu₀.2.1, hu₁_Dm1]
          omega
        set u₂ := u₁ ++ List.replicate t D
        have hDt := evalFun_append_replicate_D (u := u₁) t (by omega : 1 ≤ D)
        have hu₂_lt : ∀ i, i < D - 1 → evalFun u₂ i = 1 :=
          fun i hi => by rw [hDt.1 i (by omega), hu₁_lt i hi]
        have hu₂_Dm1 : evalFun u₂ (D - 1) = 2 := by
          rw [hDt.1 (D - 1) (by omega), hu₁_Dm1]
        have hu₂_D : evalFun u₂ D = m₀ + 2 * t + 3 := by
          rw [hDt.2.1, hu₁_D, hu₁_Dm1]
          ring
        set u₃ := u₂ ++ [1]
        have hu₃_lt : ∀ i, i < D - 1 → evalFun u₃ i = evalFun [1, 1] i := by
          intro i hi
          induction i with
          | zero => simp [evalFun_zero]
          | succ i ihi =>
            have h12 : evalFun [1] (i + 1) = 1 := by
              rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
                N_binom_one_right]
            rw [evalFun_succ, if_neg (by omega), hu₂_lt (i + 1) hi, ihi (by omega)]
            have hev : evalFun ([1, 1] : EntryWord) (i + 1) =
                1 + evalFun ([1, 1] : EntryWord) i := by
              change evalFun ([1] ++ [1]) (i + 1) = _
              rw [evalFun_succ, if_neg (by omega), h12]
              rfl
            exact hev.symm
        have hu₃_Dm1 : evalFun u₃ (D - 1) = N_binom (D - 1) 2 + 1 := by
          rw [show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
            show D - 2 + 1 = D - 1 by omega, hu₂_Dm1, hu₃_lt (D - 2) (by omega)]
          have h2 : evalFun [1, 1] (D - 2) = D - 1 := by
            change evalFun (List.replicate 2 1) (D - 2) = D - 1
            rw [evalFun_replicate_one 2 (D - 2) (by omega), N_binom_two_right (by omega)]
            omega
          have hN2 : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
          rw [h2, hN2]
          omega
        have hu₃_D : evalFun u₃ D = N_binom D 2 + (m₀ + 2 * t + 3) := by
          rw [show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
            show D - 1 + 1 = D by omega, hu₂_D, hu₃_Dm1]
          have hN2a : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
          have hN2b : N_binom D 2 = D + 1 := N_binom_two_right (by omega)
          rw [hN2a, hN2b]
          omega
        set u₄ := u₃ ++ List.replicate q D
        have hDq := evalFun_append_replicate_D (u := u₃) q (by omega : 1 ≤ D)
        have hu₄_lt : ∀ i, i < D - 1 → evalFun u₄ i = evalFun [1, 1] i :=
          fun i hi => by rw [hDq.1 i (by omega), hu₃_lt i hi]
        have hu₄_Dm1 : evalFun u₄ (D - 1) = N_binom (D - 1) 2 + 1 := by
          rw [hDq.1 (D - 1) (by omega), hu₃_Dm1]
        have hu₄_D : evalFun u₄ D = N_binom D 2 + (m₀ + 2 * t + 3 + q * (D + 1)) := by
          rw [hDq.2.1, hu₃_D, hu₃_Dm1]
          have hN2a : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
          rw [hN2a]
          ring
        have h11_Dm1 : evalFun ([1, 1] : EntryWord) (D - 1) = N_binom (D - 1) 2 := by
          change evalFun (List.replicate 2 1) (D - 1) = N_binom (D - 1) 2
          exact evalFun_replicate_one 2 (D - 1) (by omega)
        have h11_D : evalFun ([1, 1] : EntryWord) D = N_binom D 2 := by
          change evalFun (List.replicate 2 1) D = N_binom D 2
          exact evalFun_replicate_one 2 D (by omega)
        have hsh_P := evalFun_shift_append_top (by omega : 2 ≤ D) 1
          (m₀ + 2 * t + 3 + q * (D + 1)) hu₄_lt (by rw [h11_Dm1]; exact hu₄_Dm1)
          (by rw [h11_D]; exact hu₄_D) (List.replicate (n - 4) 1)
          (fun g hg => by rw [List.eq_of_mem_replicate hg]; omega)
        have hP_u₄ : P = u₄ ++ List.replicate (n - 4) 1 := by
          rw [hP_eq, hz_eq]
          simp [u₄, u₃, u₂, u₁, u₀, List.append_assoc]
        have hrep_n2 : ([1, 1] : EntryWord) ++ List.replicate (n - 4) 1 =
            List.replicate (n - 2) 1 := by
          change List.replicate 2 1 ++ List.replicate (n - 4) 1 = List.replicate (n - 2) 1
          rw [← List.replicate_add, show 2 + (n - 4) = n - 2 by omega]
        rw [← hP_u₄, hrep_n2, List.length_replicate,
          evalFun_replicate_one (n - 2) D (by omega)] at hsh_P
        have ha0_eq : a0 = m₀ + 2 * t + 3 + q * (D + 1) + (n - 4) := by omega
        have hx1 : 1 ≤ x := hx_valid.1
        have hy1 : 1 ≤ y := hy_valid.1
        have hx_le2 := hxy_le.1
        have hy_le3 := hxy_le.2
        interval_cases x <;> interval_cases y
        · have h11 : evalFun (List.replicate (n - 2) 1 ++ [1, 1]) D = N_binom D n := by
            change evalFun (List.replicate (n - 2) 1 ++ List.replicate 2 1) D = N_binom D n
            rw [← List.replicate_add, show n - 2 + 2 = n by omega,
              evalFun_replicate_one n D (by omega)]
          omega
        · have h12 := evalFun_ones_1_2 (k := n - 2) (d := D) (by omega)
          rw [show n - 2 + 2 = n by omega] at h12
          omega
        · have h13 := evalFun_ones_1_3 (k := n - 2) (d := D) (by omega)
          rw [show n - 2 + 2 = n by omega] at h13
          omega
        · have h21 := evalFun_ones_2_1 (k := n - 2) (d := D) (by omega)
          rw [show n - 2 + 2 = n by omega] at h21
          omega
        · have h22 := evalFun_ones_2_2 (k := n - 2) (d := D) (by omega)
          rw [show n - 2 + 2 = n by omega] at h22
          omega
        · have h23 := evalFun_ones_2_3 (k := n - 2) (d := D) (by omega)
          rw [show n - 2 + 2 = n by omega] at h23
          have hq0 : q = 0 := by
            by_contra hq1
            have : D + 1 ≤ q * (D + 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          subst hq0
          have hm₀_eq : m₀ = D - 4 - 2 * t := by omega
          have ht_le : 2 * t ≤ D - 4 := by omega
          have hw_R : w = R_word D n t := by
            rw [hw_xy, hP_eq, hz_eq, hm₀_eq]
            simp only [R_word, List.replicate_zero, List.append_nil]
            rw [show n - 3 = 1 + (n - 4) by omega, List.replicate_add, List.replicate_one]
            simp [List.append_assoc]
          have hgap := (R_word_eval_and_gap hD4 hnD ht_le).2
          rw [← hw_R] at hgap
          have hle_W := hc.2.2
          omega
      · have hsub_z : List.Sublist [D - 1, D - 1] z := by
          change List.Sublist (List.replicate 2 (D - 1)) z
          exact replicate_sublist_of_count (D - 1) 2 z hr2
        have hsub_P : List.Sublist ([1, D - 1, D - 1, 1] ++ List.replicate (n - 4) 1) P := by
          rw [hP_eq]
          refine List.Sublist.append ?_ (List.Sublist.refl _)
          simp only [List.append_assoc]
          refine List.Sublist.cons₂ 1 (List.Sublist.append hsub_z ?_)
          exact List.Sublist.cons₂ 1 (List.nil_sublist _)
        have hbase_eval :
            (∀ i, i < D - 1 → evalFun ([1, D - 1, D - 1, 1] : EntryWord) i =
              evalFun ([1, 1] : EntryWord) i) ∧
            evalFun ([1, D - 1, D - 1, 1] : EntryWord) (D - 1) =
              evalFun ([1, 1] : EntryWord) (D - 1) + 2 ∧
            evalFun ([1, D - 1, D - 1, 1] : EntryWord) D =
              evalFun ([1, 1] : EntryWord) D + 7 := by
          have hz2 : ∀ g ∈ ([D - 1, D - 1] : EntryWord), g = D - 1 ∨ g = D := fun g hg => by
            simp at hg; rw [hg]; exact Or.inl rfl
          have hev := evalFun_append_one_after_z hD4 hz2
          have h11_Dm1 : evalFun ([1, 1] : EntryWord) (D - 1) = N_binom (D - 1) 2 := by
            change evalFun (List.replicate 2 1) (D - 1) = N_binom (D - 1) 2
            exact evalFun_replicate_one 2 (D - 1) (by omega)
          have h11_D : evalFun ([1, 1] : EntryWord) D = D + 1 := by
            change evalFun (List.replicate 2 1) D = D + 1
            rw [evalFun_replicate_one 2 D (by omega), N_binom_two_right (by omega)]
          have hN2a : N_binom (D - 1) 2 = D := N_binom_two_right (by omega) |>.trans (by omega)
          have h_u2_D : evalFun ([1, D - 1, D - 1] : EntryWord) D = 6 := by
            have h0 : ∀ i, i < D → evalFun [1] i = 1 := fun i _ => by
              cases i with
              | zero => simp [evalFun_zero]
              | succ i =>
                rw [← List.replicate_one, evalFun_replicate_one 1 (i + 1) (by omega),
                  N_binom_one_right]
            have h1_lt : ∀ i, i < D - 1 → evalFun [1, D - 1] i = 1 := fun i hi => by
              cases i with
              | zero => simp [evalFun_zero]
              | succ i =>
                rw [show ([1, D - 1] : EntryWord) = [1] ++ [D - 1] by rfl,
                  evalFun_succ, if_pos (by omega), h0 (i + 1) (by omega)]
            have h1_Dm1 : evalFun [1, D - 1] (D - 1) = 2 := by
              rw [show ([1, D - 1] : EntryWord) = [1] ++ [D - 1] by rfl,
                show D - 1 = (D - 2) + 1 by omega, evalFun_succ, if_neg (by omega),
                show D - 2 + 1 = D - 1 by omega]
              change evalFun [1] (D - 1) + evalFun [1, D - 1] (D - 2) = 2
              rw [h1_lt (D - 2) (by omega), h0 (D - 1) (by omega)]
            have h1_D : evalFun [1, D - 1] D = 3 := by
              rw [show ([1, D - 1] : EntryWord) = [1] ++ [D - 1] by rfl,
                show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
                show D - 1 + 1 = D by omega]
              change evalFun [1] D + evalFun [1, D - 1] (D - 1) = 3
              rw [h1_Dm1]
              have h0D : evalFun [1] D = 1 := by
                rw [← List.replicate_one, evalFun_replicate_one 1 D (by omega),
                  N_binom_one_right]
              omega
            have h2_Dm1 : evalFun [1, D - 1, D - 1] (D - 1) = 3 := by
              have hc : ([D - 1, D - 1] : EntryWord).count (D - 1) = 2 := by simp
              have hz_ev := (evalFun_one_z_D_Dm1 hD4 hz2).2
              rw [hc] at hz_ev
              exact hz_ev
            rw [show ([1, D - 1, D - 1] : EntryWord) = [1, D - 1] ++ [D - 1] by rfl,
              show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
              show D - 1 + 1 = D by omega]
            rw [show [1, D - 1] ++ [D - 1] = ([1, D - 1, D - 1] : EntryWord) by rfl,
              h2_Dm1, h1_D]
          have h_u3_Dm1 : evalFun ([1, D - 1, D - 1, 1] : EntryWord) (D - 1) =
              evalFun ([1, 1] : EntryWord) (D - 1) + 2 := by
            have hc : ([D - 1, D - 1] : EntryWord).count (D - 1) = 2 := by simp
            have hz_ev := hev.2
            rw [hc, ← h11_Dm1] at hz_ev
            exact hz_ev
          have h_u3_D : evalFun ([1, D - 1, D - 1, 1] : EntryWord) D =
              evalFun ([1, 1] : EntryWord) D + 7 := by
            rw [show ([1, D - 1, D - 1, 1] : EntryWord) = [1, D - 1, D - 1] ++ [1] by rfl,
              show D = (D - 1) + 1 by omega, evalFun_succ, if_neg (by omega),
              show D - 1 + 1 = D by omega, h_u2_D,
              show [1, D - 1, D - 1] ++ [1] = ([1, D - 1, D - 1, 1] : EntryWord) by rfl,
              h_u3_Dm1, h11_Dm1, hN2a, h11_D]
            omega
          exact ⟨hev.1, h_u3_Dm1, h_u3_D⟩
        have hsh_base := evalFun_shift_append_top (by omega : 2 ≤ D) 2 7
          hbase_eval.1 hbase_eval.2.1 hbase_eval.2.2 (List.replicate (n - 4) 1)
          (fun g hg => by rw [List.eq_of_mem_replicate hg]; omega)
        have hrep_n2 : ([1, 1] : EntryWord) ++ List.replicate (n - 4) 1 =
            List.replicate (n - 2) 1 := by
          change List.replicate 2 1 ++ List.replicate (n - 4) 1 = List.replicate (n - 2) 1
          rw [← List.replicate_add, show 2 + (n - 4) = n - 2 by omega]
        rw [hrep_n2, List.length_replicate,
          evalFun_replicate_one (n - 2) D (by omega)] at hsh_base
        have hle_P := evalFun_sublist hsub_P D
        omega
    have hz_allD : ∀ g ∈ z, g = D := fun g hg => by
      rcases hz_mem g hg with hdm1 | hd
      · exfalso
        rw [hdm1] at hg
        have := List.count_pos_iff.mpr hg
        omega
      · exact hd
    set m := z.length
    have hz_eq : z = List.replicate m D := List.eq_replicate_iff.mpr ⟨rfl, hz_allD⟩
    have hpD := pureD_prefix_eval hD4 hnD (m := m) (q := q)
    rw [← hz_eq, ← hP_eq] at hpD
    have ha0_eq : a0 = m + q * D := by omega
    have hE0_eq : evalFun P (D + 1) = N_binom (D + 1) (n - 2) +
        (N_binom 2 (m + 1) + m - 1 + q * (m + D + 1) + D * N_binom 2 q) +
        a0 * (n - 4) := by
      rw [hpD.2.2, ha0_eq]
    have hW := W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ n)
    have hpas1 := N_binom_pascal (j := D) (n := n) (by omega) (by omega)
    have hpas2 := N_binom_pascal (j := D) (n := n - 1) (by omega) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hpas2
    have h1_P_pos : 1 ≤ N_binom 2 (m + 1) := N_binom_pos (by omega)
    have hposN : 2 ≤ N_binom D n := by
      have := N_binom_mono D (by omega : 2 ≤ n)
      have h2 := N_binom_two_right (d := D) (by omega)
      omega
    have hD1_w : ∀ x0 y0 : ℕ, 1 ≤ x0 → x0 ≤ D → 1 ≤ y0 → y0 ≤ D →
        evalFun (P ++ [x0, y0]) D = N_binom D n - 2 →
        hD1 D (P ++ [x0, y0]) =
          evalFun P (D + 1) + evalFun (List.replicate (n - 2) 1 ++ [x0]) D + a0 +
            (N_binom D n - 2) := by
      intro x0 y0 hx0 hx0D hy0 hy0D hD_xy
      rw [hD1_eq_evalFun (by omega : 1 ≤ D) (fun g hg => by
        rcases List.mem_append.mp hg with hgP | hgy
        · exact ((cheap_prefix_decomp hD4 hnD hc).2.1.2 g hgP).2
        · simp at hgy; rcases hgy with h | h <;> rw [h] <;> omega)]
      rw [show P ++ [x0, y0] = (P ++ [x0]) ++ [y0] by simp, evalFun_succ, if_neg (by omega)]
      have hsh1 := evalFun_shift_append (by omega : 1 ≤ D) a0
        (evalFun P (D + 1) - evalFun (List.replicate (n - 2) 1) (D + 1)) hpD.1
        (by rw [evalFun_replicate_one (n - 2) D (by omega), hpD.2.1, ha0_eq])
        (by have hle_rep : evalFun (List.replicate (n - 2) 1) (D + 1) ≤ evalFun P (D + 1) := by
              rw [evalFun_replicate_one (n - 2) (D + 1) (by omega), hpD.2.2]
              omega
            omega)
        [x0] (fun g hg => by simp at hg; rw [hg]; exact hx0D)
      rw [evalFun_succ, if_neg (by omega), hsh1.2.1,
        show P ++ [x0] ++ [y0] = P ++ [x0, y0] by simp, hD_xy]
      ring
    have hx1 : 1 ≤ x := hx_valid.1
    have hy1 : 1 ≤ y := hy_valid.1
    have hx_le2 := hxy_le.1
    have hy_le3 := hxy_le.2
    rw [hr_cases, Nat.mul_zero, Nat.add_zero] at hwD_eq
    interval_cases x <;> interval_cases y
    · have h11 : evalFun (List.replicate (n - 2) 1 ++ [1, 1]) D = N_binom D n := by
        change evalFun (List.replicate (n - 2) 1 ++ List.replicate 2 1) D = N_binom D n
        rw [← List.replicate_add, show n - 2 + 2 = n by omega,
          evalFun_replicate_one n D (by omega)]
      omega
    · have h12 := evalFun_ones_1_2 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 2 = n by omega] at h12
      omega
    · have h13 := evalFun_ones_1_3 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 2 = n by omega] at h13
      have ha0_n2 : a0 = n - 2 := by omega
      have hmq : m + q * D = n - 2 := by omega
      have h1_D : evalFun (List.replicate (n - 2) 1 ++ [1]) D = N_binom D (n - 1) := by
        rw [← List.replicate_succ', show n - 2 + 1 = n - 1 by omega,
          evalFun_replicate_one (n - 1) D (by omega)]
      have hD1_actual := hD1_w 1 3 le_rfl (by omega) (by omega) (by omega)
        (by rw [← hD_eq_evalFun (by omega : 1 ≤ D), ← hw_xy]; exact hc.2.1)
      rw [← hw_xy, h1_D, hE0_eq] at hD1_actual
      rcases lt_or_ge q 2 with hq2 | hq2
      · interval_cases q
        · simp only [Nat.zero_mul, Nat.add_zero, N_binom_zero_right,
            Nat.mul_zero] at hmq hD1_actual
          rw [hmq, ha0_n2, show n - 2 + 1 = n - 1 by omega] at hD1_actual
          have hlt_w := case13_q0_cost hD4 hnD hposN hW.2 hpas1 hpas2 hD1_actual
          exact absurd hc.2.2 (not_le_of_gt hlt_w)
        · have hn_eq : n = D + 2 + m := by omega
          have hw_V : w = V_Da D m := by
            rw [hw_xy, hP_eq, hz_eq]
            simp only [V_Da, List.replicate_one, hn_eq]
            rw [show D + 2 + m - 4 = D + m - 2 by omega,
              show D + m - 1 = (D + m - 2) + 1 by omega, List.replicate_succ']
            simp [List.append_assoc]
          have h3a8 : 3 * m + 8 ≤ D := by
            by_contra hlt3
            have hgap := V_Da_gap_exact (a := m) hD4
            have hle_W : hD1 D w ≤ hD1 D (W_Dn D n) := hc.2.2
            rw [hw_V, hn_eq] at hle_W
            have hA : (0 : ℤ) ≤ 3 * (m : ℤ) + 7 - (D : ℤ) := by omega
            have hB : (0 : ℤ) ≤ (D : ℤ) + (m : ℤ) := by omega
            have hAB : (0 : ℤ) ≤
                (3 * (m : ℤ) + 7 - (D : ℤ)) * ((D : ℤ) + (m : ℤ)) :=
              mul_nonneg hA hB
            omega
          right
          exact ⟨m, hn_eq, h3a8, hw_V⟩
      · rw [ha0_n2] at hD1_actual
        have hlt_w := case13_qge2_cost hD4 hnD hq2 hmq hposN h1_P_pos hW.2 hpas1 hpas2 hD1_actual
        exact absurd hc.2.2 (not_le_of_gt hlt_w)
    · have h21 := evalFun_ones_2_1 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 2 = n by omega] at h21
      have ha0_D2 : a0 = D - 2 := by omega
      have hmq : m + q * D = D - 2 := by omega
      have hq0 : q = 0 := by
        by_contra hq1
        have : D ≤ q * D := Nat.le_mul_of_pos_left _ (by omega)
        omega
      subst hq0
      have hm_eq : m = D - 2 := by omega
      left
      rw [hw_xy, hP_eq, hz_eq, hm_eq]
      simp only [W_Dn, List.replicate_zero, List.append_nil]
      rw [show n - 3 = 1 + (n - 4) by omega, List.replicate_add, List.replicate_one]
      simp [List.append_assoc]
    · exfalso
      have h22 := evalFun_ones_2_2 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 2 = n by omega] at h22
      have ha0_D1 : a0 = D - 1 := by omega
      have hmq : m + q * D = D - 1 := by omega
      have hq0 : q = 0 := by
        by_contra hq1
        have : D ≤ q * D := Nat.le_mul_of_pos_left _ (by omega)
        omega
      subst hq0
      have hm_eq : m = D - 1 := by omega
      have h2_D := evalFun_ones_2 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega] at h2_D
      have hD1_actual := hD1_w 2 2 (by omega) (by omega) (by omega) (by omega)
        (by rw [← hD_eq_evalFun (by omega : 1 ≤ D), ← hw_xy]; exact hc.2.1)
      rw [← hw_xy, hE0_eq, hm_eq, ha0_D1] at hD1_actual
      simp only [Nat.zero_mul, Nat.add_zero, N_binom_zero_right, Nat.mul_zero] at hD1_actual
      rw [show D - 1 + 1 = D by omega] at hD1_actual
      have hlt_w := case22_cost hD4 hnD hposN h2_D hW.2 hpas1 hpas2 hD1_actual
      have hle_W : hD1 D w ≤ hD1 D (W_Dn D n) := hc.2.2
      omega
    · exfalso
      have h23 := evalFun_ones_2_3 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 2 = n by omega] at h23
      have ha0_eq23 : a0 = D + n - 3 := by omega
      have hmq : m + q * D = D + n - 3 := by omega
      have h2_D := evalFun_ones_2 (k := n - 2) (d := D) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega] at h2_D
      have hD1_actual := hD1_w 2 3 (by omega) (by omega) (by omega) (by omega)
        (by rw [← hD_eq_evalFun (by omega : 1 ≤ D), ← hw_xy]; exact hc.2.1)
      rw [← hw_xy, hE0_eq] at hD1_actual
      have hlt_w : hD1 D (W_Dn D n) < hD1 D w := by
        rcases lt_or_ge q 2 with hq2 | hq2
        · interval_cases q
          · simp only [Nat.zero_mul, Nat.add_zero, N_binom_zero_right,
              Nat.mul_zero] at hmq hD1_actual
            rw [ha0_eq23, ← hmq] at hD1_actual
            exact case23_q0_cost hD4 hnD hmq hposN h2_D h1_P_pos hW.2 hpas1 hpas2 hD1_actual
          · simp only [Nat.one_mul, N_binom_one_right, Nat.mul_one] at hmq hD1_actual
            have hm_eq : m = n - 3 := by omega
            rw [ha0_eq23] at hD1_actual
            exact case23_q1_cost hD4 hnD hm_eq hposN h2_D h1_P_pos hW.2 hpas1 hpas2 hD1_actual
        · rw [ha0_eq23] at hD1_actual
          exact case23_qge2_cost hD4 hnD hq2 hmq hposN h2_D h1_P_pos hW.2 hpas1 hpas2 hD1_actual
      have hle_W : hD1 D w ≤ hD1 D (W_Dn D n) := hc.2.2
      omega
  · intro h
    rcases h with rfl | ⟨a, rfl, h3a8, rfl⟩
    · exact ⟨W_Dn_valid (by omega), (W_Dn_eval (by omega) (by omega)).1, le_rfl⟩
    · have hbt := V_Da_beats_W_Dn h3a8
      exact ⟨V_Da_valid (by omega), hbt.1.trans (W_Dn_eval (by omega) (by omega)).1, hbt.2.le⟩

/-! ### Section 5: Sharp Threshold `n₀(D)` and Uniqueness Theorems -/

private theorem D_le_n0_exact (D : ℕ) : D ≤ n0_exact D := by
  unfold n0_exact
  split_ifs <;> omega

private theorem no_V_Da_above_n0 {D n : ℕ} (hn : n0_exact D ≤ n) :
    ∀ a : ℕ, n = D + 2 + a → ¬ (3 * a + 8 ≤ D) := by
  intro a ha h3a8
  unfold n0_exact at hn
  split_ifs at hn <;> omega

/-- **Sharp Optimality at `N_D(n) - 2` (`D ≥ 4, n ≥ n₀(D)`):**
`F_nest D (N_D(n) - 2) = hD1 D (W_{D,n})` without per-dimension axioms. -/
theorem top_minus_two_optimal_sharp {D n : ℕ} (hD4 : 4 ≤ D) (hn : n0_exact D ≤ n) :
    Optimal D n := by
  have hnD : D ≤ n := (D_le_n0_exact D).trans hn
  have hW := W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ n)
  refine F_nest_eq_of_min (W_Dn_valid (by omega)) hW.1 fun w hw hDx => ?_
  by_contra hlt
  have hle : hD1 D w ≤ hD1 D (W_Dn D n) := by omega
  have hc : Cheap D n w := ⟨hw, hDx, hle⟩
  have hcl := (sharp_classification hD4 hnD w).mp hc
  rcases hcl with rfl | ⟨a, ha, h3a8, _⟩
  · exact hlt le_rfl
  · exact no_V_Da_above_n0 hn a ha h3a8

/-- Non-record form of `top_minus_two_optimal_sharp` (`F_nest` equality). -/
theorem top_minus_two_exact_sharp {D n : ℕ} (hD4 : 4 ≤ D) (hn : n0_exact D ≤ n) :
    F_nest D (N_binom D n - 2) = hD1 D (W_Dn D n) :=
  top_minus_two_optimal_sharp hD4 hn

/-- Explicit closed-form `F_nest` theorem (`D ≥ 4, n ≥ n₀(D)`). -/
theorem top_minus_two_F_nest_exact {D n : ℕ} (hD4 : 4 ≤ D) (hn : n0_exact D ≤ n) :
    F_nest D (N_binom D n - 2) + (D + 2) =
      N_binom (D + 1) n + (D - 2) * (n - 1) + N_binom 2 (D - 1) := by
  have hnD : D ≤ n := (D_le_n0_exact D).trans hn
  rw [top_minus_two_exact_sharp hD4 hn]
  exact (W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ n)).2

/-- **Sharp Counterexample at `n = n₀(D) - 1` (`D ≥ 4`):**
`U_{D, D-1}` (`4 ≤ D ≤ 7`) or `V_{D, n₀(D) - D - 3}` (`D ≥ 8`) strictly beats `W_{D, n₀(D)-1}`. -/
theorem top_minus_two_sharp_counterexample {D : ℕ} (hD4 : 4 ≤ D) :
    F_nest D (N_binom D (n0_exact D - 1) - 2) < hD1 D (W_Dn D (n0_exact D - 1)) := by
  rcases lt_or_ge D 8 with hD7 | hD8
  · have hn0 : n0_exact D = D := by unfold n0_exact; simp [show D ≤ 7 by omega]
    rw [hn0]
    have hbt := U_Dn_beats_W_Dn hD4 (by omega : 3 ≤ D - 1) (by omega : D - 1 < D)
    have hle : F_nest D (N_binom D (D - 1) - 2) ≤ hD1 D (U_Dn D (D - 1)) :=
      F_nest_le_of_word (U_Dn_valid (by omega))
        (hbt.1.trans (W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ D - 1)).1)
    exact lt_of_le_of_lt hle hbt.2
  · have hn0 : n0_exact D = (4 * D + 1) / 3 := by
      unfold n0_exact; simp [show ¬ D ≤ 7 by omega]
    set a := (4 * D + 1) / 3 - D - 3
    have ha_eq : n0_exact D - 1 = D + 2 + a := by rw [hn0]; omega
    have h3a8 : 3 * a + 8 ≤ D := by omega
    rw [ha_eq]
    have hbt := V_Da_beats_W_Dn h3a8
    have hle : F_nest D (N_binom D (D + 2 + a) - 2) ≤ hD1 D (V_Da D a) :=
      F_nest_le_of_word (V_Da_valid (by omega))
        (hbt.1.trans (W_Dn_eval (by omega : 3 ≤ D) (by omega : 3 ≤ D + 2 + a)).1)
    exact lt_of_le_of_lt hle hbt.2

/-- **Sharp Cutoff Characterization:** `n₀(D)` is the exact least threshold `≥ 3` above
which `W_{D,n}` is optimal for all `n`. -/
theorem top_minus_two_sharp_threshold {D : ℕ} (hD4 : 4 ≤ D) : SharpThreshold D := by
  refine ⟨⟨?_, fun n hn => top_minus_two_optimal_sharp hD4 hn⟩, fun t ht => ?_⟩
  · have := D_le_n0_exact D; omega
  · by_contra hlt
    have hn0 : t ≤ n0_exact D - 1 := by omega
    have hopt := ht.2 (n0_exact D - 1) hn0
    have hce := top_minus_two_sharp_counterexample hD4
    rw [Optimal] at hopt
    omega

/-- **Uniqueness of `W_{D,n}` (`D ≥ 4, n ≥ n₀(D)`):** every valid normalized word
achieving `F_nest D (N_D(n) - 2)` equals `W_{D,n}`. -/
theorem top_minus_two_unique_normalized {D n : ℕ} (hD4 : 4 ≤ D) (hn : n0_exact D ≤ n)
    {w : EntryWord} (hw : ValidWord D w) (hDx : hD D w = N_binom D n - 2)
    (hD1x : hD1 D w = F_nest D (N_binom D n - 2)) :
    w = W_Dn D n := by
  have hnD : D ≤ n := (D_le_n0_exact D).trans hn
  have hopt := top_minus_two_exact_sharp hD4 hn
  have hc : Cheap D n w := ⟨hw, hDx, by rw [hD1x, hopt]⟩
  rcases (sharp_classification hD4 hnD w).mp hc with rfl | ⟨a, ha, h3a8, _⟩
  · rfl
  · exact absurd h3a8 (no_V_Da_above_n0 hn a ha)

end CbsLean.OpenProb1Sharp


