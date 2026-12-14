import CbsLean.NestedChainsComplement

/-!
# Box-Shadow Minimization, Deficit Duality, and Non-Recursive Peeling

This module develops the Kruskal–Katona lower-shadow operator `kappaSet` on colex-initial
`k`-subset families and proves:

* Superadditivity of `Macaulay.up` / `Macaulay.kk`, subadditivity of `Macaulay.low`,
  and the multiset Lemma M (`lemmaM`).
* `(P2)` large-box monotonicity (`phi_le_largeBox`, `phi_le_largeBox_kk`) in additive form
  without `Nat.sub` truncation pitfalls.
* Exact deficit duality `deficit_duality`:
  `kappaSet k (boxSize d k - c) + Macaulay.kk (d - 1) c = Nat.choose (k + d - 1) d`.
* Box-only minimization `box_min_le` and `box_min_witness` (acyclic proof of `(N)` independent of
  `γ5` Theorem A), showing that the left-packed canonical box sequence achieves `Macaulay.Phi d n`.
* Non-recursive peeling inequality `(L_Φ)` (`phi_peel_of_box`, `phi_subadditive_peel`) derived
  directly from box-shadow minimization and componentwise comparability.

All references to `Macaulay.Phi` are explicitly qualified under `open Macaulay hiding Phi`.
-/

open Finset
open scoped BigOperators

namespace CbsLean

open Macaulay hiding Phi

namespace MacaulayDeficits

/-! ### Box capacities and hockey-stick identities -/

/-- Capacity `B_k(d) = C(k + d - 1, d - 1)` of degree `k` in `d` variables (`1 ≤ d`). -/
def boxSize (d k : ℕ) : ℕ := Nat.choose (k + d - 1) (d - 1)

@[simp] theorem boxSize_one (k : ℕ) : boxSize 1 k = 1 := by
  simp [boxSize]

private theorem choose_symm_eq {n a b : ℕ} (h : a + b = n) :
    Nat.choose n a = Nat.choose n b := by
  have h1 : n - b = a := by omega
  calc Nat.choose n a = Nat.choose n (n - b) := by rw [h1]
    _ = Nat.choose n b := Nat.choose_symm (by omega)

private theorem choose_pascal {n k : ℕ} (hk : 1 ≤ k) :
    Nat.choose n (k - 1) + Nat.choose n k = Nat.choose (n + 1) k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (Nat.choose_succ_succ' n k').symm

@[simp] theorem boxSize_zero_right {d : ℕ} (_ : 1 ≤ d) : boxSize d 0 = 1 := by
  unfold boxSize
  rw [Nat.zero_add, Nat.choose_self]

theorem boxSize_eq_symm {d k : ℕ} (hd : 1 ≤ d) :
    boxSize d k = Nat.choose (k + d - 1) k := by
  unfold boxSize
  exact choose_symm_eq (by omega)

theorem boxSize_succ_eq_sum {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∑ k ∈ range (M + 1), boxSize d k = Nat.choose (M + d) d := by
  induction M with
  | zero =>
    simp [boxSize_zero_right hd]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    unfold boxSize
    have h1 : M + 1 + d - 1 = M + d := by omega
    rw [h1, Nat.add_comm (Nat.choose (M + d) d), choose_pascal hd,
        show M + d + 1 = M + 1 + d by omega]

theorem sum_Icc_choose_eq {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∑ k ∈ Icc 1 M, Nat.choose (k + d - 1) d = Nat.choose (M + d) (d + 1) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : M + 1 ∉ Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have h1 : M + 1 + d - 1 = M + d := by omega
    rw [h1, ← Nat.choose_succ_succ' (M + d) d,
        show M + d + 1 = M + 1 + d by omega]

/-! ### Superadditivity, degree monotonicity, and Lemma M -/

theorem up_one_add (x y : ℕ) :
    Macaulay.up 1 x + Macaulay.up 1 y ≤ Macaulay.up 1 (x + y) := by
  rw [Macaulay.up_one, Macaulay.up_one, Macaulay.up_one]
  have hmul : ∀ n : ℕ, 2 * Nat.choose (n + 1) 2 = n * (n + 1) := fun n => by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdiv : 2 ∣ (n + 1) * n := Nat.even_mul_pred_self (n + 1) |>.two_dvd
    rw [Nat.mul_div_cancel' hdiv, Nat.mul_comm]
  have hx := hmul x
  have hy := hmul y
  have hxy := hmul (x + y)
  nlinarith

theorem up_add {D : ℕ} (hD : 1 ≤ D) (x y : ℕ) :
    Macaulay.up D x + Macaulay.up D y ≤ Macaulay.up D (x + y) := by
  induction D, hD using Nat.le_induction generalizing x y with
  | base => exact up_one_add x y
  | succ D hD ih =>
    have hlow : Macaulay.low (D + 1) (x + y) ≤
        Macaulay.low (D + 1) x + Macaulay.low (D + 1) y := by
      rw [← Macaulay.galois hD]
      have hx := Macaulay.le_up_low hD x
      have hy := Macaulay.le_up_low hD y
      have hup := ih (Macaulay.low (D + 1) x) (Macaulay.low (D + 1) y)
      omega
    have hS : Macaulay.S (D + 1) x + Macaulay.S (D + 1) y ≤ Macaulay.S (D + 1) (x + y) := by
      have h1 := Macaulay.low_le_self (D + 1) x
      have h2 := Macaulay.low_le_self (D + 1) y
      have h3 := Macaulay.low_le_self (D + 1) (x + y)
      simp only [Macaulay.S] at *
      omega
    suffices H : ∀ n a b, a + b ≤ n →
        Macaulay.up (D + 1) a + Macaulay.up (D + 1) b ≤ Macaulay.up (D + 1) (a + b) from
      H (x + y) x y le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro a b hab
      rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha hb
        simp
      · have hlowab : Macaulay.low (D + 1) (a + b) ≤
            Macaulay.low (D + 1) a + Macaulay.low (D + 1) b := by
          rw [← Macaulay.galois hD]
          have ha := Macaulay.le_up_low hD a
          have hb := Macaulay.le_up_low hD b
          have hup := ih (Macaulay.low (D + 1) a) (Macaulay.low (D + 1) b)
          omega
        have hSab : Macaulay.S (D + 1) a + Macaulay.S (D + 1) b ≤ Macaulay.S (D + 1) (a + b) := by
          have h1 := Macaulay.low_le_self (D + 1) a
          have h2 := Macaulay.low_le_self (D + 1) b
          have h3 := Macaulay.low_le_self (D + 1) (a + b)
          simp only [Macaulay.S] at *
          omega
        have hSlt : Macaulay.S (D + 1) (a + b) < a + b :=
          Macaulay.S_lt_self (by omega) hpos
        have hrec := ihn (Macaulay.S (D + 1) a + Macaulay.S (D + 1) b) (by omega)
          (Macaulay.S (D + 1) a) (Macaulay.S (D + 1) b) le_rfl
        have hmono := Macaulay.up_mono (D + 1) hSab
        rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ D + 1) a,
            Macaulay.up_eq_add_up_S (by omega : 1 ≤ D + 1) b,
            Macaulay.up_eq_add_up_S (by omega : 1 ≤ D + 1) (a + b)]
        omega

theorem low_subadd (D x y : ℕ) :
    Macaulay.low D (x + y) ≤ Macaulay.low D x + Macaulay.low D y := by
  rcases D with _ | D
  · simp [Macaulay.low]
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp only [Nat.zero_add, Macaulay.low_one]
      split_ifs <;> omega
    · rw [← Macaulay.galois hD]
      have hx := Macaulay.le_up_low hD x
      have hy := Macaulay.le_up_low hD y
      have hup := up_add hD (Macaulay.low (D + 1) x) (Macaulay.low (D + 1) y)
      omega

theorem S_superadd (D x y : ℕ) :
    Macaulay.S D x + Macaulay.S D y ≤ Macaulay.S D (x + y) := by
  have h1 := low_subadd D x y
  have h2 := Macaulay.low_le_self D x
  have h3 := Macaulay.low_le_self D y
  have h4 := Macaulay.low_le_self D (x + y)
  simp only [Macaulay.S]
  omega

theorem kk_superadd {D : ℕ} (hD : 1 ≤ D) (x y : ℕ) :
    Macaulay.kk D x + Macaulay.kk D y ≤ Macaulay.kk D (x + y) := by
  have h1 := Macaulay.kk_add_self hD x
  have h2 := Macaulay.kk_add_self hD y
  have h3 := Macaulay.kk_add_self hD (x + y)
  have h4 := up_add hD x y
  omega

theorem up_antitone_deg {D : ℕ} (hD : 1 ≤ D) (x : ℕ) :
    Macaulay.up (D + 1) x ≤ Macaulay.up D x := by
  induction D, hD using Nat.le_induction generalizing x with
  | base =>
    suffices H : ∀ n y, y ≤ n → Macaulay.up 2 y ≤ Macaulay.up 1 y from H x x le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro y hy
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · simp
      · have hlow12 : Macaulay.low 1 y ≤ Macaulay.low 2 y := by
          rw [Macaulay.low_one, if_neg (by omega)]
          exact Macaulay.low_pos (by omega : 1 ≤ 2) hypos
        have hS : Macaulay.S 2 y ≤ Macaulay.S 1 y := by
          simp only [Macaulay.S]
          omega
        have hS1lt : Macaulay.S 1 y < y := Macaulay.S_lt_self le_rfl hypos
        have hrec := ihn (Macaulay.S 1 y) (by omega) (Macaulay.S 1 y) le_rfl
        have hmono := Macaulay.up_mono 2 hS
        rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ 2) y, Macaulay.up_eq_add_up_S le_rfl y]
        omega
  | succ D hD ih =>
    have hlow : ∀ c, Macaulay.low (D + 1) c ≤ Macaulay.low (D + 2) c := by
      intro c
      rw [← Macaulay.galois hD]
      exact (Macaulay.le_up_low (by omega : 1 ≤ D + 1) c).trans (ih _)
    suffices H : ∀ n y, y ≤ n → Macaulay.up (D + 2) y ≤ Macaulay.up (D + 1) y from H x x le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro y hy
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · simp
      · have hS : Macaulay.S (D + 2) y ≤ Macaulay.S (D + 1) y := by
          have := hlow y
          simp only [Macaulay.S]
          omega
        have hSlt : Macaulay.S (D + 1) y < y := Macaulay.S_lt_self (by omega) hypos
        have hrec := ihn (Macaulay.S (D + 1) y) (by omega) (Macaulay.S (D + 1) y) le_rfl
        have hmono := Macaulay.up_mono (D + 2) hS
        rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ D + 2) y,
            Macaulay.up_eq_add_up_S (by omega : 1 ≤ D + 1) y]
        omega

theorem low_mono_deg {D : ℕ} (hD : 1 ≤ D) (x : ℕ) :
    Macaulay.low D x ≤ Macaulay.low (D + 1) x := by
  rcases Nat.lt_or_ge D 2 with hD1 | hD2
  · obtain rfl : D = 1 := by omega
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Macaulay.low_one, if_neg (by omega)]
      exact Macaulay.low_pos (by omega : 1 ≤ 2) hx
  · obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
    rw [← Macaulay.galois (by omega : 1 ≤ E)]
    exact (Macaulay.le_up_low (by omega : 1 ≤ E + 1) x).trans (up_antitone_deg (by omega) _)

theorem S_antitone_deg {D : ℕ} (hD : 1 ≤ D) (x : ℕ) :
    Macaulay.S (D + 1) x ≤ Macaulay.S D x := by
  have h := low_mono_deg hD x
  simp only [Macaulay.S]
  omega

private theorem up_eq_self_of_le {D n : ℕ} (hD : 1 ≤ D) (hn : n ≤ D) :
    Macaulay.up D n = n := by
  induction D, hD using Nat.le_induction generalizing n with
  | base =>
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · obtain rfl : n = 0 := by omega
      simp
    · obtain rfl : n = 1 := by omega
      rw [Macaulay.up_one]
      decide
  | succ D hD ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hlt : n - 1 < Nat.choose (D + 1) D := by
        rw [Nat.choose_succ_self_right]
        omega
      have heq : n = Nat.choose (D + 1) (D + 1) + (n - 1) := by
        rw [Nat.choose_self]
        omega
      rw [heq, Macaulay.up_split hlt, Nat.choose_self, ih (by omega)]
      omega

/-- Auxiliary: `kk D c = 0` when `c ≤ D`. -/
theorem kk_eq_zero_of_le {D c : ℕ} (hD : 1 ≤ D) (hc : c ≤ D) : Macaulay.kk D c = 0 := by
  have h1 := Macaulay.kk_add_self hD c
  have h2 := up_eq_self_of_le hD hc
  omega

/-- Additive deficit identity `S (D + 1) (C(a, D + 1) - 1) + C(a - 1, D) = C(a, D + 1) - 1`
for `D + 2 ≤ a` (`a = D + 1` reduces `Nat.choose (D + 1) (D + 1) - 1 = 0`). -/
theorem up_choose_sub_one {D a : ℕ} (hD : 1 ≤ D) (ha : D + 2 ≤ a) :
    Macaulay.S (D + 1) (Nat.choose a (D + 1) - 1) + Nat.choose (a - 1) D =
      Nat.choose a (D + 1) - 1 := by
  have hlow := Macaulay.low_choose_sub_one (by omega : 1 ≤ D + 1) ha
  have hle := Macaulay.low_le_self (D + 1) (Nat.choose a (D + 1) - 1)
  simp only [Macaulay.S]
  rw [hlow] at hle ⊢
  simp only [Nat.add_sub_cancel] at hle ⊢
  omega

/-- Endpoint `a = D + 1` case where `Nat.choose (D + 1) (D + 1) - 1 = 0`. -/
theorem up_choose_sub_one_self (D : ℕ) :
    Macaulay.S (D + 1) (Nat.choose (D + 1) (D + 1) - 1) = 0 := by
  simp [Nat.choose_self]

example : Macaulay.S 2 (Nat.choose 4 2 - 1) + Nat.choose 3 1 = Nat.choose 4 2 - 1 := by
  decide

/-- **Lemma M.** Multiset Macaulay peeling inequality (`ÁFL 2011` Thm 1 dual form):
`(a + b)^⟨k⟩ ≥ a^⟨k⟩ + min (a + b) b^⟨k - 1⟩` for `k ≥ 2`. -/
theorem lemmaM {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    Macaulay.up k a + min (a + b) (Macaulay.up (k - 1) b) ≤ Macaulay.up k (a + b) := by
  induction k, hk using Nat.le_induction generalizing a b with
  | base =>
    suffices H : ∀ n u v, u + v ≤ n →
        Macaulay.up 2 u + min (u + v) (Macaulay.up 1 v) ≤ Macaulay.up 2 (u + v) from
      H (a + b) a b le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro u v huv
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · simp
      · rcases le_or_gt (u + v) (Macaulay.up 1 v) with hle | hlt
        · rw [min_eq_left hle]
          have hlow : Macaulay.low 2 (u + v) ≤ v := (Macaulay.galois le_rfl (u + v) v).1 hle
          have hS : u ≤ Macaulay.S 2 (u + v) := by
            have := Macaulay.low_le_self 2 (u + v)
            simp only [Macaulay.S]
            omega
          have hm := Macaulay.up_mono 2 hS
          rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ 2) (u + v)]
          omega
        · rw [min_eq_right hlt.le]
          have hS1 : Macaulay.S 1 v ≤ Macaulay.low 2 u := by
            by_contra hcon
            push_neg at hcon
            have h1 : Macaulay.low 2 u ≤ Macaulay.S 1 v - 1 := by omega
            have h2 : u ≤ Macaulay.up 1 (Macaulay.S 1 v - 1) :=
              (Macaulay.galois le_rfl u (Macaulay.S 1 v - 1)).2 h1
            have h3 : Macaulay.up 1 (Macaulay.S 1 v - 1) < Macaulay.up 1 (Macaulay.S 1 v) :=
              Macaulay.up_strictMono le_rfl (by omega)
            have h4 := Macaulay.up_eq_add_up_S le_rfl v
            omega
          have hlow2 : Macaulay.low 2 (u + v) ≤ Macaulay.low 2 u + Macaulay.low 1 v := by
            rw [← Macaulay.galois le_rfl]
            have hu : u ≤ Nat.choose (Macaulay.low 2 u + 1) 2 := by
              simpa [Macaulay.up_one] using Macaulay.le_up_low le_rfl u
            rw [Macaulay.low_one, if_neg (by omega), Macaulay.up_one]
            have hS1v : Macaulay.S 1 v = v - 1 := by
              simp only [Macaulay.S, Macaulay.low_one, if_neg (by omega : v ≠ 0)]
            have hp : Nat.choose (Macaulay.low 2 u + 1 + 1) 2 =
                Nat.choose (Macaulay.low 2 u + 1) 1 + Nat.choose (Macaulay.low 2 u + 1) 2 :=
              Nat.choose_succ_succ' (Macaulay.low 2 u + 1) 1
            rw [Nat.choose_one_right] at hp
            omega
          have hS : Macaulay.S 2 u + Macaulay.S 1 v ≤ Macaulay.S 2 (u + v) := by
            have h1 := Macaulay.low_le_self 2 u
            have h2 := Macaulay.low_le_self 1 v
            have h3 := Macaulay.low_le_self 2 (u + v)
            simp only [Macaulay.S] at *
            omega
          have hup1S : Macaulay.up 1 (Macaulay.S 1 v) ≤ Macaulay.S 2 u + Macaulay.S 1 v := by
            have hup1v := Macaulay.up_eq_add_up_S le_rfl v
            have hult : Macaulay.up 1 (Macaulay.S 1 v) < u := by omega
            have hSm := Macaulay.S_mono 2 hult.le
            have hlu : Macaulay.S 2 (Macaulay.up 1 (Macaulay.S 1 v)) =
                Macaulay.up 1 (Macaulay.S 1 v) - Macaulay.S 1 v := by
              simp only [Macaulay.S, Macaulay.low_up le_rfl]
            have hle_up := Macaulay.le_up le_rfl (Macaulay.S 1 v)
            omega
          have hSlt : Macaulay.S 2 (u + v) < u + v :=
            Macaulay.S_lt_self (by omega) (by omega)
          have hrec := ihn (Macaulay.S 2 u + Macaulay.S 1 v) (by omega)
            (Macaulay.S 2 u) (Macaulay.S 1 v) le_rfl
          rw [min_eq_right hup1S] at hrec
          have hmono := Macaulay.up_mono 2 hS
          rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ 2) u,
              Macaulay.up_eq_add_up_S le_rfl v,
              Macaulay.up_eq_add_up_S (by omega : 1 ≤ 2) (u + v)]
          omega
  | succ k hk ih =>
    suffices H : ∀ n u v, u + v ≤ n →
        Macaulay.up (k + 1) u + min (u + v) (Macaulay.up k v) ≤ Macaulay.up (k + 1) (u + v) from
      H (a + b) a b le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro u v huv
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · simp
      · rcases le_or_gt (u + v) (Macaulay.up k v) with hle | hlt
        · rw [min_eq_left hle]
          have hlow : Macaulay.low (k + 1) (u + v) ≤ v :=
            (Macaulay.galois (by omega : 1 ≤ k) (u + v) v).1 hle
          have hS : u ≤ Macaulay.S (k + 1) (u + v) := by
            have := Macaulay.low_le_self (k + 1) (u + v)
            simp only [Macaulay.S]
            omega
          have hm := Macaulay.up_mono (k + 1) hS
          rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ k + 1) (u + v)]
          omega
        · rw [min_eq_right hlt.le]
          have hSk : Macaulay.S k v ≤ Macaulay.low (k + 1) u := by
            by_contra hcon
            push_neg at hcon
            have h1 : Macaulay.low (k + 1) u ≤ Macaulay.S k v - 1 := by omega
            have h2 : u ≤ Macaulay.up k (Macaulay.S k v - 1) :=
              (Macaulay.galois (by omega : 1 ≤ k) u (Macaulay.S k v - 1)).2 h1
            have h3 : Macaulay.up k (Macaulay.S k v - 1) < Macaulay.up k (Macaulay.S k v) :=
              Macaulay.up_strictMono (by omega : 1 ≤ k) (by omega)
            have h4 := Macaulay.up_eq_add_up_S (by omega : 1 ≤ k) v
            omega
          have hlowk : Macaulay.low (k + 1) (u + v) ≤
              Macaulay.low (k + 1) u + Macaulay.low k v := by
            rw [← Macaulay.galois (by omega : 1 ≤ k)]
            have h1 := Macaulay.le_up_low (by omega : 1 ≤ k) u
            have h2 := Macaulay.le_up_low (by omega : 1 ≤ k - 1) v
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq] at h2
            have hsum : v ≤ Macaulay.low (k + 1) u + Macaulay.low k v := by
              have hls := Macaulay.low_le_self k v
              simp only [Macaulay.S] at hSk
              omega
            have hM := ih (Macaulay.low (k + 1) u) (Macaulay.low k v)
            have hmin : v ≤ min (Macaulay.low (k + 1) u + Macaulay.low k v)
                (Macaulay.up (k - 1) (Macaulay.low k v)) := le_min hsum h2
            omega
          have hS : Macaulay.S (k + 1) u + Macaulay.S k v ≤ Macaulay.S (k + 1) (u + v) := by
            have h1 := Macaulay.low_le_self (k + 1) u
            have h2 := Macaulay.low_le_self k v
            have h3 := Macaulay.low_le_self (k + 1) (u + v)
            simp only [Macaulay.S] at *
            omega
          have hupkS : Macaulay.up k (Macaulay.S k v) ≤ Macaulay.S (k + 1) u + Macaulay.S k v := by
            have hupkv := Macaulay.up_eq_add_up_S (by omega : 1 ≤ k) v
            have hult : Macaulay.up k (Macaulay.S k v) < u := by omega
            have hSm := Macaulay.S_mono (k + 1) hult.le
            have hlu : Macaulay.S (k + 1) (Macaulay.up k (Macaulay.S k v)) =
                Macaulay.up k (Macaulay.S k v) - Macaulay.S k v := by
              simp only [Macaulay.S, Macaulay.low_up (by omega : 1 ≤ k)]
            have hle_up := Macaulay.le_up (by omega : 1 ≤ k) (Macaulay.S k v)
            omega
          have hSlt : Macaulay.S (k + 1) (u + v) < u + v :=
            Macaulay.S_lt_self (by omega) (by omega)
          have hrec := ihn (Macaulay.S (k + 1) u + Macaulay.S k v) (by omega)
            (Macaulay.S (k + 1) u) (Macaulay.S k v) le_rfl
          rw [min_eq_right hupkS] at hrec
          have hmono := Macaulay.up_mono (k + 1) hS
          rw [Macaulay.up_eq_add_up_S (by omega : 1 ≤ k + 1) u,
              Macaulay.up_eq_add_up_S (by omega : 1 ≤ k) v,
              Macaulay.up_eq_add_up_S (by omega : 1 ≤ k + 1) (u + v)]
          omega

/-! ### `(P2)` Large-box monotonicity -/

theorem phi_le_largeBox_step {d M x : ℕ} (hd : 2 ≤ d) (hx : x ≤ Nat.choose (M + d) d)
    (hM : Nat.choose (M + d + 1) (d + 1) ≤
      Macaulay.Phi d x + Macaulay.up (d - 1) (Nat.choose (M + d) d - x)) :
    Nat.choose (M + 1 + d + 1) (d + 1) ≤
      Macaulay.Phi d x + Macaulay.up (d - 1) (Nat.choose (M + 1 + d) d - x) := by
  have hP1 : Nat.choose (M + 1 + d) d =
      Nat.choose (M + d) (d - 1) + Nat.choose (M + d) d := by
    obtain ⟨E, rfl⟩ : ∃ E, d = E + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e : M + 1 + (E + 1) = M + (E + 1) + 1 := by omega
    rw [e, Nat.choose_succ_succ', Nat.add_comm]
  have hP2 : Nat.choose (M + 1 + d + 1) (d + 1) =
      Nat.choose (M + d + 1) d + Nat.choose (M + d + 1) (d + 1) := by
    have e : M + 1 + d + 1 = M + d + 1 + 1 := by omega
    rw [e, Nat.choose_succ_succ', Nat.add_comm]
  have hsub : Nat.choose (M + 1 + d) d - x =
      (Nat.choose (M + d) d - x) + Nat.choose (M + d) (d - 1) := by
    omega
  have hup := up_add (by omega : 1 ≤ d - 1)
    (Nat.choose (M + d) d - x) (Nat.choose (M + d) (d - 1))
  have huc := Macaulay.up_choose (by omega : 1 ≤ d - 1) (M + d)
  have he : d - 1 + 1 = d := by omega
  rw [he] at huc
  rw [hsub, hP2]
  omega

/-- **(P2)** Large-box lower bound in additive form (`2 ≤ d`, `x ≤ C(M + d, d)`). -/
theorem phi_le_largeBox {d M x : ℕ} (hd : 2 ≤ d) (hx : x ≤ Nat.choose (M + d) d) :
    Nat.choose (M + d + 1) (d + 1) ≤
      Macaulay.Phi d x + Macaulay.up (d - 1) (Nat.choose (M + d) d - x) := by
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · induction M with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_zero, Nat.choose_self, Macaulay.Phi_zero_right, Nat.zero_add]
      have h := Macaulay.le_up (by omega : 1 ≤ d - 1) 1
      omega
    | succ M ih =>
      exact phi_le_largeBox_step hd (Nat.zero_le _) (ih (Nat.zero_le _))
  · obtain ⟨h1, h2⟩ := Macaulay.ctop_spec (by omega : 1 ≤ d) hxpos
    have hb := Macaulay.le_ctop (by omega : 1 ≤ d) hxpos
    set b := Macaulay.ctop d x with hb_def
    have hband := Macaulay.Phi_band hd h1 h2
    have hble : b ≤ M + d := by
      by_contra hcon
      push_neg at hcon
      have hle : M + d ≤ b - 1 := by omega
      have hch := Nat.choose_le_choose d hle
      omega
    set M0 := b - d with hM0
    have hM0_eq : M0 + d = b := by omega
    have hM0_le : M0 ≤ M := by omega
    have hbase : Nat.choose (M0 + d + 1) (d + 1) ≤
        Macaulay.Phi d x + Macaulay.up (d - 1) (Nat.choose (M0 + d) d - x) := by
      rw [hM0_eq, hband]
    have hx0 : x ≤ Nat.choose (M0 + d) d := by
      rw [hM0_eq]
      exact h2
    clear h1 h2 hband hble
    induction M, hM0_le using Nat.le_induction with
    | base => exact hbase
    | succ k hkm ih =>
      have hxk : x ≤ Nat.choose (k + d) d :=
        le_trans hx0 (Nat.choose_le_choose d (by omega))
      exact phi_le_largeBox_step hd hxk (ih hxk)

/-- `(P2)` expressed via `Macaulay.kk (d - 1)`. -/
theorem phi_le_largeBox_kk {d M x : ℕ} (hd : 2 ≤ d) (hx : x ≤ Nat.choose (M + d) d) :
    x + Nat.choose (M + d + 1) (d + 1) ≤
      Macaulay.Phi d x + Nat.choose (M + d) d + Macaulay.kk (d - 1) (Nat.choose (M + d) d - x) := by
  have h1 := phi_le_largeBox hd hx
  have h2 := Macaulay.kk_add_self (by omega : 1 ≤ d - 1) (Nat.choose (M + d) d - x)
  omega

/-! ### Kruskal–Katona lower shadow `kappaSet` and Galois duality with `Macaulay.S` -/

/-- Kruskal–Katona lower shadow `κ_k(b)` of the first `b` `k`-subsets in colex order. -/
def kappaSet : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b =>
      if b = 0 then 0
      else Nat.choose (Macaulay.top (k + 1) b) k +
        kappaSet k (b - Nat.choose (Macaulay.top (k + 1) b) (k + 1))

@[simp] theorem kappaSet_zero_left (b : ℕ) : kappaSet 0 b = 0 := by simp [kappaSet]
@[simp] theorem kappaSet_zero_right (k : ℕ) : kappaSet k 0 = 0 := by
  cases k <;> simp [kappaSet]

theorem kappaSet_one {b : ℕ} (hb : 0 < b) : kappaSet 1 b = 1 := by
  rw [kappaSet, if_neg (by omega)]
  simp [kappaSet_zero_left]

theorem kappaSet_split {k a r : ℕ} (ha : k + 1 ≤ a) (h : r < Nat.choose a k) :
    kappaSet (k + 1) (Nat.choose a (k + 1) + r) = Nat.choose a k + kappaSet k r := by
  have hx : Nat.choose a (k + 1) + r ≠ 0 := by
    have hp := Nat.choose_pos ha
    omega
  rw [kappaSet, if_neg hx, Macaulay.top_split h, Nat.add_sub_cancel_left]

theorem kappaSet_choose {k a : ℕ} (hk : 1 ≤ k) (ha : k ≤ a) :
    kappaSet k (Nat.choose a k) = Nat.choose a (k - 1) := by
  obtain ⟨E, rfl⟩ : ∃ E, k = E + 1 := ⟨k - 1, by omega⟩
  have h := kappaSet_split (k := E) (a := a) (r := 0) ha (Nat.choose_pos (by omega : E ≤ a))
  rw [Nat.add_zero, kappaSet_zero_right, Nat.add_zero] at h
  simpa using h

theorem add_kappaSet_lt_choose {k a r : ℕ} (hk : 1 ≤ k) (hr : r < Nat.choose a k) :
    r + kappaSet k r < Nat.choose (a + 1) k := by
  induction k, hk using Nat.le_induction generalizing a r with
  | base =>
    rw [Nat.choose_one_right] at hr ⊢
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · rw [kappaSet_one hrpos]; omega
  | succ k hk ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [kappaSet_zero_right, Nat.zero_add]
      have hka : k + 1 ≤ a := by
        by_contra hcon
        rw [Nat.choose_eq_zero_of_lt (by omega : a < k + 1)] at hr
        omega
      exact Nat.choose_pos (by omega : k + 1 ≤ a + 1)
    · obtain ⟨u, r', rfl, hr', hu⟩ := Macaulay.exists_split k hrpos
      have hua : u < a := by
        by_contra hcon
        push_neg at hcon
        have hch := Nat.choose_le_choose (k + 1) hcon
        omega
      rw [kappaSet_split hu hr']
      have hrec := ih (a := u) (r := r') hr'
      have hp1 : Nat.choose u (k + 1) + Nat.choose u k = Nat.choose (u + 1) (k + 1) := by
        rw [Nat.add_comm]
        exact (Nat.choose_succ_succ' u k).symm
      have hp2 : Nat.choose (u + 1) (k + 1) + Nat.choose (u + 1) k =
          Nat.choose (u + 2) (k + 1) := by
        rw [Nat.add_comm]
        exact (Nat.choose_succ_succ' (u + 1) k).symm
      have hle : Nat.choose (u + 2) (k + 1) ≤ Nat.choose (a + 1) (k + 1) :=
        Nat.choose_le_choose _ (by omega)
      omega

theorem S_add_kappaSet {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    Macaulay.S k (b + kappaSet k b) = b := by
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [kappaSet_one hb]
      simp only [Macaulay.S, Macaulay.low_one, if_neg (by omega : b + 1 ≠ 0)]
      omega
  | succ k hk ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · obtain ⟨a, r, rfl, hr, ha⟩ := Macaulay.exists_split k hb
      rw [kappaSet_split ha hr]
      have hp : Nat.choose a (k + 1) + Nat.choose a k = Nat.choose (a + 1) (k + 1) := by
        rw [Nat.add_comm]
        exact (Nat.choose_succ_succ' a k).symm
      have hlt := add_kappaSet_lt_choose hk hr
      have heq : Nat.choose a (k + 1) + r + (Nat.choose a k + kappaSet k r) =
          Nat.choose (a + 1) (k + 1) + (r + kappaSet k r) := by omega
      rw [heq, Macaulay.S_split hlt (by omega : k + 1 ≤ a + 1), Nat.add_sub_cancel, ih r]

theorem S_add_kappaSet_sub_one {k : ℕ} (hk : 1 ≤ k) {b : ℕ} (hb : 0 < b) :
    Macaulay.S k (b + kappaSet k b - 1) = b - 1 := by
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    rw [kappaSet_one hb, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos (b - 1) with h0 | hpos
    · have : b = 1 := by omega
      subst this
      simp [Macaulay.S, Macaulay.low_one]
    · have hbne : b ≠ 0 := by omega
      simp only [Macaulay.S, Macaulay.low_one, if_neg hbne]
  | succ k hk ih =>
    obtain ⟨a, r, rfl, hr, ha⟩ := Macaulay.exists_split k hb
    rw [kappaSet_split ha hr]
    have hp : Nat.choose a (k + 1) + Nat.choose a k = Nat.choose (a + 1) (k + 1) := by
      rw [Nat.add_comm]
      exact (Nat.choose_succ_succ' a k).symm
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [kappaSet_zero_right, Nat.add_zero]
      have hsum : Nat.choose a (k + 1) + Nat.choose a k = Nat.choose (a + 1) (k + 1) := hp
      rw [hsum]
      simp only [Macaulay.S,
        Macaulay.low_choose_sub_one (by omega : 1 ≤ k + 1) (by omega : k + 1 + 1 ≤ a + 1)]
      rw [Nat.add_sub_cancel, show k + 1 - 1 = k by rfl]
      omega
    · have hlt := add_kappaSet_lt_choose hk hr
      have heq : Nat.choose a (k + 1) + r + (Nat.choose a k + kappaSet k r) - 1 =
          Nat.choose (a + 1) (k + 1) + (r + kappaSet k r - 1) := by omega
      rw [heq, Macaulay.S_split (by omega : r + kappaSet k r - 1 < Nat.choose (a + 1) k)
          (by omega : k + 1 ≤ a + 1), Nat.add_sub_cancel, ih hrpos]
      omega

/-- Galois equivalence between Green's hyperplane-restriction operator `Macaulay.S` and
`b ↦ b + kappaSet k b`: `b ≤ Macaulay.S k a ↔ b + kappaSet k b ≤ a` (`1 ≤ k`). -/
theorem le_S_iff_add_kappaSet {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    b ≤ Macaulay.S k a ↔ b + kappaSet k b ≤ a := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp at hcon
    · have ha : a ≤ b + kappaSet k b - 1 := by omega
      have hS := Macaulay.S_mono k ha
      rw [S_add_kappaSet_sub_one hk hb] at hS
      omega
  · intro h
    have hS := Macaulay.S_mono k h
    rw [S_add_kappaSet hk b] at hS
    exact hS

theorem kappaSet_mono {k : ℕ} (hk : 1 ≤ k) : Monotone (kappaSet k) := by
  refine monotone_nat_of_le_succ fun b => ?_
  by_contra hcon
  push_neg at hcon
  have hle : (b + 1) + kappaSet k (b + 1) ≤ b + kappaSet k b := by omega
  have hS := Macaulay.S_mono k hle
  rw [S_add_kappaSet hk (b + 1), S_add_kappaSet hk b] at hS
  omega

theorem kappaSet_mono_deg {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    kappaSet k b ≤ kappaSet (k + 1) b := by
  have h1 : b ≤ Macaulay.S k (b + kappaSet (k + 1) b) := by
    calc b = Macaulay.S (k + 1) (b + kappaSet (k + 1) b) := (S_add_kappaSet (by omega) b).symm
      _ ≤ Macaulay.S k (b + kappaSet (k + 1) b) := S_antitone_deg hk _
  have h2 := (le_S_iff_add_kappaSet hk (b + kappaSet (k + 1) b) b).1 h1
  omega

theorem kappaSet_subadd {k : ℕ} (hk : 1 ≤ k) (x y : ℕ) :
    kappaSet k (x + y) ≤ kappaSet k x + kappaSet k y := by
  have h1 : x + y ≤ Macaulay.S k (x + kappaSet k x + (y + kappaSet k y)) := by
    calc x + y = Macaulay.S k (x + kappaSet k x) + Macaulay.S k (y + kappaSet k y) := by
          rw [S_add_kappaSet hk x, S_add_kappaSet hk y]
      _ ≤ Macaulay.S k (x + kappaSet k x + (y + kappaSet k y)) := S_superadd k _ _
  have h2 := (le_S_iff_add_kappaSet hk _ (x + y)).1 h1
  omega

/-! ### Exact Deficit Duality and `kappaSet_peel` -/

theorem deficit_duality_aux (s : ℕ) :
    ∀ k r c, k + r ≤ s → 1 ≤ k → 1 ≤ r → c ≤ Nat.choose (k + r) r →
      kappaSet k (Nat.choose (k + r) r - c) + Macaulay.kk r c = Nat.choose (k + r) (r + 1) := by
  induction s with
  | zero =>
    intro k r c _ hk _ _
    omega
  | succ s ih =>
    intro k r c hs hk hr hc
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · rw [Nat.sub_zero, Macaulay.kk_zero_right, Nat.add_zero]
      rw [choose_symm_eq (by omega : r + k = k + r), kappaSet_choose hk (by omega : k ≤ k + r)]
      exact choose_symm_eq (by omega : (k - 1) + (r + 1) = k + r)
    · rcases eq_or_lt_of_le hc with rfl | hclt
      · rw [Nat.sub_self, kappaSet_zero_right, Nat.zero_add]
        have hkk := Macaulay.kk_add_self hr (Nat.choose (k + r) r)
        have hup := Macaulay.up_choose hr (k + r)
        have hp : Nat.choose (k + r + 1) (r + 1) =
            Nat.choose (k + r) r + Nat.choose (k + r) (r + 1) :=
          Nat.choose_succ_succ' (k + r) r
        omega
      · rcases Nat.lt_or_ge k 2 with hk1 | hk2
        · obtain rfl : k = 1 := by omega
          have hcr : c ≤ r := by
            rw [Nat.add_comm 1 r, Nat.choose_succ_self_right] at hclt
            omega
          have hpos : 0 < Nat.choose (1 + r) r - c := by omega
          rw [kappaSet_one hpos, kk_eq_zero_of_le hr hcr, Nat.add_zero,
              Nat.add_comm 1 r, Nat.choose_self]
        · rcases Nat.lt_or_ge r 2 with hr1 | hr2
          · obtain rfl : r = 1 := by omega
            rw [Nat.choose_one_right] at hc hclt
            rcases Nat.lt_or_ge c k with hck | hck
            · have hlt : k - c < Nat.choose k (k - 1) := by
                rw [choose_symm_eq (by omega : (k - 1) + 1 = k), Nat.choose_one_right]
                omega
              have heq : Nat.choose (k + 1) 1 - c = Nat.choose k k + (k - c) := by
                rw [Nat.choose_one_right, Nat.choose_self]
                omega
              have hsp := kappaSet_split (k := k - 1) (a := k) (r := k - c) (by omega)
              rw [show k - 1 + 1 = k by omega] at hsp
              rw [heq, hsp hlt, choose_symm_eq (by omega : (k - 1) + 1 = k), Nat.choose_one_right]
              have hrec := ih (k - 1) 1 c (by omega) (by omega) le_rfl (by
                rw [Nat.choose_one_right]; omega)
              have he1 : k - 1 + 1 = k := by omega
              rw [he1, Nat.choose_one_right, show (1 : ℕ) + 1 = 2 by rfl] at hrec
              have hp : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 :=
                Nat.choose_succ_succ' k 1
              rw [Nat.choose_one_right] at hp
              rw [show (1 : ℕ) + 1 = 2 by rfl]
              omega
            · have hc_eq : c = k := by omega
              rw [hc_eq]
              have hsub : Nat.choose (k + 1) 1 - k = 1 := by
                rw [Nat.choose_one_right]; omega
              have hk_one : kappaSet k 1 = k := by
                rw [← Nat.choose_self k, kappaSet_choose hk (le_refl k),
                    choose_symm_eq (by omega : (k - 1) + 1 = k), Nat.choose_one_right]
              rw [show (1 : ℕ) + 1 = 2 by rfl, hsub, hk_one]
              have hkk := Macaulay.kk_add_self le_rfl k
              rw [Macaulay.up_one] at hkk
              have hp : Nat.choose (k + 1) 2 = k + Nat.choose k 2 := by
                rw [Nat.choose_succ_succ', Nat.choose_one_right]
              linarith
          · have hp1 : Nat.choose (k + r) r =
                Nat.choose (k + r - 1) (r - 1) + Nat.choose (k + r - 1) r := by
              obtain ⟨m, hm⟩ : ∃ m, k + r = m + 1 := ⟨k + r - 1, by omega⟩
              obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              rw [hm, hr']
              simp only [Nat.add_sub_cancel]
              exact Nat.choose_succ_succ' m r'
            have hp2 : Nat.choose (k + r) (r + 1) =
                Nat.choose (k + r - 1) r + Nat.choose (k + r - 1) (r + 1) := by
              obtain ⟨m, hm⟩ : ∃ m, k + r = m + 1 := ⟨k + r - 1, by omega⟩
              rw [hm]
              simp only [Nat.add_sub_cancel]
              exact Nat.choose_succ_succ' m r
            rcases le_or_gt (Nat.choose (k + r - 1) r) c with hbig | hsmall
            · set c' := c - Nat.choose (k + r - 1) r
              have hc'lt : c' < Nat.choose (k + r - 1) (r - 1) := by omega
              have hce : c = Nat.choose (k + r - 1) r + c' := by omega
              have hkk_sp : Macaulay.kk r c =
                  Nat.choose (k + r - 1) (r + 1) + Macaulay.kk (r - 1) c' := by
                obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
                rw [hce, hr']
                simp only [Nat.add_sub_cancel]
                exact Macaulay.kk_split (D := r') (a := k + (r' + 1) - 1) (r := c')
                  (by simpa [hr'] using hc'lt)
              have hsub_eq : Nat.choose (k + r) r - c =
                  Nat.choose (k + r - 1) (r - 1) - c' := by omega
              have hrec := ih k (r - 1) c' (by omega) hk (by omega) (by
                rw [show k + (r - 1) = k + r - 1 by omega]
                exact hc'lt.le)
              rw [show k + (r - 1) = k + r - 1 by omega, show r - 1 + 1 = r by omega] at hrec
              rw [hsub_eq, hkk_sp, hp2]
              omega
            · set b' := Nat.choose (k + r - 1) r - c
              have hb'lt : b' < Nat.choose (k + r - 1) (k - 1) := by
                rw [choose_symm_eq (by omega : (k - 1) + r = k + r - 1)]
                omega
              have hsub_eq : Nat.choose (k + r) r - c =
                  Nat.choose (k + r - 1) k + b' := by
                rw [choose_symm_eq (by omega : (r - 1) + k = k + r - 1)] at hp1
                omega
              have hkap_sp : kappaSet k (Nat.choose (k + r - 1) k + b') =
                  Nat.choose (k + r - 1) (k - 1) + kappaSet (k - 1) b' := by
                obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                rw [hk']
                simp only [Nat.add_sub_cancel]
                exact kappaSet_split (k := k') (a := k' + 1 + r - 1) (r := b')
                  (by omega) (by simpa [hk'] using hb'lt)
              have hrec := ih (k - 1) r c (by omega) (by omega) hr (by
                rw [show k - 1 + r = k + r - 1 by omega]
                exact hsmall.le)
              rw [show k - 1 + r = k + r - 1 by omega] at hrec
              have hsym : Nat.choose (k + r - 1) (k - 1) = Nat.choose (k + r - 1) r :=
                choose_symm_eq (by omega : (k - 1) + r = k + r - 1)
              rw [hsub_eq, hkap_sp, hsym, hp2]
              dsimp only [b'] at *
              omega

/-- **Exact Deficit Duality:** `κ_k(B_k - c) + c^{(d - 1)} = C(k + d - 1, d)`
for `2 ≤ d`, `1 ≤ k`, `c ≤ boxSize d k`. -/
theorem deficit_duality {d k c : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hc : c ≤ boxSize d k) :
    kappaSet k (boxSize d k - c) + Macaulay.kk (d - 1) c = Nat.choose (k + d - 1) d := by
  have hc' : c ≤ Nat.choose (k + (d - 1)) (d - 1) := by
    unfold boxSize at hc
    rwa [show k + d - 1 = k + (d - 1) by omega] at hc
  have h := deficit_duality_aux (k + (d - 1)) k (d - 1) c le_rfl hk (by omega) hc'
  have e1 : k + (d - 1) = k + d - 1 := by omega
  have e2 : d - 1 + 1 = d := by omega
  rw [e1, e2] at h
  simpa [boxSize] using h

theorem le_choose_add_one {j m : ℕ} (hj : 1 ≤ j) : m ≤ Nat.choose (m + j) j := by
  induction j, hj using Nat.le_induction generalizing m with
  | base => simp
  | succ j hj ih =>
    induction m with
    | zero => simp
    | succ m ihm =>
      have h1 := ih (m := m + 1)
      have hp : Nat.choose (m + 1 + (j + 1)) (j + 1) =
          Nat.choose (m + (j + 1)) j + Nat.choose (m + (j + 1)) (j + 1) := by
        have e : m + 1 + (j + 1) = (m + (j + 1)) + 1 := by omega
        rw [e, Nat.choose_succ_succ']
      have e2 : m + (j + 1) = (m + 1) + j := by omega
      rw [e2] at hp
      omega

/-- Set-shadow peeling inequality (dual to `lemmaM` via `deficit_duality`):
`κ_j(a + b) ≤ max (κ_j(a)) b + κ_{j-1}(b)`. -/
theorem kappaSet_peel {j : ℕ} (hj : 1 ≤ j) (a b : ℕ) :
    kappaSet j (a + b) ≤ max (kappaSet j a) b + kappaSet (j - 1) b := by
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · obtain rfl : j = 1 := by omega
    simp only [Nat.sub_self, kappaSet_zero_left, Nat.add_zero]
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hab
    · rw [h0, kappaSet_zero_right]
      exact Nat.zero_le _
    · rw [kappaSet_one hab]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp only [Nat.add_zero] at hab ⊢
        rw [kappaSet_one hab]
        exact le_max_left _ _
      · exact le_trans hb (le_max_right _ _)
  · set d := a + b + 2 with hd_def
    have hd : 2 ≤ d := by omega
    have ha_le : a ≤ boxSize d j := by
      unfold boxSize
      rw [choose_symm_eq (by omega : (d - 1) + j = j + d - 1)]
      calc a ≤ d - 1 := by omega
        _ ≤ Nat.choose ((d - 1) + j) j := le_choose_add_one (by omega)
        _ = Nat.choose (j + d - 1) j := by congr 1; omega
    have hb_le : b ≤ boxSize (d + 1) (j - 1) := by
      unfold boxSize
      have e : j - 1 + (d + 1) - 1 = j + d - 1 := by omega
      rw [e, show d + 1 - 1 = d by omega, choose_symm_eq (by omega : d + (j - 1) = j + d - 1)]
      calc b ≤ d := by omega
        _ ≤ Nat.choose (d + (j - 1)) (j - 1) := le_choose_add_one (by omega)
        _ = Nat.choose (j + d - 1) (j - 1) := by congr 1; omega
    have hp_box : boxSize d j + boxSize (d + 1) (j - 1) = boxSize (d + 1) j := by
      unfold boxSize
      have e1 : j - 1 + (d + 1) - 1 = j + d - 1 := by omega
      have e2 : j + (d + 1) - 1 = (j + d - 1) + 1 := by omega
      have e3 : d + 1 - 1 = d := by omega
      rw [e1, e2, e3, choose_pascal (by omega : 1 ≤ d)]
    set u := boxSize d j - a with hu_def
    set v := boxSize (d + 1) (j - 1) - b with hv_def
    have hu_eq : boxSize d j - u = a := by omega
    have hv_eq : boxSize (d + 1) (j - 1) - v = b := by omega
    have huv_le : u + v ≤ boxSize (d + 1) j := by omega
    have huv_eq : boxSize (d + 1) j - (u + v) = a + b := by omega
    have hdu1 := deficit_duality hd (by omega : 1 ≤ j) (by omega : u ≤ boxSize d j)
    rw [hu_eq] at hdu1
    have hdu2 := deficit_duality (by omega : 2 ≤ d + 1) (by omega : 1 ≤ j - 1)
      (by omega : v ≤ boxSize (d + 1) (j - 1))
    rw [hv_eq, show d + 1 - 1 = d by omega, show j - 1 + (d + 1) - 1 = j + d - 1 by omega] at hdu2
    have hdu3 := deficit_duality (by omega : 2 ≤ d + 1) (by omega : 1 ≤ j) huv_le
    rw [huv_eq, show d + 1 - 1 = d by omega, show j + (d + 1) - 1 = j + d by omega] at hdu3
    have hM := lemmaM hd v u
    rw [Nat.add_comm v u] at hM
    have hkk_u := Macaulay.kk_add_self (by omega : 1 ≤ d - 1) u
    have hkk_v := Macaulay.kk_add_self (by omega : 1 ≤ d) v
    have hkk_uv := Macaulay.kk_add_self (by omega : 1 ≤ d) (u + v)
    have hP_top : Nat.choose (j + d - 1) d + Nat.choose (j + d - 1) (d + 1) =
        Nat.choose (j + d) (d + 1) := by
      rw [show j + d = (j + d - 1) + 1 by omega]
      exact (Nat.choose_succ_succ' (j + d - 1) d).symm
    have hP_box : boxSize (d + 1) (j - 1) = Nat.choose (j + d - 1) d := by
      unfold boxSize
      rw [show j - 1 + (d + 1) - 1 = j + d - 1 by omega, show d + 1 - 1 = d by omega]
    rcases le_or_gt (u + v) (Macaulay.up (d - 1) u) with hmin | hmin
    · rw [min_eq_left hmin] at hM
      omega
    · rw [min_eq_right hmin.le] at hM
      omega

/-! ### `η2` Box-Only Minimization (Independent of `γ5` Theorem A) -/

private theorem kappaSet_mono_deg_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (b : ℕ) :
    kappaSet i b ≤ kappaSet j b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact le_trans ih (kappaSet_mono_deg (by omega) b)

private theorem card_Icc_one (k : ℕ) : (Icc 1 k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp only [mem_Icc]; omega
    rw [Finset.card_eq_sum_ones, h, Finset.sum_insert hnot, ← Finset.card_eq_sum_ones, ih]
    omega

private theorem choose_two_le_sum_of_pos_finset (S : Finset ℕ) (hpos : ∀ k ∈ S, 1 ≤ k) :
    Nat.choose S.card 2 ≤ ∑ k ∈ S, (k - 1) := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.1 hn]
    simp
  | succ c ih =>
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    set m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hcard : (S.erase m).card = c := by
      rw [Finset.card_erase_of_mem hmS, hn]
      simp
    have hpos' : ∀ k ∈ S.erase m, 1 ≤ k := fun k hk => hpos k (Finset.mem_of_mem_erase hk)
    have hih := ih (S.erase m) hpos' hcard
    have hsub : S.erase m ⊆ Icc 1 (m - 1) := by
      intro x hx
      have hxS := (Finset.mem_erase.1 hx).2
      have hx_le := Finset.le_max' S x hxS
      have hne := (Finset.mem_erase.1 hx).1
      exact Finset.mem_Icc.2 ⟨hpos x hxS, by omega⟩
    have hm_bound : c ≤ m - 1 := by
      have hle := Finset.card_le_card hsub
      rw [card_Icc_one, hcard] at hle
      exact hle
    have hsum_er : ∑ k ∈ S, (k - 1) = (m - 1) + ∑ k ∈ S.erase m, (k - 1) :=
      (Finset.add_sum_erase S (fun k => k - 1) hmS).symm
    have hp : Nat.choose (c + 1) 2 = Nat.choose c 1 + Nat.choose c 2 :=
      Nat.choose_succ_succ' c 1
    rw [Nat.choose_one_right] at hp
    omega

theorem box_min_le_d1 (n M : ℕ) (b : ℕ → ℕ)
    (hbox : ∀ k ∈ Icc 1 M, b k ≤ boxSize 1 k)
    (hsum : 1 + ∑ k ∈ Icc 1 M, b k = n) :
    Macaulay.Phi 1 n ≤ n + ∑ k ∈ Icc 1 M, kappaSet k (b k) := by
  have hb01 : ∀ k ∈ Icc 1 M, b k = 0 ∨ b k = 1 := fun k hk => by
    have := hbox k hk
    rw [boxSize_one] at this
    omega
  set S := (Icc 1 M).filter (fun k => b k = 1) with hS_def
  have hS_card : S.card = n - 1 := by
    have hs1 : ∑ k ∈ Icc 1 M, b k = S.card := by
      calc ∑ k ∈ Icc 1 M, b k
          = ∑ k ∈ Icc 1 M, if b k = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rcases hb01 k hk with h0 | h1
            · simp [h0]
            · simp [h1]
        _ = S.card := by rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    omega
  have hS_sum : ∑ k ∈ Icc 1 M, kappaSet k (b k) = ∑ k ∈ S, k := by
    calc ∑ k ∈ Icc 1 M, kappaSet k (b k)
        = ∑ k ∈ Icc 1 M, if b k = 1 then k else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rcases hb01 k hk with h0 | h1
          · simp [h0]
          · have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
            rw [h1, if_pos rfl, show (1 : ℕ) = Nat.choose k k from (Nat.choose_self k).symm,
                kappaSet_choose hk1 (le_refl k), choose_symm_eq (by omega : (k - 1) + 1 = k),
                Nat.choose_one_right]
      _ = ∑ k ∈ S, k := by rw [← Finset.sum_filter]
  have hpos : ∀ k ∈ S, 1 ≤ k := fun k hk => (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
  have hchoose : Nat.choose S.card 2 ≤ ∑ k ∈ S, (k - 1) :=
    choose_two_le_sum_of_pos_finset S hpos
  rw [hS_card] at hchoose
  have hsum_k : ∑ k ∈ S, k = S.card + ∑ k ∈ S, (k - 1) := by
    have : ∑ k ∈ S, k = ∑ k ∈ S, (1 + (k - 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have := hpos k hk
      omega
    rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Macaulay.Phi_one, Macaulay.up_one, hS_sum, hsum_k, hS_card]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · have hp : Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 :=
      Nat.choose_succ_succ' n 1
    have hp2 : Nat.choose n 2 = Nat.choose (n - 1) 1 + Nat.choose (n - 1) 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact Nat.choose_succ_succ' m 1
    rw [Nat.choose_one_right] at hp hp2
    omega

theorem box_min_le_d2 {d n M : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (b : ℕ → ℕ)
    (hbox : ∀ k ∈ Icc 1 M, b k ≤ boxSize d k)
    (hsum : 1 + ∑ k ∈ Icc 1 M, b k = n) :
    Macaulay.Phi d n ≤ n + ∑ k ∈ Icc 1 M, kappaSet k (b k) := by
  classical
  suffices H : ∀ w : ℕ, ∀ f : ℕ → ℕ,
      (∀ k ∈ Icc 1 M, f k ≤ boxSize d k) →
      1 + ∑ k ∈ Icc 1 M, f k = n →
      ∑ k ∈ Icc 1 M, k * f k ≤ w →
      Macaulay.Phi d n ≤ n + ∑ k ∈ Icc 1 M, kappaSet k (f k) from
    H (∑ k ∈ Icc 1 M, k * b k) b hbox hsum le_rfl
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro f hfbox hfsum hfw
    by_cases hpush : ∃ i ∈ Icc 1 M, ∃ j ∈ Icc 1 M, i < j ∧ f i < boxSize d i ∧ 0 < f j
    · obtain ⟨i, hi, j, hj, hij, hfi, hfj⟩ := hpush
      set t := min (boxSize d i - f i) (f j) with ht_def
      have ht_pos : 0 < t := lt_min (by omega) hfj
      let f' : ℕ → ℕ := fun k => if k = i then f i + t else if k = j then f j - t else f k
      have hf'box : ∀ k ∈ Icc 1 M, f' k ≤ boxSize d k := fun k hk => by
        dsimp only [f']
        by_cases hki : k = i
        · subst hki; rw [if_pos rfl]; omega
        · by_cases hkj : k = j
          · subst hkj; rw [if_neg hki, if_pos rfl]; have := hfbox k hk; omega
          · rw [if_neg hki, if_neg hkj]; exact hfbox k hk
      have hf'sum : 1 + ∑ k ∈ Icc 1 M, f' k = n := by
        have hs : ∑ k ∈ Icc 1 M, f' k = ∑ k ∈ Icc 1 M, f k := by
          have hij_ne : i ≠ j := by omega
          have hi_s : ∑ k ∈ Icc 1 M, (if k = i then f i + t else if k = j then f j - t else f k) =
              (f i + t) + (f j - t) + ∑ k ∈ (Icc 1 M).erase i |>.erase j, f k := by
            rw [← Finset.add_sum_erase _ _ hi]
            have hj' : j ∈ (Icc 1 M).erase i := Finset.mem_erase.2 ⟨hij_ne.symm, hj⟩
            rw [← Finset.add_sum_erase _ _ hj']
            simp only [ite_true, hij_ne.symm, ite_false]
            have hcongr : ∑ k ∈ ((Icc 1 M).erase i).erase j,
                (if k = i then f i + t else if k = j then f j - t else f k) =
                ∑ k ∈ ((Icc 1 M).erase i).erase j, f k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne1 : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
              have hne2 : k ≠ j := (Finset.mem_erase.1 hk).1
              simp [hne1, hne2]
            rw [hcongr]
            omega
          have hs0 : ∑ k ∈ Icc 1 M, f k = f i + f j + ∑ k ∈ ((Icc 1 M).erase i).erase j, f k := by
            rw [← Finset.add_sum_erase _ _ hi]
            have hj' : j ∈ (Icc 1 M).erase i := Finset.mem_erase.2 ⟨hij_ne.symm, hj⟩
            rw [← Finset.add_sum_erase _ _ hj']
            omega
          dsimp only [f']
          rw [hi_s, hs0]
          omega
        omega
      have hf'w : ∑ k ∈ Icc 1 M, k * f' k < w := by
        have hij_ne : i ≠ j := by omega
        have hj' : j ∈ (Icc 1 M).erase i := Finset.mem_erase.2 ⟨hij_ne.symm, hj⟩
        have h1 : ∑ k ∈ Icc 1 M, k * f' k =
            i * (f i + t) + j * (f j - t) + ∑ k ∈ ((Icc 1 M).erase i).erase j, k * f k := by
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj']
          have hcongr : ∑ k ∈ ((Icc 1 M).erase i).erase j, k * f' k =
              ∑ k ∈ ((Icc 1 M).erase i).erase j, k * f k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne1 : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            have hne2 : k ≠ j := (Finset.mem_erase.1 hk).1
            simp [f', hne1, hne2]
          rw [hcongr]
          simp [f', hij_ne.symm]
          omega
        have h2 : ∑ k ∈ Icc 1 M, k * f k =
            i * f i + j * f j + ∑ k ∈ ((Icc 1 M).erase i).erase j, k * f k := by
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj']
          omega
        have hmul : i * (f i + t) + j * (f j - t) < i * f i + j * f j := by
          have hle1 : t ≤ f j := min_le_right _ _
          rw [Nat.mul_add, Nat.mul_sub]
          have hle2 : j * t ≤ j * f j := Nat.mul_le_mul_left j hle1
          have hlt3 : i * t < j * t := Nat.mul_lt_mul_of_pos_right hij ht_pos
          omega
        omega
      have hcost_pair : kappaSet i (f' i) + kappaSet j (f' j) ≤
          kappaSet i (f i) + kappaSet j (f j) := by
        have hi_eq : f' i = f i + t := by simp [f']
        have hj_eq : f' j = f j - t := by
          dsimp only [f']
          rw [if_neg (by omega : j ≠ i), if_pos rfl]
        rw [hi_eq, hj_eq]
        have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
        rcases le_or_gt (f i + f j) (boxSize d i) with hle | hgt
        · have ht_eq : t = f j := min_eq_right (by omega)
          rw [ht_eq, Nat.sub_self, kappaSet_zero_right, Nat.add_zero]
          calc kappaSet i (f i + f j) ≤ kappaSet i (f i) + kappaSet i (f j) :=
                kappaSet_subadd hi1 _ _
            _ ≤ kappaSet i (f i) + kappaSet j (f j) := by
                have hmono := kappaSet_mono_deg_le hi1 hij.le (f j)
                omega
        · have ht_eq : t = boxSize d i - f i := min_eq_left (by omega)
          set ci := boxSize d i - f i
          set cj := boxSize d j - f j
          have hbox_j := hfbox j hj
          have hsub_i : f i + t = boxSize d i := by omega
          have hsub_j : f j - t = boxSize d j - (ci + cj) := by omega
          have hci_le : ci ≤ boxSize d i := Nat.sub_le _ _
          have hcj_le : cj ≤ boxSize d j := Nat.sub_le _ _
          have hcij_le : ci + cj ≤ boxSize d j := by omega
          have hd1 := deficit_duality hd hi1 hci_le
          have hd2 := deficit_duality hd (by omega : 1 ≤ j) hcj_le
          have hd3 := deficit_duality hd hi1 (Nat.zero_le (boxSize d i))
          rw [Nat.sub_zero, Macaulay.kk_zero_right, Nat.add_zero] at hd3
          have hd4 := deficit_duality hd (by omega : 1 ≤ j) hcij_le
          have hkk := kk_superadd (by omega : 1 ≤ d - 1) ci cj
          rw [hsub_i, hsub_j]
          have hfi_eq : boxSize d i - ci = f i := by omega
          have hfj_eq : boxSize d j - cj = f j := by omega
          rw [hfi_eq] at hd1
          rw [hfj_eq] at hd2
          omega
      have hcost : ∑ k ∈ Icc 1 M, kappaSet k (f' k) ≤ ∑ k ∈ Icc 1 M, kappaSet k (f k) := by
        have hij_ne : i ≠ j := by omega
        have hj' : j ∈ (Icc 1 M).erase i := Finset.mem_erase.2 ⟨hij_ne.symm, hj⟩
        have h1 : ∑ k ∈ Icc 1 M, kappaSet k (f' k) =
            kappaSet i (f' i) + kappaSet j (f' j) +
              ∑ k ∈ ((Icc 1 M).erase i).erase j, kappaSet k (f k) := by
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj']
          have hcongr : ∑ k ∈ ((Icc 1 M).erase i).erase j, kappaSet k (f' k) =
              ∑ k ∈ ((Icc 1 M).erase i).erase j, kappaSet k (f k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne1 : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            have hne2 : k ≠ j := (Finset.mem_erase.1 hk).1
            simp [f', hne1, hne2]
          rw [hcongr]
          omega
        have h2 : ∑ k ∈ Icc 1 M, kappaSet k (f k) =
            kappaSet i (f i) + kappaSet j (f j) +
              ∑ k ∈ ((Icc 1 M).erase i).erase j, kappaSet k (f k) := by
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj']
          omega
        omega
      have hrec := ih (∑ k ∈ Icc 1 M, k * f' k) hf'w f' hf'box hf'sum le_rfl
      omega
    · push_neg at hpush
      rcases eq_or_lt_of_le hn with rfl | hn2
      · have hf0 : ∀ k ∈ Icc 1 M, f k = 0 := fun k hk => by
          have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hk
          omega
        have h1 : Macaulay.Phi d 1 = 1 := by
          have := Macaulay.Phi_choose (by omega : 1 ≤ d) d
          simpa using this
        have h0 : ∑ k ∈ Icc 1 M, kappaSet k (f k) = 0 := Finset.sum_eq_zero fun k hk => by
          rw [hf0 k hk, kappaSet_zero_right]
        omega
      · have hex : ∃ k ∈ Icc 1 M, 0 < f k := by
          by_contra hcon
          push_neg at hcon
          have h0 : ∑ k ∈ Icc 1 M, f k = 0 :=
            Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (hcon k hk)
          omega
        set S := (Icc 1 M).filter (fun k => 0 < f k)
        have hSne : S.Nonempty := by
          obtain ⟨k, hk, hfk⟩ := hex
          exact ⟨k, Finset.mem_filter.2 ⟨hk, hfk⟩⟩
        set K := S.max' hSne with hK_def
        have hKS : K ∈ S := Finset.max'_mem S hSne
        have hK_Icc : K ∈ Icc 1 M := (Finset.mem_filter.1 hKS).1
        have hK_pos : 0 < f K := (Finset.mem_filter.1 hKS).2
        have hK1 : 1 ≤ K := (Finset.mem_Icc.1 hK_Icc).1
        have hKM : K ≤ M := (Finset.mem_Icc.1 hK_Icc).2
        have hfull : ∀ i ∈ Icc 1 (K - 1), f i = boxSize d i := fun i hi => by
          have hi_icc := Finset.mem_Icc.1 hi
          have hi_Icc : i ∈ Icc 1 M := Finset.mem_Icc.2 ⟨hi_icc.1, by omega⟩
          have := hpush i hi_Icc K hK_Icc (by omega)
          have hle := hfbox i hi_Icc
          omega
        have hzero : ∀ k ∈ Icc (K + 1) M, f k = 0 := fun k hk => by
          have hk_icc := Finset.mem_Icc.1 hk
          by_contra hne
          have hmem : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hk_icc.2⟩, by omega⟩
          have hle := Finset.le_max' S k hmem
          omega
        have hsum_split : ∑ k ∈ Icc 1 M, f k =
            (∑ k ∈ Icc 1 (K - 1), boxSize d k) + f K := by
          have h1 : Icc 1 M = Icc 1 K ∪ Icc (K + 1) M := by
            ext k; simp only [mem_union, mem_Icc]; omega
          have hdisj : Disjoint (Icc 1 K) (Icc (K + 1) M) := by
            rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
          have h2 : Icc 1 K = insert K (Icc 1 (K - 1)) := by
            ext k; simp only [mem_insert, mem_Icc]; omega
          have hnot : K ∉ Icc 1 (K - 1) := by simp only [mem_Icc]; omega
          have hz_sum : ∑ k ∈ Icc (K + 1) M, f k = 0 := Finset.sum_eq_zero hzero
          rw [h1, Finset.sum_union hdisj, hz_sum, add_zero, h2, Finset.sum_insert hnot]
          have hcongr : ∑ k ∈ Icc 1 (K - 1), f k = ∑ k ∈ Icc 1 (K - 1), boxSize d k :=
            Finset.sum_congr rfl hfull
          rw [hcongr]
          omega
        have hbox_sum : 1 + ∑ k ∈ Icc 1 (K - 1), boxSize d k = Nat.choose (K - 1 + d) d := by
          have hs := boxSize_succ_eq_sum (by omega : 1 ≤ d) (K - 1)
          have hsplit : range (K - 1 + 1) = insert 0 (Icc 1 (K - 1)) := by
            ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
          have hnot : 0 ∉ Icc 1 (K - 1) := by simp
          rw [hsplit, Finset.sum_insert hnot, boxSize_zero_right (by omega)] at hs
          exact hs
        have hK_le : f K ≤ boxSize d K := hfbox K hK_Icc
        set c := boxSize d K - f K with hc_def
        have hc_le : c ≤ boxSize d K := Nat.sub_le _ _
        have hc_lt : c < boxSize d K := by omega
        have hn_eq : n = Nat.choose (K + d) d - c := by
          have hP : Nat.choose (K - 1 + d) d + boxSize d K = Nat.choose (K + d) d := by
            unfold boxSize
            have e1 : K + d - 1 = K - 1 + d := by omega
            have e2 : K + d = (K - 1 + d) + 1 := by omega
            rw [e1, e2, Nat.add_comm (Nat.choose (K - 1 + d) d), choose_pascal (by omega : 1 ≤ d)]
          omega
        have hband1 : Nat.choose (K + d - 1) d < n := by
          have hP : Nat.choose (K + d) d =
              Nat.choose (K + d - 1) (d - 1) + Nat.choose (K + d - 1) d := by
            calc Nat.choose (K + d) d
                = Nat.choose ((K + d - 1) + 1) d := by congr 1; omega
              _ = Nat.choose (K + d - 1) (d - 1) + Nat.choose (K + d - 1) d :=
                (choose_pascal (by omega : 1 ≤ d)).symm
          have hboxK : boxSize d K = Nat.choose (K + d - 1) (d - 1) := rfl
          have hbox_sum' : 1 + ∑ k ∈ Icc 1 (K - 1), boxSize d k = Nat.choose (K + d - 1) d := by
            rwa [show K - 1 + d = K + d - 1 by omega] at hbox_sum
          omega
        have hband2 : n ≤ Nat.choose (K + d) d := by omega
        have hPhi := Macaulay.Phi_band hd hband1 hband2
        have hcost_split : ∑ k ∈ Icc 1 M, kappaSet k (f k) =
            (∑ k ∈ Icc 1 (K - 1), Nat.choose (k + d - 1) d) + kappaSet K (f K) := by
          have h1 : Icc 1 M = Icc 1 K ∪ Icc (K + 1) M := by
            ext k; simp only [mem_union, mem_Icc]; omega
          have hdisj : Disjoint (Icc 1 K) (Icc (K + 1) M) := by
            rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
          have h2 : Icc 1 K = insert K (Icc 1 (K - 1)) := by
            ext k; simp only [mem_insert, mem_Icc]; omega
          have hnot : K ∉ Icc 1 (K - 1) := by simp only [mem_Icc]; omega
          have hz_cost : ∑ k ∈ Icc (K + 1) M, kappaSet k (f k) = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [hzero k hk, kappaSet_zero_right]
          rw [h1, Finset.sum_union hdisj, hz_cost, add_zero, h2, Finset.sum_insert hnot]
          have hcongr : ∑ k ∈ Icc 1 (K - 1), kappaSet k (f k) =
              ∑ k ∈ Icc 1 (K - 1), Nat.choose (k + d - 1) d := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
            rw [hfull k hk, boxSize_eq_symm (by omega), kappaSet_choose hk1 (by omega),
                choose_symm_eq (by omega : (k - 1) + d = k + d - 1)]
          rw [hcongr]
          omega
        have hdu := deficit_duality hd hK1 hc_le
        have hfk_eq : boxSize d K - c = f K := by omega
        rw [hfk_eq] at hdu
        have hhs := sum_Icc_choose_eq (by omega : 1 ≤ d) (K - 1)
        have e1 : K - 1 + d = K + d - 1 := by omega
        rw [e1] at hhs
        have hP_K : Nat.choose (K + d - 1) (d + 1) + Nat.choose (K + d - 1) d =
            Nat.choose (K + d) (d + 1) := by
          rw [show K + d = (K + d - 1) + 1 by omega, Nat.add_comm]
          exact (Nat.choose_succ_succ' (K + d - 1) d).symm
        have hP_top : Nat.choose (K + d) d + Nat.choose (K + d) (d + 1) =
            Nat.choose (K + d + 1) (d + 1) :=
          (Nat.choose_succ_succ' (K + d) d).symm
        have hkk_eq := Macaulay.kk_add_self (by omega : 1 ≤ d - 1) c
        have hsub_c : Nat.choose (K + d) d - n = c := by omega
        rw [hsub_c] at hPhi
        omega

/-- **η2 Box-Only Minimization** (independent of `γ5` Theorem A):
For all `d ≥ 1`, `n ≥ 1`, and any box-bounded sequence `(b_k)` with `1 + ∑_{k=1}^M b_k = n`,
`Macaulay.Phi d n ≤ n + ∑_{k=1}^M κ_k(b_k)`. -/
theorem box_min_le {d n M : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (b : ℕ → ℕ)
    (hbox : ∀ k ∈ Icc 1 M, b k ≤ boxSize d k)
    (hsum : 1 + ∑ k ∈ Icc 1 M, b k = n) :
    Macaulay.Phi d n ≤ n + ∑ k ∈ Icc 1 M, kappaSet k (b k) := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · obtain rfl : d = 1 := by omega
    exact box_min_le_d1 n M b hbox hsum
  · exact box_min_le_d2 hd2 hn b hbox hsum

/-! ### Canonical Box Sequence and Non-Recursive `(L_Φ)` -/

/-- Canonical left-packed box sequence achieving `Macaulay.Phi d n` (`n = 0` gives all `0`;
`n ≥ 1` has `u 0 = 1` and fills `boxSize d k` from left up to band `ctop d n - d`). -/
def canonicalBoxSeq (d n k : ℕ) : ℕ :=
  if n = 0 then 0
  else if d = 0 then 0
  else if k = 0 then 1
  else if k < Macaulay.ctop d n - d then boxSize d k
  else if k = Macaulay.ctop d n - d then n - Nat.choose ((Macaulay.ctop d n - d) - 1 + d) d
  else 0

theorem canonicalBoxSeq_zero_n (d k : ℕ) : canonicalBoxSeq d 0 k = 0 := by
  simp [canonicalBoxSeq]

private theorem sum_Icc_id (m : ℕ) : ∑ k ∈ Icc 1 m, k = Nat.choose (m + 1) 2 := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp only [mem_Icc]; omega
    rw [hI, Finset.sum_insert hnot, ihm, Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]

theorem canonicalBoxSeq_spec {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    let M := Macaulay.ctop d n - d
    (∀ k ∈ Icc 1 M, canonicalBoxSeq d n k ≤ boxSize d k) ∧
    (∀ k < M, 1 ≤ k → canonicalBoxSeq d n k = boxSize d k) ∧
    (∀ k > M, canonicalBoxSeq d n k = 0) ∧
    1 + ∑ k ∈ Icc 1 M, canonicalBoxSeq d n k = n ∧
    n + ∑ k ∈ Icc 1 M, kappaSet k (canonicalBoxSeq d n k) = Macaulay.Phi d n := by
  obtain ⟨h1, h2⟩ := Macaulay.ctop_spec hd hn
  have hle := Macaulay.le_ctop hd hn
  set b := Macaulay.ctop d n
  set M := b - d
  have hMb : M + d = b := by omega
  have hb_eq : Nat.choose (b - 1) d < n ∧ n ≤ Nat.choose b d := ⟨h1, h2⟩
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have hbd : b = d := by omega
    rw [hbd, Nat.choose_self] at hb_eq
    have hn1 : n = 1 := by omega
    have hPhi1 : Macaulay.Phi d 1 = 1 := by
      have := Macaulay.Phi_choose hd d
      simpa using this
    rw [hM0]
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩
    · simp at hk
    · omega
    · simp only [canonicalBoxSeq, if_neg (by omega : n ≠ 0), if_neg (by omega : d ≠ 0),
        if_neg (by omega : k ≠ 0)]
      change (if k < M then boxSize d k else if k = M then n - Nat.choose (M - 1 + d) d else 0) = 0
      rw [if_neg (by omega : ¬ k < M), if_neg (by omega : k ≠ M)]
    · simp [hn1]
    · simp [hn1, hPhi1]
  · have hbox : ∀ k ∈ Icc 1 M, canonicalBoxSeq d n k ≤ boxSize d k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hkM : k ≤ M := (Finset.mem_Icc.1 hk).2
      simp only [canonicalBoxSeq, if_neg (by omega : n ≠ 0), if_neg (by omega : d ≠ 0),
        if_neg (by omega : k ≠ 0)]
      change (if k < M then boxSize d k
        else if k = M then n - Nat.choose (M - 1 + d) d else 0) ≤ boxSize d k
      split_ifs with hlt heq
      · exact le_rfl
      · have hP : Nat.choose b d = Nat.choose (b - 1) (d - 1) + Nat.choose (b - 1) d :=
          Macaulay.ctop_spec_aux hd (by omega)
        have hboxM : boxSize d M = Nat.choose (b - 1) (d - 1) := by
          unfold boxSize
          congr 1; omega
        have e : M - 1 + d = b - 1 := by omega
        rw [e]
        rw [heq]
        omega
      · exact Nat.zero_le _
    have hfull : ∀ k < M, 1 ≤ k → canonicalBoxSeq d n k = boxSize d k := fun k hk hk1 => by
      simp only [canonicalBoxSeq, if_neg (by omega : n ≠ 0), if_neg (by omega : d ≠ 0),
        if_neg (by omega : k ≠ 0)]
      exact if_pos hk
    have hzero : ∀ k > M, canonicalBoxSeq d n k = 0 := fun k hk => by
      simp only [canonicalBoxSeq, if_neg (by omega : n ≠ 0), if_neg (by omega : d ≠ 0),
        if_neg (by omega : k ≠ 0)]
      change (if k < M then boxSize d k else if k = M then n - Nat.choose (M - 1 + d) d else 0) = 0
      rw [if_neg (by omega : ¬ k < M), if_neg (by omega : k ≠ M)]
    have hsplit : Icc 1 M = insert M (Icc 1 (M - 1)) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    have hnot : M ∉ Icc 1 (M - 1) := by simp only [mem_Icc]; omega
    have hsum_box : 1 + ∑ k ∈ Icc 1 (M - 1), boxSize d k = Nat.choose (M - 1 + d) d := by
      have hs := boxSize_succ_eq_sum hd (M - 1)
      have hs1 : range (M - 1 + 1) = insert 0 (Icc 1 (M - 1)) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      have h0not : 0 ∉ Icc 1 (M - 1) := by simp
      rw [hs1, Finset.sum_insert h0not, boxSize_zero_right hd] at hs
      exact hs
    have hMval : canonicalBoxSeq d n M = n - Nat.choose (M - 1 + d) d := by
      simp only [canonicalBoxSeq, if_neg (by omega : n ≠ 0), if_neg (by omega : d ≠ 0),
        if_neg (by omega : M ≠ 0)]
      change (if M < M then boxSize d M else if M = M then n - Nat.choose (M - 1 + d) d else 0) = _
      rw [if_neg (lt_irrefl _), if_pos rfl]
    have hsum_eq : 1 + ∑ k ∈ Icc 1 M, canonicalBoxSeq d n k = n := by
      rw [hsplit, Finset.sum_insert hnot]
      have hcongr : ∑ k ∈ Icc 1 (M - 1), canonicalBoxSeq d n k = ∑ k ∈ Icc 1 (M - 1), boxSize d k :=
        Finset.sum_congr rfl fun k hk => hfull k (by have := (Finset.mem_Icc.1 hk).2; omega)
          (Finset.mem_Icc.1 hk).1
      have e : M - 1 + d = b - 1 := by omega
      have hlt_n : Nat.choose (M - 1 + d) d < n := by rw [e]; exact h1
      rw [hcongr, hMval]
      omega
    have hcost_eq : n + ∑ k ∈ Icc 1 M, kappaSet k (canonicalBoxSeq d n k) = Macaulay.Phi d n := by
      rcases Nat.lt_or_ge d 2 with hd1 | hd2
      · obtain rfl : d = 1 := by omega
        have hb_n : b = n := by
          rw [Nat.choose_one_right, Nat.choose_one_right] at hb_eq
          omega
        have hMn : M = n - 1 := by omega
        have hcongr : ∑ k ∈ Icc 1 M, kappaSet k (canonicalBoxSeq 1 n k) = ∑ k ∈ Icc 1 M, k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hkM : k ≤ M := (Finset.mem_Icc.1 hk).2
          have hck : canonicalBoxSeq 1 n k = 1 := by
            simp only [canonicalBoxSeq, if_neg (by omega : n ≠ 0), if_neg (by omega : (1 : ℕ) ≠ 0),
              if_neg (by omega : k ≠ 0)]
            change (if k < M then boxSize 1 k
              else if k = M then n - Nat.choose (M - 1 + 1) 1 else 0) = 1
            split_ifs with hlt heq
            · exact boxSize_one k
            · rw [Nat.choose_one_right, show M - 1 + 1 = M by omega]
              omega
            · omega
          rw [hck, show (1 : ℕ) = Nat.choose k k from (Nat.choose_self k).symm,
              kappaSet_choose hk1 (le_refl k), choose_symm_eq (by omega : (k - 1) + 1 = k),
              Nat.choose_one_right]
        have hsum_k : ∑ k ∈ Icc 1 (n - 1), k = Nat.choose n 2 := by
          have := sum_Icc_id (n - 1)
          rwa [show n - 1 + 1 = n by omega] at this
        rw [hcongr, hMn, hsum_k, Macaulay.Phi_one, Macaulay.up_one]
        have hp : Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 :=
          Nat.choose_succ_succ' n 1
        rw [Nat.choose_one_right] at hp
        omega
      · rw [hsplit, Finset.sum_insert hnot]
        have hcongr : ∑ k ∈ Icc 1 (M - 1), kappaSet k (canonicalBoxSeq d n k) =
            ∑ k ∈ Icc 1 (M - 1), Nat.choose (k + d - 1) d := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          rw [hfull k (by have := (Finset.mem_Icc.1 hk).2; omega) hk1,
              boxSize_eq_symm hd, kappaSet_choose hk1 (by omega),
              choose_symm_eq (by omega : (k - 1) + d = k + d - 1)]
        set c := Nat.choose b d - n
        have hP : Nat.choose b d = Nat.choose (b - 1) (d - 1) + Nat.choose (b - 1) d :=
          Macaulay.ctop_spec_aux hd (by omega)
        have hboxM : boxSize d M = Nat.choose (b - 1) (d - 1) := by
          unfold boxSize; congr 1; omega
        have e : M - 1 + d = b - 1 := by omega
        have hMval' : canonicalBoxSeq d n M = boxSize d M - c := by
          rw [hMval, e]
          omega
        have hc_le : c ≤ boxSize d M := by omega
        have hdu := deficit_duality hd2 hMpos hc_le
        rw [show M + d - 1 = b - 1 by omega] at hdu
        have hhs := sum_Icc_choose_eq hd (M - 1)
        rw [e] at hhs
        have hPhi := Macaulay.Phi_band hd2 h1 h2
        have hsub_c : Nat.choose b d - n = c := rfl
        rw [hsub_c] at hPhi
        have hkk := Macaulay.kk_add_self (by omega : 1 ≤ d - 1) c
        have hp_b : Nat.choose (b - 1) (d + 1) + Nat.choose (b - 1) d =
            Nat.choose b (d + 1) := by
          rw [show b = (b - 1) + 1 by omega, Nat.add_comm]
          exact (Nat.choose_succ_succ' (b - 1) d).symm
        have hp_top : Nat.choose b d + Nat.choose b (d + 1) =
            Nat.choose (b + 1) (d + 1) :=
          (Nat.choose_succ_succ' b d).symm
        rw [hcongr, hMval', hhs]
        omega
    exact ⟨hbox, hfull, hzero, hsum_eq, hcost_eq⟩

theorem box_min_witness {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ M : ℕ,
      (∀ k ∈ Icc 1 M, canonicalBoxSeq d n k ≤ boxSize d k) ∧
      1 + ∑ k ∈ Icc 1 M, canonicalBoxSeq d n k = n ∧
      n + ∑ k ∈ Icc 1 M, kappaSet k (canonicalBoxSeq d n k) = Macaulay.Phi d n := by
  refine ⟨Macaulay.ctop d n - d, ?_, ?_, ?_⟩
  · exact (canonicalBoxSeq_spec hd hn).1
  · exact (canonicalBoxSeq_spec hd hn).2.2.2.1
  · exact (canonicalBoxSeq_spec hd hn).2.2.2.2

/-- A sequence `f : ℕ → ℕ` is prefix-packed with respect to capacities `C : ℕ → ℕ`
on `Icc 1 M` if for some threshold `p`, `f k = C k` for `1 ≤ k < p`, `f p ≤ C p`, and
`f k = 0` for `p < k ≤ M`. Any two prefix-packed sequences for the same `C` are globally
componentwise comparable. -/
def IsPrefixPacked (C f : ℕ → ℕ) (M : ℕ) : Prop :=
  ∃ p : ℕ, (∀ k ∈ Icc 1 M, k < p → f k = C k) ∧
           (p ∈ Icc 1 M → f p ≤ C p) ∧
           (∀ k ∈ Icc 1 M, p < k → f k = 0)

theorem prefixPacked_comparable {C f g : ℕ → ℕ} {M : ℕ}
    (hf : IsPrefixPacked C f M) (hg : IsPrefixPacked C g M) :
    (∀ k ∈ Icc 1 M, f k ≤ g k) ∨ (∀ k ∈ Icc 1 M, g k ≤ f k) := by
  obtain ⟨pf, hf1, hf2, hf3⟩ := hf
  obtain ⟨pg, hg1, hg2, hg3⟩ := hg
  rcases lt_trichotomy pf pg with hlt | rfl | hgt
  · left
    intro k hk
    rcases lt_trichotomy k pf with h1 | rfl | h3
    · rw [hf1 k hk h1, hg1 k hk (lt_trans h1 hlt)]
    · rw [hg1 k hk hlt]
      exact hf2 hk
    · rw [hf3 k hk h3]
      exact Nat.zero_le _
  · by_cases hmem : pf ∈ Icc 1 M
    · rcases le_or_gt (f pf) (g pf) with hle | hgt
      · left
        intro k hk
        rcases lt_trichotomy k pf with h1 | rfl | h3
        · rw [hf1 k hk h1, hg1 k hk h1]
        · exact hle
        · rw [hf3 k hk h3, hg3 k hk h3]
      · right
        intro k hk
        rcases lt_trichotomy k pf with h1 | rfl | h3
        · rw [hf1 k hk h1, hg1 k hk h1]
        · exact hgt.le
        · rw [hf3 k hk h3, hg3 k hk h3]
    · left
      intro k hk
      rcases lt_trichotomy k pf with h1 | rfl | h3
      · rw [hf1 k hk h1, hg1 k hk h1]
      · exact absurd hk hmem
      · rw [hf3 k hk h3, hg3 k hk h3]
  · right
    intro k hk
    rcases lt_trichotomy k pg with h1 | rfl | h3
    · rw [hf1 k hk (lt_trans h1 hgt), hg1 k hk h1]
    · rw [hf1 k hk hgt]
      exact hg2 hk
    · rw [hg3 k hk h3]
      exact Nat.zero_le _

theorem sum_max_eq_max_sum_of_comparable {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : (∀ x ∈ s, f x ≤ g x) ∨ (∀ x ∈ s, g x ≤ f x)) :
    ∑ x ∈ s, max (f x) (g x) = max (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rcases h with hle | hge
  · have h1 : ∑ x ∈ s, max (f x) (g x) = ∑ x ∈ s, g x :=
      Finset.sum_congr rfl fun x hx => max_eq_right (hle x hx)
    have h2 : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := Finset.sum_le_sum hle
    rw [h1, max_eq_right h2]
  · have h1 : ∑ x ∈ s, max (f x) (g x) = ∑ x ∈ s, f x :=
      Finset.sum_congr rfl fun x hx => max_eq_left (hge x hx)
    have h2 : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x := Finset.sum_le_sum hge
    rw [h1, max_eq_left h2]

/-- **Seat A non-recursive `(L_Φ)` proof** (`y ≥ 1`): derives `(L_Φ)` directly from
`box_min_le` + `kappaSet_peel` + `prefixPacked_comparable` without `γ6` B3 double induction. -/
theorem phi_peel_of_box {d : ℕ} (hd : 2 ≤ d) (x : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    Macaulay.Phi d (x + y) ≤ Macaulay.Phi d x + max (Macaulay.Phi (d - 1) y) (x + y) := by
  set u := canonicalBoxSeq d x
  set v := canonicalBoxSeq (d - 1) y
  set Mx := Macaulay.ctop d x - d
  set My := Macaulay.ctop (d - 1) y - (d - 1)
  set M := max (Mx + 1) My + 1
  have hM_Mx : Mx + 1 ≤ M := by omega
  have hM_My : My ≤ M := by omega
  let w : ℕ → ℕ := fun j => v j + u (j - 1)
  have hv_spec := canonicalBoxSeq_spec (by omega : 1 ≤ d - 1) hy
  have hv_le : ∀ j ∈ Icc 1 My, v j ≤ boxSize (d - 1) j := hv_spec.1
  have hv_full : ∀ j < My, 1 ≤ j → v j = boxSize (d - 1) j := hv_spec.2.1
  have hv_zero : ∀ j > My, v j = 0 := hv_spec.2.2.1
  have hv_sum0 : 1 + ∑ j ∈ Icc 1 My, v j = y := hv_spec.2.2.2.1
  have hv_cost0 : y + ∑ j ∈ Icc 1 My, kappaSet j (v j) = Macaulay.Phi (d - 1) y := hv_spec.2.2.2.2
  have hv_box : ∀ j ∈ Icc 1 M, v j ≤ boxSize (d - 1) j := fun j hj => by
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    rcases le_or_gt j My with hle | hgt
    · exact hv_le j (mem_Icc.2 ⟨hj1, hle⟩)
    · rw [hv_zero j hgt]
      exact Nat.zero_le _
  have hv_sum : 1 + ∑ j ∈ Icc 1 M, v j = y := by
    have hI : Icc 1 M = Icc 1 My ∪ Icc (My + 1) M := by
      ext j; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 My) (Icc (My + 1) M) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hz : ∑ j ∈ Icc (My + 1) M, v j = 0 :=
      Finset.sum_eq_zero fun j hj => hv_zero j (mem_Icc.1 hj).1
    rw [hI, Finset.sum_union hdisj, hz, add_zero]
    exact hv_sum0
  have hv_cost : y + ∑ j ∈ Icc 1 M, kappaSet j (v j) = Macaulay.Phi (d - 1) y := by
    have hI : Icc 1 M = Icc 1 My ∪ Icc (My + 1) M := by
      ext j; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 My) (Icc (My + 1) M) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hz : ∑ j ∈ Icc (My + 1) M, kappaSet j (v j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hv_zero j (mem_Icc.1 hj).1, kappaSet_zero_right]
    rw [hI, Finset.sum_union hdisj, hz, add_zero]
    exact hv_cost0
  have hu_box : ∀ j ∈ Icc 1 M, u (j - 1) ≤ boxSize d (j - 1) := fun j hj => by
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · simp [u, canonicalBoxSeq_zero_n]
    · have hu_spec := canonicalBoxSeq_spec (by omega : 1 ≤ d) hxpos
      have hu_le : ∀ k ∈ Icc 1 Mx, u k ≤ boxSize d k := hu_spec.1
      have hu_zero : ∀ k > Mx, u k = 0 := hu_spec.2.2.1
      rcases Nat.eq_zero_or_pos (j - 1) with h0 | hpos
      · rw [h0, boxSize_zero_right (by omega)]
        change canonicalBoxSeq d x 0 ≤ 1
        rw [canonicalBoxSeq, if_neg (by omega : x ≠ 0), if_neg (by omega : d ≠ 0), if_pos rfl]
      · rcases le_or_gt (j - 1) Mx with hle | hgt
        · exact hu_le (j - 1) (mem_Icc.2 ⟨hpos, hle⟩)
        · rw [hu_zero (j - 1) hgt]
          exact Nat.zero_le _
  have hu_sum : ∑ j ∈ Icc 1 M, u (j - 1) = x := by
    have hshift : ∑ j ∈ Icc 1 M, u (j - 1) = u 0 + ∑ k ∈ Icc 1 (M - 1), u k := by
      have h1 : Icc 1 M = insert 1 (Icc 2 M) := by ext j; simp only [mem_insert, mem_Icc]; omega
      have hnot : 1 ∉ Icc 2 M := by simp only [mem_Icc]; omega
      rw [h1, Finset.sum_insert hnot, Nat.sub_self]
      congr 1
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [mem_Icc] at ha hb; dsimp only at hab; omega
      · intro k hk; refine ⟨k + 1, ?_, by dsimp only; omega⟩; simp only [mem_Icc] at hk ⊢; omega
      · intro j _; rfl
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact Finset.sum_eq_zero fun j _ => canonicalBoxSeq_zero_n d (j - 1)
    · have hu_spec := canonicalBoxSeq_spec (by omega : 1 ≤ d) hxpos
      have hu_zero : ∀ k > Mx, u k = 0 := hu_spec.2.2.1
      have hu_sum0 : 1 + ∑ k ∈ Icc 1 Mx, u k = x := hu_spec.2.2.2.1
      have hu0 : u 0 = 1 := by
        change canonicalBoxSeq d x 0 = 1
        rw [canonicalBoxSeq, if_neg (by omega : x ≠ 0), if_neg (by omega : d ≠ 0), if_pos rfl]
      have hI : Icc 1 (M - 1) = Icc 1 Mx ∪ Icc (Mx + 1) (M - 1) := by
        ext k; simp only [mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Icc 1 Mx) (Icc (Mx + 1) (M - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
      have hz : ∑ k ∈ Icc (Mx + 1) (M - 1), u k = 0 :=
        Finset.sum_eq_zero fun k hk => hu_zero k (mem_Icc.1 hk).1
      rw [hshift, hu0, hI, Finset.sum_union hdisj, hz, add_zero]
      exact hu_sum0
  have hu_cost : x + ∑ j ∈ Icc 1 M, kappaSet (j - 1) (u (j - 1)) = Macaulay.Phi d x := by
    have hshift : ∑ j ∈ Icc 1 M, kappaSet (j - 1) (u (j - 1)) =
        ∑ k ∈ Icc 1 (M - 1), kappaSet k (u k) := by
      have h1 : Icc 1 M = insert 1 (Icc 2 M) := by ext j; simp only [mem_insert, mem_Icc]; omega
      have hnot : 1 ∉ Icc 2 M := by simp only [mem_Icc]; omega
      rw [h1, Finset.sum_insert hnot, Nat.sub_self, kappaSet_zero_left, zero_add]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [mem_Icc] at ha hb; dsimp only at hab; omega
      · intro k hk; refine ⟨k + 1, ?_, by dsimp only; omega⟩; simp only [mem_Icc] at hk ⊢; omega
      · intro j _; rfl
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · rw [Macaulay.Phi_zero_right, Nat.zero_add]
      exact Finset.sum_eq_zero fun j _ => by simp [u, canonicalBoxSeq_zero_n]
    · have hu_spec := canonicalBoxSeq_spec (by omega : 1 ≤ d) hxpos
      have hu_zero : ∀ k > Mx, u k = 0 := hu_spec.2.2.1
      have hu_cost0 : x + ∑ k ∈ Icc 1 Mx, kappaSet k (u k) = Macaulay.Phi d x := hu_spec.2.2.2.2
      have hI : Icc 1 (M - 1) = Icc 1 Mx ∪ Icc (Mx + 1) (M - 1) := by
        ext k; simp only [mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Icc 1 Mx) (Icc (Mx + 1) (M - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
      have hz : ∑ k ∈ Icc (Mx + 1) (M - 1), kappaSet k (u k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hu_zero k (mem_Icc.1 hk).1, kappaSet_zero_right]
      rw [hshift, hI, Finset.sum_union hdisj, hz, add_zero]
      exact hu_cost0
  have hw_box : ∀ j ∈ Icc 1 M, w j ≤ boxSize d j := fun j hj => by
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    have h1 := hv_box j hj
    have h2 := hu_box j hj
    have hp : boxSize (d - 1) j + boxSize d (j - 1) = boxSize d j := by
      unfold boxSize
      obtain ⟨E, rfl⟩ : ∃ E, d = E + 2 := ⟨d - 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have ed1 : E + 2 - 1 = E + 1 := rfl
      have ed2 : E + 1 - 1 = E := rfl
      rw [ed1, ed2, show j' + 1 + (E + 1) - 1 = j' + E + 1 by omega,
          show j' + (E + 2) - 1 = j' + E + 1 by omega,
          show j' + 1 + (E + 2) - 1 = (j' + E + 1) + 1 by omega]
      exact (Nat.choose_succ_succ' (j' + E + 1) E).symm
    dsimp only [w]
    omega
  have hw_sum : 1 + ∑ j ∈ Icc 1 M, w j = x + y := by
    have : ∑ j ∈ Icc 1 M, w j = ∑ j ∈ Icc 1 M, v j + ∑ j ∈ Icc 1 M, u (j - 1) :=
      Finset.sum_add_distrib
    omega
  have hPhi_xy := box_min_le (by omega : 1 ≤ d) (by omega : 1 ≤ x + y) w hw_box hw_sum
  have hpeel : ∑ j ∈ Icc 1 M, kappaSet j (w j) ≤
      ∑ j ∈ Icc 1 M, max (kappaSet j (v j)) (u (j - 1)) +
        ∑ j ∈ Icc 1 M, kappaSet (j - 1) (u (j - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => kappaSet_peel (mem_Icc.1 hj).1 (v j) (u (j - 1))
  let C' : ℕ → ℕ := fun j => boxSize d (j - 1)
  have hC_eq : ∀ j, 1 ≤ j → kappaSet j (boxSize (d - 1) j) = C' j := fun j hj => by
    dsimp only [C']
    rw [boxSize_eq_symm (by omega : 1 ≤ d - 1), kappaSet_choose hj (by omega)]
    unfold boxSize
    have hch : Nat.choose (j + (d - 1) - 1) (j - 1) = Nat.choose (j - 1 + d - 1) (d - 1) := by
      have hn : j + (d - 1) - 1 = j - 1 + d - 1 := by omega
      rw [hn]
      exact choose_symm_eq (by omega)
    exact hch
  have hv_packed : IsPrefixPacked C' (fun j => kappaSet j (v j)) M := by
    refine ⟨My, fun j hj hlt => ?_, fun hMy => ?_, fun j hj hgt => ?_⟩
    · have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
      dsimp only
      rw [hv_full j hlt hj1, hC_eq j hj1]
    · have hMy1 : 1 ≤ My := (mem_Icc.1 hMy).1
      have h1 := kappaSet_mono hMy1 (hv_box My hMy)
      dsimp only
      rwa [hC_eq My hMy1] at h1
    · dsimp only
      rw [hv_zero j hgt, kappaSet_zero_right]
  have hu_packed : IsPrefixPacked C' (fun j => u (j - 1)) M := by
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · refine ⟨0, fun _ _ hlt => by omega, fun h0 => by simp at h0, fun j _ _ => ?_⟩
      exact canonicalBoxSeq_zero_n d (j - 1)
    · have hu_spec := canonicalBoxSeq_spec (by omega : 1 ≤ d) hxpos
      have hu_full : ∀ k < Mx, 1 ≤ k → u k = boxSize d k := hu_spec.2.1
      have hu_zero : ∀ k > Mx, u k = 0 := hu_spec.2.2.1
      refine ⟨Mx + 1, fun j hj hlt => ?_, fun hMx => ?_, fun j hj hgt => ?_⟩
      · have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
        rcases Nat.eq_zero_or_pos (j - 1) with h0 | hpos
        · have hj_eq : j = 1 := by omega
          subst hj_eq
          dsimp only [C']
          rw [Nat.sub_self, boxSize_zero_right (by omega : 1 ≤ d)]
          change canonicalBoxSeq d x 0 = 1
          rw [canonicalBoxSeq, if_neg (by omega : x ≠ 0), if_neg (by omega : d ≠ 0), if_pos rfl]
        · exact hu_full (j - 1) (by omega) hpos
      · exact hu_box (Mx + 1) hMx
      · exact hu_zero (j - 1) (by omega)
  have hcomp := sum_max_eq_max_sum_of_comparable (Icc 1 M)
    (fun j => kappaSet j (v j)) (fun j => u (j - 1)) (prefixPacked_comparable hv_packed hu_packed)
  dsimp only at hcomp
  have hle_Phi_x : x ≤ Macaulay.Phi d x := Macaulay.le_Phi (by omega) x
  have hle_Phi_y : y ≤ Macaulay.Phi (d - 1) y := Macaulay.le_Phi (by omega) y
  omega

/-- Full `(L_Φ)` for all `x y : ℕ` (`2 ≤ d`). -/
theorem phi_subadditive_peel {d : ℕ} (hd : 2 ≤ d) (x y : ℕ) :
    Macaulay.Phi d (x + y) ≤ Macaulay.Phi d x + max (Macaulay.Phi (d - 1) y) (x + y) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · exact phi_peel_of_box hd x hy

/-! ### Anti-vacuity sanity checks (`rfl` / `decide`) -/

/-- Unit-push failure witness at `d = 2`: `(0, 3) ↦ (1, 2)` increases cost `3 < 4`. -/
example : kappaSet 1 0 + kappaSet 2 3 = 3 ∧ kappaSet 1 1 + kappaSet 2 2 = 4 := by decide

/-- Concrete check of `deficit_duality` (`d = 3, k = 2, c = 4`). -/
example : kappaSet 2 (boxSize 3 2 - 4) + Macaulay.kk 2 4 = Nat.choose 4 3 := by decide

/-- Check `(L_Φ)` (`Macaulay.Phi`) vs failure of `Macaulay.up` at `(d = 3, x = 3, y = 7)`. -/
example : Macaulay.Phi 3 (3 + 7) ≤ Macaulay.Phi 3 3 + max (Macaulay.Phi 2 7) 10 ∧
    Macaulay.up 3 3 + max (Macaulay.up 2 7) 10 < Macaulay.up 3 10 := by decide

end MacaulayDeficits
end CbsLean
