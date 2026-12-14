import CbsLean.OpenProb1Asymp

/-!
# Macaulay Open Problem 1 (`CBS-O04`): Sharp Band-Maximal Constant and All-`D` `z_n` Limit

This module establishes the sharp band-maximal excess constant
`C_D = 1 / ((D - 1)! * (D - 1)^((D - 1) / (D - 2)))` for all `D ≥ 3`,
the explicit `D = 4` rational peak `32 / 1029 > 1 / 48`, and the exact all-`D` limit
`delta_D(z_n) / n^(D - 1) → 1 / (4^(D - 1) * (D - 1)!)`.

Main public definitions and theorems:
* `insert_three_pascal_exact`: exact Pascal expansion for inserting `3` into a binary suffix.
* `band_max_const_upper`, `band_max_const_lower`, `sharpBandLaw_all_D`: sharp rational-power
  upper and lower envelopes across the Macaulay band `(N_D(n - 1), N_D(n)]`.
* `rationalPeak4`, `delta4_rational_peak_32_1029`: explicit `4 / 7` family exceeding `1 / 48`.
* `z_seq`, `delta_z_limit_all_D`: exact `1 / (4^(D - 1) * (D - 1)!)` limit for all `D ≥ 3`.
-/

open Finset
open scoped BigOperators

namespace CbsLean
namespace OpenProb1BandConst

open CbsLean.OpenProb1
open CbsLean.OpenProb1Asymp
open CbsLean.Macaulay hiding Phi Lmax

/-! ### Section 1: Binomial Kernel, Factorial Estimates, and Rational Power Bounds -/

/-- Natural-number binomial kernel `K_binom a s`: `1` at `a = 0`, `N_binom a s` for `a ≥ 1`. -/
def K_binom (a s : ℕ) : ℕ :=
  if a = 0 then 1 else N_binom a s

@[simp] theorem K_binom_zero_left (s : ℕ) : K_binom 0 s = 1 := by
  simp [K_binom]

@[simp] theorem K_binom_succ_zero (a : ℕ) : K_binom (a + 1) 0 = 0 := by
  simp [K_binom]

@[simp] theorem K_binom_one_left (s : ℕ) : K_binom 1 s = s := by
  simp [K_binom, N_binom_one_left]

@[simp] theorem K_binom_succ (a s : ℕ) : K_binom (a + 1) s = N_binom (a + 1) s := rfl

theorem K_binom_cast_eq (a s : ℕ) : (K_binom a s : ℤ) = K_binom_int a s := by
  cases a <;> simp [K_binom, K_binom_int]

theorem K_binom_one_right (a : ℕ) : K_binom a 1 = 1 := by
  cases a <;> simp [K_binom]

theorem K_binom_mono (a : ℕ) : Monotone (K_binom a) := by
  intro s t hst
  cases a with
  | zero => simp
  | succ a => exact N_binom_mono (a + 1) hst

theorem K_binom_pascal (a s : ℕ) :
    K_binom (a + 1) (s + 1) = K_binom (a + 1) s + K_binom a (s + 1) := by
  cases a with
  | zero => simp [N_binom_one_left]
  | succ a =>
    simp only [K_binom_succ]
    exact N_binom_succ_n (by omega)

theorem K_binom_le_pow_add (a s : ℕ) : K_binom a s ≤ (s + a) ^ a := by
  cases a with
  | zero => simp
  | succ a =>
    simp only [K_binom_succ]
    rw [N_binom_eq_choose (by omega)]
    have h1 : Nat.choose (s + (a + 1) - 1) (a + 1) ≤
        Nat.factorial (a + 1) * Nat.choose (s + (a + 1) - 1) (a + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    have h2 : Nat.factorial (a + 1) * Nat.choose (s + (a + 1) - 1) (a + 1) =
        Nat.descFactorial (s + (a + 1) - 1) (a + 1) :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have h3 : Nat.descFactorial (s + (a + 1) - 1) (a + 1) ≤ (s + (a + 1) - 1) ^ (a + 1) :=
      Nat.descFactorial_le_pow _ _
    have h4 : s + (a + 1) - 1 ≤ s + (a + 1) := by omega
    exact le_trans (le_trans h1 (h2 ▸ h3)) (Nat.pow_le_pow_left h4 _)

theorem factorial_mul_N_binom_ge (k u : ℕ) (hu : 1 ≤ u) :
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
        gcongr; omega
      _ = Nat.factorial k * ((u + k + 1) * N_binom k (u + 1)) := by ring
      _ = Nat.factorial k * ((u + k + 1) * Nat.choose (u + k) k) := by rw [hN0]
      _ = Nat.factorial k * ((k + 1) * Nat.choose (u + k + 1) (k + 1)) := by rw [← hchoose]
      _ = (k + 1) * Nat.factorial k * Nat.choose (u + k + 1) (k + 1) := by ring

theorem factorial_mul_N_binom_le (k u : ℕ) :
    Nat.factorial k * N_binom k u ≤ (u + k) ^ k := by
  cases k with
  | zero =>
    cases u <;> simp [N_binom_zero_left]
  | succ k =>
    rw [N_binom_eq_choose (by omega), ← Nat.descFactorial_eq_factorial_mul_choose]
    have h1 := Nat.descFactorial_le_pow (u + (k + 1) - 1) (k + 1)
    have h2 : u + (k + 1) - 1 ≤ u + (k + 1) := by omega
    exact le_trans h1 (Nat.pow_le_pow_left h2 _)

theorem factorial_mul_K_binom_le (a s : ℕ) :
    Nat.factorial a * K_binom a s ≤ (s + a) ^ a := by
  cases a with
  | zero => simp
  | succ a => exact factorial_mul_N_binom_le (a + 1) s

theorem N_binom_choose_absorption (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    q * K_binom q m = (m + q - 1) * K_binom (q - 1) m := by
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero => simp [N_binom_one_left]
    | succ q =>
      simp only [K_binom_succ, Nat.add_sub_cancel]
      rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega)]
      have h := Nat.add_one_mul_choose_eq (m + q + 1 - 1) (q + 1)
      have h1 : m + (q + 1 + 1) - 1 = m + q + 1 - 1 + 1 := by omega
      have h2 : m + (q + 1) - 1 = m + q + 1 - 1 := by omega
      rw [h1, h2]
      linarith

theorem factorial_mul_K_binom_eq_prod (k m : ℕ) (hm : 1 ≤ m) :
    Nat.factorial k * K_binom k m = ∏ r ∈ Finset.range k, (m + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, mul_comm (k + 1), mul_assoc,
      N_binom_choose_absorption (k + 1) m (by omega) hm, Nat.add_sub_cancel]
    calc
      Nat.factorial k * ((m + k) * K_binom k m)
          = (Nat.factorial k * K_binom k m) * (m + k) := by ring
      _ = (∏ r ∈ Finset.range k, (m + r)) * (m + k) := by rw [ih]

theorem K_binom_ratio_shift (q S L : ℕ) (hLS : L < S) :
    (S - L) ^ q * K_binom q S ≤ S ^ q * K_binom q (S - L) := by
  have hSL : 1 ≤ S - L := by omega
  have hS : 1 ≤ S := by omega
  have hfac_pos : 0 < Nat.factorial q := Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_left ?_ hfac_pos
  calc
    Nat.factorial q * ((S - L) ^ q * K_binom q S)
        = (S - L) ^ q * (Nat.factorial q * K_binom q S) := by ring
    _ = (∏ _r ∈ Finset.range q, (S - L)) * (∏ r ∈ Finset.range q, (S + r)) := by
          rw [factorial_mul_K_binom_eq_prod q S hS, Finset.prod_const, Finset.card_range]
    _ = ∏ r ∈ Finset.range q, ((S - L) * (S + r)) := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ r ∈ Finset.range q, (S * (S - L + r)) := by
          refine Finset.prod_le_prod' fun r _ => ?_
          have hsub : (S - L) + L = S := Nat.sub_add_cancel (by omega)
          nlinarith
    _ = (∏ _r ∈ Finset.range q, S) * (∏ r ∈ Finset.range q, (S - L + r)) := by
          rw [Finset.prod_mul_distrib]
    _ = Nat.factorial q * (S ^ q * K_binom q (S - L)) := by
          rw [Finset.prod_const, Finset.card_range,
            ← factorial_mul_K_binom_eq_prod q (S - L) hSL]
          ring

private theorem rat_pow_add_le_of_le_one {x δ : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    (x + δ) ^ m ≤ x ^ m + (3 : ℚ) ^ m * δ := by
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    have hxm : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
    have h3pow : (1 : ℚ) ≤ (3 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have hpow : (3 : ℚ) ^ (m + 1) = 3 * (3 : ℚ) ^ m := by rw [pow_succ]; ring
    have hcoeff : 2 * (3 : ℚ) ^ m + 1 ≤ (3 : ℚ) ^ (m + 1) := by linarith
    have hcoeff_mul : (2 * (3 : ℚ) ^ m + 1) * δ ≤ (3 : ℚ) ^ (m + 1) * δ :=
      mul_le_mul_of_nonneg_right hcoeff hδ0
    calc
      (x + δ) ^ (m + 1) = (x + δ) ^ m * (x + δ) := pow_succ _ _
      _ ≤ (x ^ m + (3 : ℚ) ^ m * δ) * (x + δ) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = x ^ (m + 1) + x ^ m * δ + (3 : ℚ) ^ m * x * δ + (3 : ℚ) ^ m * δ * δ := by ring
      _ ≤ x ^ (m + 1) + 1 * δ + (3 : ℚ) ^ m * 1 * δ + (3 : ℚ) ^ m * 1 * δ := by
          have h1 : x ^ m * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hxm hδ0
          have h2 : (3 : ℚ) ^ m * x * δ ≤ (3 : ℚ) ^ m * 1 * δ := by
            have : (3 : ℚ) ^ m * x ≤ (3 : ℚ) ^ m * 1 :=
              mul_le_mul_of_nonneg_left hx1 (by positivity)
            exact mul_le_mul_of_nonneg_right this hδ0
          have h3 : (3 : ℚ) ^ m * δ * δ ≤ (3 : ℚ) ^ m * 1 * δ := by
            have : (3 : ℚ) ^ m * δ ≤ (3 : ℚ) ^ m * 1 :=
              mul_le_mul_of_nonneg_left hδ1 (by positivity)
            exact mul_le_mul_of_nonneg_right this hδ0
          linarith
      _ = x ^ (m + 1) + (2 * (3 : ℚ) ^ m + 1) * δ := by ring
      _ ≤ x ^ (m + 1) + (3 : ℚ) ^ (m + 1) * δ := by linarith

private theorem rat_bernoulli_sub_prod {α : ℚ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (h : ℕ) :
    α ^ h * ((h + 1 : ℚ) - (h : ℚ) * α) ≤ 1 := by
  set x : ℚ := 1 - α
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hbern : 1 + (h : ℚ) * x ≤ (1 + x) ^ h := one_add_mul_le_pow (by linarith) h
  have hsub : (h + 1 : ℚ) - (h : ℚ) * α = 1 + (h : ℚ) * x := by dsimp [x]; ring
  have hα : α = 1 - x := by dsimp [x]; ring
  rw [hsub, hα]
  have hmul : (1 - x) ^ h * (1 + (h : ℚ) * x) ≤ (1 - x) ^ h * (1 + x) ^ h :=
    mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) h)
  have heq : (1 - x) ^ h * (1 + x) ^ h = (1 - x ^ 2) ^ h := by
    rw [← mul_pow]
    ring_nf
  have hle1 : (1 - x ^ 2) ^ h ≤ (1 : ℚ) := by
    refine pow_le_one₀ ?_ ?_
    · have : x ^ 2 ≤ 1 := by nlinarith
      linarith
    · have : 0 ≤ x ^ 2 := sq_nonneg x
      linarith
  linarith

private theorem poly_mono_branch_rat {τ₀ τ : ℚ} (h0 : 0 ≤ τ₀) (hτ₀ : τ₀ ≤ τ) (h1 : τ ≤ 1)
    (h : ℕ) :
    (h : ℚ) * (τ ^ (h + 1) - τ₀ ^ (h + 1)) ≤ (h + 1 : ℚ) * (τ ^ h - τ₀ ^ h) := by
  have hτ_nn : 0 ≤ τ := le_trans h0 hτ₀
  have hτ₀1 : τ₀ ≤ 1 := le_trans hτ₀ h1
  have hd : 0 ≤ τ - τ₀ := sub_nonneg.mpr hτ₀
  have h1m0 : 0 ≤ 1 - τ₀ := sub_nonneg.mpr hτ₀1
  have h1m : 0 ≤ 1 - τ := sub_nonneg.mpr h1
  have hgeom_h : τ ^ h - τ₀ ^ h = (τ - τ₀) * ∑ j ∈ Finset.range h, τ ^ j * τ₀ ^ (h - 1 - j) := by
    have hmul := geom_sum₂_mul τ τ₀ h
    linarith [hmul]
  have hgeom_h1 :
      τ ^ (h + 1) - τ₀ ^ (h + 1) =
        (τ - τ₀) * ∑ i ∈ Finset.range (h + 1), τ ^ i * τ₀ ^ (h - i) := by
    have hmul := geom_sum₂_mul τ τ₀ (h + 1)
    have heq : (∑ x ∈ Finset.range (h + 1), τ ^ x * τ₀ ^ (h - x)) * (τ - τ₀) =
        τ ^ (h + 1) - τ₀ ^ (h + 1) := by
      simpa [Nat.add_sub_cancel] using hmul
    linarith [heq]
  rw [hgeom_h, hgeom_h1]
  have hsum_ineq :
      (h : ℚ) * ∑ i ∈ Finset.range (h + 1), τ ^ i * τ₀ ^ (h - i) ≤
        (h + 1 : ℚ) * ∑ j ∈ Finset.range h, τ ^ j * τ₀ ^ (h - 1 - j) := by
    have h1_nonneg : ∀ j ∈ Finset.range h,
        0 ≤ ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) * (1 - τ₀) := fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hτ_nn j))
        (pow_nonneg h0 _)) h1m0
    have h2_nonneg : ∀ j ∈ Finset.range h,
        0 ≤ ((j + 1 : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) * (1 - τ) := fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hτ_nn j))
        (pow_nonneg h0 _)) h1m
    have hpos_sum :
        0 ≤ ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) * (1 - τ₀) +
          ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) * (1 - τ) :=
      add_nonneg (Finset.sum_nonneg h1_nonneg) (Finset.sum_nonneg h2_nonneg)
    have hsplit1 :
        ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) * (1 - τ₀) =
          ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) -
            ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j < h := Finset.mem_range.mp hj
      have hexp : h - j = (h - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hsplit2 :
        ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) * (1 - τ) =
          ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) -
            ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ (j + 1) * τ₀ ^ (h - 1 - j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    have hpos_part :
        ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) +
          ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) =
            (h + 1 : ℚ) * ∑ j ∈ Finset.range h, τ ^ j * τ₀ ^ (h - 1 - j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j < h := Finset.mem_range.mp hj
      have hcast : ((h - j : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ) = (h + 1 : ℚ) := by
        exact_mod_cast (by omega : h - j + (j + 1) = h + 1)
      calc
        ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j) +
            ((j + 1 : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - 1 - j)
            = (((h - j : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ)) * (τ ^ j * τ₀ ^ (h - 1 - j)) := by ring
        _ = (h + 1 : ℚ) * (τ ^ j * τ₀ ^ (h - 1 - j)) := by rw [hcast]
    have hneg_a :
        ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - j) =
          ∑ i ∈ Finset.range (h + 1), ((h - i : ℕ) : ℚ) * τ ^ i * τ₀ ^ (h - i) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      simp
    have hneg_b :
        ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ (j + 1) * τ₀ ^ (h - 1 - j) =
          ∑ i ∈ Finset.range (h + 1), (i : ℚ) * τ ^ i * τ₀ ^ (h - i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : h - 1 - j = h - (j + 1) := by omega
      rw [hsub]
    have hneg_part :
        ∑ j ∈ Finset.range h, ((h - j : ℕ) : ℚ) * τ ^ j * τ₀ ^ (h - j) +
          ∑ j ∈ Finset.range h, ((j + 1 : ℕ) : ℚ) * τ ^ (j + 1) * τ₀ ^ (h - 1 - j) =
            (h : ℚ) * ∑ i ∈ Finset.range (h + 1), τ ^ i * τ₀ ^ (h - i) := by
      rw [hneg_a, hneg_b, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hih : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : ((h - i : ℕ) : ℚ) + (i : ℚ) = (h : ℚ) := by
        exact_mod_cast (by omega : h - i + i = h)
      calc
        ((h - i : ℕ) : ℚ) * τ ^ i * τ₀ ^ (h - i) + (i : ℚ) * τ ^ i * τ₀ ^ (h - i)
            = (((h - i : ℕ) : ℚ) + (i : ℚ)) * (τ ^ i * τ₀ ^ (h - i)) := by ring
        _ = (h : ℚ) * (τ ^ i * τ₀ ^ (h - i)) := by rw [hcast]
    linarith
  calc
    (h : ℚ) * ((τ - τ₀) * ∑ i ∈ Finset.range (h + 1), τ ^ i * τ₀ ^ (h - i))
        = (τ - τ₀) * ((h : ℚ) * ∑ i ∈ Finset.range (h + 1), τ ^ i * τ₀ ^ (h - i)) := by ring
    _ ≤ (τ - τ₀) * ((h + 1 : ℚ) * ∑ j ∈ Finset.range h, τ ^ j * τ₀ ^ (h - 1 - j)) :=
        mul_le_mul_of_nonneg_left hsum_ineq hd
    _ = (h + 1 : ℚ) * ((τ - τ₀) * ∑ j ∈ Finset.range h, τ ^ j * τ₀ ^ (h - 1 - j)) := by ring

private theorem twoBranch_min_rat_bound (h : ℕ) (hh : 1 ≤ h) (α τ : ℚ)
    (hτ0 : 0 ≤ τ) (hτα : τ ≤ α) (hα1 : α ≤ 1) :
    let v := h + 1
    let b1 := τ ^ v
    let b2 := τ ^ v - α ^ v + (v : ℚ) / (h : ℚ) * (α ^ h - τ ^ h)
    0 ≤ min b1 b2 → (v : ℚ) ^ v * (min b1 b2) ^ h ≤ 1 := by
  intro v b1 b2 hmin_nn
  set M : ℚ := min b1 b2
  have hα0 : 0 ≤ α := le_trans hτ0 hτα
  have hτ1 : τ ≤ 1 := le_trans hτα hα1
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hv_eq : (v : ℚ) = (h : ℚ) + 1 := by dsimp [v]; push_cast; ring
  have hv_pos : (0 : ℚ) < (v : ℚ) := by linarith
  set A : ℚ := α ^ h * ((v : ℚ) - (h : ℚ) * α)
  have hA_le1 : A ≤ 1 := by
    dsimp [A]
    rw [hv_eq]
    exact rat_bernoulli_sub_prod hα0 hα1 h
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    have hsub : 0 ≤ (v : ℚ) - (h : ℚ) * α := by
      have : (h : ℚ) * α ≤ (h : ℚ) * 1 := mul_le_mul_of_nonneg_left hα1 (by positivity)
      linarith
    exact mul_nonneg (pow_nonneg hα0 h) hsub
  by_cases hsplit : (v : ℚ) * τ ^ h ≤ A
  · have hM_le1 : M ≤ τ ^ v := min_le_left b1 b2
    have hpow : M ^ h ≤ (τ ^ v) ^ h := pow_le_pow_left₀ hmin_nn hM_le1 h
    have hmul : (v : ℚ) ^ v * M ^ h ≤ (v : ℚ) ^ v * (τ ^ v) ^ h :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have hid : (v : ℚ) ^ v * (τ ^ v) ^ h = ((v : ℚ) * τ ^ h) ^ v := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm v h]
    have h1 : ((v : ℚ) * τ ^ h) ^ v ≤ 1 :=
      pow_le_one₀ (mul_nonneg hv_pos.le (pow_nonneg hτ0 h)) (le_trans hsplit hA_le1)
    linarith
  · push_neg at hsplit
    by_contra hgt
    push_neg at hgt
    set err : ℚ := (v : ℚ) ^ v * M ^ h - 1
    have herr_pos : 0 < err := sub_pos.mpr hgt
    let Cstep : ℚ := (v : ℚ) * (3 : ℚ) ^ h / (h : ℚ)
    let Cq : ℚ := (v : ℚ) ^ v * (3 : ℚ) ^ h * Cstep
    have hCstep_nn : 0 ≤ Cstep := by positivity
    have hCq_nn : 0 ≤ Cq := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (Cq / err) Cstep)
    set N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN1
    have hN_gt : max (Cq / err) Cstep < (N : ℚ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    have hN_Cq : Cq / err < (N : ℚ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have hN_step : Cstep < (N : ℚ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    let m : ℕ := Nat.findGreatest (fun m => (m : ℚ) ^ h ≤ (N : ℚ) ^ h * (A / (v : ℚ))) N
    have hm_le : m ≤ N := Nat.findGreatest_le N
    have hm_spec : (m : ℚ) ^ h ≤ (N : ℚ) ^ h * (A / (v : ℚ)) := by
      refine Nat.findGreatest_spec (P := fun m => (m : ℚ) ^ h ≤ (N : ℚ) ^ h * (A / (v : ℚ)))
        (Nat.zero_le N) ?_
      have h0h : (0 : ℚ) ^ h = 0 := zero_pow (by omega)
      simp only [Nat.cast_zero, h0h]
      positivity
    have hm_lt : m < N := by
      by_contra hcon
      have hm_eq : m = N := by omega
      rw [hm_eq] at hm_spec
      have hNpow : (0 : ℚ) < (N : ℚ) ^ h := by positivity
      have hle : 1 ≤ A / (v : ℚ) := by nlinarith [hm_spec]
      have hv2 : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast (by omega : 2 ≤ v)
      have hdiv : A / (v : ℚ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hv_pos]
        linarith
      linarith
    have hm_succ : (N : ℚ) ^ h * (A / (v : ℚ)) < ((m + 1 : ℕ) : ℚ) ^ h := by
      by_contra hcon
      push_neg at hcon
      have hle := Nat.le_findGreatest (P := fun m => (m : ℚ) ^ h ≤ (N : ℚ) ^ h * (A / (v : ℚ)))
        (by omega : m + 1 ≤ N) hcon
      omega
    set q : ℚ := (m : ℚ) / (N : ℚ)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      dsimp [q]
      rw [div_le_one hN_pos]
      exact_mod_cast hm_le
    have hq_pow : q ^ h ≤ A / (v : ℚ) := by
      dsimp [q]
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith
    have hq_lt_τ : q < τ := by
      have hqτ : q ^ h < τ ^ h := by
        have hlt : A / (v : ℚ) < τ ^ h := (div_lt_iff₀ hv_pos).mpr (by linarith [hsplit])
        exact lt_of_le_of_lt hq_pow hlt
      by_contra hcon
      push_neg at hcon
      have := pow_le_pow_left₀ hτ0 hcon h
      linarith
    have hq_add : A / (v : ℚ) < q ^ h + (3 : ℚ) ^ h / (N : ℚ) := by
      have h1 : A / (v : ℚ) < (q + 1 / (N : ℚ)) ^ h := by
        have hdiv : ((m + 1 : ℕ) : ℚ) / (N : ℚ) = q + 1 / (N : ℚ) := by
          dsimp [q]; push_cast; ring
        rw [← hdiv, div_pow, lt_div_iff₀ (by positivity)]
        linarith
      have hδ1 : 1 / (N : ℚ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast hN1
      have h2 := rat_pow_add_le_of_le_one hq0 hq1 (by positivity) hδ1 h
      have heq : (3 : ℚ) ^ h * (1 / (N : ℚ)) = (3 : ℚ) ^ h / (N : ℚ) := by ring
      linarith
    have hmono := poly_mono_branch_rat hq0 (le_of_lt hq_lt_τ) hτ1 h
    have hb2_eq_A : (h : ℚ) * b2 = A - (v : ℚ) * τ ^ h + (h : ℚ) * τ ^ (h + 1) := by
      dsimp [b2, A, v]
      field_simp [hh_pos.ne']
      ring
    have hA_diff : A - (v : ℚ) * q ^ h ≤ (v : ℚ) * (3 : ℚ) ^ h / (N : ℚ) := by
      have h1 : A ≤ (q ^ h + (3 : ℚ) ^ h / (N : ℚ)) * (v : ℚ) :=
        (div_le_iff₀ hv_pos).mp (le_of_lt hq_add)
      have h2 : (q ^ h + (3 : ℚ) ^ h / (N : ℚ)) * (v : ℚ) =
          (v : ℚ) * q ^ h + (v : ℚ) * (3 : ℚ) ^ h / (N : ℚ) := by ring
      linarith
    have hb2_le : b2 ≤ q ^ v + Cstep / (N : ℚ) := by
      have h1 : (h : ℚ) * b2 ≤ (h : ℚ) * q ^ v + (v : ℚ) * (3 : ℚ) ^ h / (N : ℚ) := by
        have hv_eq' : (v : ℕ) = h + 1 := rfl
        rw [hb2_eq_A, hv_eq']
        rw [← hv_eq] at hmono
        linarith
      have hdiv_eq :
          (h : ℚ) * (q ^ v + Cstep / (N : ℚ)) =
            (h : ℚ) * q ^ v + (v : ℚ) * (3 : ℚ) ^ h / (N : ℚ) := by
        dsimp [Cstep]
        field_simp [hh_pos.ne']
      have hle2 : (h : ℚ) * b2 ≤ (h : ℚ) * (q ^ v + Cstep / (N : ℚ)) := by linarith
      exact le_of_mul_le_mul_left hle2 hh_pos
    have hM_le_add : M ≤ q ^ v + Cstep / (N : ℚ) := le_trans (min_le_right b1 b2) hb2_le
    have hqv_nn : 0 ≤ q ^ v := pow_nonneg hq0 v
    have hqv_le1 : q ^ v ≤ 1 := pow_le_one₀ hq0 hq1
    have hδ_le1 : Cstep / (N : ℚ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact le_of_lt hN_step
    have hpow_M : M ^ h ≤ (q ^ v + Cstep / (N : ℚ)) ^ h :=
      pow_le_pow_left₀ hmin_nn hM_le_add h
    have hpow_q := rat_pow_add_le_of_le_one hqv_nn hqv_le1 (by positivity) hδ_le1 h
    have hid : (v : ℚ) ^ v * (q ^ v) ^ h = ((v : ℚ) * q ^ h) ^ v := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm v h]
    have hvq_le1 : ((v : ℚ) * q ^ h) ^ v ≤ 1 := by
      refine pow_le_one₀ (mul_nonneg hv_pos.le (pow_nonneg hq0 h)) ?_
      have hv_ge1 : (1 : ℚ) ≤ (v : ℚ) := by exact_mod_cast (by omega : 1 ≤ v)
      have hq_mul : (v : ℚ) * q ^ h ≤ A := by
        have := (le_div_iff₀ hv_pos).mp hq_pow
        linarith
      exact le_trans hq_mul hA_le1
    have hvq_mul : (v : ℚ) ^ v * M ^ h ≤ 1 + Cq / (N : ℚ) := by
      calc
        (v : ℚ) ^ v * M ^ h ≤ (v : ℚ) ^ v * ((q ^ v) ^ h + (3 : ℚ) ^ h * (Cstep / (N : ℚ))) :=
            mul_le_mul_of_nonneg_left (le_trans hpow_M hpow_q) (by positivity)
        _ = ((v : ℚ) * q ^ h) ^ v + Cq / (N : ℚ) := by
            rw [mul_add, hid]
            dsimp [Cq]
            ring
        _ ≤ 1 + Cq / (N : ℚ) := by linarith
    have hCq_lt : Cq / (N : ℚ) < err := (div_lt_iff₀ hN_pos).mpr (by
      have := (div_lt_iff₀ herr_pos).mp hN_Cq
      linarith)
    linarith

/-! ### Section 2: Early-`3` Exact Pascal Expansion and Upper Envelope (`band_max_const_upper`) -/

/-- Exact Pascal expansion for inserting a single `3` between `P` and a binary suffix `Q`
(`∀ g ∈ Q, g = 1 ∨ g = 2`): for every degree `j ≥ 1`,
`evalFun (P ++ [3] ++ Q) j = evalFun (P ++ Q) j + ∑ r ∈ Ico 2 j, H_r(P) * K_{j-1-r}(|Q| + 1)`. -/
theorem insert_three_pascal_exact (P Q : EntryWord) (hQ : ∀ g ∈ Q, g = 1 ∨ g = 2) :
    ∀ j, 1 ≤ j →
      evalFun (P ++ [3] ++ Q) j =
        evalFun (P ++ Q) j +
          ∑ r ∈ Finset.Ico 2 j, evalFun P r * K_binom (j - 1 - r) (Q.length + 1) := by
  induction Q using List.reverseRecOn with
  | nil =>
    intro j hj
    simp only [List.append_nil, List.length_nil, zero_add, K_binom_one_right, mul_one]
    induction j, hj using Nat.le_induction with
    | base =>
      have hs := evalFun_succ P 3 0
      rw [if_pos (by omega)] at hs
      simpa using hs
    | succ j hj ih =>
      rw [evalFun_succ]
      by_cases hj1 : j = 1
      · subst hj1
        rw [if_pos (by omega)]
        simp
      · have hj2 : 2 ≤ j := by omega
        rw [if_neg (by omega), ih, Finset.sum_Ico_succ_top hj2]
        ring
  | append_singleton Q g ih =>
    have hQ' : ∀ x ∈ Q, x = 1 ∨ x = 2 := fun x hx => hQ x (List.mem_append_left [g] hx)
    have hg : g = 1 ∨ g = 2 := hQ g (List.mem_append_right Q List.mem_cons_self)
    have ihQ := ih hQ'
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_eq_empty_of_le (by omega : 1 ≤ 2), Finset.sum_empty, add_zero]
      rw [← List.append_assoc, ← List.append_assoc, evalFun_succ, evalFun_succ]
      rcases hg with rfl | rfl
      · rw [if_neg (by omega), if_neg (by omega), evalFun_zero, evalFun_zero]
        have h1 := ihQ 1 le_rfl
        simp only [Finset.Ico_eq_empty_of_le (by omega : 1 ≤ 2), Finset.sum_empty, add_zero] at h1
        simp only [show 0 + 1 = 1 by rfl]
        rw [h1]
      · rw [if_pos (by omega), if_pos (by omega)]
        have h1 := ihQ 1 le_rfl
        simp only [Finset.Ico_eq_empty_of_le (by omega : 1 ≤ 2), Finset.sum_empty, add_zero] at h1
        simp only [show 0 + 1 = 1 by rfl]
        rw [h1]
    | succ j hj ihj =>
      rw [← List.append_assoc, ← List.append_assoc, evalFun_succ, evalFun_succ]
      by_cases hj1 : j = 1
      · subst hj1
        simp only [show 1 + 1 = 2 by rfl, Finset.Ico_eq_empty_of_le le_rfl,
          Finset.sum_empty, add_zero]
        have hnot2 : ¬ (1 + 1 < g) := by rcases hg with rfl | rfl <;> omega
        rw [if_neg hnot2, if_neg hnot2]
        have h2 := ihQ 2 (by omega)
        simp only [Finset.Ico_eq_empty_of_le le_rfl, Finset.sum_empty, add_zero] at h2
        have h1 := ihj
        simp only [Finset.Ico_eq_empty_of_le (by omega : 1 ≤ 2), Finset.sum_empty] at h1
        simp only [List.append_assoc] at h2 h1 ⊢
        rw [h2, h1, add_zero]
      · have hj2 : 2 ≤ j := by omega
        have hnotg : ¬ (j + 1 < g) := by rcases hg with rfl | rfl <;> omega
        rw [if_neg hnotg, if_neg hnotg]
        have hih_succ := ihQ (j + 1) (by omega)
        have hih_j := ihj
        simp only [List.append_assoc] at hih_succ hih_j ⊢
        rw [hih_succ, hih_j]
        rw [List.length_append, List.length_singleton] at *
        have hsplit :
            ∑ r ∈ Finset.Ico 2 (j + 1), evalFun P r * K_binom (j + 1 - 1 - r) (Q.length + 1) =
              ∑ r ∈ Finset.Ico 2 j, evalFun P r * K_binom (j - r) (Q.length + 1) +
                evalFun P j * K_binom 0 (Q.length + 1) := by
          rw [Finset.sum_Ico_succ_top hj2]
          simp only [Nat.add_sub_cancel, Nat.sub_self]
        have hcomb :
            ∑ r ∈ Finset.Ico 2 j, evalFun P r * K_binom (j - r) (Q.length + 1) +
                ∑ r ∈ Finset.Ico 2 j, evalFun P r * K_binom (j - 1 - r) (Q.length + 1 + 1) =
              ∑ r ∈ Finset.Ico 2 j, evalFun P r * K_binom (j - r) (Q.length + 1 + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrj : r < j := (Finset.mem_Ico.mp hr).2
          have hsub : j - r = (j - 1 - r) + 1 := by omega
          rw [hsub, K_binom_pascal (j - 1 - r) (Q.length + 1), mul_add]
        have hfull :
            ∑ r ∈ Finset.Ico 2 (j + 1), evalFun P r * K_binom (j + 1 - 1 - r) (Q.length + 1 + 1) =
              ∑ r ∈ Finset.Ico 2 j, evalFun P r * K_binom (j - r) (Q.length + 1 + 1) +
                evalFun P j * K_binom 0 (Q.length + 1 + 1) := by
          rw [Finset.sum_Ico_succ_top hj2]
          simp only [Nat.add_sub_cancel, Nat.sub_self]
        rw [hsplit, K_binom_zero_left] at *
        rw [hfull]
        linarith [hcomb]

private theorem evalFun_append_one_two_eq (A : EntryWord) :
    ∀ j, 1 ≤ j → evalFun (A ++ [1]) j = evalFun (A ++ [2]) j + 1 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [evalFun_succ, evalFun_succ, if_neg (by omega), if_pos (by omega), evalFun_zero]
  | succ j hj ih =>
    rw [evalFun_succ, evalFun_succ, if_neg (by omega), if_neg (by omega), ih]
    omega

private def tailMask (M : ℕ) (S : Finset ℕ) : EntryWord :=
  (List.range M).map fun t => if M - t ∈ S then 2 else 1

private theorem tailMask_len (M : ℕ) (S : Finset ℕ) : (tailMask M S).length = M := by
  simp [tailMask]

private theorem tailMask_mem12 {M : ℕ} {S : Finset ℕ} {g : ℕ} (hg : g ∈ tailMask M S) :
    g = 1 ∨ g = 2 := by
  simp only [tailMask, List.mem_map, List.mem_range] at hg
  obtain ⟨t, _, rfl⟩ := hg
  split_ifs <;> simp

private theorem evalFun_tailMask_exact (Pref : EntryWord) {M : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 M) :
    ∀ j, 1 ≤ j →
      evalFun (Pref ++ tailMask M S) j + ∑ ℓ ∈ S, N_binom (j - 1) ℓ =
        evalFun (Pref ++ List.replicate M 1) j := by
  induction S using Finset.induction_on with
  | empty =>
    intro j _
    have hrep : tailMask M ∅ = List.replicate M 1 := by
      refine List.ext_getElem (by simp [tailMask]) fun i hi _ => ?_
      simp [tailMask]
    rw [hrep]
    simp
  | @insert ℓ S hℓ_not ih =>
    have hS' : S ⊆ Finset.Icc 1 M := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hℓ_mem := Finset.mem_Icc.mp (hS (Finset.mem_insert_self ℓ S))
    have ih' := ih hS'
    set split := M - ℓ with hsplit_def
    have hsplit_lt : split < M := by omega
    set t0 := tailMask M S
    set t1 := tailMask M (insert ℓ S)
    set P := Pref ++ t0.take split
    set Q := t0.drop (split + 1)
    have ht0_take : t0.take split = t1.take split := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [t0, t1, tailMask]
      · dsimp only [t0] at hi1
        rw [List.length_take, tailMask_len] at hi1
        simp only [List.getElem_take, t0, t1, tailMask, List.getElem_map, List.getElem_range]
        have hne : M - i ≠ ℓ := by omega
        simp [Finset.mem_insert, hne]
    have ht0_drop : t0.drop (split + 1) = t1.drop (split + 1) := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [t0, t1, tailMask]
      · dsimp only [t0] at hi1
        rw [List.length_drop, tailMask_len] at hi1
        simp only [List.getElem_drop, t0, t1, tailMask, List.getElem_map, List.getElem_range]
        have hne : M - (split + 1 + i) ≠ ℓ := by omega
        simp [Finset.mem_insert, hne]
    have ht0_get : t0[split]'(by simp only [t0, tailMask_len]; exact hsplit_lt) = 1 := by
      simp [t0, tailMask, show M - split = ℓ by omega, hℓ_not]
    have ht1_get : t1[split]'(by simp only [t1, tailMask_len]; exact hsplit_lt) = 2 := by
      simp [t1, tailMask, show M - split = ℓ by omega]
    have hsplit0 : Pref ++ t0 = (P ++ [1]) ++ Q := by
      have h : t0 = t0.take split ++ [1] ++ Q := by
        have ha := (List.take_append_drop split t0).symm
        have hb := List.drop_eq_getElem_cons (show split < t0.length by
          simp only [t0, tailMask_len]; exact hsplit_lt)
        rw [ht0_get] at hb
        have hb' : t0.drop split = [1] ++ Q := by rw [hb]; rfl
        rw [hb'] at ha
        simpa [List.append_assoc] using ha
      calc
        Pref ++ t0 = Pref ++ (t0.take split ++ [1] ++ Q) := by conv_lhs => rw [h]
        _ = (P ++ [1]) ++ Q := by simp [P, List.append_assoc]
    have hsplit1 : Pref ++ t1 = (P ++ [2]) ++ Q := by
      have h : t1 = t1.take split ++ [2] ++ t1.drop (split + 1) := by
        have ha := (List.take_append_drop split t1).symm
        have hb := List.drop_eq_getElem_cons (show split < t1.length by
          simp only [t1, tailMask_len]; exact hsplit_lt)
        rw [ht1_get] at hb
        have hb' : t1.drop split = [2] ++ t1.drop (split + 1) := by rw [hb]; rfl
        rw [hb'] at ha
        simpa [List.append_assoc] using ha
      rw [← ht0_take, ← ht0_drop] at h
      calc
        Pref ++ t1 = Pref ++ (t0.take split ++ [2] ++ Q) := by conv_lhs => rw [h]
        _ = (P ++ [2]) ++ Q := by simp [P, List.append_assoc]
    have hQ_len : Q.length + 1 = ℓ := by
      simp [Q, List.length_drop, t0, tailMask_len]
      omega
    have hQ_mem : ∀ g ∈ Q, g = 1 ∨ g = 2 := fun g hg =>
      tailMask_mem12 (List.mem_of_mem_drop hg)
    have hlin := evalFun_one_two_linear (evalFun_append_one_two_eq P) Q hQ_mem
    intro j hj
    have hj_lin := hlin j hj
    rw [← hsplit0, ← hsplit1, hQ_len] at hj_lin
    have hih := ih' j hj
    rw [Finset.sum_insert hℓ_not]
    omega

private theorem Phi_N_sub_lt {D n c : ℕ} (hD2 : 2 ≤ D) (hn : 1 ≤ n)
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

/-- Binary base word `B_word n k`: `1^{n-1}` when `k = n - 1`, and `1^{n-k-1} 2 1^k` otherwise. -/
private def B_word (n k : ℕ) : EntryWord :=
  if k = n - 1 then List.replicate (n - 1) 1
  else List.replicate (n - k - 1) 1 ++ [2] ++ List.replicate k 1

private theorem B_word_head {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    (B_word n k).head? = some 1 := by
  unfold B_word
  split_ifs with hkn
  · cases hm : n - 1 with
    | zero => omega
    | succ m => simp [List.replicate_succ]
  · have h1 : 1 ≤ n - k - 1 := by omega
    cases hm : n - k - 1 with
    | zero => omega
    | succ m => simp [List.replicate_succ]

private theorem B_word_mem12 {n k : ℕ} : ∀ g ∈ B_word n k, g = 1 ∨ g = 2 := by
  unfold B_word
  split_ifs
  · intro g hg
    rw [List.mem_replicate] at hg
    exact Or.inl hg.2
  · intro g hg
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp

private theorem B_word_len {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    n - 1 ≤ (B_word n k).length ∧ (B_word n k).length ≤ n := by
  unfold B_word
  split_ifs with hkn
  · simp
  · simp; omega

private theorem B_word_eval {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    ∀ j, 1 ≤ j → evalFun (B_word n k) j + N_binom (j - 1) (k + 1) = N_binom j n := by
  intro j hj
  unfold B_word
  split_ifs with hkn
  · rw [hkn, show n - 1 + 1 = n by omega, evalFun_replicate_one (n - 1) j hj]
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [show (1 : ℕ) - 1 = 0 by rfl, N_binom_zero_left (by omega), N_binom_one_left,
        N_binom_one_left]
      omega
    · have hp := N_binom_pascal (j := j - 1) (n := n) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at hp
      omega
  · have ha : 1 ≤ n - k - 1 := by omega
    have hsum : (n - k - 1) + 1 + k = n := by omega
    have h := evalFun_singleTwo ha k hj
    rwa [hsum] at h

private theorem B_word_take_H2 {n k b : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) (hb1 : 1 ≤ b)
    (hb2 : b ≤ (B_word n k).length) :
    N_binom 2 (b - 1) ≤ evalFun ((B_word n k).take b) 2 := by
  have hpas : N_binom 2 b = N_binom 2 (b - 1) + b := by
    have hp := N_binom_pascal (j := 1) (n := b) le_rfl hb1
    simpa [N_binom_one_left] using hp
  unfold B_word at hb2 ⊢
  split_ifs at hb2 ⊢ with hkn
  · have hlen : (List.replicate (n - 1) 1).length = n - 1 := List.length_replicate
    have htake : (List.replicate (n - 1) 1).take b = List.replicate b 1 := by
      rw [List.take_replicate, min_eq_left (by omega)]
    rw [htake, evalFun_replicate_one b 2 (by omega)]
    exact N_binom_mono 2 (by omega)
  · set a := n - k - 1
    have ha : 1 ≤ a := by omega
    by_cases hba : b ≤ a
    · have htake : (List.replicate a 1 ++ [2] ++ List.replicate k 1).take b =
          List.replicate b 1 := by
        rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
          List.take_replicate, min_eq_left hba]
      rw [htake, evalFun_replicate_one b 2 (by omega)]
      exact N_binom_mono 2 (by omega)
    · push_neg at hba
      have hlen_pre : (List.replicate a 1 ++ [2]).length = a + 1 := by simp
      have hlen_full : (List.replicate a 1 ++ [2] ++ List.replicate k 1).length =
          a + 1 + k := by simp; ring
      have htake : (List.replicate a 1 ++ [2] ++ List.replicate k 1).take b =
          List.replicate a 1 ++ [2] ++ List.replicate (b - a - 1) 1 := by
        rw [List.take_append, List.take_of_length_le (by simp; omega), hlen_pre,
          List.take_replicate, min_eq_left (by simp at hb2; omega), Nat.sub_sub]
      rw [htake]
      have h := evalFun_singleTwo ha (b - a - 1) (i := 2) (by omega)
      rw [show a + 1 + (b - a - 1) = b by omega,
        show b - a - 1 + 1 = b - a by omega, N_binom_one_left] at h
      omega

private theorem B_word_drop_tail {n k b : ℕ} (hn : 12 ≤ n) (hk1 : n / 3 ≤ k)
    (hk2 : k ≤ n - 1) (hb1 : 1 ≤ b) (hb2 : b ≤ n / 4) :
    ∃ mid, (∀ g ∈ mid, g = 1 ∨ g = 2) ∧
      (B_word n k).drop b = mid ++ List.replicate (n / 3) 1 := by
  unfold B_word
  split_ifs with hkn
  · refine ⟨List.replicate (n - 1 - b - n / 3) 1, fun g hg => ?_, ?_⟩
    · rw [List.mem_replicate] at hg; exact Or.inl hg.2
    · rw [List.drop_replicate, ← List.replicate_add]
      congr 1; omega
  · by_cases hba : b ≤ n - k - 1
    · refine ⟨List.replicate (n - k - 1 - b) 1 ++ [2] ++ List.replicate (k - n / 3) 1,
        fun g hg => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hg
        rcases hg with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp
      · rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
          List.drop_replicate, List.append_assoc, List.append_assoc, ← List.replicate_add,
          show (k - n / 3) + n / 3 = k by omega]
    · push_neg at hba
      refine ⟨List.replicate (n - b - n / 3) 1, fun g hg => ?_, ?_⟩
      · rw [List.mem_replicate] at hg; exact Or.inl hg.2
      · have hlen_pre : (List.replicate (n - k - 1) 1 ++ [2]).length = n - k := by
          simp; omega
        rw [List.drop_append]
        have hdrop1 : (List.replicate (n - k - 1) 1 ++ [2]).drop b = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hdrop1, List.nil_append, hlen_pre, List.drop_replicate, ← List.replicate_add]
        congr 1; omega

private def delta3 (B : EntryWord) (b j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 2 j, evalFun (B.take b) r * K_binom (j - 1 - r) (B.length - b + 1)

private theorem delta3_zero (B : EntryWord) (j : ℕ) : delta3 B 0 j = 0 := by
  unfold delta3
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
  simp [evalFun_nil, show r ≠ 0 by omega]

private theorem evalFun_take_succ_diff_le {B : EntryWord} (hB : ∀ g ∈ B, g = 1 ∨ g = 2)
    {b r : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ B.length) (hr : 2 ≤ r) :
    evalFun (B.take (b - 1)) r ≤ evalFun (B.take b) r ∧
      evalFun (B.take b) r - evalFun (B.take (b - 1)) r ≤ (b + r) ^ (r - 1) := by
  have hlt : b - 1 < B.length := by omega
  have htake : B.take b = B.take (b - 1) ++ [B[b - 1]] := by
    have h1 := List.take_succ_eq_append_getElem hlt
    rwa [show b - 1 + 1 = b by omega] at h1
  have hg : B[b - 1] = 1 ∨ B[b - 1] = 2 := hB _ (List.getElem_mem hlt)
  have hnot : ¬ (r - 1 + 1 < B[b - 1]) := by rcases hg with h | h <;> omega
  have hstep : evalFun (B.take b) r =
      evalFun (B.take (b - 1)) r + evalFun (B.take b) (r - 1) := by
    conv_lhs =>
      rw [htake, show r = (r - 1) + 1 by omega, evalFun_succ, if_neg hnot,
        Nat.sub_add_cancel (by omega : 1 ≤ r), ← htake]
  have hle_N : evalFun (B.take b) (r - 1) ≤ N_binom (r - 1) b := by
    have hlen : (B.take b).length = b := List.length_take_of_le hb2
    simpa [hlen] using evalFun_le_N_binom (B.take b) (by omega : 1 ≤ r - 1)
  have hpow : N_binom (r - 1) b ≤ (b + r) ^ (r - 1) := by
    have h1 : N_binom (r - 1) b = K_binom (r - 1) b := by
      cases hr1 : r - 1 with
      | zero => omega
      | succ m => rfl
    have h2 := K_binom_le_pow_add (r - 1) b
    have h3 : (b + (r - 1)) ^ (r - 1) ≤ (b + r) ^ (r - 1) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  exact ⟨by omega, by omega⟩

private theorem delta3_step_le {D b : ℕ} (_hD3 : 3 ≤ D) {B : EntryWord}
    (hB : ∀ g ∈ B, g = 1 ∨ g = 2) (hb1 : 1 ≤ b) (hb2 : b ≤ B.length) :
    delta3 B b D - delta3 B (b - 1) D ≤
      ∑ r ∈ Finset.Ico 2 D, (b + D) ^ (r - 1) * (B.length + D) ^ (D - 1 - r) := by
  have hmono_k : ∀ r ∈ Finset.Ico 2 D,
      evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - b + 1) ≤
        evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) := by
    intro r _
    exact Nat.mul_le_mul_left _ (K_binom_mono _ (by omega))
  have hmono_e : ∀ r ∈ Finset.Ico 2 D,
      evalFun (B.take (b - 1)) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) ≤
        evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
    exact Nat.mul_le_mul_right _ (evalFun_take_succ_diff_le hB hb1 hb2 hr2).1
  have hsum_le : delta3 B (b - 1) D ≤
      ∑ r ∈ Finset.Ico 2 D,
        evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) :=
    Finset.sum_le_sum hmono_e
  have hle_diff : delta3 B b D - delta3 B (b - 1) D ≤
      ∑ r ∈ Finset.Ico 2 D,
        (evalFun (B.take b) r - evalFun (B.take (b - 1)) r) *
          K_binom (D - 1 - r) (B.length - (b - 1) + 1) := by
    have h1 : delta3 B b D ≤
        ∑ r ∈ Finset.Ico 2 D,
          evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) :=
      Finset.sum_le_sum hmono_k
    have h2 :
        ∑ r ∈ Finset.Ico 2 D,
            evalFun (B.take (b - 1)) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) +
          ∑ r ∈ Finset.Ico 2 D,
            (evalFun (B.take b) r - evalFun (B.take (b - 1)) r) *
              K_binom (D - 1 - r) (B.length - (b - 1) + 1) =
          ∑ r ∈ Finset.Ico 2 D,
            evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - (b - 1) + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have hle := (evalFun_take_succ_diff_le hB hb1 hb2 hr2).1
      rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
    dsimp [delta3] at h1 ⊢
    omega
  refine le_trans hle_diff (Finset.sum_le_sum fun r hr => ?_)
  have hr_mem := Finset.mem_Ico.mp hr
  have hd := (evalFun_take_succ_diff_le hB hb1 hb2 hr_mem.1).2
  have hb_pow : (b + r) ^ (r - 1) ≤ (b + D) ^ (r - 1) := Nat.pow_le_pow_left (by omega) _
  have hk_pow : K_binom (D - 1 - r) (B.length - (b - 1) + 1) ≤ (B.length + D) ^ (D - 1 - r) := by
    have h1 := K_binom_le_pow_add (D - 1 - r) (B.length - (b - 1) + 1)
    have h2 : B.length - (b - 1) + 1 + (D - 1 - r) ≤ B.length + D := by omega
    exact le_trans h1 (Nat.pow_le_pow_left h2 _)
  exact Nat.mul_le_mul (le_trans hd hb_pow) hk_pow

private theorem delta3_bmax_ge {D n k : ℕ} (hD3 : 3 ≤ D)
    (hn : (24 * 6 ^ (D - 2) + 24 * D) ^ 2 ≤ n) (hk : k ≤ n - 1) :
    let h := D - 2
    let bmax := 2 * 6 ^ h * (Nat.sqrt n + 1) + 1
    bmax ≤ n / 4 ∧ N_binom h n ≤ delta3 (B_word n k) bmax D := by
  intro h bmax
  have h12 : 12 ≤ n := by
    have hsq : 24 * 3 ≤ 24 * 6 ^ h + 24 * D := by
      have : 1 ≤ 6 ^ h := Nat.one_le_pow _ _ (by omega)
      omega
    have hpow : (24 * 3) ^ 2 ≤ (24 * 6 ^ h + 24 * D) ^ 2 := Nat.pow_le_pow_left hsq 2
    have h5184 : 12 ≤ (24 * 3) ^ 2 := by norm_num
    exact le_trans h5184 (le_trans hpow hn)
  have hDn : D ≤ n := by
    have h1 : 1 ≤ 24 * 6 ^ h + 24 * D := by omega
    have h2 : D ≤ 24 * 6 ^ h + 24 * D := by omega
    have h3 : 24 * 6 ^ h + 24 * D ≤ (24 * 6 ^ h + 24 * D) ^ 2 := Nat.le_self_pow (by omega) _
    exact le_trans h2 (le_trans h3 hn)
  have hsqrt_le : (24 * 6 ^ h + 24 * D) * (Nat.sqrt n) ≤ n := by
    have hmul := Nat.mul_le_mul_right (Nat.sqrt n) (by
      calc 24 * 6 ^ h + 24 * D
          = Nat.sqrt ((24 * 6 ^ h + 24 * D) * (24 * 6 ^ h + 24 * D)) := (Nat.sqrt_eq _).symm
        _ = Nat.sqrt ((24 * 6 ^ h + 24 * D) ^ 2) := by rw [sq]
        _ ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hn)
    exact le_trans hmul (Nat.sqrt_le n)
  have h_ge_one : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
  have hbmax_le : bmax ≤ n / 4 := by
    have h4 : 4 * bmax = 8 * 6 ^ h * Nat.sqrt n + 8 * 6 ^ h + 4 := by
      dsimp [bmax]; ring
    have h8 : 8 * 6 ^ h + 4 ≤ 16 * 6 ^ h * Nat.sqrt n := by
      have hpow : 1 ≤ 6 ^ h := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h24 : 24 * 6 ^ h * Nat.sqrt n ≤ n := by
      have : 24 * 6 ^ h * Nat.sqrt n ≤ (24 * 6 ^ h + 24 * D) * Nat.sqrt n := by
        exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans this hsqrt_le
    have h4_le_n : 4 * bmax ≤ n := by linarith [h4, h8, h24]
    omega
  refine ⟨hbmax_le, ?_⟩
  have hB_len := B_word_len (by omega : 2 ≤ n) hk
  have hbmax_B : bmax ≤ (B_word n k).length := by omega
  have hterm2 : evalFun ((B_word n k).take bmax) 2 *
      K_binom (h - 1) ((B_word n k).length - bmax + 1) ≤ delta3 (B_word n k) bmax D := by
    have hmem : 2 ∈ Finset.Ico 2 D := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsum := Finset.single_le_sum (f := fun r =>
        evalFun ((B_word n k).take bmax) r * K_binom (D - 1 - r) ((B_word n k).length - bmax + 1))
      (fun _ _ => Nat.zero_le _) hmem
    simpa [show D - 1 - 2 = h - 1 by omega] using hsum
  have hH2 : N_binom 2 (bmax - 1) ≤ evalFun ((B_word n k).take bmax) 2 :=
    B_word_take_H2 (by omega) hk (by dsimp [bmax]; omega) hbmax_B
  have hL_ge : n / 2 ≤ (B_word n k).length - bmax + 1 := by omega
  have hK_ge : K_binom (h - 1) (n / 2) ≤ K_binom (h - 1) ((B_word n k).length - bmax + 1) :=
    K_binom_mono (h - 1) hL_ge
  have h2N : 2 * N_binom 2 (bmax - 1) = (bmax - 1) * bmax := by
    have h2 := N_binom_two (bmax - 1)
    have h3 : Nat.choose (bmax - 1 + 1) 2 * 2 = (bmax - 1 + 1) * (bmax - 1) := by
      have hab := Nat.add_one_mul_choose_eq (bmax - 1) 1
      rw [Nat.choose_one_right] at hab
      linarith
    have hb1 : bmax - 1 + 1 = bmax := Nat.sub_add_cancel (by dsimp [bmax]; omega)
    rw [hb1] at h2 h3
    linarith
  have hbmax_sq : 4 * 6 ^ (2 * h) * n < 2 * N_binom 2 (bmax - 1) := by
    have hsq : n < (Nat.sqrt n + 1) ^ 2 := by
      simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have h1 : 2 * 6 ^ h * (Nat.sqrt n + 1) ≤ bmax - 1 := by dsimp [bmax]; omega
    have h2 : 2 * 6 ^ h * (Nat.sqrt n + 1) < bmax := by dsimp [bmax]; omega
    have hpos_b1 : 0 < bmax - 1 := by dsimp [bmax]; positivity
    have hmul : (2 * 6 ^ h * (Nat.sqrt n + 1)) * (2 * 6 ^ h * (Nat.sqrt n + 1)) <
        (bmax - 1) * bmax := Nat.mul_lt_mul_of_le_of_lt h1 h2 hpos_b1
    have hpow_eq : (2 * 6 ^ h * (Nat.sqrt n + 1)) * (2 * 6 ^ h * (Nat.sqrt n + 1)) =
        4 * 6 ^ (2 * h) * (Nat.sqrt n + 1) ^ 2 := by
      rw [show 2 * h = h + h by ring, pow_add]; ring
    have hlt_n : 4 * 6 ^ (2 * h) * n < 4 * 6 ^ (2 * h) * (Nat.sqrt n + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hsq (by positivity)
    linarith
  have hNh_le : 2 * h * N_binom h n ≤ 4 * 6 ^ (2 * h) * n * K_binom (h - 1) (n / 2) := by
    rcases eq_or_lt_of_le (by omega : 1 ≤ h) with hh1 | hh2
    · rw [← hh1, N_binom_one_left]
      simp only [Nat.sub_self, K_binom_zero_left, mul_one]
      omega
    · have hfac_ge := factorial_mul_N_binom_ge (h - 1) (n / 2) (by omega)
      have hfac_le := factorial_mul_N_binom_le h n
      have hnh : n + h ≤ 2 * n := by omega
      have hn_div : n ≤ 3 * (n / 2) := by omega
      have hnh6 : n + h ≤ 6 * (n / 2) := by omega
      have hpow_le : (n + h) ^ h ≤ 2 * 6 ^ (h - 1) * n * (n / 2) ^ (h - 1) := by
        have h1 : (n + h) ^ h = (n + h) * (n + h) ^ (h - 1) := by
          calc (n + h) ^ h = (n + h) ^ ((h - 1) + 1) := by congr 1; omega
            _ = (n + h) * (n + h) ^ (h - 1) := pow_succ' _ _
        have h2 : (n + h) ^ (h - 1) ≤ (6 * (n / 2)) ^ (h - 1) := Nat.pow_le_pow_left hnh6 _
        rw [mul_pow] at h2
        calc
          (n + h) ^ h = (n + h) * (n + h) ^ (h - 1) := h1
          _ ≤ (2 * n) * (6 ^ (h - 1) * (n / 2) ^ (h - 1)) := Nat.mul_le_mul hnh h2
          _ = 2 * 6 ^ (h - 1) * n * (n / 2) ^ (h - 1) := by ring
      have hcomb : Nat.factorial (h - 1) * (h * N_binom h n) ≤
          Nat.factorial (h - 1) * (2 * 6 ^ (h - 1) * n * K_binom (h - 1) (n / 2)) := by
        have hfac_h : Nat.factorial h = Nat.factorial (h - 1) * h := by
          calc Nat.factorial h = Nat.factorial ((h - 1) + 1) := by congr 1; omega
            _ = ((h - 1) + 1) * Nat.factorial (h - 1) := Nat.factorial_succ _
            _ = Nat.factorial (h - 1) * h := by rw [Nat.sub_add_cancel (by omega)]; ring
        have hK_eq : K_binom (h - 1) (n / 2) = N_binom (h - 1) (n / 2) := by
          cases hm : h - 1 with
          | zero => omega
          | succ m => rfl
        rw [hK_eq]
        calc
          Nat.factorial (h - 1) * (h * N_binom h n) = Nat.factorial h * N_binom h n := by
            rw [hfac_h]; ring
          _ ≤ (n + h) ^ h := hfac_le
          _ ≤ 2 * 6 ^ (h - 1) * n * (n / 2) ^ (h - 1) := hpow_le
          _ ≤ 2 * 6 ^ (h - 1) * n * (Nat.factorial (h - 1) * N_binom (h - 1) (n / 2)) :=
              Nat.mul_le_mul_left _ hfac_ge
          _ = Nat.factorial (h - 1) * (2 * 6 ^ (h - 1) * n * N_binom (h - 1) (n / 2)) := by ring
      have hdiv := Nat.le_of_mul_le_mul_left hcomb (Nat.factorial_pos _)
      have h6_le : 6 ^ (h - 1) ≤ 6 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul2 : 2 * h * N_binom h n ≤ 4 * 6 ^ (h - 1) * n * K_binom (h - 1) (n / 2) := by
        calc 2 * h * N_binom h n = 2 * (h * N_binom h n) := by ring
          _ ≤ 2 * (2 * 6 ^ (h - 1) * n * K_binom (h - 1) (n / 2)) := Nat.mul_le_mul_left 2 hdiv
          _ = 4 * 6 ^ (h - 1) * n * K_binom (h - 1) (n / 2) := by ring
      calc
        2 * h * N_binom h n ≤ 4 * 6 ^ (h - 1) * n * K_binom (h - 1) (n / 2) := hmul2
        _ ≤ 4 * 6 ^ (2 * h) * n * K_binom (h - 1) (n / 2) := by gcongr
  have h1 : 2 * N_binom h n ≤ 2 * h * N_binom h n := by
    have : N_binom h n ≤ h * N_binom h n := Nat.le_mul_of_pos_left _ (by omega)
    linarith
  have h2 : 4 * 6 ^ (2 * h) * n * K_binom (h - 1) (n / 2) ≤
      2 * N_binom 2 (bmax - 1) * K_binom (h - 1) (n / 2) :=
    Nat.mul_le_mul_right _ hbmax_sq.le
  have h3 :
      2 * N_binom 2 (bmax - 1) * K_binom (h - 1) (n / 2) ≤ 2 * delta3 (B_word n k) bmax D := by
    have hmul := Nat.mul_le_mul hH2 hK_ge
    have hle := le_trans hmul hterm2
    linarith
  have h2_le : 2 * N_binom h n ≤ 2 * delta3 (B_word n k) bmax D :=
    le_trans h1 (le_trans hNh_le (le_trans h2 h3))
  linarith

private theorem W_band_upper_one {D n x : ℕ} (hD3 : 3 ≤ D) (hn : D + 1 ≤ n)
    (hx1 : N_binom D (n - 1) < x) (hx2 : x ≤ N_binom D n) :
    let c := N_binom D n - x
    let k := Nat.findGreatest (fun j => N_binom (D - 1) j ≤ c) (n - 1)
    let r := c - N_binom (D - 1) k
    let t := Nat.findGreatest (fun j => N_binom (D - 2) j ≤ r) k
    t ≤ k ∧ k ≤ n - 1 ∧ N_binom (D - 2) t ≤ r ∧ r < N_binom (D - 2) (t + 1) ∧
      delta_nest D x ≤ N_binom (D - 1) (t + 1) +
        (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) +
          N_binom (D - 1) D) * n := by
  intro c k r t
  have hpas := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas
  have hc_lt : c < N_binom (D - 1) n := by omega
  have hk_le : k ≤ n - 1 := Nat.findGreatest_le _
  have hk_cond : N_binom (D - 1) k ≤ c :=
    Nat.findGreatest_spec (P := fun j => N_binom (D - 1) j ≤ c) (Nat.zero_le _) (by simp)
  have hk_max : c < N_binom (D - 1) (k + 1) := by
    by_cases hkn : k = n - 1
    · rwa [show k + 1 = n by omega]
    · by_contra hcon
      push_neg at hcon
      have := Nat.le_findGreatest (P := fun j => N_binom (D - 1) j ≤ c) (by omega : k + 1 ≤ n - 1)
        hcon
      omega
  have hr_lt : r < N_binom (D - 2) (k + 1) := by
    have hpk := N_binom_pascal (j := D - 2) (n := k + 1) (by omega) (by omega)
    rw [show D - 2 + 1 = D - 1 by omega, Nat.add_sub_cancel] at hpk
    omega
  have ht_le : t ≤ k := Nat.findGreatest_le _
  have ht_cond : N_binom (D - 2) t ≤ r :=
    Nat.findGreatest_spec (P := fun j => N_binom (D - 2) j ≤ r) (Nat.zero_le _) (by simp)
  have ht_max : r < N_binom (D - 2) (t + 1) := by
    by_cases htk : t = k
    · rwa [htk]
    · by_contra hcon
      push_neg at hcon
      have := Nat.le_findGreatest (P := fun j => N_binom (D - 2) j ≤ r) (by omega : t + 1 ≤ k)
        hcon
      omega
  refine ⟨ht_le, hk_le, ht_cond, ht_max, ?_⟩
  have hphi := Phi_N_sub_lt (D := D) (n := n) (c := c) (by omega) (by omega) hc_lt
  rw [show N_binom D n - c = x by omega] at hphi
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
    have hdel := delta_nest_le_of_word hval (by omega : hD D (W_upper_word D n res.2 res.1) = x)
      (by omega : hD1 D (W_upper_word D n res.2 res.1) ≤ Macaulay.Phi D x +
        (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) +
          N_binom (D - 1) D * n))
    have hC0 : Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) ≤
        (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1)) * n :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc delta_nest D x
        ≤ Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) +
            N_binom (D - 1) D * n := hdel
      _ ≤ (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1)) * n +
            N_binom (D - 1) D * n := by gcongr
      _ ≤ N_binom (D - 1) (t + 1) +
            ((Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1)) * n +
              N_binom (D - 1) D * n) := Nat.le_add_left _ _
      _ = N_binom (D - 1) (t + 1) +
            (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) +
              N_binom (D - 1) D) * n := by ring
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
    have hD1_le_k : D + 1 ≤ k := by
      refine Nat.le_findGreatest (by omega) ?_
      rwa [hN_DD]
    have hr_lt_D : r < N_binom D (k - 1) := by
      have hN : N_binom (D - 2) (k + 1) ≤ N_binom D (k - 1) := by
        rw [N_binom_eq_choose (by omega), N_binom_eq_choose (by omega),
          show k + 1 + (D - 2) - 1 = k - 1 + D - 1 by omega]
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : D ≤ k - 1 + D - 1)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : D - 2 ≤ k - 1 + D - 1)
        rw [show k - 1 + D - 1 - D = k - 2 by omega] at h1
        rw [show k - 1 + D - 1 - (D - 2) = k by omega] at h2
        have hfacD : Nat.factorial D = D * (D - 1) * Nat.factorial (D - 2) := by
          calc Nat.factorial D = Nat.factorial ((D - 2 + 1) + 1) := by congr 1; omega
            _ = (D - 2 + 1 + 1) * ((D - 2 + 1) * Nat.factorial (D - 2)) := by
                rw [Nat.factorial_succ, Nat.factorial_succ]
            _ = D * (D - 1) * Nat.factorial (D - 2) := by
                rw [show D - 2 + 1 = D - 1 by omega, show D - 1 + 1 = D by omega]; ring
        have hfack : Nat.factorial k = k * (k - 1) * Nat.factorial (k - 2) := by
          calc Nat.factorial k = Nat.factorial ((k - 2 + 1) + 1) := by congr 1; omega
            _ = (k - 2 + 1 + 1) * ((k - 2 + 1) * Nat.factorial (k - 2)) := by
                rw [Nat.factorial_succ, Nat.factorial_succ]
            _ = k * (k - 1) * Nat.factorial (k - 2) := by
                rw [show k - 2 + 1 = k - 1 by omega, show k - 1 + 1 = k by omega]; ring
        have hpos : 0 < Nat.factorial (D - 2) * Nat.factorial (k - 2) := by positivity
        have hprod : Nat.choose (k - 1 + D - 1) D * (D * (D - 1)) *
            (Nat.factorial (D - 2) * Nat.factorial (k - 2)) =
            Nat.choose (k - 1 + D - 1) (D - 2) * (k * (k - 1)) *
              (Nat.factorial (D - 2) * Nat.factorial (k - 2)) := by
          calc Nat.choose (k - 1 + D - 1) D * (D * (D - 1)) *
                (Nat.factorial (D - 2) * Nat.factorial (k - 2))
              = (Nat.choose (k - 1 + D - 1) D * (D * (D - 1) * Nat.factorial (D - 2))) *
                  Nat.factorial (k - 2) := by ring
            _ = Nat.choose (k - 1 + D - 1) D * Nat.factorial D * Nat.factorial (k - 2) := by
                rw [← hfacD]
            _ = Nat.factorial (k - 1 + D - 1) := h1
            _ = Nat.choose (k - 1 + D - 1) (D - 2) * Nat.factorial (D - 2) *
                  Nat.factorial k := h2.symm
            _ = (Nat.choose (k - 1 + D - 1) (D - 2) * Nat.factorial (D - 2)) *
                  (k * (k - 1) * Nat.factorial (k - 2)) := by rw [hfack]
            _ = Nat.choose (k - 1 + D - 1) (D - 2) * (k * (k - 1)) *
                  (Nat.factorial (D - 2) * Nat.factorial (k - 2)) := by ring
        have hmul := Nat.eq_of_mul_eq_mul_right hpos hprod
        have hk_ge : D * (D - 1) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
        have hle : Nat.choose (k - 1 + D - 1) (D - 2) * (D * (D - 1)) ≤
            Nat.choose (k - 1 + D - 1) (D - 2) * (k * (k - 1)) := Nat.mul_le_mul_left _ hk_ge
        rw [← hmul] at hle
        exact Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (by omega) (by omega))
      exact lt_of_lt_of_le hr_lt hN
    obtain ⟨hsub, hsum, hb⟩ := greedyUp_spec hD3 hr_lt_D
    set res := greedyUp D (k - 1) r
    have hnot : k ∉ res.1 := fun hmem => by
      have h := Finset.mem_Icc.mp (hsub hmem); omega
    set S := insert k res.1
    have hS : S ⊆ Finset.Icc 1 (n - 1) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
      · have h := Finset.mem_Icc.mp (hsub hy')
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    obtain ⟨hval, hDw, hD1w⟩ := W_upper_word_eval hD3 (by omega : 1 ≤ n) S hS (b := res.2)
    have hsum_S : ∑ ℓ ∈ S, N_binom (D - 1) ℓ = c + res.2 := by
      rw [Finset.sum_insert hnot, hsum]; omega
    have hsum_SD : ∑ ℓ ∈ S, N_binom D ℓ = N_binom D k + ∑ ℓ ∈ res.1, N_binom D ℓ :=
      Finset.sum_insert hnot
    have hup_c : Macaulay.up (D - 1) c = N_binom D k + Macaulay.up (D - 2) r := by
      have hc_eq : c = Nat.choose (k + D - 2) (D - 1) + r := by
        have hNk : N_binom (D - 1) k = Nat.choose (k + D - 2) (D - 1) := by
          rw [N_binom_eq_choose (by omega)]; congr 1; omega
        omega
      have hD1s : D - 1 = (D - 2) + 1 := by omega
      have hr_ch : r < Nat.choose (k + D - 2) (D - 2) := by
        have hNk2 : N_binom (D - 2) (k + 1) = Nat.choose (k + D - 2) (D - 2) := by
          rw [N_binom_eq_choose (by omega)]; congr 1; omega
        omega
      rw [hc_eq, hD1s, Macaulay.up_split hr_ch, N_binom_eq_choose (by omega)]
      congr 2 <;> omega
    have hup_r : Macaulay.up (D - 2) r ≤ N_binom (D - 1) (t + 1) := by
      have h1 : Macaulay.up (D - 2) r ≤ Macaulay.up (D - 2) (N_binom (D - 2) (t + 1)) :=
        Macaulay.up_mono (D - 2) (le_of_lt ht_max)
      have h2 : Macaulay.up (D - 2) (N_binom (D - 2) (t + 1)) = N_binom (D - 1) (t + 1) := by
        rw [N_binom_eq_choose (by omega), Macaulay.up_choose (by omega),
          N_binom_eq_choose (by omega)]
        congr 1 <;> omega
      omega
    have hN2_mono : N_binom 2 (res.2 + 1) ≤ N_binom 2 (N_binom (D - 1) D + 1) :=
      N_binom_mono 2 (by omega)
    have hbmul : res.2 * (n - 1) ≤ N_binom (D - 1) D * n := Nat.mul_le_mul hb (by omega)
    rw [hup_c] at hphi
    rw [hsum_SD] at hD1w
    have hdel := delta_nest_le_of_word hval (by omega : hD D (W_upper_word D n res.2 S) = x)
      (by omega : hD1 D (W_upper_word D n res.2 S) ≤ Macaulay.Phi D x +
        (N_binom (D - 1) (t + 1) + N_binom 2 (N_binom (D - 1) D + 1) +
          N_binom (D - 1) D * n))
    have hC0 : N_binom 2 (N_binom (D - 1) D + 1) ≤
        (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1)) * n :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
    calc delta_nest D x
        ≤ N_binom (D - 1) (t + 1) +
            (N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n) := by
          rw [← add_assoc]; exact hdel
      _ ≤ N_binom (D - 1) (t + 1) +
            ((Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1)) * n +
              N_binom (D - 1) D * n) := by gcongr
      _ = N_binom (D - 1) (t + 1) +
            (Macaulay.up (D - 1) (N_binom D D) + N_binom 2 (N_binom (D - 1) D + 1) +
              N_binom (D - 1) D) * n := by ring

private def upperCb (D : ℕ) : ℕ := 2 * 6 ^ (D - 2) + 2 + D

private def upperCov (D : ℕ) : ℕ := D * (4 * (upperCb D) ^ 2 * 2 ^ (D - 2))

private def upperCtail (D : ℕ) : ℕ :=
  D * ((D - 2) * 16 * (upperCb D) ^ 4 * 2 ^ D) + (D - 2) * 2 ^ (D - 2) + 2 * upperCov D +
    (D - 2) * (N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D) + 1

private def upperN0 (D : ℕ) : ℕ :=
  max ((24 * 6 ^ (D - 2) + 24 * D) ^ 2)
    (2 * (upperCov D + 1) * (4 ^ D * Nat.factorial D) + 2 * D + 12)

private theorem upperN0_ge (D : ℕ) :
    (24 * 6 ^ (D - 2) + 24 * D) ^ 2 ≤ upperN0 D ∧
      2 * (upperCov D + 1) * (4 ^ D * Nat.factorial D) + 2 * D + 12 ≤ upperN0 D :=
  ⟨le_max_left _ _, le_max_right _ _⟩

private theorem delta3_step_upper {D n b : ℕ} {B : EntryWord} (hD3 : 3 ≤ D)
    (hb_le_B : b ≤ B.length) (hB_len : B.length ≤ n) (hBnD : B.length + D ≤ 2 * n)
    (hsqrt_sq : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n)
    (hbD_le_sqrt : b + D ≤ upperCb D * (Nat.sqrt n + 1)) (hbD_le_2n : b + D ≤ 2 * n) :
    let h := D - 2
    h * delta3 B b (D + 1) ≤ (n + h) * delta3 B b D +
      D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h := by
  intro h
  have hsplit : delta3 B b (D + 1) =
      evalFun (B.take b) 2 * K_binom h (B.length - b + 1) +
        ∑ r ∈ Finset.Ico 3 (D + 1),
          evalFun (B.take b) r * K_binom (D - r) (B.length - b + 1) := by
    dsimp [delta3]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < D + 1)]
  have hr2_eq : h * (evalFun (B.take b) 2 * K_binom h (B.length - b + 1)) ≤
      (n + h) * delta3 B b D := by
    have hab := N_binom_choose_absorption h (B.length - b + 1) (by omega) (by omega)
    have hterm2 : evalFun (B.take b) 2 * K_binom (h - 1) (B.length - b + 1) ≤ delta3 B b D := by
      have hmem : 2 ∈ Finset.Ico 2 D := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsum := Finset.single_le_sum (f := fun r =>
          evalFun (B.take b) r * K_binom (D - 1 - r) (B.length - b + 1))
        (fun _ _ => Nat.zero_le _) hmem
      simpa [show D - 1 - 2 = h - 1 by omega] using hsum
    have hlen_le : B.length - b + 1 + h - 1 ≤ n + h := by
      have hB_sub : B.length - b ≤ n := le_trans (Nat.sub_le _ _) hB_len
      have h1_h : 1 + h - 1 = h := Nat.add_sub_cancel_left 1 h
      rw [add_assoc, Nat.add_sub_assoc (by omega : 1 ≤ 1 + h), h1_h]
      exact Nat.add_le_add_right hB_sub h
    calc
      h * (evalFun (B.take b) 2 * K_binom h (B.length - b + 1))
          = evalFun (B.take b) 2 * (h * K_binom h (B.length - b + 1)) := by ring
      _ = (B.length - b + 1 + h - 1) *
            (evalFun (B.take b) 2 * K_binom (h - 1) (B.length - b + 1)) := by
            rw [hab]; ring
      _ ≤ (n + h) * delta3 B b D := Nat.mul_le_mul hlen_le hterm2
  have htail_term : ∀ r ∈ Finset.Ico 3 (D + 1),
      h * (evalFun (B.take b) r * K_binom (D - r) (B.length - b + 1)) ≤
        h * 16 * (upperCb D) ^ 4 * 2 ^ D * (Nat.sqrt n + 1) * n ^ h := by
    intro r hr
    have hr_mem := Finset.mem_Ico.mp hr
    have hev_le : evalFun (B.take b) r ≤ (b + D) ^ r := by
      have h1 := evalFun_le_N_binom (B.take b) (by omega : 1 ≤ r)
      have hlen : (B.take b).length = b := List.length_take_of_le hb_le_B
      have h2 : N_binom r b ≤ (b + r) ^ r := by
        have : N_binom r b = K_binom r b := by cases hr' : r with | zero => omega | succ _ => rfl
        rw [this]; exact K_binom_le_pow_add r b
      have h3 : (b + r) ^ r ≤ (b + D) ^ r := Nat.pow_le_pow_left (by omega) _
      rw [hlen] at h1
      exact le_trans h1 (le_trans h2 h3)
    have hK_le : K_binom (D - r) (B.length - b + 1) ≤ (2 * n) ^ (D - r) := by
      have h1 := K_binom_le_pow_add (D - r) (B.length - b + 1)
      have h2 : B.length - b + 1 + (D - r) ≤ 2 * n := by omega
      exact le_trans h1 (Nat.pow_le_pow_left h2 _)
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hr4
    · have hpow3 : (b + D) ^ 3 ≤ 4 * (upperCb D) ^ 3 * n * (Nat.sqrt n + 1) := by
        calc (b + D) ^ 3 = (b + D) ^ 2 * (b + D) := by ring
          _ ≤ (upperCb D * (Nat.sqrt n + 1)) ^ 2 * (upperCb D * (Nat.sqrt n + 1)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hbD_le_sqrt 2) hbD_le_sqrt
          _ = (upperCb D) ^ 3 * (Nat.sqrt n + 1) ^ 2 * (Nat.sqrt n + 1) := by ring
          _ ≤ (upperCb D) ^ 3 * (4 * n) * (Nat.sqrt n + 1) := by gcongr
          _ = 4 * (upperCb D) ^ 3 * n * (Nat.sqrt n + 1) := by ring
      have hK3 : (2 * n) ^ (D - 3) = 2 ^ (D - 3) * n ^ (D - 3) := mul_pow _ _ _
      have hcb3 : 4 * (upperCb D) ^ 3 ≤ 16 * (upperCb D) ^ 4 := by
        have hcb1 : 1 ≤ upperCb D := by
          dsimp [upperCb]
          exact le_trans (by decide : 1 ≤ 3) (le_trans hD3 (Nat.le_add_left D _))
        calc 4 * (upperCb D) ^ 3 = 4 * 1 * (upperCb D) ^ 3 := by ring
          _ ≤ 16 * (upperCb D) * (upperCb D) ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 4 ≤ 16) hcb1)
          _ = 16 * (upperCb D) ^ 4 := by ring
      have h2pow : 2 ^ (D - 3) ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
      have hnh : n * n ^ (D - 3) = n ^ h := by
        rw [show h = (D - 3) + 1 by omega, pow_succ']
      calc
        h * (evalFun (B.take b) 3 * K_binom (D - 3) (B.length - b + 1))
            ≤ h * ((b + D) ^ 3 * (2 * n) ^ (D - 3)) := by gcongr
        _ ≤ h * ((4 * (upperCb D) ^ 3 * n * (Nat.sqrt n + 1)) *
              (2 ^ (D - 3) * n ^ (D - 3))) := by rw [hK3]; gcongr
        _ = h * (4 * (upperCb D) ^ 3) * 2 ^ (D - 3) * (Nat.sqrt n + 1) *
              (n * n ^ (D - 3)) := by ring
        _ ≤ h * (16 * (upperCb D) ^ 4) * 2 ^ D * (Nat.sqrt n + 1) * n ^ h := by
            rw [hnh]; gcongr
        _ = h * 16 * (upperCb D) ^ 4 * 2 ^ D * (Nat.sqrt n + 1) * n ^ h := by ring
    · have hr_ge4 : 4 ≤ r := hr4
      have hpow_b4 : (b + D) ^ 4 ≤ 16 * (upperCb D) ^ 4 * n ^ 2 := by
        calc (b + D) ^ 4 = ((b + D) ^ 2) ^ 2 := by ring
          _ ≤ ((upperCb D * (Nat.sqrt n + 1)) ^ 2) ^ 2 :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_left hbD_le_sqrt 2) 2
          _ = (upperCb D) ^ 4 * ((Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
          _ ≤ (upperCb D) ^ 4 * (4 * n) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsqrt_sq 2)
          _ = 16 * (upperCb D) ^ 4 * n ^ 2 := by ring
      have hpow_r : (b + D) ^ r = (b + D) ^ 4 * (b + D) ^ (r - 4) := by
        rw [← pow_add, show 4 + (r - 4) = r by omega]
      have hpow_rest : (b + D) ^ (r - 4) * (2 * n) ^ (D - r) ≤ (2 * n) ^ (D - 4) := by
        have h1 : (b + D) ^ (r - 4) ≤ (2 * n) ^ (r - 4) := Nat.pow_le_pow_left hbD_le_2n _
        calc (b + D) ^ (r - 4) * (2 * n) ^ (D - r)
            ≤ (2 * n) ^ (r - 4) * (2 * n) ^ (D - r) := Nat.mul_le_mul_right _ h1
          _ = (2 * n) ^ (r - 4 + (D - r)) := (pow_add _ _ _).symm
          _ = (2 * n) ^ (D - 4) := by congr 1; omega
      rw [mul_pow (2 : ℕ) n (D - 4)] at hpow_rest
      have h2pow : 2 ^ (D - 4) ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
      have h1_sqrt : 1 ≤ Nat.sqrt n + 1 := by omega
      have hn_eq : n ^ 2 * n ^ (D - 4) = n ^ h := by
        rw [← pow_add, show 2 + (D - 4) = h by omega]
      calc
        h * (evalFun (B.take b) r * K_binom (D - r) (B.length - b + 1))
            ≤ h * ((b + D) ^ r * (2 * n) ^ (D - r)) := by gcongr
        _ = h * ((b + D) ^ 4 * ((b + D) ^ (r - 4) * (2 * n) ^ (D - r))) := by
            rw [hpow_r]; ring
        _ ≤ h * ((16 * (upperCb D) ^ 4 * n ^ 2) * (2 ^ (D - 4) * n ^ (D - 4))) :=
            Nat.mul_le_mul_left h (Nat.mul_le_mul hpow_b4 hpow_rest)
        _ = h * 16 * (upperCb D) ^ 4 * 2 ^ (D - 4) * 1 * (n ^ 2 * n ^ (D - 4)) := by ring
        _ ≤ h * 16 * (upperCb D) ^ 4 * 2 ^ D * (Nat.sqrt n + 1) * n ^ h := by
            rw [hn_eq]; gcongr
  have hsum_tail :
      h * ∑ r ∈ Finset.Ico 3 (D + 1),
          evalFun (B.take b) r * K_binom (D - r) (B.length - b + 1) ≤
        D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum htail_term
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h1
    have hcard : D + 1 - 3 ≤ D := by omega
    calc
      ∑ r ∈ Finset.Ico 3 (D + 1),
          h * (evalFun (B.take b) r * K_binom (D - r) (B.length - b + 1))
          ≤ (D + 1 - 3) * (h * 16 * (upperCb D) ^ 4 * 2 ^ D * (Nat.sqrt n + 1) * n ^ h) := h1
      _ ≤ D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D * (Nat.sqrt n + 1) * n ^ h) :=
          Nat.mul_le_mul_right _ hcard
      _ = D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h := by ring
  rw [hsplit, mul_add]
  exact Nat.add_le_add hr2_eq hsum_tail

private theorem W_band_upper_del_step {D n x k t a b R : ℕ} {B : EntryWord}
    (hD3 : 3 ≤ D) (hn12 : 12 ≤ n) (hx2 : x ≤ N_binom D n)
    (hk_ge : n / 3 ≤ k) (hk_le : k ≤ n - 1)
    (hk_cond : N_binom (D - 1) k ≤ N_binom D n - x)
    (ht_max : (N_binom D n - x) - N_binom (D - 1) k < N_binom (D - 2) (t + 1))
    (hr_lt_h : (N_binom D n - x) - N_binom (D - 1) k < N_binom (D - 2) (k + 1))
    (ha_eq : a = N_binom (D - 2) (k + 1) - ((N_binom D n - x) - N_binom (D - 1) k))
    (hB_eq_word : B = B_word n k)
    (hc_lt : N_binom D n - x < N_binom (D - 1) n)
    (hpas_k : N_binom (D - 1) (k + 1) = N_binom (D - 1) k + N_binom (D - 2) (k + 1))
    (hB_mem : ∀ g ∈ B, g = 1 ∨ g = 2) (hB_head : B.head? = some 1)
    (hB_len : n - 1 ≤ B.length ∧ B.length ≤ n)
    (hB_eval : ∀ j, 1 ≤ j → evalFun B j + N_binom (j - 1) (k + 1) = N_binom j n)
    (hb_pos : 1 ≤ b) (hb_le_div4 : b ≤ n / 4) (hb_le_B : b ≤ B.length)
    (ha_le_delta : a ≤ delta3 B b D) (hR_eq : R = delta3 B b D - a)
    (hR_lt_ND : R < N_binom D (n / 3)) :
    delta_nest D x + N_binom (D - 1) (k + 1) ≤
      N_binom (D - 1) (t + 1) + delta3 B b (D + 1) +
        N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n := by
  let h := D - 2
  let v := D - 1
  let c := N_binom D n - x
  let r := c - N_binom v k
  have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ n / 3) hk_ge
  obtain ⟨hS_sub, hS_sum, hrem_b⟩ := greedyUp_spec hD3 hR_lt_ND
  set res := greedyUp D (n / 3) R
  set S := res.1
  set rem_b := res.2
  obtain ⟨mid, hmid_mem, hdrop⟩ := B_word_drop_tail hn12 hk_ge hk_le hb_pos hb_le_div4
  rw [← hB_eq_word] at hdrop
  have htake_head : (B.take b).head? = some 1 := by
    cases hB_eq : B with
    | nil => simp [hB_eq] at hB_head
    | cons a1 rest =>
      rw [hB_eq] at hB_head
      simp only [List.head?_cons, Option.some.injEq] at hB_head
      subst hB_head
      rw [show b = (b - 1) + 1 by omega, List.take_succ_cons]
      simp
  have htake_cons : B.take b = [1] ++ (B.take b).tail := by
    cases ht : B.take b with
    | nil => simp [ht] at htake_head
    | cons a1 rest =>
      rw [ht] at htake_head
      simp only [List.head?_cons, Option.some.injEq] at htake_head
      subst htake_head
      simp
  set Pref_mid : EntryWord := (B.take b).tail ++ [3] ++ mid
  set v_tail : EntryWord := Pref_mid ++ tailMask (n / 3) S
  have hW3_eq : B.take b ++ [3] ++ B.drop b =
      ([1] ++ Pref_mid) ++ List.replicate (n / 3) 1 := by
    calc
      B.take b ++ [3] ++ B.drop b
          = ([1] ++ (B.take b).tail) ++ [3] ++ (mid ++ List.replicate (n / 3) 1) := by
            rw [← htake_cons, hdrop]
      _ = ([1] ++ Pref_mid) ++ List.replicate (n / 3) 1 := by
            simp [Pref_mid, List.append_assoc]
  have hQ_mem : ∀ g ∈ B.drop b, g = 1 ∨ g = 2 := fun g hg =>
    hB_mem g (List.mem_of_mem_drop hg)
  have hins_D := insert_three_pascal_exact (B.take b) (B.drop b) hQ_mem D (by omega)
  have hins_D1 := insert_three_pascal_exact (B.take b) (B.drop b) hQ_mem (D + 1) (by omega)
  have hB_append : B.take b ++ B.drop b = B := List.take_append_drop b B
  have hQ_len : (B.drop b).length = B.length - b := List.length_drop
  rw [hB_append, hQ_len] at hins_D hins_D1
  change evalFun (B.take b ++ [3] ++ B.drop b) D = evalFun B D + delta3 B b D at hins_D
  change evalFun (B.take b ++ [3] ++ B.drop b) (D + 1) =
    evalFun B (D + 1) + delta3 B b (D + 1) at hins_D1
  have hBD := hB_eval D (by omega)
  have hBD1 := hB_eval (D + 1) (by omega)
  rw [Nat.add_sub_cancel] at hBD1
  have hx_eq : evalFun B D + a = x := by
    have hsum_k1 : N_binom v (k + 1) = c + a := by
      have h1 : N_binom v k + r = c := Nat.add_sub_of_le hk_cond
      have h2 : r + a = N_binom h (k + 1) := by
        dsimp only [r, c, h, v]
        rw [ha_eq]
        exact Nat.add_sub_of_le hr_lt_h.le
      have hpk : N_binom v (k + 1) = N_binom v k + N_binom h (k + 1) := hpas_k
      omega
    have h1 : x + c = N_binom D n := Nat.add_sub_of_le hx2
    have hBD' : evalFun B D + (c + a) = N_binom D n := by rw [← hsum_k1]; exact hBD
    omega
  have hW3_D : evalFun (B.take b ++ [3] ++ B.drop b) D = x + R := by
    have h1 : a + R = delta3 B b D := by rw [hR_eq]; exact Nat.add_sub_of_le ha_le_delta
    rw [hins_D, ← h1, ← hx_eq]
    ring
  have hmask_D := evalFun_tailMask_exact ([1] ++ Pref_mid) S hS_sub D (by omega)
  have hmask_D1 := evalFun_tailMask_exact ([1] ++ Pref_mid) S hS_sub (D + 1) (by omega)
  have hv_tail_eq : [1] ++ v_tail = ([1] ++ Pref_mid) ++ tailMask (n / 3) S := by
    simp [v_tail]
  rw [← hv_tail_eq, ← hW3_eq, hW3_D, hS_sum] at hmask_D
  have h1v_D : evalFun ([1] ++ v_tail) D + rem_b = x := by omega
  have h1v_D1 : evalFun ([1] ++ v_tail) (D + 1) ≤
      evalFun (B.take b ++ [3] ++ B.drop b) (D + 1) := by
    rw [← hv_tail_eq, ← hW3_eq] at hmask_D1
    omega
  set W_fin : EntryWord := ([1] ++ List.replicate rem_b D) ++ v_tail
  have hv_mem : ∀ g ∈ v_tail, 1 ≤ g ∧ g ≤ D := by
    intro g hg
    simp only [v_tail, Pref_mid, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at hg
    rcases hg with hg1 | rfl | hg_mid | hg_mask
    · have := hB_mem g (List.mem_of_mem_take (List.mem_of_mem_tail hg1))
      rcases this with rfl | rfl <;> omega
    · omega
    · rcases hmid_mem g hg_mid with rfl | rfl <;> omega
    · rcases tailMask_mem12 hg_mask with rfl | rfl <;> omega
  have hW_val : ValidWord D W_fin := by
    refine ⟨by simp [W_fin], fun g hg => ?_⟩
    simp only [W_fin, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with (rfl | ⟨_, rfl⟩) | hg_v
    · omega
    · omega
    · exact hv_mem g hg_v
  have hinit := evalFun_init_D_rep D rem_b (by omega)
  have hshift := evalFun_shift_append (D := D) (by omega)
    (p := [1] ++ List.replicate rem_b D) (q := [1]) rem_b (N_binom 2 (rem_b + 1) - 1)
    hinit.1
    (by rw [hinit.2.1, evalFun_singleton])
    (by
      have hpos := N_binom_pos (j := 2) (n := rem_b + 1) (by omega)
      rw [hinit.2.2, evalFun_singleton]
      omega)
    v_tail (fun g hg => (hv_mem g hg).2)
  have hv_len : v_tail.length ≤ n := by
    have hlen_mask : (tailMask (n / 3) S).length = (List.replicate (n / 3) 1).length := by
      rw [tailMask_len, List.length_replicate]
    have hlen1 : ([1] ++ v_tail).length = (B.take b ++ [3] ++ B.drop b).length := by
      rw [hv_tail_eq, hW3_eq]
      simp only [List.length_append, hlen_mask]
    have hlen2 : (B.take b ++ [3] ++ B.drop b).length = B.length + 1 := by
      simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]
      omega
    rw [hlen2, List.length_append, List.length_singleton] at hlen1
    omega
  have hW_D : hD D W_fin = x := by
    rw [hD_eq_evalFun (by omega)]
    rw [show W_fin = ([1] ++ List.replicate rem_b D) ++ v_tail from rfl, hshift.2.1, h1v_D]
  have hW_D1 : hD1 D W_fin ≤ evalFun B (D + 1) + delta3 B b (D + 1) +
      N_binom 2 (N_binom v D + 1) + N_binom v D * n := by
    rw [hD1_eq_evalFun (by omega) (fun g hg => (hW_val.2 g hg).2)]
    rw [show W_fin = ([1] ++ List.replicate rem_b D) ++ v_tail from rfl, hshift.2.2]
    rw [hins_D1] at h1v_D1
    have hN2 : N_binom 2 (rem_b + 1) ≤ N_binom 2 (N_binom v D + 1) :=
      N_binom_mono 2 (Nat.succ_le_succ hrem_b)
    have hmul : rem_b * v_tail.length ≤ N_binom v D * n := Nat.mul_le_mul hrem_b hv_len
    omega
  have hphi := Phi_N_sub_lt (D := D) (n := n) (c := c) (by omega) (by omega) hc_lt
  rw [show N_binom D n - c = x by dsimp only [c]; exact Nat.sub_sub_self hx2] at hphi
  have hup_c : Macaulay.up v c = N_binom D k + Macaulay.up h r := by
    have hc_eq : c = Nat.choose (k + D - 2) (h + 1) + r := by
      have hNk : N_binom v k = Nat.choose (k + D - 2) (h + 1) := by
        rw [N_binom_eq_choose (by omega)]; congr 1 <;> (dsimp [v, h]; omega)
      rw [← hNk]
      exact (Nat.add_sub_of_le hk_cond).symm
    have hv_eq : v = h + 1 := by dsimp [v, h]; omega
    have hr_ch : r < Nat.choose (k + D - 2) h := by
      have hNk2 : N_binom h (k + 1) = Nat.choose (k + D - 2) h := by
        rw [N_binom_eq_choose (by omega)]; congr 1; omega
      rwa [← hNk2]
    rw [hc_eq, hv_eq, Macaulay.up_split hr_ch, N_binom_eq_choose (by omega)]
    congr 2 <;> omega
  have hup_r : Macaulay.up h r ≤ N_binom v (t + 1) := by
    have h1 := Macaulay.up_mono h (le_of_lt ht_max)
    have h2 : Macaulay.up h (N_binom h (t + 1)) = N_binom v (t + 1) := by
      rw [N_binom_eq_choose (by omega), Macaulay.up_choose (by omega),
        N_binom_eq_choose (by omega)]
      have hv1 : h + 1 = v := by
        dsimp only [v, h]
        calc D - 2 + 1 = D - 1 - 1 + 1 := by rw [← Nat.sub_sub D 1 1]
          _ = D - 1 := Nat.sub_add_cancel
                (Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3))
      have ht1 : t + 1 + h - 1 + 1 = t + 1 + v - 1 := by
        rw [← hv1,
          Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 t) (Nat.le_add_right _ h)),
          ← add_assoc, Nat.add_sub_cancel]
      rw [ht1, hv1]
    exact le_trans h1 h2.le
  have hpas_D : N_binom D (k + 1) = N_binom D k + N_binom v (k + 1) := by
    have hp := N_binom_pascal (j := v) (n := k + 1) (by omega) (by omega)
    rwa [show v + 1 = D by omega] at hp
  have hF : F_nest D x ≤ hD1 D W_fin := F_nest_le_of_word hW_val hW_D
  have hPhi : Macaulay.Phi D x ≤ F_nest D x :=
    Phi_le_F_nest (by omega : 1 ≤ D) ⟨W_fin, hW_val, hW_D⟩
  dsimp only [v, h] at hW_D1 hup_r hpas_D hup_c
  have hdel_le : delta_nest D x + Macaulay.Phi D x ≤ hD1 D W_fin := by
    dsimp [delta_nest]
    rw [Nat.sub_add_cancel hPhi]
    exact hF
  have hsum_eq :
      Macaulay.Phi D x + (N_binom D k + Macaulay.up (D - 2) r) =
        evalFun B (D + 1) + (N_binom D k + N_binom (D - 1) (k + 1)) := by
    rw [hup_c] at hphi
    rw [hpas_D] at hBD1
    exact hphi.trans hBD1.symm
  linarith only [hdel_le, hW_D1, hsum_eq, hup_r]

private theorem W_band_upper_second {D n x : ℕ} (hD3 : 3 ≤ D) (hn : upperN0 D ≤ n)
    (hx1 : N_binom D (n - 1) < x) (hx2 : x ≤ N_binom D n)
    (hk_ge : n / 3 ≤ Nat.findGreatest (fun j => N_binom (D - 1) j ≤ N_binom D n - x) (n - 1)) :
    let h := D - 2
    let v := D - 1
    let c := N_binom D n - x
    let k := Nat.findGreatest (fun j => N_binom v j ≤ c) (n - 1)
    let r := c - N_binom v k
    let t := Nat.findGreatest (fun j => N_binom h j ≤ r) k
    (h : ℚ) * (delta_nest D x : ℚ) + (h : ℚ) * (N_binom v (k + 1) : ℚ) ≤
      (h : ℚ) * (N_binom v (t + 1) : ℚ) +
        (n : ℚ) * ((N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ)) +
        (upperCtail D : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h := by
  intro h v c k r t
  have hn_sq := (upperN0_ge D).1.trans hn
  have hn_lin := (upperN0_ge D).2.trans hn
  have hn12 : 12 ≤ n := by omega
  have hnD : D + 1 ≤ n := by omega
  have h1 := W_band_upper_one hD3 hnD hx1 hx2
  dsimp only at h1
  obtain ⟨ht_le, hk_le, ht_cond, ht_max, _hdel_one⟩ := h1
  have hpas_c := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at hpas_c
  have hc_lt : c < N_binom (D - 1) n := by
    dsimp [c]
    clear hk_ge ht_le ht_cond ht_max hk_le hn hn_sq hn_lin hn12 hnD
    omega
  have hk_cond : N_binom v k ≤ c :=
    Nat.findGreatest_spec (P := fun j => N_binom v j ≤ c) (Nat.zero_le _) (by simp)
  have hk_max : c < N_binom v (k + 1) := by
    by_cases hkn : k = n - 1
    · rw [hkn, Nat.sub_add_cancel (by clear hk_ge ht_le ht_cond ht_max hk_cond; omega)]
      exact hc_lt
    · by_contra hcon
      push_neg at hcon
      have hk1_le : k + 1 ≤ n - 1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk_le hkn)
      have hge := Nat.le_findGreatest (P := fun j => N_binom v j ≤ c) hk1_le hcon
      exact Nat.not_succ_le_self k hge
  have hpas_k := N_binom_pascal (j := h) (n := k + 1) (by omega) (by omega)
  rw [show h + 1 = v by omega, Nat.add_sub_cancel] at hpas_k
  have hr_lt_h : r < N_binom h (k + 1) := by omega
  set a : ℕ := N_binom h (k + 1) - r
  have ha_pos : 1 ≤ a := by omega
  have ha_le : a ≤ N_binom h n := by
    have hk1_n : k + 1 ≤ n := Nat.add_le_of_le_sub (le_trans (by omega : 1 ≤ 12) hn12) hk_le
    exact le_trans (Nat.sub_le _ _) (N_binom_mono h hk1_n)
  set B := B_word n k
  have hB_mem : ∀ g ∈ B, g = 1 ∨ g = 2 := B_word_mem12
  have hB_head : B.head? = some 1 := B_word_head (by omega) hk_le
  have hB_len : n - 1 ≤ B.length ∧ B.length ≤ n := B_word_len (by omega : 2 ≤ n) hk_le
  have hB_eval : ∀ j, 1 ≤ j → evalFun B j + N_binom (j - 1) (k + 1) = N_binom j n :=
    B_word_eval (by omega : 2 ≤ n) hk_le
  obtain ⟨hbmax_le, hbmax_ge⟩ := delta3_bmax_ge hD3 hn_sq hk_le
  set bmax := 2 * 6 ^ h * (Nat.sqrt n + 1) + 1
  let b₀ : ℕ := Nat.findGreatest (fun j => delta3 B j D < a) bmax
  have hb0_le : b₀ ≤ bmax := Nat.findGreatest_le _
  have hb0_lt : delta3 B b₀ D < a :=
    Nat.findGreatest_spec (P := fun j => delta3 B j D < a) (Nat.zero_le _)
      (by dsimp only; rw [delta3_zero]; exact ha_pos)
  have hb0_lt_bmax : b₀ < bmax := by
    by_contra hcon
    have heq : b₀ = bmax := le_antisymm hb0_le (not_lt.mp hcon)
    rw [heq] at hb0_lt
    exact absurd hb0_lt (not_lt.mpr (le_trans ha_le hbmax_ge))
  set b : ℕ := b₀ + 1
  have hb_pos : 1 ≤ b := Nat.succ_pos b₀
  have hb_le_bmax : b ≤ bmax := Nat.succ_le_of_lt hb0_lt_bmax
  have hb_le_div4 : b ≤ n / 4 := le_trans hb_le_bmax hbmax_le
  have hb_le_B : b ≤ B.length := by
    have hn4 : n / 4 ≤ n - 1 := by
      clear hk_ge ht_le ht_cond ht_max hk_cond hk_max hpas_k hr_lt_h ha_pos ha_le
        hB_eval hbmax_ge hb0_lt_bmax
      omega
    exact le_trans hb_le_div4 (le_trans hn4 hB_len.1)
  have ha_le_delta : a ≤ delta3 B b D := by
    by_contra hcon
    push_neg at hcon
    have hge := Nat.le_findGreatest (P := fun j => delta3 B j D < a) hb_le_bmax hcon
    exact Nat.not_succ_le_self b₀ hge
  set R : ℕ := delta3 B b D - a
  have hR_le_step : R ≤ delta3 B b D - delta3 B (b - 1) D := by
    have : b - 1 = b₀ := rfl
    rw [this]; exact Nat.sub_le_sub_left hb0_lt.le _
  have hsqrt_sq : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
    have h1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
    have h2 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    calc (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sqrt_le n)
  have hbD_le_sqrt : b + D ≤ upperCb D * (Nat.sqrt n + 1) := by
    have h1 : b ≤ (2 * 6 ^ h + 2) * (Nat.sqrt n + 1) := by
      dsimp [bmax] at hb_le_bmax
      calc b ≤ 2 * 6 ^ h * (Nat.sqrt n + 1) + 1 := hb_le_bmax
        _ ≤ 2 * 6 ^ h * (Nat.sqrt n + 1) + 2 * (Nat.sqrt n + 1) := by omega
        _ = (2 * 6 ^ h + 2) * (Nat.sqrt n + 1) := by ring
    have h2 : D ≤ D * (Nat.sqrt n + 1) := Nat.le_mul_of_pos_right D (by omega)
    calc b + D ≤ (2 * 6 ^ h + 2) * (Nat.sqrt n + 1) + D * (Nat.sqrt n + 1) := Nat.add_le_add h1 h2
      _ = upperCb D * (Nat.sqrt n + 1) := by dsimp [upperCb]; ring
  have hBnD : B.length + D ≤ 2 * n := by
    have hDn : D ≤ n := by
      clear hk_ge ht_le ht_cond ht_max hk_cond hk_max hpas_k hr_lt_h ha_pos ha_le
        hB_eval hbmax_ge hb0_lt_bmax hb_le_B hR_le_step hsqrt_sq hbD_le_sqrt
      omega
    exact Nat.add_le_add hB_len.2 hDn |> fun h => by rwa [two_mul]
  have hbD_le_2n : b + D ≤ 2 * n := le_trans (Nat.add_le_add_right hb_le_B D) hBnD
  have hR_bound : R ≤ upperCov D * (Nat.sqrt n + 1) * n ^ (h - 1) := by
    have hstep := delta3_step_le hD3 hB_mem hb_pos hb_le_B
    have hterm : ∀ r ∈ Finset.Ico 2 D,
        (b + D) ^ (r - 1) * (B.length + D) ^ (D - 1 - r) ≤
          4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1) := by
      intro r hr
      have hr_mem := Finset.mem_Ico.mp hr
      rcases eq_or_lt_of_le hr_mem.1 with rfl | hr3
      · rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, show D - 1 - 2 = h - 1 by omega]
        have h1 : (B.length + D) ^ (h - 1) ≤ (2 * n) ^ (h - 1) := Nat.pow_le_pow_left hBnD _
        rw [mul_pow] at h1
        have h2 : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : upperCb D ≤ 4 * (upperCb D) ^ 2 := by
          have hcb1 : 1 ≤ upperCb D := by dsimp [upperCb]; omega
          calc upperCb D = 1 * upperCb D := (one_mul _).symm
            _ ≤ (4 * upperCb D) * upperCb D := Nat.mul_le_mul_right _ (by omega)
            _ = 4 * (upperCb D) ^ 2 := by ring
        calc
          (b + D) * (B.length + D) ^ (h - 1)
              ≤ (upperCb D * (Nat.sqrt n + 1)) * (2 ^ (h - 1) * n ^ (h - 1)) :=
                Nat.mul_le_mul hbD_le_sqrt h1
          _ ≤ ((4 * (upperCb D) ^ 2) * (Nat.sqrt n + 1)) * (2 ^ h * n ^ (h - 1)) := by gcongr
          _ = 4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1) := by ring
      · have hr_ge3 : 3 ≤ r := hr3
        have hpow1 : (b + D) ^ (r - 1) = (b + D) ^ 2 * (b + D) ^ (r - 3) := by
          rw [← pow_add, show 2 + (r - 3) = r - 1 by omega]
        have hpow_b2 : (b + D) ^ 2 ≤ 4 * (upperCb D) ^ 2 * n := by
          calc (b + D) ^ 2 ≤ (upperCb D * (Nat.sqrt n + 1)) ^ 2 :=
                Nat.pow_le_pow_left hbD_le_sqrt 2
            _ = (upperCb D) ^ 2 * (Nat.sqrt n + 1) ^ 2 := by ring
            _ ≤ (upperCb D) ^ 2 * (4 * n) := Nat.mul_le_mul_left _ hsqrt_sq
            _ = 4 * (upperCb D) ^ 2 * n := by ring
        have hpow_rest : (b + D) ^ (r - 3) * (B.length + D) ^ (D - 1 - r) ≤
            (2 * n) ^ (h - 2) := by
          have h1 : (b + D) ^ (r - 3) ≤ (2 * n) ^ (r - 3) := Nat.pow_le_pow_left hbD_le_2n _
          have h2 : (B.length + D) ^ (D - 1 - r) ≤ (2 * n) ^ (D - 1 - r) :=
            Nat.pow_le_pow_left hBnD _
          calc
            (b + D) ^ (r - 3) * (B.length + D) ^ (D - 1 - r)
                ≤ (2 * n) ^ (r - 3) * (2 * n) ^ (D - 1 - r) := Nat.mul_le_mul h1 h2
            _ = (2 * n) ^ (r - 3 + (D - 1 - r)) := (pow_add _ _ _).symm
            _ = (2 * n) ^ (h - 2) := by congr 1; omega
        rw [mul_pow] at hpow_rest
        have h2pow : 2 ^ (h - 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        have h1_sqrt : 1 ≤ Nat.sqrt n + 1 := by omega
        have hn_eq : n * n ^ (h - 2) = n ^ (h - 1) := by
          rw [show h - 1 = (h - 2) + 1 by omega, pow_succ']
        calc
          (b + D) ^ (r - 1) * (B.length + D) ^ (D - 1 - r)
              = (b + D) ^ 2 * ((b + D) ^ (r - 3) * (B.length + D) ^ (D - 1 - r)) := by
                rw [hpow1]; ring
          _ ≤ (4 * (upperCb D) ^ 2 * n) * (2 ^ (h - 2) * n ^ (h - 2)) :=
              Nat.mul_le_mul hpow_b2 hpow_rest
          _ = 4 * (upperCb D) ^ 2 * 2 ^ (h - 2) * 1 * (n * n ^ (h - 2)) := by ring
          _ ≤ 4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1) := by
              rw [hn_eq]; gcongr
    have hsum_bnd : ∑ r ∈ Finset.Ico 2 D, (b + D) ^ (r - 1) * (B.length + D) ^ (D - 1 - r) ≤
        ∑ _r ∈ Finset.Ico 2 D, 4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsum_bnd
    have hcard : D - 2 ≤ D := by omega
    have hfin : (D - 2) * (4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1)) ≤
        upperCov D * (Nat.sqrt n + 1) * n ^ (h - 1) := by
      dsimp [upperCov]
      calc (D - 2) * (4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1))
          ≤ D * (4 * (upperCb D) ^ 2 * 2 ^ h * (Nat.sqrt n + 1) * n ^ (h - 1)) :=
            Nat.mul_le_mul_right _ hcard
        _ = D * (4 * (upperCb D) ^ 2 * 2 ^ h) * (Nat.sqrt n + 1) * n ^ (h - 1) := by ring
    exact le_trans hR_le_step (le_trans hstep (le_trans hsum_bnd hfin))
  have hR_lt_ND : R < N_binom D (n / 3) := by
    have hfac_ge := factorial_mul_N_binom_ge D (n / 3) (by omega)
    have h3 : n ≤ 4 * (n / 3) := by omega
    have hpow4 : n ^ D ≤ 4 ^ D * (n / 3) ^ D := by
      have := Nat.pow_le_pow_left h3 D
      rwa [mul_pow] at this
    have hsq_le : Nat.sqrt n + 1 ≤ 2 * n := by
      have : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      omega
    have hlt_n : 2 * upperCov D * (4 ^ D * Nat.factorial D) < n :=
      calc 2 * upperCov D * (4 ^ D * Nat.factorial D)
          < 2 * upperCov D * (4 ^ D * Nat.factorial D) + 2 * (4 ^ D * Nat.factorial D) := by
              have hpos : 0 < 4 ^ D * Nat.factorial D := by positivity
              exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hpos)
        _ = 2 * (upperCov D + 1) * (4 ^ D * Nat.factorial D) := by ring
        _ ≤ 2 * (upperCov D + 1) * (4 ^ D * Nat.factorial D) + 2 * D + 12 := by omega
        _ ≤ n := hn_lin
    have hn_pow_le : n ^ h * n ≤ n ^ D := by
      have : n ^ h * n ≤ n ^ h * n ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) n)
      rw [← pow_add, show h + 2 = D by omega] at this
      exact this
    have hmul_R : R * (4 ^ D * Nat.factorial D) < 4 ^ D * Nat.factorial D * N_binom D (n / 3) := by
      calc
        R * (4 ^ D * Nat.factorial D)
            ≤ upperCov D * (Nat.sqrt n + 1) * n ^ (h - 1) * (4 ^ D * Nat.factorial D) :=
              Nat.mul_le_mul_right _ hR_bound
        _ ≤ upperCov D * (2 * n) * n ^ (h - 1) * (4 ^ D * Nat.factorial D) := by gcongr
        _ = (2 * upperCov D * (4 ^ D * Nat.factorial D)) * (n * n ^ (h - 1)) := by ring
        _ = (2 * upperCov D * (4 ^ D * Nat.factorial D)) * n ^ h := by
              calc (2 * upperCov D * (4 ^ D * Nat.factorial D)) * (n * n ^ (h - 1))
                  = (2 * upperCov D * (4 ^ D * Nat.factorial D)) * n ^ ((h - 1) + 1) := by
                      rw [pow_succ']
                _ = (2 * upperCov D * (4 ^ D * Nat.factorial D)) * n ^ h := by
                      congr 2; omega
        _ < n * n ^ h := Nat.mul_lt_mul_of_pos_right hlt_n (by positivity)
        _ ≤ n ^ D := by rw [mul_comm]; exact hn_pow_le
        _ ≤ 4 ^ D * (n / 3) ^ D := hpow4
        _ ≤ 4 ^ D * (Nat.factorial D * N_binom D (n / 3)) := Nat.mul_le_mul_left _ hfac_ge
        _ = 4 ^ D * Nat.factorial D * N_binom D (n / 3) := by ring
    have hpos4 : 0 < 4 ^ D * Nat.factorial D := by positivity
    rw [mul_comm R _] at hmul_R
    exact Nat.lt_of_mul_lt_mul_left hmul_R
  have hdel_nat : delta_nest D x + N_binom v (k + 1) ≤
      N_binom v (t + 1) + delta3 B b (D + 1) +
        N_binom 2 (N_binom v D + 1) + N_binom v D * n :=
    W_band_upper_del_step hD3 hn12 hx2 hk_ge hk_le hk_cond ht_max hr_lt_h rfl
      rfl hc_lt hpas_k hB_mem hB_head hB_len hB_eval hb_pos hb_le_div4 hb_le_B
      ha_le_delta rfl hR_lt_ND
  have hdelta3_D1 :=
    delta3_step_upper hD3 hb_le_B hB_len.2 hBnD hsqrt_sq hbD_le_sqrt hbD_le_2n
  have ha_le_pow : a ≤ 2 ^ h * n ^ h := by
    have h1 := K_binom_le_pow_add h n
    have hNh_eq : N_binom h n = K_binom h n := by
      have hh1'' : 1 ≤ h := Nat.le_sub_of_add_le hD3
      cases hh' : h with
      | zero => exact absurd hh' (Nat.ne_of_gt hh1'')
      | succ _ => rfl
    have h2 : (n + h) ^ h ≤ (2 * n) ^ h := Nat.pow_le_pow_left (by omega) _
    calc a ≤ N_binom h n := ha_le
      _ = K_binom h n := hNh_eq
      _ ≤ (n + h) ^ h := h1
      _ ≤ (2 * n) ^ h := h2
      _ = 2 ^ h * n ^ h := mul_pow _ _ _
  have hR_mul : (n + h) * R ≤ 2 * upperCov D * (Nat.sqrt n + 1) * n ^ h := by
    have hnh : n + h ≤ 2 * n := by omega
    have hh1_sub : (h - 1) + 1 = h := Nat.sub_add_cancel (Nat.le_sub_of_add_le hD3)
    have hnh_eq : n * n ^ (h - 1) = n ^ h := by
      conv_rhs => rw [← hh1_sub, pow_succ']
    calc (n + h) * R
        ≤ (2 * n) * (upperCov D * (Nat.sqrt n + 1) * n ^ (h - 1)) := Nat.mul_le_mul hnh hR_bound
      _ = 2 * upperCov D * (Nat.sqrt n + 1) * (n * n ^ (h - 1)) := by ring
      _ = 2 * upperCov D * (Nat.sqrt n + 1) * n ^ h := by rw [hnh_eq]
  have ha_diff : a ≤ N_binom h (k + 1) - N_binom h t := by
    dsimp [a]
    exact Nat.sub_le_sub_left ht_cond _
  have hconst_le :
      h * (N_binom 2 (N_binom v D + 1) + N_binom v D * n) ≤
        h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h := by
    have h1 : 1 ≤ n ^ h := Nat.one_le_pow _ _ (by omega)
    have hn_le_nh : n ≤ n ^ h := Nat.le_self_pow (by omega) n
    have h1s : 1 ≤ Nat.sqrt n + 1 := by omega
    calc
      h * (N_binom 2 (N_binom v D + 1) + N_binom v D * n)
          ≤ h * (N_binom 2 (N_binom v D + 1) * n ^ h + N_binom v D * n ^ h) :=
            Nat.mul_le_mul_left h
              (add_le_add (Nat.le_mul_of_pos_right _ h1) (Nat.mul_le_mul_left _ hn_le_nh))
      _ = h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * 1 * n ^ h := by ring
      _ ≤ h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h :=
          Nat.mul_le_mul_right (n ^ h) (Nat.mul_le_mul_left _ h1s)
  have hmain_nat : h * delta_nest D x + h * N_binom v (k + 1) ≤
      h * N_binom v (t + 1) + n * (N_binom h (k + 1) - N_binom h t) +
        upperCtail D * (Nat.sqrt n + 1) * n ^ h := by
    have hmul_del : h * (delta_nest D x + N_binom v (k + 1)) ≤
        h * N_binom v (t + 1) + h * delta3 B b (D + 1) +
          h * (N_binom 2 (N_binom v D + 1) + N_binom v D * n) := by
      calc h * (delta_nest D x + N_binom v (k + 1))
          ≤ h * (N_binom v (t + 1) + delta3 B b (D + 1) +
              N_binom 2 (N_binom v D + 1) + N_binom v D * n) :=
            Nat.mul_le_mul_left h hdel_nat
        _ = h * N_binom v (t + 1) + h * delta3 B b (D + 1) +
              h * (N_binom 2 (N_binom v D + 1) + N_binom v D * n) := by ring
    have hdelta3_a : (n + h) * delta3 B b D ≤
        n * (N_binom h (k + 1) - N_binom h t) +
          (h * 2 ^ h + 2 * upperCov D) * (Nat.sqrt n + 1) * n ^ h := by
      have hd_eq : delta3 B b D = a + R := by omega
      have h1s : 1 ≤ Nat.sqrt n + 1 := by omega
      have hna : n * a ≤ n * (N_binom h (k + 1) - N_binom h t) :=
        Nat.mul_le_mul_left n ha_diff
      have hha : h * a ≤ h * 2 ^ h * (Nat.sqrt n + 1) * n ^ h := by
        calc h * a ≤ h * (2 ^ h * n ^ h) := Nat.mul_le_mul_left h ha_le_pow
          _ = h * 2 ^ h * 1 * n ^ h := by ring
          _ ≤ h * 2 ^ h * (Nat.sqrt n + 1) * n ^ h :=
              Nat.mul_le_mul_right (n ^ h) (Nat.mul_le_mul_left _ h1s)
      calc (n + h) * delta3 B b D
          = n * a + h * a + (n + h) * R := by rw [hd_eq, mul_add, add_mul]
        _ ≤ n * (N_binom h (k + 1) - N_binom h t) +
              h * 2 ^ h * (Nat.sqrt n + 1) * n ^ h +
              2 * upperCov D * (Nat.sqrt n + 1) * n ^ h :=
            add_le_add (add_le_add hna hha) hR_mul
        _ = n * (N_binom h (k + 1) - N_binom h t) +
              (h * 2 ^ h + 2 * upperCov D) * (Nat.sqrt n + 1) * n ^ h := by ring
    have hCtail_eq :
        D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) + (h * 2 ^ h + 2 * upperCov D) +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D) ≤ upperCtail D := by
      calc
        D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) + (h * 2 ^ h + 2 * upperCov D) +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D)
            = D * ((D - 2) * 16 * (upperCb D) ^ 4 * 2 ^ D) + (D - 2) * 2 ^ (D - 2) +
                2 * upperCov D +
                (D - 2) * (N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D) := by
              dsimp only [h, v]
              rw [← add_assoc (D * ((D - 2) * 16 * (upperCb D) ^ 4 * 2 ^ D))]
        _ ≤ upperCtail D := Nat.le_succ _
    have hCtail_mul :
        D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h +
            (h * 2 ^ h + 2 * upperCov D) * (Nat.sqrt n + 1) * n ^ h +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h ≤
          upperCtail D * (Nat.sqrt n + 1) * n ^ h := by
      have hmul_c := Nat.mul_le_mul_right ((Nat.sqrt n + 1) * n ^ h) hCtail_eq
      calc
        D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h +
            (h * 2 ^ h + 2 * upperCov D) * (Nat.sqrt n + 1) * n ^ h +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h
            = (D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) + (h * 2 ^ h + 2 * upperCov D) +
                h * (N_binom 2 (N_binom v D + 1) + N_binom v D)) *
                ((Nat.sqrt n + 1) * n ^ h) := by ring
        _ ≤ upperCtail D * ((Nat.sqrt n + 1) * n ^ h) := hmul_c
        _ = upperCtail D * (Nat.sqrt n + 1) * n ^ h := by ring
    calc
      h * delta_nest D x + h * N_binom v (k + 1)
          = h * (delta_nest D x + N_binom v (k + 1)) := (mul_add _ _ _).symm
      _ ≤ h * N_binom v (t + 1) + h * delta3 B b (D + 1) +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D * n) := hmul_del
      _ ≤ h * N_binom v (t + 1) +
            ((n + h) * delta3 B b D +
              D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h) +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h :=
          add_le_add (add_le_add le_rfl hdelta3_D1) hconst_le
      _ ≤ h * N_binom v (t + 1) +
            (n * (N_binom h (k + 1) - N_binom h t) +
              (h * 2 ^ h + 2 * upperCov D) * (Nat.sqrt n + 1) * n ^ h +
              D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h) +
            h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h :=
          add_le_add (add_le_add le_rfl (add_le_add hdelta3_a le_rfl)) le_rfl
      _ = h * N_binom v (t + 1) + n * (N_binom h (k + 1) - N_binom h t) +
            (D * (h * 16 * (upperCb D) ^ 4 * 2 ^ D) * (Nat.sqrt n + 1) * n ^ h +
              (h * 2 ^ h + 2 * upperCov D) * (Nat.sqrt n + 1) * n ^ h +
              h * (N_binom 2 (N_binom v D + 1) + N_binom v D) * (Nat.sqrt n + 1) * n ^ h) := by
          ring
      _ ≤ h * N_binom v (t + 1) + n * (N_binom h (k + 1) - N_binom h t) +
            upperCtail D * (Nat.sqrt n + 1) * n ^ h := add_le_add le_rfl hCtail_mul
  have hmain_q : (h : ℚ) * (delta_nest D x : ℚ) + (h : ℚ) * (N_binom v (k + 1) : ℚ) ≤
      (h : ℚ) * (N_binom v (t + 1) : ℚ) +
        (n : ℚ) * ((N_binom h (k + 1) - N_binom h t : ℕ) : ℚ) +
        (upperCtail D : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h := by
    exact_mod_cast hmain_nat
  have hsub_q : ((N_binom h (k + 1) - N_binom h t : ℕ) : ℚ) =
      (N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ) := by
    have hmono : N_binom h t ≤ N_binom h (k + 1) := N_binom_mono h (ht_le.trans (Nat.le_succ k))
    exact_mod_cast Int.ofNat_sub hmono
  rw [← hsub_q]
  exact hmain_q

private theorem pow3_gt_add_two (h : ℕ) (hh : 1 ≤ h) : h + 2 ≤ 3 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega

private theorem mul_sqrt_add_one_le (C n : ℕ) (hn : 1 ≤ n) (hsq : 4 * C ^ 2 ≤ n) :
    C * (Nat.sqrt n + 1) ≤ n := by
  have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hsqrt_sq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hsq1 : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by nlinarith
  have h1_nat : (C * (Nat.sqrt n + 1)) ^ 2 ≤ n ^ 2 := by
    calc (C * (Nat.sqrt n + 1)) ^ 2
        = C ^ 2 * (Nat.sqrt n + 1) ^ 2 := by ring
      _ ≤ C ^ 2 * (4 * n) := Nat.mul_le_mul_left _ hsq1
      _ = (4 * C ^ 2) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hsq
      _ = n ^ 2 := by ring
  by_contra hlt
  have hge : n + 1 ≤ C * (Nat.sqrt n + 1) := by omega
  have hsq_lt : n ^ 2 < (C * (Nat.sqrt n + 1)) ^ 2 := by nlinarith
  omega

private theorem band_excess_rational_le (D : ℕ) (hD3 : 3 ≤ D) :
    ∃ N C : ℕ, 1 ≤ N ∧ ∀ n x, N ≤ n → N_binom D (n - 1) < x → x ≤ N_binom D n →
      ((D - 1 : ℕ) : ℚ) ^ (D - 1) *
          (((Nat.factorial (D - 1) : ℕ) : ℚ) * (delta_nest D x : ℚ) /
            (n : ℚ) ^ (D - 1)) ^ (D - 2) ≤
        1 + (C : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) := by
  let v := D - 1
  let h := D - 2
  have hh : 1 ≤ h := by omega
  have hv : 2 ≤ v := by omega
  have hv_eq : v = h + 1 := by omega
  let C1 : ℕ :=
    Macaulay.up v (N_binom D D) + N_binom 2 (N_binom v D + 1) + N_binom v D
  let Cone : ℕ := 3 ^ v * D + Nat.factorial v * C1
  let C2 : ℕ := Nat.factorial v * upperCtail D
  let Ctwo : ℕ := Cone + v * 3 ^ h * D + C2
  let Ctot : ℕ := max Cone Ctwo
  let Cbnd : ℕ := v ^ v * 3 ^ h * Ctot
  have h3_gt : v + 1 ≤ 3 ^ h := by
    simpa [show v + 1 = h + 2 by omega] using pow3_gt_add_two h hh
  have hrat_1_3 : ((v : ℚ) / (3 : ℚ) ^ h) ^ v < 1 := by
    have hlt1 : (v : ℚ) / (3 : ℚ) ^ h < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : v < 3 ^ h)
    exact pow_lt_one₀ (by positivity) hlt1 (by omega)
  set gap : ℚ := 1 - ((v : ℚ) / (3 : ℚ) ^ h) ^ v
  have hgap_pos : 0 < gap := sub_pos.mpr hrat_1_3
  let Csm : ℚ := (v : ℚ) ^ v * (3 : ℚ) ^ h * (Cone : ℚ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (Csm / gap) (max (Cone : ℚ) (Ctot : ℚ)))
  let N : ℕ := max (upperN0 D) (max N₀ (max (4 * Ctot ^ 2 + 4) (max (4 * D) 12)))
  refine ⟨N, Cbnd, by dsimp [N]; omega, fun n x hn hx1 hx2 => ?_⟩
  have hn_upper : upperN0 D ≤ n := le_trans (le_max_left _ _) hn
  have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_sq : 4 * Ctot ^ 2 + 4 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_4D : 4 * D ≤ n :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hn_N₀_gt : max (Csm / gap) (max (Cone : ℚ) (Ctot : ℚ)) < (n : ℚ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hn_N0)
  have h1 := W_band_upper_one hD3 (by omega : D + 1 ≤ n) hx1 hx2
  dsimp only at h1
  set c := N_binom D n - x
  set k := Nat.findGreatest (fun j => N_binom v j ≤ c) (n - 1)
  set r := c - N_binom v k
  set t := Nat.findGreatest (fun j => N_binom h j ≤ r) k
  obtain ⟨ht_le, hk_le, _, _, hdel_one⟩ := h1
  have hv_fac_pos : (0 : ℚ) < (Nat.factorial v : ℚ) := by exact_mod_cast Nat.factorial_pos v
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := by positivity
  set α : ℚ := (k : ℚ) / (n : ℚ)
  set τ : ℚ := (t : ℚ) / (n : ℚ)
  have hτ0 : 0 ≤ τ := by positivity
  have hτα : τ ≤ α := div_le_div_of_nonneg_right (by exact_mod_cast ht_le) hn_pos.le
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one hn_pos]
    exact_mod_cast (by omega : k ≤ n)
  have hτ1 : τ ≤ 1 := le_trans hτα hα1
  have h_branch1 :
      (Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v ≤
        τ ^ v + (Cone : ℚ) / (n : ℚ) := by
    have hfac_N := factorial_mul_N_binom_le v (t + 1)
    have htv_le : t + 1 + v ≤ t + D := by omega
    have hpow_nat : Nat.factorial v * delta_nest D x ≤
        (t + D) ^ v + Nat.factorial v * C1 * n := by
      calc Nat.factorial v * delta_nest D x
          ≤ Nat.factorial v * (N_binom v (t + 1) + C1 * n) := Nat.mul_le_mul_left _ hdel_one
        _ = Nat.factorial v * N_binom v (t + 1) + Nat.factorial v * C1 * n := by ring
        _ ≤ (t + 1 + v) ^ v + Nat.factorial v * C1 * n := Nat.add_le_add_right hfac_N _
        _ ≤ (t + D) ^ v + Nat.factorial v * C1 * n :=
            Nat.add_le_add_right (Nat.pow_le_pow_left htv_le _) _
    have hq1 : (Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v ≤
        (τ + (D : ℚ) / (n : ℚ)) ^ v + ((Nat.factorial v * C1 : ℕ) : ℚ) / (n : ℚ) := by
      have hdiv_eq : ((t + D : ℕ) : ℚ) / (n : ℚ) = τ + (D : ℚ) / (n : ℚ) := by
        dsimp [τ]; push_cast; ring
      have hpow_q : ((Nat.factorial v * delta_nest D x : ℕ) : ℚ) ≤
          ((t + D : ℕ) : ℚ) ^ v + ((Nat.factorial v * C1 : ℕ) : ℚ) * (n : ℚ) := by
        exact_mod_cast hpow_nat
      have hdiv_c1 : ((Nat.factorial v * C1 : ℕ) : ℚ) * (n : ℚ) / (n : ℚ) ^ v ≤
          ((Nat.factorial v * C1 : ℕ) : ℚ) / (n : ℚ) := by
        have hnv_eq : (n : ℚ) ^ v = (n : ℚ) * (n : ℚ) ^ (v - 1) := by
          conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
        rw [hnv_eq, mul_comm (n : ℚ) _, mul_div_mul_right _ _ hn_pos.ne']
        refine div_le_div_of_nonneg_left (by positivity) hn_pos ?_
        calc (n : ℚ) = (n : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℚ) ^ (v - 1) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n))
              (by omega)
      calc
        (Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v
            ≤ (((t + D : ℕ) : ℚ) ^ v + ((Nat.factorial v * C1 : ℕ) : ℚ) * (n : ℚ)) / (n : ℚ) ^ v :=
              div_le_div_of_nonneg_right (by push_cast at hpow_q ⊢; exact hpow_q) hnv_pos.le
        _ = (((t + D : ℕ) : ℚ) / (n : ℚ)) ^ v +
              ((Nat.factorial v * C1 : ℕ) : ℚ) * (n : ℚ) / (n : ℚ) ^ v := by
              rw [add_div, div_pow]
        _ ≤ (τ + (D : ℚ) / (n : ℚ)) ^ v + ((Nat.factorial v * C1 : ℕ) : ℚ) / (n : ℚ) := by
              rw [hdiv_eq]; linarith
    have hD_le1 : (D : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast (by omega : D ≤ n)
    have hpow_tau := rat_pow_add_le_of_le_one hτ0 hτ1 (by positivity) hD_le1 v
    have hCone_eq : (Cone : ℚ) = (3 : ℚ) ^ v * (D : ℚ) + ((Nat.factorial v * C1 : ℕ) : ℚ) := by
      dsimp [Cone]; push_cast; ring
    have heq : (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ)) + ((Nat.factorial v * C1 : ℕ) : ℚ) / (n : ℚ) =
        (Cone : ℚ) / (n : ℚ) := by
      rw [hCone_eq]; ring
    linarith
  by_cases hk_small : k < n / 3
  · have hτ_le_1_3 : τ ≤ 1 / 3 := by
      dsimp [τ]
      rw [div_le_iff₀ hn_pos]
      have h3t : 3 * t ≤ n := by omega
      have h3tq : (3 : ℚ) * (t : ℚ) ≤ (n : ℚ) := by exact_mod_cast h3t
      linarith only [h3tq]
    have hpow_le : τ ^ v ≤ ((1 : ℚ) / 3) ^ v := pow_le_pow_left₀ hτ0 hτ_le_1_3 v
    have h_ratio_le :
        (Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v ≤
          ((1 : ℚ) / 3) ^ v + (Cone : ℚ) / (n : ℚ) := by
      have hbr1 : (Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v ≤
          τ ^ v + (Cone : ℚ) / (n : ℚ) := h_branch1
      linarith only [hbr1, hpow_le]
    have hCone_le1 : (Cone : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have hgt := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_N₀_gt
      exact hgt.le
    have h13_nn : (0 : ℚ) ≤ ((1 : ℚ) / 3) ^ v := by positivity
    have h13_le1 : ((1 : ℚ) / 3) ^ v ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpow_h :
        ((Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v) ^ h ≤
          (((1 : ℚ) / 3) ^ v) ^ h + (3 : ℚ) ^ h * ((Cone : ℚ) / (n : ℚ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) h_ratio_le h
      have h2 := rat_pow_add_le_of_le_one h13_nn h13_le1 (by positivity) hCone_le1 h
      exact le_trans h1 h2
    have hid : (v : ℚ) ^ v * (((1 : ℚ) / 3) ^ v) ^ h = ((v : ℚ) / (3 : ℚ) ^ h) ^ v := by
      rw [← pow_mul, mul_comm v h, pow_mul, ← mul_pow, div_pow, one_pow, mul_one_div]
    have hCsm_lt : Csm / (n : ℚ) ≤ gap := by
      have h1 : Csm / gap < (n : ℚ) := lt_of_le_of_lt (le_max_left _ _) hn_N₀_gt
      have h2 : Csm < (n : ℚ) * gap := (div_lt_iff₀ hgap_pos).mp h1
      rw [mul_comm] at h2
      exact (div_le_iff₀ hn_pos).mpr h2.le
    have hle1 : (v : ℚ) ^ v *
        ((Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v) ^ h ≤ 1 := by
      calc (v : ℚ) ^ v * ((Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v) ^ h
          ≤ (v : ℚ) ^ v * ((((1 : ℚ) / 3) ^ v) ^ h + (3 : ℚ) ^ h * ((Cone : ℚ) / (n : ℚ))) :=
            mul_le_mul_of_nonneg_left hpow_h (by positivity)
        _ = ((v : ℚ) / (3 : ℚ) ^ h) ^ v + Csm / (n : ℚ) := by
            rw [mul_add, hid]; dsimp [Csm]; ring
        _ ≤ ((v : ℚ) / (3 : ℚ) ^ h) ^ v + gap := add_le_add le_rfl hCsm_lt
        _ = 1 := by dsimp [gap]; ring
    have hnn : 0 ≤ (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) := by positivity
    linarith only [hle1, hnn]
  · push_neg at hk_small
    have hsec := W_band_upper_second hD3 hn_upper hx1 hx2 hk_small
    dsimp only at hsec
    have hk_pos : 1 ≤ k := by omega
    have hfac_k := factorial_mul_N_binom_ge v (k + 1) (by omega)
    have hk_pow : k ^ v ≤ Nat.factorial v * N_binom v (k + 1) :=
      le_trans (Nat.pow_le_pow_left (by omega : k ≤ k + 1) _) hfac_k
    have hfac_t : t ^ h ≤ Nat.factorial h * N_binom h t := by
      cases ht0 : t with
      | zero => rw [zero_pow (by omega)]; exact Nat.zero_le _
      | succ t' => exact factorial_mul_N_binom_ge h (t' + 1) (by omega)
    have hfac_k1 : Nat.factorial h * N_binom h (k + 1) ≤ (k + 1 + h) ^ h :=
      factorial_mul_N_binom_le h (k + 1)
    have hkh_le : k + 1 + h ≤ k + h + 1 := by omega
    have hfac_h_pos : (0 : ℚ) < (Nat.factorial h : ℚ) := by exact_mod_cast Nat.factorial_pos h
    have hfac_v_eq : (Nat.factorial v : ℚ) = (v : ℚ) * (Nat.factorial h : ℚ) := by
      have : Nat.factorial v = v * Nat.factorial h := by
        rw [show v = h + 1 by omega, Nat.factorial_succ]
      exact_mod_cast this
    have hk_pow_q : (k : ℚ) ^ v ≤ (Nat.factorial v : ℚ) * (N_binom v (k + 1) : ℚ) := by
      exact_mod_cast hk_pow
    have hfac_t_q : (t : ℚ) ^ h ≤ (Nat.factorial h : ℚ) * (N_binom h t : ℚ) := by
      exact_mod_cast hfac_t
    have hfac_k1_q : (Nat.factorial h : ℚ) * (N_binom h (k + 1) : ℚ) ≤ ((k + D : ℕ) : ℚ) ^ h := by
      have hfac_kD : Nat.factorial h * N_binom h (k + 1) ≤ (k + D) ^ h :=
        le_trans hfac_k1 (Nat.pow_le_pow_left (by omega : k + 1 + h ≤ k + D) h)
      exact_mod_cast hfac_kD
    have hmul_hfac := mul_le_mul_of_nonneg_left hsec hfac_h_pos.le
    have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
    have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
    have h_pre_div :
        (h : ℚ) * ((Nat.factorial v : ℚ) * (delta_nest D x : ℚ)) + (h : ℚ) * (k : ℚ) ^ v ≤
          (h : ℚ) * ((t + D : ℕ) : ℚ) ^ v +
            (v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h) +
            (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h := by
      have hfac_N := factorial_mul_N_binom_le v (t + 1)
      have htD_q : (Nat.factorial v : ℚ) * (N_binom v (t + 1) : ℚ) ≤ ((t + D : ℕ) : ℚ) ^ v := by
        have : Nat.factorial v * N_binom v (t + 1) ≤ (t + D) ^ v :=
          le_trans hfac_N (Nat.pow_le_pow_left (by omega) _)
        exact_mod_cast this
      have hC2_q : (Nat.factorial v : ℚ) * (upperCtail D : ℚ) = (C2 : ℚ) := by
        dsimp [C2]; push_cast; ring
      have hmul_vfac := mul_le_mul_of_nonneg_left hsec hv_fac_pos.le
      have h1_lhs :
          (h : ℚ) * ((Nat.factorial v : ℚ) * (delta_nest D x : ℚ)) + (h : ℚ) * (k : ℚ) ^ v ≤
            (Nat.factorial v : ℚ) *
              ((h : ℚ) * (delta_nest D x : ℚ) + (h : ℚ) * (N_binom v (k + 1) : ℚ)) := by
        rw [mul_add]
        have hk_mul :
            (h : ℚ) * (k : ℚ) ^ v ≤ (Nat.factorial v : ℚ) * ((h : ℚ) * (N_binom v (k + 1) : ℚ)) :=
          by
          calc (h : ℚ) * (k : ℚ) ^ v
              ≤ (h : ℚ) * ((Nat.factorial v : ℚ) * (N_binom v (k + 1) : ℚ)) :=
                mul_le_mul_of_nonneg_left hk_pow_q hh_pos.le
            _ = (Nat.factorial v : ℚ) * ((h : ℚ) * (N_binom v (k + 1) : ℚ)) := by ring
        rw [mul_left_comm (h : ℚ) (Nat.factorial v : ℚ) _]
        exact add_le_add le_rfl hk_mul
      have h2_rhs :
          (Nat.factorial v : ℚ) * ((h : ℚ) * (N_binom v (t + 1) : ℚ) +
              (n : ℚ) * ((N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ)) +
              (upperCtail D : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h) ≤
            (h : ℚ) * ((t + D : ℕ) : ℚ) ^ v +
              (v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h) +
              (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h := by
        have hstep1 :
            (Nat.factorial v : ℚ) * ((h : ℚ) * (N_binom v (t + 1) : ℚ)) ≤
              (h : ℚ) * ((t + D : ℕ) : ℚ) ^ v := by
          calc (Nat.factorial v : ℚ) * ((h : ℚ) * (N_binom v (t + 1) : ℚ))
              = (h : ℚ) * ((Nat.factorial v : ℚ) * (N_binom v (t + 1) : ℚ)) := by ring
            _ ≤ (h : ℚ) * ((t + D : ℕ) : ℚ) ^ v := mul_le_mul_of_nonneg_left htD_q hh_pos.le
        have hstep2 :
            (Nat.factorial v : ℚ) * ((n : ℚ) * ((N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ))) ≤
              (v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h) := by
          rw [hfac_v_eq]
          have hsub : (Nat.factorial h : ℚ) * ((N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ)) ≤
              ((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h := by
            rw [mul_sub]; exact sub_le_sub hfac_k1_q hfac_t_q
          calc (v : ℚ) * (Nat.factorial h : ℚ) *
                ((n : ℚ) * ((N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ)))
              = (v : ℚ) * (n : ℚ) *
                  ((Nat.factorial h : ℚ) * ((N_binom h (k + 1) : ℚ) - (N_binom h t : ℚ))) := by
                ring
            _ ≤ (v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
        have hstep3 :
            (Nat.factorial v : ℚ) *
                ((upperCtail D : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h) =
              (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h := by
          rw [← hC2_q]; ring
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add hstep1 hstep2) hstep3.le
      linarith only [h1_lhs, hmul_vfac, h2_rhs]
    set S : ℚ := (Nat.factorial v : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v
    set δ : ℚ := (Ctot : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ)
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := by
      dsimp [δ]
      rw [div_le_one hn_pos]
      exact_mod_cast mul_sqrt_add_one_le Ctot n (by omega) (by omega)
    have hnv_h_pos : (0 : ℚ) < (h : ℚ) * (n : ℚ) ^ v := mul_pos hh_pos hnv_pos
    have hdiv := div_le_div_of_nonneg_right h_pre_div hnv_h_pos.le
    have hdiv_lhs :
        ((h : ℚ) * ((Nat.factorial v : ℚ) * (delta_nest D x : ℚ)) +
            (h : ℚ) * (k : ℚ) ^ v) / ((h : ℚ) * (n : ℚ) ^ v) = S + α ^ v := by
      dsimp [S, α]
      rw [add_div, mul_div_mul_left _ _ hh_pos.ne', mul_div_mul_left _ _ hh_pos.ne', div_pow]
    have hdiv_rhs1 :
        ((h : ℚ) * ((t + D : ℕ) : ℚ) ^ v) / ((h : ℚ) * (n : ℚ) ^ v) ≤
          τ ^ v + (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ)) := by
      have hdiv_eq : ((t + D : ℕ) : ℚ) / (n : ℚ) = τ + (D : ℚ) / (n : ℚ) := by
        dsimp [τ]; push_cast; ring
      have hD_le1 : (D : ℚ) / (n : ℚ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by omega : D ≤ n)
      have hpow := rat_pow_add_le_of_le_one hτ0 hτ1 (by positivity) hD_le1 v
      rw [mul_div_mul_left _ _ hh_pos.ne', ← div_pow, hdiv_eq]
      exact hpow
    have hnv_split : (n : ℚ) ^ v = (n : ℚ) * (n : ℚ) ^ h := by
      rw [hv_eq, pow_succ']
    have hdiv_rhs2 :
        ((v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h)) /
            ((h : ℚ) * (n : ℚ) ^ v) ≤
          ((v : ℚ) / (h : ℚ)) * (α ^ h - τ ^ h) +
            (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) / (n : ℚ) := by
      have hkD_eq : ((k + D : ℕ) : ℚ) / (n : ℚ) = α + (D : ℚ) / (n : ℚ) := by
        dsimp [α]; push_cast; ring
      have hD_le1 : (D : ℚ) / (n : ℚ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by omega : D ≤ n)
      have hα0 : 0 ≤ α := by positivity
      have hpow := rat_pow_add_le_of_le_one hα0 hα1 (by positivity) hD_le1 h
      have hterm_eq :
          ((v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h)) /
              ((h : ℚ) * (n : ℚ) ^ v) =
            ((v : ℚ) / (h : ℚ)) * ((α + (D : ℚ) / (n : ℚ)) ^ h - τ ^ h) := by
        rw [hnv_split]
        have hdiv_pow : (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h) / (n : ℚ) ^ h =
            (α + (D : ℚ) / (n : ℚ)) ^ h - τ ^ h := by
          dsimp [τ]; rw [sub_div, ← div_pow, ← div_pow, hkD_eq]
        have hn0 : (n : ℚ) ≠ 0 := hn_pos.ne'
        have hh0 : (h : ℚ) ≠ 0 := hh_pos.ne'
        have hnh0 : (n : ℚ) ^ h ≠ 0 := pow_ne_zero h hn0
        calc ((v : ℚ) * (n : ℚ) * (((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h)) /
              ((h : ℚ) * ((n : ℚ) * (n : ℚ) ^ h))
            = ((v : ℚ) / (h : ℚ)) *
                ((((k + D : ℕ) : ℚ) ^ h - (t : ℚ) ^ h) / (n : ℚ) ^ h) := by
              field_simp
          _ = ((v : ℚ) / (h : ℚ)) * ((α + (D : ℚ) / (n : ℚ)) ^ h - τ ^ h) := by
              rw [hdiv_pow]
      have hsub_le : (α + (D : ℚ) / (n : ℚ)) ^ h - τ ^ h ≤
          (α ^ h - τ ^ h) + (3 : ℚ) ^ h * ((D : ℚ) / (n : ℚ)) := by linarith only [hpow]
      have hv_div_h : 0 ≤ (v : ℚ) / (h : ℚ) := by positivity
      have hmul_le := mul_le_mul_of_nonneg_left hsub_le hv_div_h
      have hh1 : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
      have hdrop_h :
          ((v : ℚ) / (h : ℚ)) * ((3 : ℚ) ^ h * ((D : ℚ) / (n : ℚ))) ≤
            (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) / (n : ℚ) := by
        have heq :
            ((v : ℚ) / (h : ℚ)) * ((3 : ℚ) ^ h * ((D : ℚ) / (n : ℚ))) =
              ((v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) / (n : ℚ)) / (h : ℚ) := by ring
        rw [heq]
        exact div_le_self (by positivity) hh1
      linarith only [hterm_eq, hmul_le, hdrop_h]
    have hdiv_rhs3 :
        ((C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h) / ((h : ℚ) * (n : ℚ) ^ v) ≤
          (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) := by
      have hh1 : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
      have hnh0 : (n : ℚ) ^ h ≠ 0 := pow_ne_zero h hn_pos.ne'
      have heq :
          ((C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) * (n : ℚ) ^ h) / ((h : ℚ) * (n : ℚ) ^ v) =
            ((C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ)) / (h : ℚ) := by
        rw [hnv_split]
        field_simp
      rw [heq]
      exact div_le_self (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn_pos.le)
        hh1
    have hsqrt1_ge : (1 : ℚ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 1 ≤ Nat.sqrt n + 1)
    have hCone_le_δ : (Cone : ℚ) / (n : ℚ) ≤ δ := by
      have h1 : (Cone : ℚ) ≤ (Ctot : ℚ) := by exact_mod_cast le_max_left Cone Ctwo
      have h2 : (Cone : ℚ) ≤ (Ctot : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) :=
        calc (Cone : ℚ) ≤ (Ctot : ℚ) := h1
          _ = (Ctot : ℚ) * 1 := (mul_one _).symm
          _ ≤ (Ctot : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) :=
              mul_le_mul_of_nonneg_left hsqrt1_ge (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right h2 hn_pos.le
    have hCtwo_le_δ :
        (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ)) + (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) / (n : ℚ) +
            (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) ≤ δ := by
      have hnum :
          (3 : ℚ) ^ v * (D : ℚ) + (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) +
              (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) ≤
            (Ctot : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) := by
        have hnat1 : 3 ^ v * D ≤ Cone := by dsimp [Cone]; exact Nat.le_add_right _ _
        have hnat2 : 3 ^ v * D + v * 3 ^ h * D ≤ Cone + v * 3 ^ h * D :=
          Nat.add_le_add_right hnat1 _
        have hnat3 : Cone + v * 3 ^ h * D ≤ (Cone + v * 3 ^ h * D) * (Nat.sqrt n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hnat4 :
            3 ^ v * D + v * 3 ^ h * D + C2 * (Nat.sqrt n + 1) ≤
              Ctot * (Nat.sqrt n + 1) :=
          calc 3 ^ v * D + v * 3 ^ h * D + C2 * (Nat.sqrt n + 1)
              ≤ (Cone + v * 3 ^ h * D) * (Nat.sqrt n + 1) + C2 * (Nat.sqrt n + 1) :=
                Nat.add_le_add_right (le_trans hnat2 hnat3) _
            _ = Ctwo * (Nat.sqrt n + 1) := by dsimp [Ctwo]; ring
            _ ≤ Ctot * (Nat.sqrt n + 1) := Nat.mul_le_mul_right _ (le_max_right Cone Ctwo)
        have hq :
            ((3 ^ v * D + v * 3 ^ h * D + C2 * (Nat.sqrt n + 1) : ℕ) : ℚ) ≤
              (Ctot : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) := by
          exact_mod_cast hnat4
        rw [Nat.cast_add (3 ^ v * D + v * 3 ^ h * D), Nat.cast_mul C2] at hq
        have hcast :
            (3 : ℚ) ^ v * (D : ℚ) + (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) =
              ((3 ^ v * D + v * 3 ^ h * D : ℕ) : ℚ) := by
          push_cast; ring
        rwa [← hcast] at hq
      have heq_sum :
          (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ)) + (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) / (n : ℚ) +
              (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) =
            ((3 : ℚ) ^ v * (D : ℚ) + (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) +
              (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ)) / (n : ℚ) := by ring
      rw [heq_sum]
      exact div_le_div_of_nonneg_right hnum hn_pos.le
    set b1 : ℚ := τ ^ v
    set b2 : ℚ := τ ^ v - α ^ v + (v : ℚ) / (h : ℚ) * (α ^ h - τ ^ h)
    have hS_b1 : S ≤ b1 + δ := by
      have hbr1 := h_branch1
      dsimp [S, b1]
      linarith only [hbr1, hCone_le_δ]
    have hS_b2 : S ≤ b2 + δ := by
      have hdiv_all :
          S + α ^ v ≤
            τ ^ v + ((v : ℚ) / (h : ℚ)) * (α ^ h - τ ^ h) +
              ((3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ)) +
                (v : ℚ) * (3 : ℚ) ^ h * (D : ℚ) / (n : ℚ) +
                (C2 : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ)) := by
        rw [hdiv_lhs] at hdiv
        rw [add_div, add_div] at hdiv
        linarith only [hdiv, hdiv_rhs1, hdiv_rhs2, hdiv_rhs3]
      dsimp [b2]
      linarith only [hdiv_all, hCtwo_le_δ]
    have hS_min : S ≤ min b1 b2 + δ := by
      by_cases hcmp : b1 ≤ b2
      · rw [min_eq_left hcmp]; exact hS_b1
      · rw [min_eq_right (le_of_not_ge hcmp)]; exact hS_b2
    have hb1_nn : 0 ≤ b1 := pow_nonneg hτ0 v
    have hb2_nn : 0 ≤ b2 := by
      have hpoly := poly_mono_branch_rat hτ0 hτα hα1 h
      have hvq : (h : ℚ) + 1 = (v : ℚ) := by exact_mod_cast hv_eq.symm
      rw [hvq, hv_eq.symm] at hpoly
      have hdiv_poly := div_le_div_of_nonneg_right hpoly hh_pos.le
      rw [mul_div_cancel_left₀ _ hh_pos.ne'] at hdiv_poly
      have hb2_eq : b2 = τ ^ v - α ^ v + (v : ℚ) * (α ^ h - τ ^ h) / (h : ℚ) := by
        dsimp [b2]; ring
      linarith only [hdiv_poly, hb2_eq]
    have hM_nn : 0 ≤ min b1 b2 := le_min hb1_nn hb2_nn
    have hM_le1 : min b1 b2 ≤ 1 := le_trans (min_le_left b1 b2) (pow_le_one₀ hτ0 hτ1)
    have hS_nn : 0 ≤ S := by positivity
    have hpow_S : S ^ h ≤ (min b1 b2) ^ h + (3 : ℚ) ^ h * δ := by
      have h1 := pow_le_pow_left₀ hS_nn hS_min h
      have h2 := rat_pow_add_le_of_le_one hM_nn hM_le1 hδ0 hδ1 h
      exact le_trans h1 h2
    have hvq_nat : ((h + 1 : ℕ) : ℚ) = (v : ℚ) := by exact_mod_cast hv_eq.symm
    have hM_nn' :
        0 ≤ min (τ ^ (h + 1))
          (τ ^ (h + 1) - α ^ (h + 1) + ((h + 1 : ℕ) : ℚ) / (h : ℚ) * (α ^ h - τ ^ h)) := by
      rw [hvq_nat, hv_eq.symm]
      exact hM_nn
    have hbranch_two : (v : ℚ) ^ v * (min b1 b2) ^ h ≤ 1 := by
      have hb := twoBranch_min_rat_bound h hh α τ hτ0 hτα hα1 hM_nn'
      rwa [hvq_nat, hv_eq.symm] at hb
    have hid_cbnd :
        (v : ℚ) ^ v * ((3 : ℚ) ^ h * δ) =
          (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) := by
      dsimp [Cbnd, δ]
      push_cast
      ring
    calc
      (v : ℚ) ^ v * S ^ h
          ≤ (v : ℚ) ^ v * ((min b1 b2) ^ h + (3 : ℚ) ^ h * δ) :=
            mul_le_mul_of_nonneg_left hpow_S (by positivity)
      _ = (v : ℚ) ^ v * (min b1 b2) ^ h + (v : ℚ) ^ v * ((3 : ℚ) ^ h * δ) := by ring
      _ ≤ 1 + (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) := by
            rw [hid_cbnd]
            exact add_le_add hbranch_two le_rfl

theorem band_max_const_upper (D : ℕ) (hD3 : 3 ≤ D) (C : ℚ) (hC0 : 0 < C)
    (hC : (1 : ℚ) < ((D - 1 : ℕ) : ℚ) ^ (D - 1) *
      (((Nat.factorial (D - 1) : ℕ) : ℚ) * C) ^ (D - 2)) :
    ∃ N : ℕ, ∀ n x : ℕ, N ≤ n → N_binom D (n - 1) < x → x ≤ N_binom D n →
      (delta_nest D x : ℚ) ≤ C * (n : ℚ) ^ (D - 1) := by
  let v := D - 1
  let h := D - 2
  have hh : 1 ≤ h := by omega
  have hv : 2 ≤ v := by omega
  obtain ⟨N₁, Cbnd, hN₁, hbound⟩ := band_excess_rational_le D hD3
  set ε : ℚ := (v : ℚ) ^ v * (((Nat.factorial v : ℕ) : ℚ) * C) ^ h - 1
  have hε_pos : 0 < ε := sub_pos.mpr hC
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (Cbnd : ℚ) ^ 2 / ε ^ 2)
  refine ⟨max N₁ (max N₂ 1), fun n x hn hx1 hx2 => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos_nat : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos_nat
  have hbr := hbound n x hn1 hx1 hx2
  have hsqrt_sq : ((Nat.sqrt n + 1 : ℕ) : ℚ) ^ 2 ≤ 4 * (n : ℚ) := by
    have hsp : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn_pos_nat
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hnat : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by nlinarith
    exact_mod_cast hnat
  have herr_le : (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have hN₂_lt : 4 * (Cbnd : ℚ) ^ 2 / ε ^ 2 < (n : ℚ) :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
    have hmul : 4 * (Cbnd : ℚ) ^ 2 < (n : ℚ) * ε ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp hN₂_lt
    have hsq_le : ((Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ)) ^ 2 ≤ (ε * (n : ℚ)) ^ 2 := by
      calc ((Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ)) ^ 2
          = (Cbnd : ℚ) ^ 2 * ((Nat.sqrt n + 1 : ℕ) : ℚ) ^ 2 := by ring
        _ ≤ (Cbnd : ℚ) ^ 2 * (4 * (n : ℚ)) :=
            mul_le_mul_of_nonneg_left hsqrt_sq (by positivity)
        _ = (4 * (Cbnd : ℚ) ^ 2) * (n : ℚ) := by ring
        _ ≤ ((n : ℚ) * ε ^ 2) * (n : ℚ) := mul_le_mul_of_nonneg_right hmul.le hn_pos.le
        _ = (ε * (n : ℚ)) ^ 2 := by ring
    have ha_nn : 0 ≤ (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) := by positivity
    have hb_pos : 0 < ε * (n : ℚ) := mul_pos hε_pos hn_pos
    nlinarith
  have hpow_le :
      (v : ℚ) ^ v * (((Nat.factorial v : ℕ) : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v) ^ h ≤
        (v : ℚ) ^ v * (((Nat.factorial v : ℕ) : ℚ) * C) ^ h := by
    dsimp [ε] at herr_le
    linarith
  have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
  have hv_pow_pos : (0 : ℚ) < (v : ℚ) ^ v := pow_pos hv_pos v
  have hpow_h :
      (((Nat.factorial v : ℕ) : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v) ^ h ≤
        (((Nat.factorial v : ℕ) : ℚ) * C) ^ h :=
    le_of_mul_le_mul_left hpow_le hv_pow_pos
  have hratio_le :
      ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ v ≤
        ((Nat.factorial v : ℕ) : ℚ) * C := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by omega : h ≠ 0)
    linarith
  have hv_fac_pos : (0 : ℚ) < ((Nat.factorial v : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos v
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := by positivity
  rw [div_le_iff₀ hnv_pos] at hratio_le
  have hfinal : ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D x : ℚ) ≤
      ((Nat.factorial v : ℕ) : ℚ) * (C * (n : ℚ) ^ v) := by
    linarith [hratio_le]
  exact le_of_mul_le_mul_left hfinal hv_fac_pos

/-! ### Section 3: Matching Lower Envelope (`H₂`-Reference Comparison and Exact Shift Bounds) -/

private theorem sum_Icc2_asymp_d_le {D i u e₁ S M : ℕ} (hD : 3 ≤ D) (hu : 1 ≤ u) (hui : u ≤ i)
    {P : EntryWord} (hP : ValidWord D P) (htop : evalFun P D ≤ X_buf_nat i u D + e₁)
    (hguard : (D - 1).factorial * e₁ < u ^ (D - 1)) (hSM : S + D ≤ M * u) :
    ∑ j ∈ Finset.Icc 2 D, asymp_d P i u j * K_binom_int (D - j) S ≤
      ((M + 1 : ℕ) : ℤ) ^ (D - 1) * (e₁ : ℤ) := by
  have hd := downward_stability_int hD hu hui hP htop hguard
  have hterm : ∀ j ∈ Finset.Icc 2 D,
      asymp_d P i u j * K_binom_int (D - j) S ≤
        ((Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ : ℕ) : ℤ) := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hj2 : 2 ≤ j := hj_mem.1
    have hjD : j ≤ D := hj_mem.2
    have hX := X_buf_nat_cast_eq (i := i) (u := u) (j := j) (by omega) hu hui
    have had : asymp_d P i u j ≤ ((evalFun P j - X_buf_nat i u j : ℕ) : ℤ) := by
      dsimp [asymp_d]
      rw [← hX]
      omega
    have hK_nn : 0 ≤ K_binom_int (D - j) S := K_binom_int_nonneg (D - j) S
    have hmul1 : asymp_d P i u j * K_binom_int (D - j) S ≤
        ((evalFun P j - X_buf_nat i u j : ℕ) : ℤ) * K_binom_int (D - j) S :=
      mul_le_mul_of_nonneg_right had hK_nn
    rw [← K_binom_cast_eq] at hmul1
    set dj : ℕ := evalFun P j - X_buf_nat i u j
    have hnat : dj * K_binom (D - j) S ≤ Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ := by
      have hd_j := hd.2 j hj2 hjD
      have hK_le : (D - j).factorial * K_binom (D - j) S ≤ M ^ (D - j) * u ^ (D - j) := by
        have h1 := factorial_mul_K_binom_le (D - j) S
        have h2 : S + (D - j) ≤ M * u := by omega
        calc (D - j).factorial * K_binom (D - j) S
            ≤ (S + (D - j)) ^ (D - j) := h1
          _ ≤ (M * u) ^ (D - j) := Nat.pow_le_pow_left h2 _
          _ = M ^ (D - j) * u ^ (D - j) := mul_pow _ _ _
      have hprod :
          u ^ (D - j) * (((D - j).factorial * (j - 1).factorial) * (dj * K_binom (D - j) S)) ≤
            u ^ (D - j) * ((D - 1).factorial * M ^ (D - j) * e₁) := by
        calc u ^ (D - j) * (((D - j).factorial * (j - 1).factorial) * (dj * K_binom (D - j) S))
            = (u ^ (D - j) * (j - 1).factorial * dj) *
                ((D - j).factorial * K_binom (D - j) S) := by ring
          _ ≤ ((D - 1).factorial * e₁) * (M ^ (D - j) * u ^ (D - j)) :=
              Nat.mul_le_mul hd_j hK_le
          _ = u ^ (D - j) * ((D - 1).factorial * M ^ (D - j) * e₁) := by ring
      have hu_pow : 0 < u ^ (D - j) := Nat.pow_pos hu
      have hcancel := Nat.le_of_mul_le_mul_left hprod hu_pow
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ D - 1)
      rw [show D - 1 - (j - 1) = D - j by omega] at hch
      have hfac_eq : Nat.choose (D - 1) (j - 1) * ((D - j).factorial * (j - 1).factorial) =
          (D - 1).factorial := by
        linarith [hch]
      have hmul_ch := Nat.mul_le_mul_left (Nat.choose (D - 1) (j - 1)) hcancel
      rw [← mul_assoc, hfac_eq] at hmul_ch
      have hfac_pos : 0 < (D - 1).factorial := Nat.factorial_pos _
      have hfinal : (D - 1).factorial * (dj * K_binom (D - j) S) ≤
          (D - 1).factorial * (Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁) := by
        linarith [hmul_ch]
      exact Nat.le_of_mul_le_mul_left hfinal hfac_pos
    rw [K_binom_cast_eq] at hmul1
    have hnat_z : ((dj * K_binom (D - j) S : ℕ) : ℤ) ≤
        ((Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, K_binom_cast_eq] at hnat_z
    exact le_trans hmul1 hnat_z
  have hsum_le :
      ∑ j ∈ Finset.Icc 2 D, asymp_d P i u j * K_binom_int (D - j) S ≤
        ∑ j ∈ Finset.Icc 2 D, ((Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ : ℕ) : ℤ) :=
    Finset.sum_le_sum hterm
  have hsum_nat :
      ∑ j ∈ Finset.Icc 2 D, Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ ≤
        (M + 1) ^ (D - 1) * e₁ := by
    rw [← Finset.sum_mul]
    refine Nat.mul_le_mul_right e₁ ?_
    have hbij :
        ∑ j ∈ Finset.Icc 2 D, Nat.choose (D - 1) (j - 1) * M ^ (D - j) =
          ∑ r ∈ Finset.Ico 1 D, 1 ^ r * M ^ (D - 1 - r) * Nat.choose (D - 1) r := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        dsimp only
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        obtain ⟨h₁, _⟩ := Finset.mem_Icc.mp hj₁
        obtain ⟨h₂, _⟩ := Finset.mem_Icc.mp hj₂
        dsimp only at heq
        omega
      · intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
        refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only
        omega
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        simp only [one_pow, one_mul]
        rw [show D - 1 - (j - 1) = D - j by omega]
        ring
    have hsub :
        ∑ r ∈ Finset.Ico 1 D, 1 ^ r * M ^ (D - 1 - r) * Nat.choose (D - 1) r ≤
          ∑ r ∈ Finset.range D, 1 ^ r * M ^ (D - 1 - r) * Nat.choose (D - 1) r :=
      Finset.sum_le_sum_of_subset (fun r hr =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)
    have hbin :
        (1 + M) ^ (D - 1) =
          ∑ r ∈ Finset.range D, 1 ^ r * M ^ (D - 1 - r) * Nat.choose (D - 1) r := by
      simpa [show D - 1 + 1 = D by omega] using add_pow (1 : ℕ) M (D - 1)
    rw [hbij]
    rw [show M + 1 = 1 + M by omega, hbin]
    exact hsub
  have hcast :
      ∑ j ∈ Finset.Icc 2 D, ((Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ : ℕ) : ℤ) ≤
        ((M + 1 : ℕ) : ℤ) ^ (D - 1) * (e₁ : ℤ) := by
    have h1 :
        ∑ j ∈ Finset.Icc 2 D, ((Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ : ℕ) : ℤ) =
          ((∑ j ∈ Finset.Icc 2 D, Nat.choose (D - 1) (j - 1) * M ^ (D - j) * e₁ : ℕ) : ℤ) := by
      push_cast; rfl
    rw [h1]
    exact_mod_cast hsum_nat
  exact le_trans hsum_le hcast

private theorem neg_Q_tail_upper_with_deg1 {D i u e₁ S M : ℕ}
    (hD : 3 ≤ D) (hu : 1 ≤ u) (hui : u ≤ i) {P : EntryWord} (hP : ValidWord D P)
    (htop : evalFun P D ≤ X_buf_nat i u D + e₁)
    (hguard : (D - 1).factorial * e₁ < u ^ (D - 1)) (hSM : S + D ≤ M * u) :
    -Q_asymp D P i u S ≤
      asymp_d P i u 1 * K_binom_int (D - 1) S + ((M + 1 : ℕ) : ℤ) ^ (D - 1) * (e₁ : ℤ) := by
  rw [neg_Q_poly_eq]
  have hIcc : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hsum := sum_Icc2_asymp_d_le hD hu hui hP htop hguard hSM
  linarith

private theorem aligned_H1_exact {D n k₀ t₀ i₁ u₁ S e₁ M : ℕ}
    (hD : 3 ≤ D) (hu : 1 ≤ u₁) (hui : u₁ ≤ i₁)
    (hiS : i₁ + S = n) (huS : u₁ + S = k₀) (hkn : k₀ + 1 ≤ n) (htk : t₀ ≤ k₀)
    {P suffix : EntryWord} (hP : ValidWord D P) (hsuf : ∀ g ∈ suffix, 1 ≤ g)
    (hlen : suffix.length = S) (hwD : evalFun (P ++ suffix) D = twoTermTarget D n k₀ t₀)
    (htop : evalFun P D ≤ X_buf_nat i₁ u₁ D + e₁)
    (hguard : (D - 1).factorial * e₁ < u₁ ^ (D - 1)) (hSM : S + D ≤ M * u₁)
    (hbeat : N_binom (D - 2) t₀ + (M + 1) ^ (D - 1) * e₁ < N_binom (D - 1) S) :
    evalFun P 1 = i₁ - 1 := by
  have hd := downward_stability_int hD hu hui hP htop hguard
  have hle : evalFun P 1 ≤ i₁ - 1 := hd.1
  by_contra hne
  have hlt : evalFun P 1 ≤ i₁ - 2 := by omega
  have ha1 : asymp_d P i₁ u₁ 1 ≤ -1 := by
    dsimp [asymp_d, X_buf_int]
    have hN1 : N_binom 1 i₁ = i₁ := N_binom_one_left i₁
    have hK0 : K_binom_int 0 u₁ = 1 := rfl
    rw [hN1, hK0]
    omega
  have hnegQ := neg_Q_tail_upper_with_deg1 hD hu hui hP htop hguard hSM
  have hK_nn : 0 ≤ K_binom_int (D - 1) S := K_binom_int_nonneg (D - 1) S
  have hterm1 : asymp_d P i₁ u₁ 1 * K_binom_int (D - 1) S ≤ -K_binom_int (D - 1) S := by
    calc asymp_d P i₁ u₁ 1 * K_binom_int (D - 1) S
        ≤ (-1) * K_binom_int (D - 1) S := mul_le_mul_of_nonneg_right ha1 hK_nn
      _ = -K_binom_int (D - 1) S := by ring
  have happ : evalFun (P ++ suffix) D ≤ evalFun (P ++ List.replicate S 1) D := by
    simpa [hlen] using evalFun_append_ones_le_of_all_ge_one suffix hsuf D
  have hwD_le : twoTermTarget D n k₀ t₀ ≤ evalFun (P ++ List.replicate S 1) D := by
    linarith [hwD, happ]
  have hX_cast := X_buf_nat_cast_eq (i := n) (u := k₀) (j := D) (by omega) (by omega)
    (by omega : k₀ ≤ n)
  have hbuf_ge : N_binom (D - 2) t₀ ≤ X_buf_nat n k₀ D := by
    have h1 := N_binom_mono (D - 2) (by omega : t₀ ≤ k₀ + 1)
    have hpk := N_binom_pascal (j := D - 2) (n := k₀ + 1) (by omega) (by omega)
    rw [show D - 2 + 1 = D - 1 by omega, Nat.add_sub_cancel] at hpk
    have h2 : N_binom (D - 1) (k₀ + 1) ≤ N_binom (D - 1) n := N_binom_mono (D - 1) hkn
    have h3 : N_binom (D - 1) n ≤ N_binom D n := by
      have hp := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
      rw [show D - 1 + 1 = D by omega] at hp
      omega
    dsimp [X_buf_nat]
    omega
  have htwo_eq : (twoTermTarget D n k₀ t₀ : ℤ) =
      X_buf_int n k₀ D - (N_binom (D - 2) t₀ : ℤ) := by
    rw [← hX_cast]
    have hk_n : N_binom (D - 1) k₀ ≤ N_binom (D - 1) n := N_binom_mono (D - 1) (by omega)
    have h3 : N_binom (D - 1) n ≤ N_binom D n := by
      have hp := N_binom_pascal (j := D - 1) (n := n) (by omega) (by omega)
      rw [show D - 1 + 1 = D by omega] at hp
      omega
    dsimp [X_buf_nat] at hbuf_ge
    rw [twoTermTarget, X_buf_nat, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hnegQ_ge : -(N_binom (D - 2) t₀ : ℤ) ≤ -Q_asymp D P i₁ u₁ S := by
    dsimp [Q_asymp]
    rw [hiS, huS]
    have hwD_z : (twoTermTarget D n k₀ t₀ : ℤ) ≤ (evalFun (P ++ List.replicate S 1) D : ℤ) := by
      exact_mod_cast hwD_le
    linarith [hwD_z, htwo_eq]
  have hK_eq : K_binom_int (D - 1) S = (N_binom (D - 1) S : ℤ) := by
    rw [← K_binom_cast_eq]
    have : K_binom (D - 1) S = N_binom (D - 1) S := by
      cases hD' : D - 1 with
      | zero => omega
      | succ _ => rfl
    rw [this]
  rw [hK_eq] at hterm1 hnegQ
  have hcontra_z : (N_binom (D - 1) S : ℤ) ≤
      (N_binom (D - 2) t₀ : ℤ) + ((M + 1 : ℕ) : ℤ) ^ (D - 1) * (e₁ : ℤ) := by
    linarith [hnegQ_ge, hnegQ, hterm1]
  have hcontra : N_binom (D - 1) S ≤ N_binom (D - 2) t₀ + (M + 1) ^ (D - 1) * e₁ := by
    exact_mod_cast hcontra_z
  omega

private theorem evalFun_N_le (P : EntryWord) :
    ∀ j, 1 ≤ j → N_binom j (evalFun P 1) ≤ evalFun P j := by
  induction P using List.reverseRecOn with
  | nil =>
    intro j hj
    rw [evalFun_nil]
    cases hj' : j with
    | zero => omega
    | succ m => simp
  | append_singleton P g ih =>
    intro j hj
    by_cases hg : g ≤ 1
    · have h1_eq : evalFun (P ++ [g]) 1 = evalFun P 1 + 1 := by
        rw [evalFun_succ, if_neg (by omega), evalFun_zero]
      rw [h1_eq]
      induction j, hj using Nat.le_induction with
      | base => rw [N_binom_one_left]; omega
      | succ j hj ihj =>
        rw [evalFun_succ, if_neg (by omega)]
        have ihP := ih (j + 1) (by omega)
        by_cases hP0 : evalFun P 1 = 0
        · rw [hP0, N_binom_one_right]
          rw [hP0, N_binom_one_right] at ihj
          omega
        · have hp := N_binom_pascal (j := j) (n := evalFun P 1 + 1) hj (by omega)
          rw [Nat.add_sub_cancel] at hp
          omega
    · have hg2 : 2 ≤ g := by omega
      have h1_eq : evalFun (P ++ [g]) 1 = evalFun P 1 := by
        rw [evalFun_succ, if_pos (by omega)]
      rw [h1_eq]
      exact le_trans (ih j hj) (evalFun_mono_append P g j)

private theorem H2_reference_min {D i₁ u₁ e₁ : ℕ} (hD : 3 ≤ D) (hu : 1 ≤ u₁) (hui : u₁ ≤ i₁)
    {P : EntryWord} (hP : ValidWord D P) (htop : evalFun P D ≤ X_buf_nat i₁ u₁ D + e₁)
    (hguard : (D - 1).factorial * e₁ < u₁ ^ (D - 1)) (hH1 : evalFun P 1 = i₁ - 1) :
    let w_two := evalFun P 2 - N_binom 2 (i₁ - 1)
    let u_ref := i₁ - w_two
    1 ≤ u_ref ∧ u_ref ≤ i₁ ∧
      asymp_d P i₁ u_ref 1 = 0 ∧ asymp_d P i₁ u_ref 2 = 0 ∧
      ∀ j, 2 ≤ j → j ≤ D → 0 ≤ asymp_d P i₁ u_ref j := by
  intro w_two u_ref
  have hN2 : N_binom 2 (i₁ - 1) ≤ evalFun P 2 := by
    rw [← hH1]; exact evalFun_N_le P 2 (by omega)
  have hev2_eq : evalFun P 2 = N_binom 2 (i₁ - 1) + w_two := by
    dsimp [w_two]; omega
  have hpas2 : N_binom 2 i₁ = N_binom 2 (i₁ - 1) + i₁ := by
    have hp := N_binom_pascal (j := 1) (n := i₁) le_rfl (by omega)
    simpa [N_binom_one_left] using hp
  have hd := downward_stability_int hD hu hui hP htop hguard
  have hd2 := hd.2 2 (by omega) (by omega)
  have hw_lt : w_two < i₁ := by
    have hmul : u₁ ^ (D - 2) * (evalFun P 2 - X_buf_nat i₁ u₁ 2) < u₁ ^ (D - 2) * u₁ := by
      have hfac1 : (2 - 1).factorial = 1 := rfl
      have hpow : u₁ ^ (D - 1) = u₁ ^ (D - 2) * u₁ := by
        rw [show D - 1 = (D - 2) + 1 by omega, pow_succ]
      rw [hfac1, mul_one] at hd2
      omega
    have hlt_u1 : evalFun P 2 - X_buf_nat i₁ u₁ 2 < u₁ :=
      Nat.lt_of_mul_lt_mul_left hmul
    have hX2 : X_buf_nat i₁ u₁ 2 = N_binom 2 (i₁ - 1) + i₁ - u₁ := by
      dsimp [X_buf_nat]
      rw [N_binom_one_left, hpas2]
    omega
  have hu_ref_ge : 1 ≤ u_ref := by dsimp [u_ref]; omega
  have hu_ref_le : u_ref ≤ i₁ := by dsimp [u_ref]; omega
  have hX_ge : ∀ j, 2 ≤ j → j ≤ D → X_buf_nat i₁ u_ref j ≤ evalFun P j := by
    intro j hj hjD
    induction j, hj using Nat.le_induction with
    | base =>
      dsimp [X_buf_nat, u_ref]
      rw [N_binom_one_left, hpas2]
      omega
    | succ j hj ihj =>
      have ih := ihj (by omega)
      have hPhi_mono : Macaulay.Phi j (X_buf_nat i₁ u_ref j) ≤ Macaulay.Phi j (evalFun P j) :=
        (Macaulay.Phi_strictMono (by omega : 1 ≤ j)).le_iff_le.mpr ih
      have hPhi_ev : Macaulay.Phi j (evalFun P j) ≤ evalFun P (j + 1) :=
        Phi_evalFun_le_succ (by omega) (by omega) hP
      have hPhi_X : Macaulay.Phi j (X_buf_nat i₁ u_ref j) = X_buf_nat i₁ u_ref (j + 1) := by
        rcases eq_or_lt_of_le hu_ref_le with hu_eq | hu_lt
        · rw [hu_eq]
          have hX_eq : ∀ m, 2 ≤ m → X_buf_nat i₁ i₁ m = N_binom m (i₁ - 1) := by
            intro m hm
            dsimp [X_buf_nat]
            have hp := N_binom_pascal (j := m - 1) (n := i₁) (by omega) (by omega)
            rw [show m - 1 + 1 = m by omega] at hp
            omega
          rw [hX_eq j hj, hX_eq (j + 1) (by omega), Phi_N_binom (by omega)]
        · have hN_lt : N_binom (j - 1) u_ref < N_binom (j - 1) i₁ :=
            N_binom_strictMono (by omega) hu_lt
          have hsub := Phi_N_sub_lt (D := j) (n := i₁) (c := N_binom (j - 1) u_ref)
            hj (by omega) hN_lt
          have hup : Macaulay.up (j - 1) (N_binom (j - 1) u_ref) = N_binom j u_ref := by
            rw [N_binom_eq_choose (by omega), Macaulay.up_choose (by omega),
              N_binom_eq_choose (by omega)]
            congr 2 <;> omega
          rw [hup] at hsub
          dsimp [X_buf_nat]
          omega
      omega
  refine ⟨hu_ref_ge, hu_ref_le, ?_, ?_, ?_⟩
  · dsimp [asymp_d]
    rw [← X_buf_nat_cast_eq le_rfl hu_ref_ge hu_ref_le]
    dsimp [X_buf_nat]
    rw [N_binom_one_left, N_binom_zero_left hu_ref_ge, hH1]
    omega
  · dsimp [asymp_d]
    rw [← X_buf_nat_cast_eq (by omega : 1 ≤ 2) hu_ref_ge hu_ref_le]
    dsimp [X_buf_nat, u_ref]
    rw [N_binom_one_left, hpas2]
    omega
  · intro j hj hjD
    dsimp [asymp_d]
    rw [← X_buf_nat_cast_eq (by omega : 1 ≤ j) hu_ref_ge hu_ref_le]
    have := hX_ge j hj hjD
    omega

private def A_sum (D : ℕ) (P : EntryWord) (i₁ u_ref s : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 3 D, asymp_d P i₁ u_ref j * K_binom_int (D - j) s

private def P_shift (D u₁ u_ref s : ℕ) : ℤ :=
  K_binom_int (D - 1) (u_ref + s) - K_binom_int (D - 1) (u₁ + s)

private theorem positive_pascal_expansion (D : ℕ) (P : EntryWord) (i₁ u₁ u_ref s : ℕ)
    (hD : 3 ≤ D) (ha1 : asymp_d P i₁ u_ref 1 = 0) (ha2 : asymp_d P i₁ u_ref 2 = 0) :
    (evalFun (P ++ List.replicate s 1) D : ℤ) - X_buf_int (i₁ + s) (u₁ + s) D =
      A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s := by
  have hQ : -Q_asymp D P i₁ u_ref s = A_sum D P i₁ u_ref s := by
    rw [neg_Q_poly_eq]
    have hIcc1 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ha1, ha2]
    simp [A_sum]
  have hX_diff : X_buf_int (i₁ + s) (u_ref + s) D - X_buf_int (i₁ + s) (u₁ + s) D =
      -P_shift D u₁ u_ref s := by
    rw [show D = (D - 1) + 1 by omega]
    dsimp [X_buf_int, P_shift]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ D)]
    ring
  have hQ_def : -Q_asymp D P i₁ u_ref s =
      (evalFun (P ++ List.replicate s 1) D : ℤ) - X_buf_int (i₁ + s) (u_ref + s) D := by
    dsimp [Q_asymp]; ring
  linarith [hQ, hQ_def, hX_diff]

private theorem A_sum_nonneg {D i₁ u_ref s : ℕ} {P : EntryWord}
    (ha : ∀ j, 3 ≤ j → j ≤ D → 0 ≤ asymp_d P i₁ u_ref j) :
    0 ≤ A_sum D P i₁ u_ref s := by
  refine Finset.sum_nonneg fun j hj => ?_
  have hmem := Finset.mem_Icc.mp hj
  exact mul_nonneg (ha j hmem.1 hmem.2) (K_binom_int_nonneg _ _)

private theorem positive_pascal_mass (D : ℕ) (P : EntryWord) (i₁ u_ref S : ℕ)
    (hD : 3 ≤ D) (hS : 1 ≤ S) (ha : ∀ j, 3 ≤ j → j ≤ D → 0 ≤ asymp_d P i₁ u_ref j) :
    (S : ℤ) * A_sum D P i₁ u_ref S ≤
      ((D - 2 : ℕ) : ℤ) * ∑ s ∈ Finset.Icc 1 S, A_sum D P i₁ u_ref s := by
  let h := D - 2
  have hh : 1 ≤ h := by omega
  have hsum_eq : ∑ s ∈ Finset.Icc 1 S, A_sum D P i₁ u_ref s =
      ∑ j ∈ Finset.Icc 3 D, asymp_d P i₁ u_ref j * K_binom_int (D - j + 1) S := by
    dsimp [A_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, K_binom_int_sum_Icc]
    simp [K_binom_int]
  rw [hsum_eq]
  dsimp only [A_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hmem := Finset.mem_Icc.mp hj
  set q := D - j
  have hqh : q + 1 ≤ h := by omega
  have ha_nn : 0 ≤ asymp_d P i₁ u_ref j := ha j hmem.1 hmem.2
  have hK_nat : S * K_binom q S ≤ h * K_binom (q + 1) S := by
    have hab := N_binom_choose_absorption (q + 1) S (by omega) hS
    rw [Nat.add_sub_cancel] at hab
    calc S * K_binom q S
        ≤ (S + q) * K_binom q S := Nat.mul_le_mul_right _ (by omega)
      _ = (q + 1) * K_binom (q + 1) S := hab.symm
      _ ≤ h * K_binom (q + 1) S := Nat.mul_le_mul_right _ hqh
  have hK_z : (S : ℤ) * K_binom_int q S ≤ (h : ℤ) * K_binom_int (q + 1) S := by
    rw [← K_binom_cast_eq, ← K_binom_cast_eq]
    exact_mod_cast hK_nat
  calc (S : ℤ) * (asymp_d P i₁ u_ref j * K_binom_int q S)
      = asymp_d P i₁ u_ref j * ((S : ℤ) * K_binom_int q S) := by ring
    _ ≤ asymp_d P i₁ u_ref j * ((h : ℤ) * K_binom_int (q + 1) S) :=
        mul_le_mul_of_nonneg_left hK_z ha_nn
    _ = (h : ℤ) * (asymp_d P i₁ u_ref j * K_binom_int (q + 1) S) := by ring

private def fdiff (b : ℕ) (f : ℕ → ℤ) (s : ℕ) : ℤ :=
  f (s + b) - f s

private theorem fdiff_iter_add (b m : ℕ) (f g : ℕ → ℤ) :
    ∀ s, (fdiff b)^[m] (fun x => f x + g x) s =
      (fdiff b)^[m] f s + (fdiff b)^[m] g s := by
  induction m generalizing f g with
  | zero => intro s; rfl
  | succ m ih =>
    intro s
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : fdiff b (fun x => f x + g x) = fun x => fdiff b f x + fdiff b g x := by
      ext x; dsimp [fdiff]; ring
    rw [hfun]
    exact ih _ _ s

private theorem fdiff_iter_sub (b m : ℕ) (f g : ℕ → ℤ) :
    ∀ s, (fdiff b)^[m] (fun x => f x - g x) s =
      (fdiff b)^[m] f s - (fdiff b)^[m] g s := by
  induction m generalizing f g with
  | zero => intro s; rfl
  | succ m ih =>
    intro s
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : fdiff b (fun x => f x - g x) = fun x => fdiff b f x - fdiff b g x := by
      ext x; dsimp [fdiff]; ring
    rw [hfun]
    exact ih _ _ s

private theorem fdiff_iter_smul (b m : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ∀ s, (fdiff b)^[m] (fun x => c * f x) s = c * (fdiff b)^[m] f s := by
  induction m generalizing f with
  | zero => intro s; rfl
  | succ m ih =>
    intro s
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : fdiff b (fun x => c * f x) = fun x => c * fdiff b f x := by
      ext x; dsimp [fdiff]; ring
    rw [hfun]
    exact ih _ s

private theorem fdiff_iter_sum {ι : Type*} [DecidableEq ι] (t : Finset ι) (b m : ℕ)
    (F : ι → ℕ → ℤ) :
    ∀ s, (fdiff b)^[m] (fun x => ∑ i ∈ t, F i x) s =
      ∑ i ∈ t, (fdiff b)^[m] (F i) s := by
  induction t using Finset.induction_on with
  | empty =>
    intro s
    simp only [Finset.sum_empty]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have h0 : fdiff b (fun _ => (0 : ℤ)) = fun _ => 0 := by ext x; simp [fdiff]
      rw [h0, ih]
  | @insert a t ha ih =>
    intro s
    have hfun : (fun x => ∑ i ∈ insert a t, F i x) =
        fun x => F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, fdiff_iter_add, Finset.sum_insert ha, ih]

private theorem fdiff_iter_const (b m : ℕ) (c : ℤ) (hm : 1 ≤ m) :
    ∀ s, (fdiff b)^[m] (fun _ => c) s = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro s; dsimp [fdiff]; ring
  | succ m hm ih =>
    intro s
    rw [Function.iterate_succ_apply']
    have hfun : (fdiff b)^[m] (fun _ => c) = fun _ => 0 := by ext x; exact ih x
    rw [hfun]
    simp [fdiff]

private theorem K_binom_int_diff_add (m c b x : ℕ) :
    K_binom_int (m + 1) (x + c + b) - K_binom_int (m + 1) (x + c) =
      ∑ j ∈ Finset.range b, K_binom_int m (x + (c + 1 + j)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ← ih, show x + c + (b + 1) = x + c + b + 1 by omega,
      K_binom_int_pascal, show x + (c + 1 + b) = x + c + b + 1 by omega]
    ring

private theorem fdiff_iter_K_binom_eq (b m : ℕ) :
    ∀ c s, (fdiff b)^[m] (fun x => K_binom_int m (x + c)) s = (b : ℤ) ^ m := by
  induction m with
  | zero =>
    intro c s
    rfl
  | succ m ih =>
    intro c s
    rw [Function.iterate_succ_apply]
    have hfun : fdiff b (fun x => K_binom_int (m + 1) (x + c)) =
        fun x => ∑ j ∈ Finset.range b, K_binom_int m (x + (c + 1 + j)) := by
      ext x
      dsimp [fdiff]
      rw [show x + b + c = x + c + b by omega]
      exact K_binom_int_diff_add m c b x
    rw [hfun, fdiff_iter_sum]
    simp_rw [ih _ s]
    simp [pow_succ']

private theorem fdiff_iter_K_binom_lt_zero (b m q : ℕ) (hq : q < m) :
    ∀ c s, (fdiff b)^[m] (fun x => K_binom_int q (x + c)) s = 0 := by
  intro c s
  have hm : m = (m - q) + q := by omega
  rw [hm, Function.iterate_add_apply]
  have hinner : (fdiff b)^[q] (fun x => K_binom_int q (x + c)) = fun _ => (b : ℤ) ^ q := by
    ext x; exact fdiff_iter_K_binom_eq b q c x
  rw [hinner]
  exact fdiff_iter_const b (m - q) _ (by omega) s

private theorem fdiff_iter_abs_le (b m : ℕ) (f : ℕ → ℤ) :
    ∀ s, |(fdiff b)^[m] f s| ≤
      ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℤ) * |f (s + i * b)| := by
  induction m with
  | zero =>
    intro s
    simp
  | succ m ih =>
    intro s
    rw [Function.iterate_succ_apply']
    dsimp [fdiff]
    have htri : |(fdiff b)^[m] f (s + b) - (fdiff b)^[m] f s| ≤
        |(fdiff b)^[m] f (s + b)| + |(fdiff b)^[m] f s| := abs_sub _ _
    have h1 := ih (s + b)
    have h2 := ih s
    have hshift :
        ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℤ) * |f (s + b + i * b)| =
          ∑ j ∈ Finset.Ico 1 (m + 2), (Nat.choose m (j - 1) : ℤ) * |f (s + j * b)| := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        dsimp only
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h
        dsimp only at h
        omega
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only
        omega
      · intro i _
        rw [Nat.add_sub_cancel, show s + b + i * b = s + (i + 1) * b by ring]
    have hsplit1 :
        ∑ j ∈ Finset.Ico 1 (m + 2), (Nat.choose m (j - 1) : ℤ) * |f (s + j * b)| =
          ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose m (j - 1) : ℤ) * |f (s + j * b)| +
            (Nat.choose m m : ℤ) * |f (s + (m + 1) * b)| := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
    have hsplit2 :
        ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℤ) * |f (s + i * b)| =
          (Nat.choose m 0 : ℤ) * |f (s + 0 * b)| +
            ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose m j : ℤ) * |f (s + j * b)| := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
    have hsplit_tgt :
        ∑ i ∈ Finset.range (m + 2), (Nat.choose (m + 1) i : ℤ) * |f (s + i * b)| =
          (Nat.choose m 0 : ℤ) * |f (s + 0 * b)| +
            ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) j : ℤ) * |f (s + j * b)| +
            (Nat.choose m m : ℤ) * |f (s + (m + 1) * b)| := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_succ_top (by omega : 0 ≤ m + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
      simp only [Nat.choose_zero_right, Nat.choose_self]
    have hmid :
        ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose m (j - 1) : ℤ) * |f (s + j * b)| +
            ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose m j : ℤ) * |f (s + j * b)| =
          ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (m + 1) j : ℤ) * |f (s + j * b)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hpas : Nat.choose (m + 1) j = Nat.choose m (j - 1) + Nat.choose m j := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
        rw [Nat.choose_succ_succ, Nat.succ_sub_one]
      rw [hpas]
      push_cast
      ring
    rw [show m + 1 + 1 = m + 2 by omega]
    linarith [htri, h1, h2, hshift, hsplit1, hsplit2, hsplit_tgt, hmid]

private theorem P_shift_eq_sum_K {D u₁ u_ref s : ℕ} (hu : u₁ ≤ u_ref) (hD : 2 ≤ D) :
    P_shift D u₁ u_ref s =
      ∑ j ∈ Finset.range (u_ref - u₁), K_binom_int (D - 2) (s + (u₁ + 1 + j)) := by
  dsimp [P_shift]
  set ℓ := u_ref - u₁
  have hsum_eq : u₁ + ℓ = u_ref := by omega
  rw [← hsum_eq]
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ← ih, show u₁ + (ℓ + 1) + s = u₁ + ℓ + s + 1 by omega,
      show D - 1 = (D - 2) + 1 by omega, K_binom_int_pascal,
      show s + (u₁ + 1 + ℓ) = u₁ + ℓ + s + 1 by omega]
    ring

private theorem integer_shift_bound {D i₁ u₁ u_ref r₀ s_max t₀ Wbnd : ℕ}
    {P : EntryWord} (hD : 3 ≤ D) (hu : u₁ < u_ref)
    (_hsS : s_max < r₀) (_hb_pos : 1 ≤ (r₀ - s_max) / (D - 1))
    {f_ex : ℕ → ℕ} (hsum_ex : ∑ s ∈ Finset.Icc 1 (r₀ - s_max), f_ex (r₀ - s) ≤ Wbnd)
    (hg_ex : ∀ s ∈ Finset.Icc 1 (r₀ - s_max),
      A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s + (N_binom (D - 2) (t₀ - (r₀ - s)) : ℤ) =
        (f_ex (r₀ - s) : ℤ)) :
    let h := D - 2
    let S := r₀ - s_max
    let b := S / (D - 1)
    let ℓ := u_ref - u₁
    (ℓ : ℤ) * (b : ℤ) ^ (h + 1) ≤
      (2 : ℤ) ^ h * ((Wbnd : ℤ) + (b : ℤ) * (N_binom h t₀ : ℤ)) := by
  intro h S b ℓ
  have hh : 1 ≤ h := by omega
  let g : ℕ → ℤ := fun s => A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s
  have hA_zero : ∀ s, (fdiff b)^[h] (fun x => A_sum D P i₁ u_ref x) s = 0 := by
    intro s
    dsimp [A_sum]
    rw [fdiff_iter_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [fdiff_iter_smul]
    have hlt := fdiff_iter_K_binom_lt_zero b h (D - j) (by omega) 0 s
    simp only [add_zero] at hlt
    rw [hlt, mul_zero]
  have hP_eq : ∀ s, (fdiff b)^[h] (P_shift D u₁ u_ref) s = (ℓ : ℤ) * (b : ℤ) ^ h := by
    intro s
    have hfun : P_shift D u₁ u_ref =
        fun x => ∑ j ∈ Finset.range ℓ, K_binom_int h (x + (u₁ + 1 + j)) := by
      ext x; exact P_shift_eq_sum_K hu.le (by omega)
    rw [hfun, fdiff_iter_sum]
    simp_rw [fdiff_iter_K_binom_eq b h _ s]
    simp [h]
  have hfg : ∀ s, (fdiff b)^[h] (fun x => -g x) s = (ℓ : ℤ) * (b : ℤ) ^ h := by
    intro s
    have hfun : (fun x => -g x) = fun x => P_shift D u₁ u_ref x - A_sum D P i₁ u_ref x := by
      ext x; dsimp [g]; ring
    rw [hfun, fdiff_iter_sub, hP_eq s, hA_zero s, sub_zero]
  have hb_mul : (h + 1) * b ≤ S := by
    rw [show h + 1 = D - 1 by omega]
    exact Nat.mul_div_le S (D - 1)
  have hg_abs : ∀ x ∈ Finset.Icc 1 S,
      |g x| ≤ (f_ex (r₀ - x) : ℤ) + (N_binom h t₀ : ℤ) := by
    intro x hx
    have hgx := hg_ex x hx
    have ht_le : (N_binom h (t₀ - (r₀ - x)) : ℤ) ≤ (N_binom h t₀ : ℤ) := by
      exact_mod_cast N_binom_mono h (Nat.sub_le t₀ _)
    have ht_nn : (0 : ℤ) ≤ (N_binom h (t₀ - (r₀ - x)) : ℤ) := Int.natCast_nonneg _
    have hf_nn : (0 : ℤ) ≤ (f_ex (r₀ - x) : ℤ) := Int.natCast_nonneg _
    have hg_eq : g x = (f_ex (r₀ - x) : ℤ) - (N_binom h (t₀ - (r₀ - x)) : ℤ) := by
      dsimp [g]; linarith [hgx]
    rw [hg_eq, abs_le]
    constructor <;> linarith
  have hsum_i : ∀ i ∈ Finset.range (h + 1),
      ∑ s ∈ Finset.Icc 1 b, |g (s + i * b)| ≤ (Wbnd : ℤ) + (b : ℤ) * (N_binom h t₀ : ℤ) := by
    intro i hi
    have hi_le : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmem_S : ∀ s ∈ Finset.Icc 1 b, s + i * b ∈ Finset.Icc 1 S := by
      intro s hs
      have hsm := Finset.mem_Icc.mp hs
      have hup : s + i * b ≤ (h + 1) * b := by nlinarith
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hup hb_mul⟩
    have h1 : ∑ s ∈ Finset.Icc 1 b, |g (s + i * b)| ≤
        ∑ s ∈ Finset.Icc 1 b, ((f_ex (r₀ - (s + i * b)) : ℤ) + (N_binom h t₀ : ℤ)) :=
      Finset.sum_le_sum fun s hs => hg_abs _ (hmem_S s hs)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      Nat.add_sub_cancel] at h1
    have hsub_inj :
        ∑ s ∈ Finset.Icc 1 b, f_ex (r₀ - (s + i * b)) ≤
          ∑ x ∈ Finset.Icc 1 S, f_ex (r₀ - x) := by
      have himg : (Finset.Icc 1 b).image (fun s => s + i * b) ⊆ Finset.Icc 1 S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        exact hmem_S s hs
      have hinj : ∑ s ∈ Finset.Icc 1 b, f_ex (r₀ - (s + i * b)) =
          ∑ x ∈ (Finset.Icc 1 b).image (fun s => s + i * b), f_ex (r₀ - x) := by
        rw [Finset.sum_image]
        intro s₁ _ s₂ _ heq
        dsimp only at heq
        exact Nat.add_right_cancel heq
      rw [hinj]
      exact Finset.sum_le_sum_of_subset himg
    have hsum_z : ∑ s ∈ Finset.Icc 1 b, (f_ex (r₀ - (s + i * b)) : ℤ) ≤ (Wbnd : ℤ) := by
      have hcast : ∑ s ∈ Finset.Icc 1 b, (f_ex (r₀ - (s + i * b)) : ℤ) =
          ((∑ s ∈ Finset.Icc 1 b, f_ex (r₀ - (s + i * b)) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast]
      exact_mod_cast le_trans hsub_inj hsum_ex
    linarith [h1, hsum_z]
  have hsum_s : (ℓ : ℤ) * (b : ℤ) ^ (h + 1) =
      ∑ s ∈ Finset.Icc 1 b, (fdiff b)^[h] (fun x => -g x) s := by
    simp_rw [hfg]
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have hbound :
      ∑ s ∈ Finset.Icc 1 b, (fdiff b)^[h] (fun x => -g x) s ≤
        ∑ s ∈ Finset.Icc 1 b, ∑ i ∈ Finset.range (h + 1),
          (Nat.choose h i : ℤ) * |g (s + i * b)| := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hneg : (fdiff b)^[h] (fun x => -g x) s = -((fdiff b)^[h] g s) := by
      have hfun : (fun x => -g x) = fun x => (-1 : ℤ) * g x := by ext x; ring
      rw [hfun, fdiff_iter_smul]
      ring
    rw [hneg]
    exact le_trans (neg_le_abs _) (fdiff_iter_abs_le b h g s)
  rw [Finset.sum_comm] at hbound
  have hsum_fin :
      ∑ i ∈ Finset.range (h + 1), ∑ s ∈ Finset.Icc 1 b,
          (Nat.choose h i : ℤ) * |g (s + i * b)| ≤
        ∑ i ∈ Finset.range (h + 1),
          (Nat.choose h i : ℤ) * ((Wbnd : ℤ) + (b : ℤ) * (N_binom h t₀ : ℤ)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum_i i hi) (Int.natCast_nonneg _)
  rw [← Finset.sum_mul] at hsum_fin
  have htwo : ∑ i ∈ Finset.range (h + 1), (Nat.choose h i : ℤ) = (2 : ℤ) ^ h := by
    exact_mod_cast Nat.sum_range_choose h
  rw [htwo] at hsum_fin
  linarith [hsum_s, hbound, hsum_fin]

private theorem icc_shift_sum (h t₀ s_max r₀ S : ℕ) (hh : 1 ≤ h)
    (htS : t₀ - s_max ≤ S) (hSr : S + s_max = r₀) (hs_le : s_max ≤ t₀) :
    ∑ j ∈ Finset.Icc 1 (t₀ - s_max), N_binom h j =
      ∑ s ∈ Finset.Icc 1 S, N_binom h (t₀ - (r₀ - s)) := by
  have hsplit : ∑ s ∈ Finset.Icc 1 S, N_binom h (t₀ - (r₀ - s)) =
      ∑ s ∈ (Finset.Icc 1 (t₀ - s_max)).image (fun j => S - (t₀ - s_max - j)),
        N_binom h (t₀ - (r₀ - s)) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
      have hjm := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro s hs hnot
      have hsm := Finset.mem_Icc.mp hs
      have hzero : t₀ - (r₀ - s) = 0 := by
        by_contra hnz
        have hle : t₀ - (r₀ - s) ≤ t₀ - s_max := by omega
        apply hnot
        refine Finset.mem_image.mpr ⟨t₀ - (r₀ - s), Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
        omega
      rw [hzero]
      cases hh' : h with | zero => omega | succ _ => simp
  rw [hsplit, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjm := Finset.mem_Icc.mp hj
    congr 1; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₁)
    have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₂)
    dsimp only at heq
    omega

private theorem twoTerm_lower_core_ineq {D i₁ k₀ t₀ s_max u₁ u_ref S ℓ wordDef : ℕ}
    {P : EntryWord} (hD3 : 3 ≤ D)
    (hS_pos : 1 ≤ S) (hSu_eq : S + u₁ = k₀ - s_max)
    (hu_cmp : u₁ < u_ref) (hℓ_eq : ℓ = u_ref - u₁)
    (ha_ge3 : ∀ j, 3 ≤ j → j ≤ D → 0 ≤ asymp_d P i₁ u_ref j)
    (hA_S_ge : P_shift D u₁ u_ref S - (N_binom (D - 2) t₀ : ℤ) ≤ A_sum D P i₁ u_ref S)
    (hsum_ex_all : ∑ s ∈ Finset.Icc 1 S, A_sum D P i₁ u_ref s -
      ∑ s ∈ Finset.Icc 1 S, P_shift D u₁ u_ref s + (N_binom (D - 1) (t₀ - s_max) : ℤ) ≤
      (wordDef : ℤ)) :
    (S : ℤ) * ((ℓ : ℤ) * (N_binom (D - 2) (k₀ - s_max) : ℤ) - (N_binom (D - 2) t₀ : ℤ)) -
        ((D - 2 : ℕ) : ℤ) * (ℓ : ℤ) * (N_binom (D - 1) (k₀ - s_max + ℓ) : ℤ) +
        ((D - 2 : ℕ) : ℤ) * (N_binom (D - 1) (t₀ - s_max) : ℤ) ≤
      ((D - 2 : ℕ) : ℤ) * (wordDef : ℤ) := by
  let h := D - 2
  let v := D - 1
  have hh1 : 1 ≤ h := Nat.le_sub_of_add_le hD3
  have hv1 : 1 ≤ v := Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3)
  have hD2 : 2 ≤ D := le_trans (by decide : 2 ≤ 3) hD3
  have hv_eq : h + 1 = v := by
    dsimp only [v, h]
    calc D - 2 + 1 = D - 1 - 1 + 1 := by rw [← Nat.sub_sub D 1 1]
      _ = D - 1 := Nat.sub_add_cancel hv1
  have hP_S_ge : (ℓ : ℤ) * (N_binom h (k₀ - s_max) : ℤ) ≤ P_shift D u₁ u_ref S := by
    rw [P_shift_eq_sum_K hu_cmp.le hD2, ← hℓ_eq]
    have hterm_ge : ∀ j ∈ Finset.range ℓ,
        (N_binom h (k₀ - s_max) : ℤ) ≤ K_binom_int h (S + (u₁ + 1 + j)) := by
      intro j _
      rw [← K_binom_cast_eq]
      have hK_eq : K_binom h (k₀ - s_max) = N_binom h (k₀ - s_max) := by
        cases hh' : h with
        | zero => exact absurd hh' (Nat.ne_of_gt hh1)
        | succ _ => rfl
      rw [← hK_eq]
      have hle_j : k₀ - s_max ≤ S + (u₁ + 1 + j) := by
        calc k₀ - s_max = S + u₁ := hSu_eq.symm
          _ ≤ S + (u₁ + (1 + j)) := Nat.add_le_add_left (Nat.le_add_right u₁ _) S
          _ = S + (u₁ + 1 + j) := by rw [add_assoc u₁ 1 j]
      exact_mod_cast K_binom_mono h hle_j
    have hsum := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hP_sum_le : ∑ s ∈ Finset.Icc 1 S, P_shift D u₁ u_ref s ≤
      (ℓ : ℤ) * (N_binom v (k₀ - s_max + ℓ) : ℤ) := by
    have hfun : ∀ s, P_shift D u₁ u_ref s =
        ∑ j ∈ Finset.range ℓ, K_binom_int h (s + (u₁ + 1 + j)) := fun s => by
      rw [P_shift_eq_sum_K hu_cmp.le hD2, ← hℓ_eq]
    simp_rw [hfun]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range ℓ,
        ∑ s ∈ Finset.Icc 1 S, K_binom_int h (s + (u₁ + 1 + j)) ≤
          (N_binom v (k₀ - s_max + ℓ) : ℤ) := by
      intro j hj
      have hj_lt : j < ℓ := Finset.mem_range.mp hj
      have hle_tot : ∑ s ∈ Finset.Icc 1 S, K_binom_int h (s + (u₁ + 1 + j)) ≤
          ∑ x ∈ Finset.Icc 1 (k₀ - s_max + ℓ), K_binom_int h x := by
        have hinj : ∑ s ∈ Finset.Icc 1 S, K_binom_int h (s + (u₁ + 1 + j)) =
            ∑ x ∈ (Finset.Icc 1 S).image (fun s => s + (u₁ + 1 + j)), K_binom_int h x := by
          rw [Finset.sum_image]
          intro s₁ _ s₂ _ heq
          dsimp only at heq
          exact Nat.add_right_cancel heq
        have hsub : (Finset.Icc 1 S).image (fun s => s + (u₁ + 1 + j)) ⊆
            Finset.Icc 1 (k₀ - s_max + ℓ) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
          have hsm := Finset.mem_Icc.mp hs
          have h1x : 1 ≤ s + (u₁ + 1 + j) :=
            Nat.le_trans hsm.1 (Nat.le_add_right s _)
          have h2x : s + (u₁ + 1 + j) ≤ k₀ - s_max + ℓ := by
            have hj1 : 1 + j ≤ ℓ := by rw [add_comm]; exact hj_lt
            have hstep : s + (u₁ + 1 + j) ≤ (S + u₁) + ℓ := by
              calc s + (u₁ + 1 + j) = s + (u₁ + (1 + j)) := by rw [add_assoc u₁ 1 j]
                _ ≤ S + (u₁ + ℓ) := Nat.add_le_add hsm.2 (Nat.add_le_add_left hj1 u₁)
                _ = (S + u₁) + ℓ := (add_assoc S u₁ ℓ).symm
            rwa [hSu_eq] at hstep
          exact Finset.mem_Icc.mpr ⟨h1x, h2x⟩
        rw [hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => K_binom_int_nonneg h x
      rw [K_binom_int_sum_Icc, ← K_binom_cast_eq, hv_eq] at hle_tot
      have hK_eq : K_binom v (k₀ - s_max + ℓ) = N_binom v (k₀ - s_max + ℓ) := by
        cases hv' : v with
        | zero => exact absurd hv' (Nat.ne_of_gt hv1)
        | succ _ => rfl
      rwa [hK_eq] at hle_tot
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hmass := positive_pascal_mass D P i₁ u_ref S hD3 hS_pos ha_ge3
  have hh_nn : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg h
  have hmul_h := mul_le_mul_of_nonneg_left hsum_ex_all hh_nn
  have hS_nn : (0 : ℤ) ≤ (S : ℤ) := Int.natCast_nonneg S
  have hAS_lb : (ℓ : ℤ) * (N_binom h (k₀ - s_max) : ℤ) - (N_binom h t₀ : ℤ) ≤
      A_sum D P i₁ u_ref S := by
    linarith only [hP_S_ge, hA_S_ge]
  have hS_mul := mul_le_mul_of_nonneg_left hAS_lb hS_nn
  have hh_P : (h : ℤ) * ∑ s ∈ Finset.Icc 1 S, P_shift D u₁ u_ref s ≤
      (h : ℤ) * ((ℓ : ℤ) * (N_binom v (k₀ - s_max + ℓ) : ℤ)) :=
    mul_le_mul_of_nonneg_left hP_sum_le hh_nn
  linarith only [hmass, hmul_h, hS_mul, hh_P]

private theorem twoTerm_lower_core {D n k₀ t₀ q s_max Wbnd : ℕ}
    (hD3 : 3 ≤ D) (hn : D + 2 ≤ n) (hkD : D + 1 ≤ k₀) (hk_le : k₀ ≤ n - 1)
    (hq : 1 ≤ q) (htk : t₀ + 2 * q + 1 ≤ k₀) (hs_le : s_max ≤ t₀)
    (hb_pos : 1 ≤ (k₀ - 2 * q - s_max) / (D - 1))
    (hguard_q : (D - 1).factorial * (Wbnd / q) < q ^ (D - 1))
    (hbeat : N_binom (D - 2) t₀ + (n / q + D + 3) ^ (D - 1) * (Wbnd / q) <
      N_binom (D - 1) (s_max + 1))
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = twoTermTarget D n k₀ t₀)
    (hW : wordDeficit D w ≤ Wbnd) :
    ∃ r₀ ℓ : ℕ, k₀ - 2 * q ≤ r₀ ∧ r₀ ≤ k₀ - q ∧
      ((N_binom (D - 1) (t₀ - s_max) ≤ wordDeficit D w) ∨
        ((if k₀ = n - 1 then ℓ = 1 else
            1 ≤ ℓ ∧ (ℓ : ℤ) * (((r₀ - s_max) / (D - 1) : ℕ) : ℤ) ^ (D - 1) ≤
              (2 : ℤ) ^ (D - 2) *
                ((Wbnd : ℤ) + (((r₀ - s_max) / (D - 1) : ℕ) : ℤ) *
                  (N_binom (D - 2) t₀ : ℤ))) ∧
          ((r₀ - s_max : ℕ) : ℤ) *
              ((ℓ : ℤ) * (N_binom (D - 2) (k₀ - s_max) : ℤ) - (N_binom (D - 2) t₀ : ℤ)) -
            ((D - 2 : ℕ) : ℤ) * (ℓ : ℤ) * (N_binom (D - 1) (k₀ - s_max + ℓ) : ℤ) +
            ((D - 2 : ℕ) : ℤ) * (N_binom (D - 1) (t₀ - s_max) : ℤ) ≤
          ((D - 2 : ℕ) : ℤ) * (wordDeficit D w : ℤ))) := by
  let h := D - 2
  let v := D - 1
  have halign := aligned_twoTerm_excess_le hD3 (by omega : k₀ + 1 ≤ n) (by omega : t₀ ≤ k₀) hw hx
  set m := w.length
  have hm_ge : n ≤ m := halign.1
  let lo := k₀ - 2 * q
  let hi := k₀ - q
  let f_ex : ℕ → ℕ := fun r =>
    evalFun (w.take (m - r)) D - twoTermTarget D (n - r) (k₀ - r) (t₀ - r)
  have hf_sum_all : ∑ r ∈ Finset.range n, f_ex r ≤ wordDeficit D w :=
    le_trans (Nat.le_add_left _ _) halign.2.2
  have hf_sum_Icc : ∑ r ∈ Finset.Icc lo hi, f_ex r ≤ Wbnd := by
    have hsub : Finset.Icc lo hi ⊆ Finset.range n := fun r hr => by
      have hrm := Finset.mem_Icc.mp hr
      exact Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.sum_le_sum_of_subset hsub) (le_trans hf_sum_all hW)
  have hex_r0 : ∃ r₀ ∈ Finset.Icc lo hi, f_ex r₀ ≤ Wbnd / q := by
    by_contra hnone
    push_neg at hnone
    have hcard : q ≤ (Finset.Icc lo hi).card := by
      rw [Nat.card_Icc]
      dsimp [lo, hi]
      omega
    have hsum_gt : Wbnd < ∑ r ∈ Finset.Icc lo hi, f_ex r := by
      have h1 : (Finset.Icc lo hi).card * (Wbnd / q + 1) ≤ ∑ r ∈ Finset.Icc lo hi, f_ex r := by
        calc (Finset.Icc lo hi).card * (Wbnd / q + 1)
            = ∑ _r ∈ Finset.Icc lo hi, (Wbnd / q + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ r ∈ Finset.Icc lo hi, f_ex r :=
              Finset.sum_le_sum fun r hr => hnone r hr
      have h2 : Wbnd < q * (Wbnd / q + 1) := by
        have hdm := Nat.div_add_mod Wbnd q
        have hml := Nat.mod_lt Wbnd (by omega : 0 < q)
        nlinarith
      have h3 : q * (Wbnd / q + 1) ≤ (Finset.Icc lo hi).card * (Wbnd / q + 1) :=
        Nat.mul_le_mul_right _ hcard
      omega
    omega
  obtain ⟨r₀, hr₀_mem, hr₀_ex⟩ := hex_r0
  have hr₀_range := Finset.mem_Icc.mp hr₀_mem
  have hr₀_lo : lo ≤ r₀ := hr₀_range.1
  have hr₀_hi : r₀ ≤ hi := hr₀_range.2
  set i₁ := n - r₀
  set u₁ := k₀ - r₀
  set P := w.take (m - r₀)
  have hu₁_ge : q ≤ u₁ := by dsimp [u₁, hi] at *; omega
  have hu₁_le : u₁ ≤ i₁ := by dsimp [u₁, i₁]; omega
  have hi₁_eq : i₁ + r₀ = n := by dsimp [i₁]; omega
  have hu₁_eq : u₁ + r₀ = k₀ := by dsimp [u₁]; omega
  have hP_val : ValidWord D P := validWord_take hw (by omega : 1 ≤ m - r₀)
  have hP_top : evalFun P D ≤ X_buf_nat i₁ u₁ D + (Wbnd / q) := by
    have hf : evalFun P D - twoTermTarget D i₁ u₁ (t₀ - r₀) ≤ Wbnd / q := hr₀_ex
    have htwo_le : twoTermTarget D i₁ u₁ (t₀ - r₀) ≤ X_buf_nat i₁ u₁ D := by
      dsimp [twoTermTarget, X_buf_nat]; exact Nat.sub_le _ _
    have hsub : evalFun P D - X_buf_nat i₁ u₁ D ≤ Wbnd / q :=
      le_trans (Nat.sub_le_sub_left htwo_le _) hf
    have hle := Nat.sub_le_iff_le_add.mp hsub
    rw [add_comm] at hle
    exact hle
  have hguard_u₁ : (D - 1).factorial * (Wbnd / q) < u₁ ^ (D - 1) :=
    lt_of_lt_of_le hguard_q (Nat.pow_le_pow_left hu₁_ge _)
  set M := n / q + D + 2
  have hSM : r₀ + D ≤ M * u₁ := by
    have hn_le : n ≤ (n / q + 1) * q := by
      have hdm := Nat.div_add_mod n q
      have hml := Nat.mod_lt n (by omega : 0 < q)
      linarith
    have hrD : r₀ + D ≤ n + D := by
      clear hk_le htk hs_le hb_pos hguard_q hbeat hw hx hW halign hf_sum_all hf_sum_Icc
        hr₀_ex hP_val hP_top hguard_u₁
      omega
    have hM1 : n + D ≤ M * q := by
      calc n + D ≤ (n / q + 1) * q + D * q := Nat.add_le_add hn_le (Nat.le_mul_of_pos_right D hq)
        _ = (n / q + D + 1) * q := by ring
        _ ≤ M * q := Nat.mul_le_mul_right q (by dsimp [M]; omega)
    exact le_trans hrD (le_trans hM1 (Nat.mul_le_mul_left M hu₁_ge))
  have hnegQ := neg_Q_tail_upper hD3 (by omega : 1 ≤ u₁) hu₁_le hP_val hP_top hguard_u₁ hSM
  have hev_rep_le : evalFun (P ++ List.replicate r₀ 1) D ≤
      N_binom D n - N_binom (D - 1) k₀ + (M + 1) ^ (D - 1) * (Wbnd / q) := by
    have hX_cast := X_buf_nat_cast_eq (i := n) (u := k₀) (j := D) (by omega) (by omega)
      (by omega : k₀ ≤ n)
    have hQ_z : (evalFun (P ++ List.replicate r₀ 1) D : ℤ) - (X_buf_nat n k₀ D : ℤ) =
        -Q_asymp D P i₁ u₁ r₀ := by
      dsimp [Q_asymp]
      rw [hi₁_eq, hu₁_eq, hX_cast]
      ring
    have hle_z : (evalFun (P ++ List.replicate r₀ 1) D : ℤ) ≤
        (X_buf_nat n k₀ D : ℤ) + (((M + 1) ^ (D - 1) * (Wbnd / q) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      linarith [hQ_z, hnegQ]
    have hle_nat : evalFun (P ++ List.replicate r₀ 1) D ≤
        X_buf_nat n k₀ D + (M + 1) ^ (D - 1) * (Wbnd / q) := by
      exact_mod_cast hle_z
    simpa [X_buf_nat] using hle_nat
  have hsuf_mem : ∀ g ∈ w.drop (m - r₀), 1 ≤ g := fun g hg =>
    (hw.2 g (List.mem_of_mem_drop hg)).1
  have hsuf_len : (w.drop (m - r₀)).length = r₀ := by
    rw [List.length_drop]; omega
  have hw_split : P ++ w.drop (m - r₀) = w := List.take_append_drop (m - r₀) w
  have hwD_eval : evalFun (P ++ w.drop (m - r₀)) D = twoTermTarget D n k₀ t₀ := by
    rw [hw_split, ← hD_eq_evalFun (by omega : 1 ≤ D), hx]
  have hs_lo : s_max + 1 ≤ r₀ := by dsimp [lo] at hr₀_lo; omega
  have hbeat' : N_binom (D - 2) t₀ + (M + 1) ^ (D - 1) * (Wbnd / q) < N_binom (D - 1) r₀ := by
    have hmono := N_binom_mono (D - 1) hs_lo
    have hMeq : M + 1 = n / q + D + 3 := rfl
    rw [hMeq]
    exact lt_of_lt_of_le hbeat hmono
  have hH1 : evalFun P 1 = i₁ - 1 :=
    aligned_H1_exact hD3 (by omega : 1 ≤ u₁) hu₁_le hi₁_eq hu₁_eq (by omega : k₀ + 1 ≤ n)
      (by omega : t₀ ≤ k₀) hP_val hsuf_mem hsuf_len hwD_eval hP_top hguard_u₁ hSM hbeat'
  have hsuf_ones := suffix_non_one_lower hD3 hw hx hm_ge (by omega : i₁ ≤ n)
    (by omega : 1 ≤ m - n + i₁) (by
      have hm_eq : m - n + i₁ = m - r₀ := by omega
      have hn_eq : n - i₁ = r₀ := by omega
      rw [hm_eq, hn_eq]
      exact hev_rep_le)
    (by omega : 1 ≤ s_max + 1)
    (by
      have hMeq : M + 1 = n / q + D + 3 := rfl
      rwa [← hMeq] at hbeat)
  set S := r₀ - s_max
  have hS_pos : 1 ≤ S := by omega
  have htake_eq : ∀ s, s ≤ S → w.take (m - (r₀ - s)) = P ++ List.replicate s 1 := by
    intro s hs
    refine List.ext_getElem ?_ fun idx hidx1 hidx2 => ?_
    · simp only [List.length_take, List.length_append, List.length_replicate, P]
      omega
    · simp only [List.length_take] at hidx1
      rw [List.getElem_take]
      by_cases hleft : idx < m - r₀
      · have heq : P[idx]'(by simp [P]; omega) = w[idx]'(by omega) := List.getElem_take
        rw [List.getElem_append_left (by simp [P]; omega), heq]
      · have hidx_range : m - r₀ ≤ idx ∧ idx < m - (r₀ - s) := by omega
        rw [List.getElem_append_right (by simp [P]; omega)]
        simp only [List.getElem_replicate]
        have h1 := hsuf_ones idx (by omega) (by omega) (by omega)
        have hget : w[idx]! = w[idx]'(by omega) := getElem!_pos w idx (by omega)
        rw [hget] at h1
        exact h1
  obtain ⟨hu_ref_ge, hu_ref_le, ha1, ha2, ha_ge⟩ :=
    H2_reference_min hD3 (by omega : 1 ≤ u₁) hu₁_le hP_val hP_top hguard_u₁ hH1
  set w_two := evalFun P 2 - N_binom 2 (i₁ - 1)
  set u_ref := i₁ - w_two
  have hexp : ∀ s, (evalFun (P ++ List.replicate s 1) D : ℤ) - X_buf_int (i₁ + s) (u₁ + s) D =
      A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s :=
    fun s => positive_pascal_expansion D P i₁ u₁ u_ref s hD3 ha1 ha2
  have ha_ge3 : ∀ j, 3 ≤ j → j ≤ D → 0 ≤ asymp_d P i₁ u_ref j :=
    fun j hj => ha_ge j (by omega)
  have hf_ex_eq : ∀ s ∈ Finset.Icc 1 S,
      A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s + (N_binom h (t₀ - (r₀ - s)) : ℤ) =
        (f_ex (r₀ - s) : ℤ) := by
    intro s hs
    have hs_mem := Finset.mem_Icc.mp hs
    have hsS : s ≤ S := hs_mem.2
    have hr_le : r₀ - s ≤ n := by omega
    have h2_le := halign.2.1 (r₀ - s) hr_le
    rw [htake_eq s hsS, show n - (r₀ - s) = i₁ + s by omega,
      show k₀ - (r₀ - s) = u₁ + s by omega] at h2_le
    have hf_def : f_ex (r₀ - s) = evalFun (P ++ List.replicate s 1) D -
        twoTermTarget D (i₁ + s) (u₁ + s) (t₀ - (r₀ - s)) := by
      dsimp [f_ex]
      rw [htake_eq s hsS, show n - (r₀ - s) = i₁ + s by omega,
        show k₀ - (r₀ - s) = u₁ + s by omega]
    have hX_cast := X_buf_nat_cast_eq (i := i₁ + s) (u := u₁ + s) (j := D) (by omega)
      (by omega) (by omega : u₁ + s ≤ i₁ + s)
    have htwo_z : (twoTermTarget D (i₁ + s) (u₁ + s) (t₀ - (r₀ - s)) : ℤ) =
        X_buf_int (i₁ + s) (u₁ + s) D - (N_binom h (t₀ - (r₀ - s)) : ℤ) := by
      rw [← hX_cast]
      have htk_s : t₀ - (r₀ - s) ≤ u₁ + s := by omega
      have h1 := N_binom_mono h htk_s
      have hp := N_binom_pascal (j := h) (n := u₁ + s + 1) (by omega) (by omega)
      rw [show h + 1 = D - 1 by omega, Nat.add_sub_cancel] at hp
      have h2 : N_binom (D - 1) (u₁ + s + 1) ≤ N_binom (D - 1) (i₁ + s) := by
        have hu_lt_i : u₁ + s + 1 ≤ i₁ + s := by
          clear halign hf_sum_all hf_sum_Icc hP_val hP_top hnegQ hev_rep_le hsuf_ones htake_eq
            hexp h2_le hf_def h1 htk hs_le hb_pos hguard_q hbeat
          omega
        exact N_binom_mono (D - 1) hu_lt_i
      have h3 : N_binom (D - 1) (i₁ + s) ≤ N_binom D (i₁ + s) := by
        have h1_is : 1 ≤ i₁ + s := by
          clear halign hf_sum_all hf_sum_Icc hP_val hP_top hnegQ hev_rep_le hsuf_ones htake_eq
            hexp h2_le hf_def h1 h2 htk hs_le hb_pos hguard_q hbeat
          omega
        have hp2 := N_binom_pascal (j := D - 1) (n := i₁ + s) (by omega) h1_is
        rw [show D - 1 + 1 = D by omega] at hp2
        omega
      have h1m : N_binom h (u₁ + s) ≤ N_binom h (u₁ + s + 1) := N_binom_mono h (Nat.le_succ _)
      have hle_a : N_binom h (t₀ - (r₀ - s)) ≤ N_binom D (i₁ + s) - N_binom (D - 1) (u₁ + s) := by
        clear halign hf_sum_all hf_sum_Icc hP_val hP_top hnegQ hev_rep_le hsuf_ones htake_eq hexp
          h2_le hf_def hX_cast htk hs_le hb_pos hguard_q hbeat
        omega
      have hle_b : N_binom (D - 1) (u₁ + s) ≤ N_binom D (i₁ + s) := by
        clear halign hf_sum_all hf_sum_Icc hP_val hP_top hnegQ hev_rep_le hsuf_ones htake_eq hexp
          h2_le hf_def hX_cast htk hs_le hb_pos hguard_q hbeat
        omega
      rw [twoTermTarget, X_buf_nat, show D - 2 = h from rfl, Nat.cast_sub hle_a,
        Nat.cast_sub hle_b]
    have hf_z : (f_ex (r₀ - s) : ℤ) =
        (evalFun (P ++ List.replicate s 1) D : ℤ) -
          (twoTermTarget D (i₁ + s) (u₁ + s) (t₀ - (r₀ - s)) : ℤ) := by
      rw [hf_def]
      exact_mod_cast Int.ofNat_sub h2_le
    rw [hf_z, htwo_z, ← hexp s]
    dsimp [h]
    ring
  have hsum_IccS : ∑ s ∈ Finset.Icc 1 S, f_ex (r₀ - s) ≤ wordDeficit D w := by
    have hinj : ∑ s ∈ Finset.Icc 1 S, f_ex (r₀ - s) =
        ∑ r ∈ (Finset.Icc 1 S).image (fun s => r₀ - s), f_ex r := by
      rw [Finset.sum_image]
      intro s₁ hs₁ s₂ hs₂ heq
      have h₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hs₁)).2
      have h₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hs₂)).2
      dsimp only at heq
      omega
    have hsub : (Finset.Icc 1 S).image (fun s => r₀ - s) ⊆ Finset.range n := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
      have hs1 := (Finset.mem_Icc.mp hs).1
      exact Finset.mem_range.mpr (by omega)
    rw [hinj]
    exact le_trans (Finset.sum_le_sum_of_subset hsub) hf_sum_all
  have ht₀_sum : ∑ s ∈ Finset.Icc 1 S, (N_binom h (t₀ - (r₀ - s)) : ℤ) =
      (N_binom v (t₀ - s_max) : ℤ) := by
    clear halign hf_sum_all hf_sum_Icc hP_val hP_top hnegQ hev_rep_le hsuf_ones htake_eq hexp
      hf_ex_eq hsum_IccS hH1 hw hx hW hguard_q hbeat hguard_u₁ hSM hbeat'
    have hSr : S + s_max = r₀ := by
      dsimp [S]
      omega
    have htS : t₀ - s_max ≤ S := by
      dsimp [lo] at hr₀_lo
      omega
    have hh1' : 1 ≤ h := Nat.le_sub_of_add_le hD3
    have hbij := icc_shift_sum h t₀ s_max r₀ S hh1' htS hSr hs_le
    have hK_sum := K_binom_int_sum_Icc h (t₀ - s_max)
    have hK_eq_lhs : ∑ j ∈ Finset.Icc 1 (t₀ - s_max), K_binom_int h j =
        ((∑ j ∈ Finset.Icc 1 (t₀ - s_max), N_binom h j : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← K_binom_cast_eq]
      have : K_binom h j = N_binom h j := by
        cases hh' : h with
        | zero => exact absurd hh' (Nat.ne_of_gt hh1')
        | succ _ => rfl
      rw [this]
    have hK_eq_rhs : (N_binom v (t₀ - s_max) : ℤ) = K_binom_int (h + 1) (t₀ - s_max) := by
      have hv_eq : h + 1 = v := by
        dsimp only [v, h]
        calc D - 2 + 1 = D - 1 - 1 + 1 := by rw [← Nat.sub_sub D 1 1]
          _ = D - 1 := Nat.sub_add_cancel
                (Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3))
      rw [← K_binom_cast_eq, hv_eq]
      have hv1' : 1 ≤ v := Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3)
      have : K_binom v (t₀ - s_max) = N_binom v (t₀ - s_max) := by
        cases hv' : v with
        | zero => exact absurd hv' (Nat.ne_of_gt hv1')
        | succ _ => rfl
      rw [this]
    have hcast : ∑ s ∈ Finset.Icc 1 S, (N_binom h (t₀ - (r₀ - s)) : ℤ) =
        ((∑ s ∈ Finset.Icc 1 S, N_binom h (t₀ - (r₀ - s)) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, ← hbij, hK_eq_rhs, ← hK_sum, hK_eq_lhs]
  by_cases hu_cmp : u_ref ≤ u₁
  · refine ⟨r₀, 0, hr₀_lo, hr₀_hi, Or.inl ?_⟩
    have hsum_z : ∑ s ∈ Finset.Icc 1 S, (f_ex (r₀ - s) : ℤ) ≤ (wordDeficit D w : ℤ) := by
      exact_mod_cast hsum_IccS
    have hP_nonpos : ∀ s, P_shift D u₁ u_ref s ≤ 0 := by
      intro s
      dsimp [P_shift]
      rw [← K_binom_cast_eq, ← K_binom_cast_eq]
      have hK_mono : K_binom (D - 1) (u_ref + s) ≤ K_binom (D - 1) (u₁ + s) :=
        K_binom_mono (D - 1) (by omega)
      exact sub_nonpos.mpr (by exact_mod_cast hK_mono)
    have hterm_ge : ∀ s ∈ Finset.Icc 1 S,
        (N_binom h (t₀ - (r₀ - s)) : ℤ) ≤ (f_ex (r₀ - s) : ℤ) := by
      intro s hs
      have hA_nn := A_sum_nonneg (s := s) ha_ge3
      have hP_le := hP_nonpos s
      have heq := hf_ex_eq s hs
      linarith only [hA_nn, hP_le, heq]
    have hsum_ge : ∑ s ∈ Finset.Icc 1 S, (N_binom h (t₀ - (r₀ - s)) : ℤ) ≤
        ∑ s ∈ Finset.Icc 1 S, (f_ex (r₀ - s) : ℤ) := Finset.sum_le_sum hterm_ge
    rw [ht₀_sum] at hsum_ge
    exact_mod_cast le_trans hsum_ge hsum_z
  · push_neg at hu_cmp
    set ℓ := u_ref - u₁
    refine ⟨r₀, ℓ, hr₀_lo, hr₀_hi, Or.inr ⟨?_, ?_⟩⟩
    · clear halign hf_sum_all hf_sum_Icc hP_val hP_top hnegQ hev_rep_le hsuf_ones htake_eq hexp
        hH1 hguard_q hbeat hguard_u₁ hSM hbeat' hw hx
      split_ifs with hkn_eq
      · have hu1_eq' : u₁ = i₁ - 1 := by
          calc u₁ = k₀ - r₀ := rfl
            _ = n - 1 - r₀ := by rw [hkn_eq]
            _ = n - r₀ - 1 := Nat.sub_right_comm n 1 r₀
            _ = i₁ - 1 := rfl
        have hu_ref_le' : u_ref ≤ u₁ + 1 :=
          le_trans hu_ref_le (by rw [hu1_eq']; exact Nat.le_add_of_sub_le le_rfl)
        have hu_ref_eq : u_ref = u₁ + 1 := le_antisymm hu_ref_le' hu_cmp
        rw [show ℓ = u_ref - u₁ from rfl, hu_ref_eq, Nat.add_sub_cancel_left]
      · refine ⟨Nat.sub_pos_of_lt hu_cmp, ?_⟩
        have hb_pos' : 1 ≤ (r₀ - s_max) / (D - 1) :=
          le_trans hb_pos (Nat.div_le_div_right (Nat.sub_le_sub_right hr₀_lo s_max))
        have hsum_Wbnd : ∑ s ∈ Finset.Icc 1 (r₀ - s_max), f_ex (r₀ - s) ≤ Wbnd :=
          le_trans hsum_IccS hW
        have hsh := integer_shift_bound hD3 hu_cmp hs_lo hb_pos' hsum_Wbnd hf_ex_eq
        dsimp only at hsh
        have hD21 : D - 2 + 1 = D - 1 := by
          calc D - 2 + 1 = D - 1 - 1 + 1 := by rw [← Nat.sub_sub D 1 1]
            _ = D - 1 := Nat.sub_add_cancel
                  (Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3))
        rwa [hD21] at hsh
    · have hS_eq : A_sum D P i₁ u_ref S - P_shift D u₁ u_ref S +
          (N_binom h (t₀ - (r₀ - S)) : ℤ) = (f_ex (r₀ - S) : ℤ) :=
        hf_ex_eq S (Finset.mem_Icc.mpr ⟨hS_pos, le_rfl⟩)
      have hA_S_ge : P_shift D u₁ u_ref S - (N_binom h t₀ : ℤ) ≤ A_sum D P i₁ u_ref S := by
        have h1 : (N_binom h (t₀ - (r₀ - S)) : ℤ) ≤ (N_binom h t₀ : ℤ) := by
          exact_mod_cast N_binom_mono h (Nat.sub_le t₀ _)
        have h2 : (0 : ℤ) ≤ (f_ex (r₀ - S) : ℤ) := Int.natCast_nonneg _
        linarith only [hS_eq, h1, h2]
      have hsum_ex_all : ∑ s ∈ Finset.Icc 1 S, A_sum D P i₁ u_ref s -
          ∑ s ∈ Finset.Icc 1 S, P_shift D u₁ u_ref s + (N_binom v (t₀ - s_max) : ℤ) ≤
          (wordDeficit D w : ℤ) := by
        have h1 : ∑ s ∈ Finset.Icc 1 S, (A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s +
            (N_binom h (t₀ - (r₀ - s)) : ℤ)) ≤ (wordDeficit D w : ℤ) := by
          calc ∑ s ∈ Finset.Icc 1 S, (A_sum D P i₁ u_ref s - P_shift D u₁ u_ref s +
                (N_binom h (t₀ - (r₀ - s)) : ℤ))
              = ∑ s ∈ Finset.Icc 1 S, (f_ex (r₀ - s) : ℤ) := Finset.sum_congr rfl hf_ex_eq
            _ ≤ (wordDeficit D w : ℤ) := by exact_mod_cast hsum_IccS
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ht₀_sum] at h1
        exact h1
      have hsr : s_max ≤ r₀ := le_trans (Nat.le_succ s_max) hs_lo
      have hrk : r₀ ≤ k₀ := le_trans hr₀_hi (Nat.sub_le k₀ q)
      have hSu_eq : S + u₁ = k₀ - s_max := by
        dsimp only [S, u₁]
        rw [← Nat.sub_add_comm hsr, Nat.add_sub_cancel' hrk]
      exact twoTerm_lower_core_ineq hD3 hS_pos hSu_eq hu_cmp rfl ha_ge3 hA_S_ge
        hsum_ex_all

/-! ### Section 4: Sharp Band Envelope, Rational Peak `32 / 1029`, and All-`D` `z_n` Limit -/

def peakT (D n : ℕ) : ℕ :=
  Nat.findGreatest (fun t => (D - 1) * t ^ (D - 2) ≤ (n - 1) ^ (D - 2)) (n - 1)

def peakTarget (D n : ℕ) : ℕ :=
  twoTermTarget D n (n - 1) (peakT D n)

def sharpScale (D n : ℕ) : ℚ :=
  ((D - 1 : ℕ) : ℚ) ^ (D - 1) *
    (((Nat.factorial (D - 1) : ℕ) : ℚ) / (n : ℚ) ^ (D - 1)) ^ (D - 2)

noncomputable def scaledExcess (D n x : ℕ) : ℚ :=
  ((D - 1 : ℕ) : ℚ) ^ (D - 1) *
    (((Nat.factorial (D - 1) : ℕ) : ℚ) * (delta_nest D x : ℚ) /
      (n : ℚ) ^ (D - 1)) ^ (D - 2)

theorem scaledExcess_eq_sharpScale_mul (D n x : ℕ) :
    scaledExcess D n x = sharpScale D n * (delta_nest D x : ℚ) ^ (D - 2) := by
  dsimp [scaledExcess, sharpScale]
  have hpow :
      (((Nat.factorial (D - 1) : ℕ) : ℚ) * (delta_nest D x : ℚ) /
        (n : ℚ) ^ (D - 1)) ^ (D - 2) =
        (((Nat.factorial (D - 1) : ℕ) : ℚ) / (n : ℚ) ^ (D - 1)) ^ (D - 2) *
          (delta_nest D x : ℚ) ^ (D - 2) := by
    rw [div_pow, div_pow, mul_pow, div_mul_eq_mul_div]
  rw [hpow, mul_assoc]

def SharpBandLaw (D : ℕ) : Prop :=
  (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n x : ℕ, N ≤ n → N_binom D (n - 1) < x → x ≤ N_binom D n →
    scaledExcess D n x ≤ 1 + ε) ∧
  (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    N_binom D (n - 1) < peakTarget D n ∧ peakTarget D n ≤ N_binom D n ∧
      1 - ε ≤ scaledExcess D n (peakTarget D n))

def rationalPeak4 (n : ℕ) : ℕ :=
  twoTermTarget 4 n (n - 1) (4 * (n - 1) / 7)

def z_seq (D n : ℕ) : ℕ :=
  twoTermTarget D n (n / 2) (n / 4)

private theorem rat_pow_sub_ge_of_le_one {x δ : ℚ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδx : δ ≤ x) (m : ℕ) :
    x ^ m - (3 : ℚ) ^ m * δ ≤ (x - δ) ^ m := by
  have h1 : 0 ≤ x - δ := sub_nonneg.mpr hδx
  have h2 : x - δ ≤ 1 := by linarith
  have h3 : δ ≤ 1 := le_trans hδx hx1
  have h := rat_pow_add_le_of_le_one h1 h2 hδ0 h3 m
  rw [sub_add_cancel] at h
  linarith

private theorem one_sub_mul_le_pow_rat {x : ℚ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℚ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (m : ℚ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (m : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
    rw [pow_succ]
    push_cast
    nlinarith

private theorem two_pow_ge_add_one (h : ℕ) : h + 1 ≤ 2 ^ h := by
  induction h with
  | zero => norm_num
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega

private theorem two_mul_v_sub_one_pow_gt (v : ℕ) (hv : 2 ≤ v) :
    (2 * v) ^ (v - 1) < v * (2 * v - 1) ^ (v - 1) := by
  let h := v - 1
  have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
  have h2v_pos : (0 : ℚ) < 2 * (v : ℚ) := by linarith
  set x : ℚ := 1 / (2 * (v : ℚ))
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one h2v_pos]
    have hvq : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
    linarith
  have hbern := one_sub_mul_le_pow_rat hx0 hx1 h
  have h1mx : 1 - x = ((2 * v - 1 : ℕ) : ℚ) / (2 * (v : ℚ)) := by
    have h2v_ge : 1 ≤ 2 * v := by omega
    rw [Nat.cast_sub h2v_ge]
    dsimp [x]
    push_cast
    field_simp
  have hlin : (1 : ℚ) / (v : ℚ) < 1 - (h : ℚ) * x := by
    have hv_eq : (h : ℚ) = (v : ℚ) - 1 := by
      dsimp [h]
      rw [Nat.cast_sub (by omega : 1 ≤ v)]
      simp
    rw [div_lt_iff₀ hv_pos]
    dsimp [x]
    rw [hv_eq]
    have hvq : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
    have heq : (1 - ((v : ℚ) - 1) * (1 / (2 * (v : ℚ)))) * (v : ℚ) = ((v : ℚ) + 1) / 2 := by
      field_simp
      ring
    rw [heq]
    linarith
  have hpow_gt : (1 : ℚ) / (v : ℚ) < (((2 * v - 1 : ℕ) : ℚ) / (2 * (v : ℚ))) ^ h := by
    rw [← h1mx]
    exact lt_of_lt_of_le hlin hbern
  have h2v_pow : (0 : ℚ) < (2 * (v : ℚ)) ^ h := by positivity
  rw [div_pow, lt_div_iff₀ h2v_pow] at hpow_gt
  have hmul := mul_lt_mul_of_pos_right hpow_gt hv_pos
  have hne : (v : ℚ) ≠ 0 := hv_pos.ne'
  have heq_lhs : (1 : ℚ) / (v : ℚ) * (2 * (v : ℚ)) ^ h * (v : ℚ) =
      ((2 * v : ℕ) : ℚ) ^ h := by
    push_cast
    field_simp
  rw [heq_lhs] at hmul
  have hq : ((2 * v : ℕ) : ℚ) ^ h < (v : ℚ) * ((2 * v - 1 : ℕ) : ℚ) ^ h := by
    linarith
  exact_mod_cast hq

private theorem peakT_bounds {D n : ℕ} (hD3 : 3 ≤ D) (hn : 4 * D ≤ n) :
    let v := D - 1
    let h := D - 2
    let t := peakT D n
    t ≤ n - 1 ∧ v * t ^ h ≤ (n - 1) ^ h ∧ 2 * v * t < (2 * v - 1) * n ∧
      t + 1 ≤ n - 1 ∧ (n - 1) ^ h < v * (t + 1) ^ h ∧ n / (2 * v) ≤ t := by
  intro v h t
  have hv2 : 2 ≤ v := by omega
  have hh1 : 1 ≤ h := by omega
  have ht_le : t ≤ n - 1 := Nat.findGreatest_le _
  have ht_spec : v * t ^ h ≤ (n - 1) ^ h :=
    Nat.findGreatest_spec (P := fun s => v * s ^ h ≤ (n - 1) ^ h) (Nat.zero_le _)
      (by simp [zero_pow (by omega : h ≠ 0)])
  have h2v_pow := two_mul_v_sub_one_pow_gt v hv2
  rw [show v - 1 = h by omega] at h2v_pow
  have hmul_pow : (2 * v * t) ^ h < ((2 * v - 1) * n) ^ h := by
    have hv_pos : 0 < v := by omega
    have hn_pos : 0 < n := by omega
    have hprod : v * (2 * v * t) ^ h < v * ((2 * v - 1) * n) ^ h := by
      calc v * (2 * v * t) ^ h
          = (2 * v) ^ h * (v * t ^ h) := by rw [mul_pow]; ring
        _ ≤ (2 * v) ^ h * (n - 1) ^ h := Nat.mul_le_mul_left _ ht_spec
        _ ≤ (2 * v) ^ h * n ^ h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ < (v * (2 * v - 1) ^ h) * n ^ h := Nat.mul_lt_mul_of_pos_right h2v_pow (pow_pos hn_pos h)
        _ = v * ((2 * v - 1) * n) ^ h := by rw [mul_pow]; ring
    exact Nat.lt_of_mul_lt_mul_left hprod
  have ht_2v : 2 * v * t < (2 * v - 1) * n := by
    by_contra hcon
    push_neg at hcon
    have := Nat.pow_le_pow_left hcon h
    omega
  have ht_lt_n1 : t + 1 ≤ n - 1 := by
    by_contra hcon
    have hteq : t = n - 1 := by omega
    rw [hteq] at ht_2v
    have h2v_eq : (2 * v - 1) + 1 = 2 * v := by omega
    have hn1_eq : (n - 1) + 1 = n := by omega
    have hmul_eq : (2 * v - 1) * n + n = 2 * v * (n - 1) + 2 * v := by
      calc (2 * v - 1) * n + n = ((2 * v - 1) + 1) * n := by ring
        _ = 2 * v * ((n - 1) + 1) := by rw [h2v_eq, hn1_eq]
        _ = 2 * v * (n - 1) + 2 * v := by ring
    omega
  have ht_max : (n - 1) ^ h < v * (t + 1) ^ h := by
    by_contra hcon
    push_neg at hcon
    have hge := Nat.le_findGreatest (P := fun s => v * s ^ h ≤ (n - 1) ^ h) ht_lt_n1 hcon
    exact Nat.not_succ_le_self t hge
  have hlin_t : n - 1 < v * (t + 1) := by
    by_contra hcon
    push_neg at hcon
    have hvh : v * (t + 1) ^ h ≤ (v * (t + 1)) ^ h := by
      rw [mul_pow]
      have h1 : 1 ≤ v ^ (h - 1) := Nat.one_le_pow _ _ (by omega)
      calc v * (t + 1) ^ h = v * 1 * (t + 1) ^ h := by ring
        _ ≤ v * v ^ (h - 1) * (t + 1) ^ h := by gcongr
        _ = (v ^ (h - 1) * v) * (t + 1) ^ h := by ring
        _ = v ^ ((h - 1) + 1) * (t + 1) ^ h := by rw [← pow_succ]
        _ = v ^ h * (t + 1) ^ h := by rw [Nat.sub_add_cancel hh1]
    have hpow := Nat.pow_le_pow_left hcon h
    omega
  have ht_lb : n / (2 * v) ≤ t := by
    by_contra hcon
    push_neg at hcon
    have h1 : t + 1 ≤ n / (2 * v) := hcon
    have h2 : v * (t + 1) ≤ v * (n / (2 * v)) := Nat.mul_le_mul_left v h1
    have h3 : 2 * (v * (n / (2 * v))) ≤ n := by
      calc 2 * (v * (n / (2 * v))) = (2 * v) * (n / (2 * v)) := by ring
        _ ≤ n := Nat.mul_div_le n (2 * v)
    omega
  exact ⟨ht_le, ht_spec, ht_2v, ht_lt_n1, ht_max, ht_lb⟩

private def shiftBound (D : ℕ) : ℕ :=
  2 ^ (D - 2) * (2 + 2 ^ (D - 2)) * (16 * (D - 1)) ^ (D - 1)

private def errConst (D : ℕ) : ℕ :=
  (shiftBound D + 1) * (3 * D * 3 ^ (D - 1) + 1)

private theorem twoTerm_lower_guards {D n k₀ t₀ K : ℕ}
    (hD3 : 3 ≤ D) (hK : 16 * (D - 1) ≤ K)
    (hnK : 4 * (D - 1).factorial * K * (2 * K) ^ (D - 1) +
      K ^ (D - 1) * (D - 1).factorial * (2 ^ (D - 2) + (2 * K + D + 4) ^ (D - 1) * 4 * K) +
      8 * K * (shiftBound D + D + 4) ≤ n)
    (hk_le : k₀ ≤ n - 1) (htk : t₀ + 2 * (n / K) + 1 ≤ k₀)
    (hb_ge_n : n / (8 * (D - 1)) ≤ (k₀ - 2 * (n / K) - n / K) / (D - 1)) :
    let q := n / K
    let Wbnd := 2 * n ^ (D - 1)
    1 ≤ q ∧
      (D - 1).factorial * (Wbnd / q) < q ^ (D - 1) ∧
      N_binom (D - 2) t₀ + (n / q + D + 3) ^ (D - 1) * (Wbnd / q) <
        N_binom (D - 1) (q + 1) ∧
      1 ≤ (k₀ - 2 * q - q) / (D - 1) := by
  intro q Wbnd
  let v := D - 1
  let h := D - 2
  have hh1 : 1 ≤ h := Nat.le_sub_of_add_le hD3
  have hv1 : 1 ≤ v := Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3)
  have hD0 : 0 < D := lt_of_lt_of_le (by decide : 0 < 3) hD3
  have hv_pos : 0 < v := hv1
  have hK16 : 16 ≤ K := le_trans (Nat.le_mul_of_pos_right 16 hv1) hK
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide : 0 < 16) hK16
  have hK1 : 1 ≤ K := hK_pos
  have hn_sh : 8 * K * (shiftBound D + D + 4) ≤ n := le_trans (Nat.le_add_left _ _) hnK
  have h2K_le_n : 2 * K ≤ n := by
    have h1 : 2 * K ≤ 8 * K := Nat.mul_le_mul_right K (by decide : 2 ≤ 8)
    have h2 : 8 * K ≤ 8 * K * (shiftBound D + D + 4) :=
      Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left 4 _))
    exact le_trans h1 (le_trans h2 hn_sh)
  have hq_pos : 1 ≤ q :=
    Nat.div_pos (le_trans (Nat.le_mul_of_pos_left K (by decide : 0 < 2)) h2K_le_n) hK_pos
  have hn_pos_nat : 1 ≤ n := le_trans (Nat.le_trans (by decide : 1 ≤ 2 * 16)
    (Nat.mul_le_mul_left 2 hK16)) h2K_le_n
  have hn_le_2Kq : n ≤ 2 * K * q := by
    have hdm := Nat.div_add_mod n K
    have hml := Nat.mod_lt n hK_pos
    have h2 : K ≤ K * q := Nat.le_mul_of_pos_right K hq_pos
    calc n = K * q + n % K := hdm.symm
      _ ≤ K * q + K := Nat.add_le_add_left hml.le _
      _ ≤ K * q + K * q := Nat.add_le_add_left h2 _
      _ = 2 * K * q := by ring
  have hn_le_Kq1 : n < K * (q + 1) := by
    have hdm := Nat.div_add_mod n K
    have hml := Nat.mod_lt n hK_pos
    calc n = K * q + n % K := hdm.symm
      _ < K * q + K := Nat.add_lt_add_left hml _
      _ = K * (q + 1) := by ring
  have hv_eq : v = h + 1 := by
    dsimp only [v, h]
    calc D - 1 = D - 1 - 1 + 1 := (Nat.sub_add_cancel hv1).symm
      _ = D - 2 + 1 := by rw [Nat.sub_sub D 1 1]
  have hW_div : Wbnd / q ≤ 4 * K * n ^ h := by
    rw [Nat.div_le_iff_le_mul_add_pred hq_pos]
    have hnv : n ^ v = n ^ h * n := by rw [hv_eq, pow_succ]
    have hmul : 2 * n ^ v ≤ 4 * K * n ^ h * q := by
      calc 2 * n ^ v = 2 * n ^ h * n := by rw [hnv]; ring
        _ ≤ 2 * n ^ h * (2 * K * q) := Nat.mul_le_mul_left _ hn_le_2Kq
        _ = 4 * K * n ^ h * q := by ring
    dsimp [Wbnd]
    rw [mul_comm q _]
    exact le_trans hmul (Nat.le_add_right _ _)
  have hguard_q : (D - 1).factorial * (Wbnd / q) < q ^ (D - 1) := by
    have h1 : (D - 1).factorial * (Wbnd / q) ≤ 4 * v.factorial * K * n ^ h := by
      calc (D - 1).factorial * (Wbnd / q)
          ≤ v.factorial * (4 * K * n ^ h) := Nat.mul_le_mul_left _ hW_div
        _ = 4 * v.factorial * K * n ^ h := by ring
    have h2 : (4 * v.factorial * K * (2 * K) ^ v) * n ^ h < n ^ v := by
      have hnv : n ^ v = n * n ^ h := by rw [hv_eq, pow_succ']
      have hpos_sh : 0 < 8 * K * (shiftBound D + D + 4) :=
        Nat.mul_pos (Nat.mul_pos (by decide) hK_pos)
          (Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left 4 _))
      have hlt_n : 4 * v.factorial * K * (2 * K) ^ v < n := by
        calc 4 * v.factorial * K * (2 * K) ^ v
            ≤ 4 * v.factorial * K * (2 * K) ^ v +
                K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) :=
              Nat.le_add_right _ _
          _ < 4 * v.factorial * K * (2 * K) ^ v +
                K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) +
                8 * K * (shiftBound D + D + 4) :=
              Nat.lt_add_of_pos_right hpos_sh
          _ ≤ n := hnK
      rw [hnv]
      exact Nat.mul_lt_mul_of_pos_right hlt_n (pow_pos hn_pos_nat h)
    have h3 : n ^ v ≤ (2 * K) ^ v * q ^ v := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hn_le_2Kq v
    have hprod : (2 * K) ^ v * ((D - 1).factorial * (Wbnd / q)) ≤
        (2 * K) ^ v * (4 * v.factorial * K * n ^ h) := Nat.mul_le_mul_left _ h1
    have hrhs_eq : (2 * K) ^ v * (4 * v.factorial * K * n ^ h) =
        (4 * v.factorial * K * (2 * K) ^ v) * n ^ h := by ring
    rw [hrhs_eq] at hprod
    have hlt_pow : (2 * K) ^ v * ((D - 1).factorial * (Wbnd / q)) < (2 * K) ^ v * q ^ v :=
      lt_of_le_of_lt hprod (lt_of_lt_of_le h2 h3)
    exact Nat.lt_of_mul_lt_mul_left hlt_pow
  have hbeat : N_binom (D - 2) t₀ + (n / q + D + 3) ^ (D - 1) * (Wbnd / q) <
      N_binom (D - 1) (q + 1) := by
    have hnq : n / q + D + 3 ≤ 2 * K + D + 4 := by
      have h1 : n / q ≤ 2 * K := by
        rw [Nat.div_le_iff_le_mul_add_pred hq_pos, mul_comm q _]
        exact le_trans hn_le_2Kq (Nat.le_add_right _ _)
      exact Nat.add_le_add_right (Nat.add_le_add_right h1 D) 3 |>.trans (Nat.le_succ _)
    have htn : t₀ ≤ n :=
      le_trans (le_trans (Nat.le_add_right t₀ (2 * (n / K))) (le_trans (Nat.le_succ _) htk))
        (le_trans hk_le (Nat.sub_le n 1))
    have hN_le : N_binom h t₀ ≤ 2 ^ h * n ^ h := by
      have h1 := factorial_mul_N_binom_le h t₀
      have h2 : N_binom h t₀ ≤ h.factorial * N_binom h t₀ :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
      have h3 : (t₀ + h) ^ h ≤ (2 * n) ^ h := by
        have hth : t₀ + h ≤ 2 * n := by
          have hnD : D ≤ n := le_trans (Nat.le_trans (Nat.le_add_left D _)
            (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_mul_of_pos_left _
              (Nat.mul_pos (by decide : 0 < 8) hK_pos)))) hn_sh
          calc t₀ + h ≤ n + D := Nat.add_le_add htn (Nat.sub_le D 2)
            _ ≤ n + n := Nat.add_le_add_left hnD n
            _ = 2 * n := (two_mul n).symm
        exact Nat.pow_le_pow_left hth h
      rw [mul_pow] at h3
      exact le_trans h2 (le_trans h1 h3)
    have hterm2 : (n / q + D + 3) ^ v * (Wbnd / q) ≤ (2 * K + D + 4) ^ v * (4 * K * n ^ h) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hnq v) hW_div
    have hcomb_lhs : K ^ v * v.factorial * (N_binom h t₀ + (n / q + D + 3) ^ v * (Wbnd / q)) ≤
        (K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K)) * n ^ h := by
      have hsum : N_binom h t₀ + (n / q + D + 3) ^ v * (Wbnd / q) ≤
          (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) * n ^ h := by
        calc N_binom h t₀ + (n / q + D + 3) ^ v * (Wbnd / q)
            ≤ 2 ^ h * n ^ h + (2 * K + D + 4) ^ v * (4 * K * n ^ h) := add_le_add hN_le hterm2
          _ = (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) * n ^ h := by ring
      calc K ^ v * v.factorial * (N_binom h t₀ + (n / q + D + 3) ^ v * (Wbnd / q))
          ≤ K ^ v * v.factorial * ((2 ^ h + (2 * K + D + 4) ^ v * 4 * K) * n ^ h) :=
            Nat.mul_le_mul_left _ hsum
        _ = (K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K)) * n ^ h := by ring
    have hlt_nv : (K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K)) * n ^ h <
        n ^ v := by
      have hnv : n ^ v = n * n ^ h := by rw [hv_eq, pow_succ']
      have hlt_n : K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) < n := by
        have hpos4 : 0 < 4 * v.factorial * K * (2 * K) ^ v :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) hK_pos)
            (pow_pos (Nat.mul_pos (by decide) hK_pos) _)
        calc K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K)
            < 4 * v.factorial * K * (2 * K) ^ v +
                K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) +
                8 * K * (shiftBound D + D + 4) :=
              lt_of_lt_of_le (Nat.lt_add_of_pos_left hpos4) (Nat.le_add_right _ _)
          _ ≤ n := hnK
      rw [hnv]
      exact Nat.mul_lt_mul_of_pos_right hlt_n (pow_pos hn_pos_nat h)
    have hnv_le_rhs : n ^ v < K ^ v * (v.factorial * N_binom v (q + 1)) := by
      have hp : n ^ v < (K * (q + 1)) ^ v := Nat.pow_lt_pow_left hn_le_Kq1 hv_pos.ne'
      rw [mul_pow] at hp
      have hfac := factorial_mul_N_binom_ge v (q + 1) (Nat.succ_pos q)
      exact lt_of_lt_of_le hp (Nat.mul_le_mul_left _ hfac)
    have hfin : K ^ v * v.factorial * (N_binom h t₀ + (n / q + D + 3) ^ v * (Wbnd / q)) <
        K ^ v * v.factorial * N_binom v (q + 1) := by
      have heq : K ^ v * (v.factorial * N_binom v (q + 1)) =
          K ^ v * v.factorial * N_binom v (q + 1) := by ring
      rw [← heq]
      exact lt_trans (lt_of_le_of_lt hcomb_lhs hlt_nv) hnv_le_rhs
    exact Nat.lt_of_mul_lt_mul_left hfin
  have hb_pos : 1 ≤ (k₀ - 2 * q - q) / (D - 1) := by
    have h8v : 8 * v ≤ n := by
      have h1 : 8 * v ≤ 8 * K := Nat.mul_le_mul_left 8
        (le_trans (Nat.le_mul_of_pos_left v (by decide : 0 < 16)) hK)
      have h2 : 8 * K ≤ 8 * K * (shiftBound D + D + 4) :=
        Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left 4 _))
      exact le_trans h1 (le_trans h2 hn_sh)
    exact le_trans (Nat.div_pos h8v (Nat.mul_pos (by decide) hv_pos)) hb_ge_n
  exact ⟨hq_pos, hguard_q, hbeat, hb_pos⟩

private theorem twoTerm_lower_ell_bound {D n k₀ t₀ K r₀ ℓ : ℕ}
    (hD3 : 3 ≤ D) (hK : 16 * (D - 1) ≤ K)
    (hn_sh : 8 * K * (shiftBound D + D + 4) ≤ n) (hk_le : k₀ ≤ n - 1)
    (hr₀_lo : k₀ - 2 * (n / K) ≤ r₀) (hr₀_hi : r₀ ≤ k₀ - n / K)
    (hb_ge_n : n / (8 * (D - 1)) ≤ (k₀ - 2 * (n / K) - n / K) / (D - 1))
    (htn : t₀ ≤ n)
    (hℓ_info : if k₀ = n - 1 then ℓ = 1 else
      1 ≤ ℓ ∧ (ℓ : ℤ) * (((r₀ - n / K) / (D - 1) : ℕ) : ℤ) ^ (D - 1) ≤
        (2 : ℤ) ^ (D - 2) *
          (((2 * n ^ (D - 1) : ℕ) : ℤ) + (((r₀ - n / K) / (D - 1) : ℕ) : ℤ) *
            (N_binom (D - 2) t₀ : ℤ))) :
    1 ≤ ℓ ∧ ℓ ≤ shiftBound D ∧ (k₀ = n - 1 → ℓ = 1) := by
  let v := D - 1
  let h := D - 2
  let s_max := n / K
  have hh1 : 1 ≤ h := Nat.le_sub_of_add_le hD3
  have hv1 : 1 ≤ v := Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3)
  have hv_eq : v = h + 1 := by
    dsimp only [v, h]
    calc D - 1 = D - 1 - 1 + 1 := (Nat.sub_add_cancel hv1).symm
      _ = D - 2 + 1 := by rw [Nat.sub_sub D 1 1]
  have hK16 : 16 ≤ K := le_trans (Nat.le_mul_of_pos_right 16 hv1) hK
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide : 0 < 16) hK16
  by_cases hkn_eq : k₀ = n - 1
  · rw [if_pos hkn_eq] at hℓ_info
    have h1 : 1 ≤ shiftBound D := by
      dsimp [shiftBound]
      exact Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
        (Nat.add_pos_left (by decide) _)) (pow_pos (Nat.mul_pos (by decide) hv1) _)
    exact ⟨le_of_eq hℓ_info.symm, le_trans (le_of_eq hℓ_info) h1, fun _ => hℓ_info⟩
  · rw [if_neg hkn_eq] at hℓ_info
    have hb_pos' : n / (8 * v) ≤ (r₀ - s_max) / v :=
      le_trans hb_ge_n (Nat.div_le_div_right (Nat.sub_le_sub_right hr₀_lo s_max))
    set b := (r₀ - s_max) / v
    have h8v_pos : 0 < 8 * v := Nat.mul_pos (by decide) hv1
    have h8v_le : 8 * v ≤ n := by
      have h1 : 8 * v ≤ 8 * K :=
        Nat.mul_le_mul_left 8 (le_trans (Nat.le_mul_of_pos_left v (by decide : 0 < 16)) hK)
      have h2 : 8 * K ≤ 8 * K * (shiftBound D + D + 4) :=
        Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left 4 _))
      exact le_trans h1 (le_trans h2 hn_sh)
    have hn_16vb : n ≤ 16 * v * b := by
      have hdm := Nat.div_add_mod n (8 * v)
      have hml := Nat.mod_lt n h8v_pos
      have hdiv1 : 1 ≤ n / (8 * v) := Nat.div_pos h8v_le h8v_pos
      have hlt : n < 8 * v * (n / (8 * v)) + 8 * v :=
        calc n = 8 * v * (n / (8 * v)) + n % (8 * v) := hdm.symm
          _ < 8 * v * (n / (8 * v)) + 8 * v := Nat.add_lt_add_left hml _
      have hle1 : 8 * v ≤ 8 * v * (n / (8 * v)) := Nat.le_mul_of_pos_right _ hdiv1
      have hle2 : n ≤ 16 * v * (n / (8 * v)) :=
        calc n ≤ 8 * v * (n / (8 * v)) + 8 * v := hlt.le
          _ ≤ 8 * v * (n / (8 * v)) + 8 * v * (n / (8 * v)) := Nat.add_le_add_left hle1 _
          _ = 16 * v * (n / (8 * v)) := by ring
      exact le_trans hle2 (Nat.mul_le_mul_left _ hb_pos')
    have hb_le_n : b ≤ n := by
      have hrm : r₀ - s_max ≤ n :=
        le_trans (Nat.sub_le _ _)
          (le_trans hr₀_hi (le_trans (Nat.sub_le _ _) (le_trans hk_le (Nat.sub_le _ _))))
      exact le_trans (Nat.div_le_self _ _) hrm
    have hnD : D ≤ n := le_trans (Nat.le_trans (Nat.le_add_left D (shiftBound D))
      (Nat.le_trans (Nat.le_add_right _ 4)
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 8) hK_pos)))) hn_sh
    have hN_le : N_binom h t₀ ≤ 2 ^ h * n ^ h := by
      have h1 := factorial_mul_N_binom_le h t₀
      have h2 : N_binom h t₀ ≤ h.factorial * N_binom h t₀ :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
      have hth : t₀ + h ≤ 2 * n := by
        calc t₀ + h ≤ n + D := add_le_add htn (Nat.sub_le D 2)
          _ ≤ n + n := add_le_add le_rfl hnD
          _ = 2 * n := (two_mul n).symm
      have h3 : (t₀ + h) ^ h ≤ (2 * n) ^ h := Nat.pow_le_pow_left hth h
      rw [mul_pow] at h3
      exact le_trans h2 (le_trans h1 h3)
    have hbr_nat : ℓ * b ^ v ≤ 2 ^ h * (2 * n ^ v + b * N_binom h t₀) := by
      exact_mod_cast hℓ_info.2
    have hrhs : 2 ^ h * (2 * n ^ v + b * N_binom h t₀) ≤ shiftBound D * b ^ v := by
      have h1 : 2 * n ^ v + b * N_binom h t₀ ≤ (2 + 2 ^ h) * n ^ v := by
        have hnv : n ^ v = n * n ^ h := by rw [hv_eq, pow_succ']
        calc 2 * n ^ v + b * N_binom h t₀
            ≤ 2 * n ^ v + n * (2 ^ h * n ^ h) :=
              add_le_add le_rfl (Nat.mul_le_mul hb_le_n hN_le)
          _ = (2 + 2 ^ h) * n ^ v := by rw [hnv]; ring
      have h2 : (2 + 2 ^ h) * n ^ v ≤ (2 + 2 ^ h) * (16 * v) ^ v * b ^ v := by
        have hp : n ^ v ≤ (16 * v * b) ^ v := Nat.pow_le_pow_left hn_16vb v
        rw [mul_pow] at hp
        calc (2 + 2 ^ h) * n ^ v ≤ (2 + 2 ^ h) * ((16 * v) ^ v * b ^ v) :=
          Nat.mul_le_mul_left _ hp
          _ = (2 + 2 ^ h) * (16 * v) ^ v * b ^ v := by ring
      have h3 : 2 ^ h * ((2 + 2 ^ h) * (16 * v) ^ v * b ^ v) = shiftBound D * b ^ v := by
        dsimp [shiftBound, h, v]; ring
      calc 2 ^ h * (2 * n ^ v + b * N_binom h t₀)
          ≤ 2 ^ h * ((2 + 2 ^ h) * (16 * v) ^ v * b ^ v) :=
            Nat.mul_le_mul_left _ (le_trans h1 h2)
        _ = shiftBound D * b ^ v := h3
    have hb_pos_nat : 0 < b :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (Nat.div_pos h8v_le h8v_pos) hb_pos')
    have hfin := le_trans hbr_nat hrhs
    exact ⟨hℓ_info.1, Nat.le_of_mul_le_mul_right hfin (pow_pos hb_pos_nat v),
      fun h => absurd h hkn_eq⟩

private theorem twoTerm_lower_rat_main {D n k₀ t₀ K r₀ ℓ wordDef : ℕ}
    (hD3 : 3 ≤ D) (hK : 16 * (D - 1) ≤ K)
    (hn_sh : 8 * K * (shiftBound D + D + 4) ≤ n) (hk_le : k₀ ≤ n - 1)
    (htk : t₀ + 2 * (n / K) + 1 ≤ k₀) (hs_le : n / K ≤ t₀)
    (ht_h_le : t₀ + (D - 2) ≤ k₀ - n / K)
    (hα_ge : (3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
      ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)) ≤ (k₀ : ℚ) / (n : ℚ))
    (hr₀_lo : k₀ - 2 * (n / K) ≤ r₀)
    (hℓ1 : 1 ≤ ℓ) (hℓ_sh : ℓ ≤ shiftBound D)
    (hmain_z :
      ((r₀ - n / K : ℕ) : ℤ) *
          ((ℓ : ℤ) * (N_binom (D - 2) (k₀ - n / K) : ℤ) - (N_binom (D - 2) t₀ : ℤ)) -
        ((D - 2 : ℕ) : ℤ) * (ℓ : ℤ) * (N_binom (D - 1) (k₀ - n / K + ℓ) : ℤ) +
        ((D - 2 : ℕ) : ℤ) * (N_binom (D - 1) (t₀ - n / K) : ℤ) ≤
      ((D - 2 : ℕ) : ℤ) * (wordDef : ℤ)) :
    let v := D - 1
    let h := D - 2
    let α : ℚ := (k₀ : ℚ) / (n : ℚ)
    let τ : ℚ := (t₀ : ℚ) / (n : ℚ)
    let η : ℚ := 3 / (K : ℚ) + ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)
    min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
      (ℓ : ℚ) * α ^ v + τ ^ v) - (errConst D : ℚ) * η ≤
      ((Nat.factorial v : ℕ) : ℚ) * (wordDef : ℚ) / (n : ℚ) ^ v := by
  intro v h α τ η
  set s_max := n / K
  set S := r₀ - s_max
  have hh1 : 1 ≤ h := Nat.le_sub_of_add_le hD3
  have hv1 : 1 ≤ v := Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3)
  have hv_eq : v = h + 1 := by
    dsimp only [v, h]
    calc D - 1 = D - 1 - 1 + 1 := (Nat.sub_add_cancel hv1).symm
      _ = D - 2 + 1 := by rw [Nat.sub_sub D 1 1]
  have hK16 : 16 ≤ K := le_trans (Nat.le_mul_of_pos_right 16 hv1) hK
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (by decide : 0 < 16) hK16
  have hK1 : 1 ≤ K := hK_pos_nat
  have hn_pos_nat : 1 ≤ n :=
    le_trans (Nat.lt_of_lt_of_le (by decide : 0 < 8 * 1 * 4)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hK1) (Nat.le_add_left 4 _))) hn_sh
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos_nat
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK_pos_nat
  have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv1
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh1
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := pow_pos hn_pos v
  have hv_fac_pos : (0 : ℚ) < ((Nat.factorial v : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos v
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hk_le_n : k₀ ≤ n := le_trans hk_le (Nat.sub_le n 1)
  have hα1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hn_pos]; exact_mod_cast hk_le_n
  have htk_le : t₀ ≤ k₀ :=
    le_trans (Nat.le_add_right t₀ (2 * (n / K))) (le_trans (Nat.le_succ _) htk)
  have hτα : τ ≤ α := div_le_div_of_nonneg_right (by exact_mod_cast htk_le) hn_pos.le
  have hτ1 : τ ≤ 1 := le_trans hτα hα1
  have hη0 : 0 ≤ η :=
    add_nonneg (div_nonneg (by norm_num) hK_pos.le) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  have hK_inv_η : 1 / (K : ℚ) ≤ η := by
    dsimp [η]
    have h0 : 0 ≤ ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have h1 : 1 / (K : ℚ) ≤ 3 / (K : ℚ) := div_le_div_of_nonneg_right (by norm_num) hK_pos.le
    linarith only [h0, h1]
  have hs_le_D : D ≤ s_max := by
    have h8D : D ≤ 8 * (shiftBound D + D + 4) :=
      le_trans (Nat.le_add_left D _)
        (le_trans (Nat.le_add_right _ 4) (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)))
    have h1 : K * D ≤ n := by
      calc K * D ≤ K * (8 * (shiftBound D + D + 4)) := Nat.mul_le_mul_left K h8D
        _ = 8 * K * (shiftBound D + D + 4) := by ring
        _ ≤ n := hn_sh
    exact (Nat.le_div_iff_mul_le hK_pos_nat).mpr (by rw [mul_comm]; exact h1)
  have hsk : s_max ≤ k₀ := le_trans hs_le htk_le
  have hk_s_h_le : k₀ - s_max + h ≤ n := by
    have h_le_s : h ≤ s_max := le_trans (Nat.sub_le D 2) hs_le_D
    have h_sum_le : k₀ - s_max + h ≤ k₀ - s_max + s_max := Nat.add_le_add_left h_le_s _
    rw [Nat.sub_add_cancel hsk] at h_sum_le
    exact le_trans h_sum_le hk_le_n
  have hmain_q :
      (S : ℚ) * ((ℓ : ℚ) * (N_binom h (k₀ - s_max) : ℚ) - (N_binom h t₀ : ℚ)) -
          (h : ℚ) * (ℓ : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ) +
          (h : ℚ) * (N_binom v (t₀ - s_max) : ℚ) ≤
        (h : ℚ) * (wordDef : ℚ) := by
    exact_mod_cast hmain_z
  have hfac_v_eq : ((Nat.factorial v : ℕ) : ℚ) = (v : ℚ) * ((Nat.factorial h : ℕ) : ℚ) := by
    have : Nat.factorial v = v * Nat.factorial h := by rw [hv_eq, Nat.factorial_succ]
    exact_mod_cast this
  have hnv_split : (n : ℚ) ^ v = (n : ℚ) * (n : ℚ) ^ h := by rw [hv_eq, pow_succ']
  have hmul_scale := mul_le_mul_of_nonneg_left hmain_q hv_fac_pos.le
  have hdiv_scale := div_le_div_of_nonneg_right hmul_scale (mul_pos hh_pos hnv_pos).le
  set X1 : ℚ := ((Nat.factorial h : ℕ) : ℚ) * (N_binom h (k₀ - s_max) : ℚ) / (n : ℚ) ^ h
  set X2 : ℚ := ((Nat.factorial h : ℕ) : ℚ) * (N_binom h t₀ : ℚ) / (n : ℚ) ^ h
  have hnh_pos : (0 : ℚ) < (n : ℚ) ^ h := pow_pos hn_pos h
  have hX1_ge : ((k₀ - s_max : ℕ) : ℚ) ^ h / (n : ℚ) ^ h ≤ X1 := by
    dsimp [X1]
    refine div_le_div_of_nonneg_right ?_ hnh_pos.le
    by_cases hks0 : k₀ - s_max = 0
    · rw [hks0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hh1)]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast factorial_mul_N_binom_ge h (k₀ - s_max) (Nat.pos_of_ne_zero hks0)
  have hX1_le1 : X1 ≤ 1 := by
    dsimp [X1]
    rw [div_le_one hnh_pos]
    have h1 := factorial_mul_N_binom_le h (k₀ - s_max)
    have h2 : (k₀ - s_max + h) ^ h ≤ n ^ h := Nat.pow_le_pow_left hk_s_h_le h
    exact_mod_cast le_trans h1 h2
  have hX2_nn : 0 ≤ X2 := by
    dsimp [X2]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hnh_pos.le
  have hX2_le : X2 ≤ ((t₀ + h : ℕ) : ℚ) ^ h / (n : ℚ) ^ h := by
    dsimp [X2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast factorial_mul_N_binom_le h t₀) hnh_pos.le
  have hX2_le_X1 : X2 ≤ X1 := by
    have h1 : ((t₀ + h : ℕ) : ℚ) ^ h / (n : ℚ) ^ h ≤ ((k₀ - s_max : ℕ) : ℚ) ^ h / (n : ℚ) ^ h :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left ht_h_le h) hnh_pos.le
    exact le_trans hX2_le (le_trans h1 hX1_ge)
  have hdiff_nn : 0 ≤ (ℓ : ℚ) * X1 - X2 := by
    have h1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ1
    have hX1_nn : 0 ≤ X1 := le_trans hX2_nn hX2_le_X1
    have hmulℓ : X1 ≤ (ℓ : ℚ) * X1 := le_mul_of_one_le_left hX1_nn h1
    linarith only [hmulℓ, hX2_le_X1]
  have hdiff_le : (ℓ : ℚ) * X1 - X2 ≤ (ℓ : ℚ) := by
    have h1 : (ℓ : ℚ) * X1 ≤ (ℓ : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left hX1_le1 (Nat.cast_nonneg _)
    linarith only [h1, hX2_nn]
  have hSn_ge : α - η ≤ (S : ℚ) / (n : ℚ) := by
    have hS_nat : k₀ ≤ S + 3 * s_max := by
      have h1 : k₀ ≤ r₀ + 2 * s_max := Nat.sub_le_iff_le_add.mp hr₀_lo
      have h2 : r₀ ≤ S + s_max := Nat.sub_le_iff_le_add.mp (le_refl (r₀ - s_max))
      calc k₀ ≤ (S + s_max) + 2 * s_max := le_trans h1 (Nat.add_le_add_right h2 _)
        _ = S + 3 * s_max := by ring
    have hS_q : α - (3 : ℚ) / (K : ℚ) ≤ (S : ℚ) / (n : ℚ) := by
      dsimp [α]
      have h1 : (k₀ : ℚ) ≤ (S : ℚ) + ((3 * s_max : ℕ) : ℚ) := by exact_mod_cast hS_nat
      have h2 : (k₀ : ℚ) / (n : ℚ) ≤ (S : ℚ) / (n : ℚ) + ((3 * s_max : ℕ) : ℚ) / (n : ℚ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right h1 hn_pos.le
      have h3_le : ((3 * s_max : ℕ) : ℚ) / (n : ℚ) ≤ 3 / (K : ℚ) := by
        rw [div_le_div_iff₀ hn_pos hK_pos]
        have : 3 * s_max * K ≤ 3 * n := by
          calc 3 * s_max * K = 3 * (s_max * K) := by ring
            _ ≤ 3 * n := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self n K)
        exact_mod_cast this
      linarith only [h2, h3_le]
    have h3K_le_η : (3 : ℚ) / (K : ℚ) ≤ η := by
      dsimp [η]
      have hnn3 : 0 ≤ ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) hn_pos.le
      linarith only [hnn3]
    linarith only [hS_q, h3K_le_η]
  have hα_sub_nn : 0 ≤ α - η := by
    have h3η : 3 * η ≤ α := hα_ge
    linarith only [h3η, hη0]
  have hη_le_α : η ≤ α := by linarith only [hα_ge, hη0]
  have hks_div_ge : α - η ≤ ((k₀ - s_max : ℕ) : ℚ) / (n : ℚ) := by
    have h1 : (s_max : ℚ) / (n : ℚ) ≤ 1 / (K : ℚ) := by
      rw [div_le_div_iff₀ hn_pos hK_pos, one_mul]
      exact_mod_cast (Nat.div_mul_le_self n K : s_max * K ≤ n)
    have h2 : ((k₀ - s_max : ℕ) : ℚ) / (n : ℚ) = α - (s_max : ℚ) / (n : ℚ) := by
      dsimp [α]
      rw [Nat.cast_sub hsk, sub_div]
    linarith only [h1, h2, hK_inv_η]
  have hX1_lb : α ^ h - (3 : ℚ) ^ h * η ≤ X1 := by
    have hpow := rat_pow_sub_ge_of_le_one hα0 hα1 hη0 hη_le_α h
    have hle_pow : (α - η) ^ h ≤ ((k₀ - s_max : ℕ) : ℚ) ^ h / (n : ℚ) ^ h := by
      rw [← div_pow]
      exact pow_le_pow_left₀ hα_sub_nn hks_div_ge h
    linarith only [hpow, hle_pow, hX1_ge]
  have hhn_nonneg : 0 ≤ (h : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hX2_ub : X2 ≤ τ ^ h + (3 : ℚ) ^ h * η := by
    have hD_le1 : (h : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast le_trans (Nat.sub_le D 2) (le_trans hs_le_D (Nat.div_le_self n K))
    have hpow := rat_pow_add_le_of_le_one hτ0 hτ1 hhn_nonneg hD_le1 h
    have hsum_eq : ((t₀ + h : ℕ) : ℚ) / (n : ℚ) = τ + (h : ℚ) / (n : ℚ) := by
      dsimp [τ]; push_cast; ring
    have hhn : (h : ℚ) / (n : ℚ) ≤ η := by
      dsimp [η]
      have h1 : (h : ℚ) ≤ ((shiftBound D + D + 2 : ℕ) : ℚ) := by
        exact_mod_cast le_trans (Nat.sub_le D 2)
          (le_trans (Nat.le_add_left D (shiftBound D)) (Nat.le_add_right _ 2))
      have h2 : 0 ≤ 3 / (K : ℚ) := div_nonneg (by norm_num) hK_pos.le
      have h3 := div_le_div_of_nonneg_right h1 hn_pos.le
      linarith only [h2, h3]
    have hpow_le : ((t₀ + h : ℕ) : ℚ) ^ h / (n : ℚ) ^ h ≤ τ ^ h + (3 : ℚ) ^ h * η := by
      rw [← div_pow, hsum_eq]
      have hmul_e : (3 : ℚ) ^ h * ((h : ℚ) / (n : ℚ)) ≤ (3 : ℚ) ^ h * η :=
        mul_le_mul_of_nonneg_left hhn (pow_nonneg (by norm_num) h)
      linarith only [hpow, hmul_e]
    exact le_trans hX2_le hpow_le
  have hT1_sub_eq :
      ((Nat.factorial v : ℕ) : ℚ) * ((S : ℚ) * ((ℓ : ℚ) * (N_binom h (k₀ - s_max) : ℚ) -
          (N_binom h t₀ : ℚ))) / ((h : ℚ) * (n : ℚ) ^ v) =
        ((S : ℚ) / (n : ℚ)) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) := by
    rw [hfac_v_eq, hnv_split]
    dsimp [X1, X2]
    have hn0 : (n : ℚ) ≠ 0 := hn_pos.ne'
    have hh0 : (h : ℚ) ≠ 0 := hh_pos.ne'
    have hnh0 : (n : ℚ) ^ h ≠ 0 := pow_ne_zero h hn0
    field_simp
  have hT2_eq :
      ((Nat.factorial v : ℕ) : ℚ) * ((h : ℚ) * (ℓ : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ)) /
          ((h : ℚ) * (n : ℚ) ^ v) =
        (ℓ : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ) /
          (n : ℚ) ^ v) := by
    have hh0 : (h : ℚ) ≠ 0 := hh_pos.ne'
    have hnv0 : (n : ℚ) ^ v ≠ 0 := hnv_pos.ne'
    field_simp
  have hT3_eq :
      ((Nat.factorial v : ℕ) : ℚ) * ((h : ℚ) * (N_binom v (t₀ - s_max) : ℚ)) /
          ((h : ℚ) * (n : ℚ) ^ v) =
        ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (t₀ - s_max) : ℚ) / (n : ℚ) ^ v := by
    have hh0 : (h : ℚ) ≠ 0 := hh_pos.ne'
    have hnv0 : (n : ℚ) ^ v ≠ 0 := hnv_pos.ne'
    field_simp
  have hRHS_eq :
      ((Nat.factorial v : ℕ) : ℚ) * ((h : ℚ) * (wordDef : ℚ)) /
          ((h : ℚ) * (n : ℚ) ^ v) =
        ((Nat.factorial v : ℕ) : ℚ) * (wordDef : ℚ) / (n : ℚ) ^ v := by
    have hh0 : (h : ℚ) ≠ 0 := hh_pos.ne'
    have hnv0 : (n : ℚ) ^ v ≠ 0 := hnv_pos.ne'
    field_simp
  have hT1_lb :
      α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
          ((v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h + (v : ℚ) * (ℓ : ℚ)) * η ≤
        ((S : ℚ) / (n : ℚ)) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) := by
    have hv_h_nn : 0 ≤ (v : ℚ) / (h : ℚ) := div_nonneg hv_pos.le hh_pos.le
    have hvh_le_v : (v : ℚ) / (h : ℚ) ≤ (v : ℚ) :=
      div_le_self hv_pos.le (by exact_mod_cast hh1 : (1 : ℚ) ≤ (h : ℚ))
    have h1 : (α - η) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) ≤
        ((S : ℚ) / (n : ℚ)) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSn_ge hv_h_nn) hdiff_nn
    have h2 : α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) -
        (v : ℚ) * (ℓ : ℚ) * η ≤
        (α - η) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) := by
      have hsub : η * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) ≤ (v : ℚ) * (ℓ : ℚ) * η := by
        have ha1 : ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) ≤ (v : ℚ) * (ℓ : ℚ) :=
          mul_le_mul hvh_le_v hdiff_le hdiff_nn hv_pos.le
        calc η * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2)
            = (((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2)) * η := by ring
          _ ≤ ((v : ℚ) * (ℓ : ℚ)) * η := mul_le_mul_of_nonneg_right ha1 hη0
          _ = (v : ℚ) * (ℓ : ℚ) * η := by ring
      have heq_l : α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) -
          η * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) =
          (α - η) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) := by ring
      linarith only [hsub, heq_l]
    have h3 : (ℓ : ℚ) * α ^ h - τ ^ h - ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η ≤
        (ℓ : ℚ) * X1 - X2 := by
      have hℓX : (ℓ : ℚ) * (α ^ h - (3 : ℚ) ^ h * η) ≤ (ℓ : ℚ) * X1 :=
        mul_le_mul_of_nonneg_left hX1_lb (Nat.cast_nonneg _)
      have hℓ_eq : (ℓ : ℚ) * (α ^ h - (3 : ℚ) ^ h * η) - (τ ^ h + (3 : ℚ) ^ h * η) =
          (ℓ : ℚ) * α ^ h - τ ^ h - ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η := by ring
      linarith only [hℓX, hX2_ub, hℓ_eq]
    have h4 : α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
        (v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η ≤
        α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) := by
      have hmul3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hα0 hv_h_nn)
      have hsub2 : α * ((v : ℚ) / (h : ℚ)) * (((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η) ≤
          (v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η := by
        have hαv : α * ((v : ℚ) / (h : ℚ)) ≤ (v : ℚ) := by
          calc α * ((v : ℚ) / (h : ℚ)) ≤ 1 * ((v : ℚ) / (h : ℚ)) :=
                mul_le_mul_of_nonneg_right hα1 hv_h_nn
            _ = (v : ℚ) / (h : ℚ) := one_mul _
            _ ≤ (v : ℚ) := hvh_le_v
        have hnn : 0 ≤ ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η :=
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by norm_num) h)) hη0
        calc α * ((v : ℚ) / (h : ℚ)) * (((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η)
            ≤ (v : ℚ) * (((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η) := mul_le_mul_of_nonneg_right hαv hnn
          _ = (v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η := by ring
      have heq_r : α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h -
          ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η) =
          α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
            α * ((v : ℚ) / (h : ℚ)) * (((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η) := by ring
      linarith only [hmul3, hsub2, heq_r]
    have heq_err : ((v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h + (v : ℚ) * (ℓ : ℚ)) * η =
        (v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h * η + (v : ℚ) * (ℓ : ℚ) * η := by ring
    linarith only [h1, h2, h4, heq_err]
  have hT2_ub :
      ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ) / (n : ℚ) ^ v ≤
        α ^ v + (3 : ℚ) ^ v * η := by
    have hfac := factorial_mul_N_binom_le v (k₀ - s_max + ℓ)
    have hle_sum : k₀ - s_max + ℓ + v ≤ k₀ + (shiftBound D + D) := by
      have h1 := add_le_add (add_le_add (Nat.sub_le k₀ s_max) hℓ_sh) (Nat.sub_le D 1)
      rwa [add_assoc k₀] at h1
    have h1 : ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ) /
        (n : ℚ) ^ v ≤ (((k₀ + (shiftBound D + D) : ℕ) : ℚ) / (n : ℚ)) ^ v := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast le_trans hfac (Nat.pow_le_pow_left hle_sum v)) hnv_pos.le
    have hdiv_eq : ((k₀ + (shiftBound D + D) : ℕ) : ℚ) / (n : ℚ) =
        α + ((shiftBound D + D : ℕ) : ℚ) / (n : ℚ) := by
      dsimp [α]; push_cast; ring
    have hδ_nn : 0 ≤ ((shiftBound D + D : ℕ) : ℚ) / (n : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hδ1 : ((shiftBound D + D : ℕ) : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have h8_pos : 1 ≤ 8 * K := Nat.mul_pos (by decide) hK_pos_nat
      have hnat : shiftBound D + D ≤ n :=
        le_trans (Nat.le_add_right _ 4) (le_trans (Nat.le_mul_of_pos_left _ h8_pos) hn_sh)
      exact_mod_cast hnat
    have hpow := rat_pow_add_le_of_le_one hα0 hα1 hδ_nn hδ1 v
    have hle_η : ((shiftBound D + D : ℕ) : ℚ) / (n : ℚ) ≤ η := by
      have hη_eq : η = 3 / (K : ℚ) + ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ) := rfl
      have h1' : ((shiftBound D + D : ℕ) : ℚ) ≤ ((shiftBound D + D + 2 : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_add_right (shiftBound D + D) 2
      have h2' : 0 ≤ 3 / (K : ℚ) := div_nonneg (by norm_num) hK_pos.le
      have h3' := div_le_div_of_nonneg_right h1' hn_pos.le
      linarith only [hη_eq, h2', h3']
    have h3le : (3 : ℚ) ^ v * (((shiftBound D + D : ℕ) : ℚ) / (n : ℚ)) ≤ (3 : ℚ) ^ v * η :=
      mul_le_mul_of_nonneg_left hle_η (pow_nonneg (by norm_num) v)
    rw [hdiv_eq] at h1
    linarith only [h1, hpow, h3le]
  have hT3_lb : τ ^ v - (3 : ℚ) ^ v * η ≤
      ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (t₀ - s_max) : ℚ) / (n : ℚ) ^ v := by
    have hfac_ge : ((t₀ - s_max : ℕ) : ℚ) ^ v ≤
        ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (t₀ - s_max) : ℚ) := by
      by_cases hts0 : t₀ - s_max = 0
      · rw [hts0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv1)]
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact_mod_cast factorial_mul_N_binom_ge v (t₀ - s_max) (Nat.pos_of_ne_zero hts0)
    have hdiv_ge : (((t₀ - s_max : ℕ) : ℚ) / (n : ℚ)) ^ v ≤
        ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (t₀ - s_max) : ℚ) / (n : ℚ) ^ v := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hfac_ge hnv_pos.le
    have hsub_q : ((t₀ - s_max : ℕ) : ℚ) / (n : ℚ) = τ - (s_max : ℚ) / (n : ℚ) := by
      dsimp [τ]; rw [Nat.cast_sub hs_le, sub_div]
    have hs_le_η : (s_max : ℚ) / (n : ℚ) ≤ η := by
      have h1 : (s_max : ℚ) / (n : ℚ) ≤ 1 / (K : ℚ) := by
        rw [div_le_div_iff₀ hn_pos hK_pos, one_mul]
        exact_mod_cast (Nat.div_mul_le_self n K : s_max * K ≤ n)
      exact le_trans h1 hK_inv_η
    have hs_le_τ : (s_max : ℚ) / (n : ℚ) ≤ τ :=
      div_le_div_of_nonneg_right (by exact_mod_cast hs_le) hn_pos.le
    have hsn_nn : 0 ≤ (s_max : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hpow := rat_pow_sub_ge_of_le_one hτ0 hτ1 hsn_nn hs_le_τ v
    have h3le : (3 : ℚ) ^ v * ((s_max : ℚ) / (n : ℚ)) ≤ (3 : ℚ) ^ v * η :=
      mul_le_mul_of_nonneg_left hs_le_η (pow_nonneg (by norm_num) v)
    rw [hsub_q] at hdiv_ge
    linarith only [hdiv_ge, hpow, h3le]
  have hcomb_eq :
      (((Nat.factorial v : ℕ) : ℚ) *
          ((S : ℚ) * ((ℓ : ℚ) * (N_binom h (k₀ - s_max) : ℚ) - (N_binom h t₀ : ℚ)) -
            (h : ℚ) * (ℓ : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ) +
            (h : ℚ) * (N_binom v (t₀ - s_max) : ℚ))) / ((h : ℚ) * (n : ℚ) ^ v) =
        ((S : ℚ) / (n : ℚ)) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * X1 - X2) -
          (ℓ : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * (N_binom v (k₀ - s_max + ℓ) : ℚ) /
            (n : ℚ) ^ v) +
          ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (t₀ - s_max) : ℚ) / (n : ℚ) ^ v := by
    rw [mul_add, mul_sub, add_div, sub_div, hT1_sub_eq, hT2_eq, hT3_eq]
  have hcomb_lb :
      α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) - (ℓ : ℚ) * α ^ v + τ ^ v -
          ((v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h + (v : ℚ) * (ℓ : ℚ) +
            ((ℓ : ℚ) + 1) * (3 : ℚ) ^ v) * η ≤
        ((Nat.factorial v : ℕ) : ℚ) * (wordDef : ℚ) / (n : ℚ) ^ v := by
    have h2mul : (ℓ : ℚ) * (((Nat.factorial v : ℕ) : ℚ) *
        (N_binom v (k₀ - s_max + ℓ) : ℚ) / (n : ℚ) ^ v) ≤
        (ℓ : ℚ) * (α ^ v + (3 : ℚ) ^ v * η) :=
      mul_le_mul_of_nonneg_left hT2_ub (Nat.cast_nonneg _)
    have hlin_err :
        ((v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h + (v : ℚ) * (ℓ : ℚ)) * η +
            (ℓ : ℚ) * ((3 : ℚ) ^ v * η) + (3 : ℚ) ^ v * η =
          ((v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h + (v : ℚ) * (ℓ : ℚ) +
            ((ℓ : ℚ) + 1) * (3 : ℚ) ^ v) * η := by ring
    have hmul_a : (ℓ : ℚ) * (α ^ v + (3 : ℚ) ^ v * η) =
        (ℓ : ℚ) * α ^ v + (ℓ : ℚ) * ((3 : ℚ) ^ v * η) := by ring
    rw [hcomb_eq, hRHS_eq] at hdiv_scale
    linarith only [hdiv_scale, hT1_lb, h2mul, hT3_lb, hlin_err, hmul_a]
  have herr_coeff :
      (v : ℚ) * ((ℓ : ℚ) + 1) * (3 : ℚ) ^ h + (v : ℚ) * (ℓ : ℚ) +
          ((ℓ : ℚ) + 1) * (3 : ℚ) ^ v ≤ (errConst D : ℚ) := by
    have hnat : v * (ℓ + 1) * 3 ^ h + v * ℓ + (ℓ + 1) * 3 ^ v ≤ errConst D := by
      have h3h : 3 ^ h ≤ 3 ^ v :=
        Nat.pow_le_pow_right (by decide) (by rw [hv_eq]; exact Nat.le_succ h)
      have hv_leD : v ≤ D := Nat.sub_le D 1
      have h3p : 1 ≤ 3 ^ v := Nat.one_le_pow _ _ (by decide)
      have hD_pos : 0 < D := lt_of_lt_of_le (by decide : 0 < 3) hD3
      have hsum_step : v * (ℓ + 1) * 3 ^ h + v * ℓ + (ℓ + 1) * 3 ^ v ≤
          (shiftBound D + 1) * (v * 3 ^ v + v + 3 ^ v) := by
        have h1 : v * (ℓ + 1) * 3 ^ h ≤ v * (shiftBound D + 1) * 3 ^ v :=
          Nat.mul_le_mul (Nat.mul_le_mul_left v (Nat.add_le_add_right hℓ_sh 1)) h3h
        have h2 : v * ℓ ≤ v * (shiftBound D + 1) :=
          Nat.mul_le_mul_left v (le_trans hℓ_sh (Nat.le_succ _))
        have h3 : (ℓ + 1) * 3 ^ v ≤ (shiftBound D + 1) * 3 ^ v :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right hℓ_sh 1)
        calc v * (ℓ + 1) * 3 ^ h + v * ℓ + (ℓ + 1) * 3 ^ v
            ≤ v * (shiftBound D + 1) * 3 ^ v + v * (shiftBound D + 1) +
                (shiftBound D + 1) * 3 ^ v := add_le_add (add_le_add h1 h2) h3
          _ = (shiftBound D + 1) * (v * 3 ^ v + v + 3 ^ v) := by ring
      have hinner : v * 3 ^ v + v + 3 ^ v ≤ 3 * D * 3 ^ v + 1 := by
        have hv3 : v * 3 ^ v ≤ D * 3 ^ v := Nat.mul_le_mul_right _ hv_leD
        have hv_d : v ≤ D * 3 ^ v := le_trans hv_leD (Nat.le_mul_of_pos_right D h3p)
        have h3_d : 3 ^ v ≤ D * 3 ^ v := Nat.le_mul_of_pos_left _ hD_pos
        calc v * 3 ^ v + v + 3 ^ v ≤ D * 3 ^ v + D * 3 ^ v + D * 3 ^ v :=
              add_le_add (add_le_add hv3 hv_d) h3_d
          _ = 3 * D * 3 ^ v := by ring
          _ ≤ 3 * D * 3 ^ v + 1 := Nat.le_succ _
      calc v * (ℓ + 1) * 3 ^ h + v * ℓ + (ℓ + 1) * 3 ^ v
          ≤ (shiftBound D + 1) * (v * 3 ^ v + v + 3 ^ v) := hsum_step
        _ ≤ (shiftBound D + 1) * (3 * D * 3 ^ v + 1) := Nat.mul_le_mul_left _ hinner
        _ = errConst D := rfl
    exact_mod_cast hnat
  have herr_mul := mul_le_mul_of_nonneg_right herr_coeff hη0
  have hm_le : min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
      (ℓ : ℚ) * α ^ v + τ ^ v) ≤
      α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) - (ℓ : ℚ) * α ^ v + τ ^ v :=
    min_le_right _ _
  linarith only [hm_le, herr_mul, hcomb_lb]

private theorem twoTerm_lower_rat_helper {D n k₀ t₀ K : ℕ}
    (hD3 : 3 ≤ D) (hK : 16 * (D - 1) ≤ K)
    (hnK : 4 * (D - 1).factorial * K * (2 * K) ^ (D - 1) +
      K ^ (D - 1) * (D - 1).factorial * (2 ^ (D - 2) + (2 * K + D + 4) ^ (D - 1) * 4 * K) +
      8 * K * (shiftBound D + D + 4) ≤ n)
    (hkD : D + 1 ≤ k₀) (hk_le : k₀ ≤ n - 1)
    (htk : t₀ + 2 * (n / K) + 1 ≤ k₀) (hs_le : n / K ≤ t₀)
    (ht_h_le : t₀ + (D - 2) ≤ k₀ - n / K)
    (hb_ge_n : n / (8 * (D - 1)) ≤ (k₀ - 2 * (n / K) - n / K) / (D - 1))
    (hα_ge : (3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
      ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)) ≤ (k₀ : ℚ) / (n : ℚ))
    {w : EntryWord} (hw : ValidWord D w) (hx : hD D w = twoTermTarget D n k₀ t₀) :
    let v := D - 1
    let h := D - 2
    let α : ℚ := (k₀ : ℚ) / (n : ℚ)
    let τ : ℚ := (t₀ : ℚ) / (n : ℚ)
    let η : ℚ := 3 / (K : ℚ) + ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ shiftBound D ∧ (k₀ = n - 1 → ℓ = 1) ∧
      min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
        (ℓ : ℚ) * α ^ v + τ ^ v) - (errConst D : ℚ) * η ≤
        ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) / (n : ℚ) ^ v := by
  intro v h α τ η
  have hh1 : 1 ≤ h := Nat.le_sub_of_add_le hD3
  have hv1 : 1 ≤ v := Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3)
  have hK16 : 16 ≤ K := le_trans (Nat.le_mul_of_pos_right 16 hv1) hK
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (by decide : 0 < 16) hK16
  have hn_sh : 8 * K * (shiftBound D + D + 4) ≤ n := le_trans (Nat.le_add_left _ _) hnK
  have hn_pos_nat : 1 ≤ n :=
    le_trans (Nat.lt_of_lt_of_le (by decide : 0 < 8 * 1 * 4)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hK_pos_nat) (Nat.le_add_left 4 _))) hn_sh
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos_nat
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK_pos_nat
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := pow_pos hn_pos v
  have hv_fac_pos : (0 : ℚ) < ((Nat.factorial v : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos v
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hk_le_n : k₀ ≤ n := le_trans hk_le (Nat.sub_le n 1)
  have htk_le : t₀ ≤ k₀ :=
    le_trans (Nat.le_add_right t₀ (2 * (n / K))) (le_trans (Nat.le_succ _) htk)
  have hτα : τ ≤ α := div_le_div_of_nonneg_right (by exact_mod_cast htk_le) hn_pos.le
  have hτ1 : τ ≤ 1 :=
    le_trans hτα (by dsimp [α]; rw [div_le_one hn_pos]; exact_mod_cast hk_le_n)
  have hη0 : 0 ≤ η :=
    add_nonneg (div_nonneg (by norm_num) hK_pos.le) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  have hK_inv_η : 1 / (K : ℚ) ≤ η := by
    dsimp [η]
    have h0 : 0 ≤ ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have h1 : 1 / (K : ℚ) ≤ 3 / (K : ℚ) := div_le_div_of_nonneg_right (by norm_num) hK_pos.le
    linarith only [h0, h1]
  have h1_le_sh : 1 ≤ shiftBound D := by
    dsimp [shiftBound]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
      (Nat.add_pos_left (by decide) _)) (pow_pos (Nat.mul_pos (by decide) hv1) _)
  by_cases hW_big : 2 * n ^ v < wordDeficit D w
  · refine ⟨1, le_rfl, h1_le_sh, fun _ => rfl, ?_⟩
    have hmin_le : min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((1 : ℚ) * α ^ h - τ ^ h) -
        (1 : ℚ) * α ^ v + τ ^ v) - (errConst D : ℚ) * η ≤ 1 := by
      have hm := min_le_left (τ ^ v)
        (α * ((v : ℚ) / (h : ℚ)) * ((1 : ℚ) * α ^ h - τ ^ h) -
          (1 : ℚ) * α ^ v + τ ^ v)
      have hτv : τ ^ v ≤ 1 := pow_le_one₀ hτ0 hτ1
      have hnn : 0 ≤ (errConst D : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη0
      linarith only [hm, hτv, hnn]
    have hdef_ge :
        (2 : ℚ) ≤ ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) / (n : ℚ) ^ v := by
      have h1 : 2 * n ^ v ≤ Nat.factorial v * wordDeficit D w :=
        le_trans hW_big.le (Nat.le_mul_of_pos_left _ (Nat.factorial_pos v))
      have h1q :
          (2 : ℚ) * (n : ℚ) ^ v ≤ ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) := by
        exact_mod_cast h1
      exact (le_div_iff₀ hnv_pos).mpr h1q
    linarith only [hmin_le, hdef_ge]
  · push_neg at hW_big
    obtain ⟨hq_pos, hguard_q, hbeat, hb_pos⟩ :=
      twoTerm_lower_guards hD3 hK hnK hk_le htk hb_ge_n
    have hDn2 : D + 2 ≤ n :=
      le_trans (Nat.add_le_add_right hkD 1) (Nat.add_le_of_le_sub hn_pos_nat hk_le)
    obtain ⟨r₀, ℓ, hr₀_lo, hr₀_hi, hres⟩ := twoTerm_lower_core hD3
      hDn2 hkD hk_le hq_pos
      htk hs_le hb_pos hguard_q hbeat hw hx hW_big
    rcases hres with hcase0 | ⟨hℓ_info, hmain_z⟩
    · refine ⟨1, le_rfl, h1_le_sh, fun _ => rfl, ?_⟩
      set s_max := n / K
      have hfac_ge : ((t₀ - s_max : ℕ) : ℚ) ^ v ≤
          ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (t₀ - s_max) : ℚ) := by
        by_cases hts0 : t₀ - s_max = 0
        · rw [hts0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv1)]
          exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact_mod_cast factorial_mul_N_binom_ge v (t₀ - s_max) (Nat.pos_of_ne_zero hts0)
      have hdef_ge : ((t₀ - s_max : ℕ) : ℚ) ^ v / (n : ℚ) ^ v ≤
          ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) / (n : ℚ) ^ v := by
        have hW_q : (N_binom v (t₀ - s_max) : ℚ) ≤ (wordDeficit D w : ℚ) := by
          exact_mod_cast hcase0
        have h1 : ((t₀ - s_max : ℕ) : ℚ) ^ v ≤
            ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) :=
          le_trans hfac_ge (mul_le_mul_of_nonneg_left hW_q hv_fac_pos.le)
        exact div_le_div_of_nonneg_right h1 hnv_pos.le
      have hsub_q : ((t₀ - s_max : ℕ) : ℚ) / (n : ℚ) = τ - (s_max : ℚ) / (n : ℚ) := by
        dsimp [τ]; rw [Nat.cast_sub hs_le, sub_div]
      have hs_le_η : (s_max : ℚ) / (n : ℚ) ≤ η := by
        have h2 : (s_max : ℚ) / (n : ℚ) ≤ 1 / (K : ℚ) := by
          rw [div_le_div_iff₀ hn_pos hK_pos, one_mul]
          exact_mod_cast (Nat.div_mul_le_self n K : s_max * K ≤ n)
        exact le_trans h2 hK_inv_η
      have hs_le_τ : (s_max : ℚ) / (n : ℚ) ≤ τ :=
        div_le_div_of_nonneg_right (by exact_mod_cast hs_le) hn_pos.le
      have hsn_nn : 0 ≤ (s_max : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hpow_sub := rat_pow_sub_ge_of_le_one hτ0 hτ1 hsn_nn hs_le_τ v
      rw [← div_pow, hsub_q] at hdef_ge
      have h3_le : (3 : ℚ) ^ v * ((s_max : ℚ) / (n : ℚ)) ≤ (errConst D : ℚ) * η := by
        have h3v_le : (3 : ℚ) ^ v ≤ (errConst D : ℚ) := by
          have h1 : 3 ^ v ≤ errConst D := by
            dsimp [errConst]
            have h3p : 3 ^ v ≤ 3 * D * 3 ^ v + 1 :=
              le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide)
                (lt_of_lt_of_le (by decide : 0 < 3) hD3))) (Nat.le_succ _)
            exact le_trans h3p (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          exact_mod_cast h1
        exact mul_le_mul h3v_le hs_le_η hsn_nn (Nat.cast_nonneg _)
      exact le_trans (sub_le_sub (min_le_left _ _) h3_le) (le_trans hpow_sub hdef_ge)
    · have htn : t₀ ≤ n := le_trans htk_le hk_le_n
      obtain ⟨hℓ1, hℓ_sh, hℓ_n1⟩ :=
        twoTerm_lower_ell_bound hD3 hK hn_sh hk_le hr₀_lo hr₀_hi hb_ge_n htn hℓ_info
      refine ⟨ℓ, hℓ1, hℓ_sh, hℓ_n1, ?_⟩
      exact twoTerm_lower_rat_main hD3 hK hn_sh hk_le htk hs_le ht_h_le hα_ge hr₀_lo hℓ1 hℓ_sh
        hmain_z

private theorem le_delta_nest_rat {D n x : ℕ} (hD3 : 3 ≤ D) (hn : 1 ≤ n)
    (hne : ∃ w : EntryWord, ValidWord D w ∧ hD D w = x) (B : ℚ)
    (hB : ∀ w : EntryWord, ValidWord D w → hD D w = x →
      B ≤ ((Nat.factorial (D - 1) : ℕ) : ℚ) * (wordDeficit D w : ℚ) / (n : ℚ) ^ (D - 1)) :
    B ≤ ((Nat.factorial (D - 1) : ℕ) : ℚ) * (delta_nest D x : ℚ) / (n : ℚ) ^ (D - 1) := by
  let v := D - 1
  have hv_fac_pos : (0 : ℚ) < ((Nat.factorial v : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos v
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := by positivity
  set L : ℕ := Nat.ceil (B * (n : ℚ) ^ v / ((Nat.factorial v : ℕ) : ℚ))
  have hL : L ≤ delta_nest D x := by
    refine le_delta_nest_of_forall hne fun w hw hx => ?_
    have hBw := hB w hw hx
    have hmul : B * (n : ℚ) ^ v / ((Nat.factorial v : ℕ) : ℚ) ≤ (wordDeficit D w : ℚ) := by
      rw [div_le_iff₀ hv_fac_pos]
      have h1 : B * (n : ℚ) ^ v ≤ ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) :=
        (le_div_iff₀ hnv_pos).mp hBw
      linarith
    have hL_le : L ≤ wordDeficit D w := Nat.ceil_le.mpr hmul
    have hphi := Phi_hD_le_hD1 (by omega : 1 ≤ D) hw
    rw [hx] at hphi
    dsimp [wordDeficit] at hL_le
    rw [hx] at hL_le
    omega
  have hceil := Nat.le_ceil (B * (n : ℚ) ^ v / ((Nat.factorial v : ℕ) : ℚ))
  have hL_q : (L : ℚ) ≤ (delta_nest D x : ℚ) := by exact_mod_cast hL
  have h1 : B * (n : ℚ) ^ v ≤ ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D x : ℚ) := by
    have h2 : B * (n : ℚ) ^ v / ((Nat.factorial v : ℕ) : ℚ) ≤ (delta_nest D x : ℚ) :=
      le_trans hceil hL_q
    have h3 := (div_le_iff₀ hv_fac_pos).mp h2
    linarith
  exact (le_div_iff₀ hnv_pos).mpr h1

private theorem peak_branch_ge_tau_pow {v h : ℕ} (hh1 : 1 ≤ h) (hv : v = h + 1)
    {α τ : ℚ} (hα0 : 0 ≤ α) (_hτ0 : 0 ≤ τ) (hvτ : (v : ℚ) * τ ^ h ≤ α ^ h) :
    τ ^ v ≤ α * ((v : ℚ) / (h : ℚ)) * ((1 : ℚ) * α ^ h - τ ^ h) - (1 : ℚ) * α ^ v + τ ^ v := by
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh1
  have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
  have hα_pow : α * α ^ h = α ^ v := by rw [hv, pow_succ']
  have hsub : (h : ℚ) / (v : ℚ) * α ^ h ≤ α ^ h - τ ^ h := by
    have h1 : τ ^ h ≤ α ^ h / (v : ℚ) := (le_div_iff₀' hv_pos).mpr hvτ
    have h2 : α ^ h - α ^ h / (v : ℚ) = ((v : ℚ) - 1) / (v : ℚ) * α ^ h := by
      field_simp [hv_pos.ne']
    have hv1 : (v : ℚ) - 1 = (h : ℚ) := by rw [hv]; push_cast; ring
    rw [hv1] at h2
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ α * ((v : ℚ) / (h : ℚ)))
  have hid : α * ((v : ℚ) / (h : ℚ)) * ((h : ℚ) / (v : ℚ) * α ^ h) = α ^ v := by
    have heq : (v : ℚ) / (h : ℚ) * ((h : ℚ) / (v : ℚ)) = 1 := by
      field_simp [hh_pos.ne', hv_pos.ne']
    calc α * ((v : ℚ) / (h : ℚ)) * ((h : ℚ) / (v : ℚ) * α ^ h)
        = (α * α ^ h) * ((v : ℚ) / (h : ℚ) * ((h : ℚ) / (v : ℚ))) := by ring
      _ = α ^ v * 1 := by rw [hα_pow, heq]
      _ = α ^ v := mul_one _
  rw [hid] at hmul
  linarith

theorem sharpBandLaw_all_D (D : ℕ) (hD3 : 3 ≤ D) : SharpBandLaw D := by
  let v := D - 1
  let h := D - 2
  have hv2 : 2 ≤ v := by omega
  have hh1 : 1 ≤ h := by omega
  have hv_eq : v = h + 1 := by omega
  constructor
  · intro ε hε
    obtain ⟨N₁, Cbnd, _, hbound⟩ := band_excess_rational_le D hD3
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (Cbnd : ℚ) ^ 2 / ε ^ 2)
    refine ⟨max N₁ (max N₂ 1), fun n x hn hx1 hx2 => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_pos_nat : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos_nat
    have hbr := hbound n x hn1 hx1 hx2
    have hsqrt_sq : ((Nat.sqrt n + 1 : ℕ) : ℚ) ^ 2 ≤ 4 * (n : ℚ) := by
      have hsp : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn_pos_nat
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hnat : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by nlinarith
      exact_mod_cast hnat
    have herr_le : (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) / (n : ℚ) ≤ ε := by
      rw [div_le_iff₀ hn_pos]
      have hN₂_lt : 4 * (Cbnd : ℚ) ^ 2 / ε ^ 2 < (n : ℚ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
      have hmul : 4 * (Cbnd : ℚ) ^ 2 < (n : ℚ) * ε ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN₂_lt
      have hsq_le : ((Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ)) ^ 2 ≤ (ε * (n : ℚ)) ^ 2 := by
        calc ((Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ)) ^ 2
            = (Cbnd : ℚ) ^ 2 * ((Nat.sqrt n + 1 : ℕ) : ℚ) ^ 2 := by ring
          _ ≤ (Cbnd : ℚ) ^ 2 * (4 * (n : ℚ)) := mul_le_mul_of_nonneg_left hsqrt_sq (by positivity)
          _ = (4 * (Cbnd : ℚ) ^ 2) * (n : ℚ) := by ring
          _ ≤ ((n : ℚ) * ε ^ 2) * (n : ℚ) := mul_le_mul_of_nonneg_right hmul.le hn_pos.le
          _ = (ε * (n : ℚ)) ^ 2 := by ring
      have ha_nn : 0 ≤ (Cbnd : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) := by positivity
      have hb_pos : 0 < ε * (n : ℚ) := mul_pos hε hn_pos
      nlinarith
    dsimp [scaledExcess]
    linarith
  · intro ε hε
    let gap_pos : ℚ := min (1 / (4 * (v : ℚ)) ^ v) (ε / (2 * (v : ℚ) ^ v * (3 : ℚ) ^ h))
    have hgap_pos : 0 < gap_pos := by positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (6 * ((errConst D : ℕ) : ℚ) / gap_pos)
    set K := max (16 * D) K₀
    have hK_16v : 16 * v ≤ K := by dsimp [K, v]; omega
    have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
    let Ctop_n : ℚ := 2 * ((errConst D : ℕ) : ℚ) * ((shiftBound D + D + 2 : ℕ) : ℚ)
    let Ctau_n : ℚ := (3 : ℚ) ^ v * ((v : ℚ) + 1) * (3 : ℚ) ^ h
    let Cex_n : ℚ := max (Ctop_n / gap_pos) (2 * Ctau_n / ε)
    let N_guard : ℕ :=
      4 * v.factorial * K * (2 * K) ^ v +
        K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) +
        8 * K * (shiftBound D + D + 4) +
        16 * K * D + 12
    obtain ⟨N_n, hN_n⟩ := exists_nat_gt (max Cex_n (2 * ((v : ℚ) + 1) * (3 : ℚ) ^ h))
    refine ⟨max N_guard N_n, fun n hn => ?_⟩
    have hn_g : N_guard ≤ n := le_trans (le_max_left _ _) hn
    have hn_n : N_n ≤ n := le_trans (le_max_right _ _) hn
    have hn_12 : 12 ≤ n := le_trans (Nat.le_add_left _ _) hn_g
    have hnK_s :
        4 * (D - 1).factorial * K * (2 * K) ^ (D - 1) +
          K ^ (D - 1) * (D - 1).factorial *
            (2 ^ (D - 2) + (2 * K + D + 4) ^ (D - 1) * 4 * K) +
          8 * K * (shiftBound D + D + 4) ≤ n :=
      le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hn_g)
    have hn4D : 4 * D ≤ n := by
      have h16KD : 16 * K * D ≤ n :=
        le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hn_g)
      have hK1 : 1 ≤ K := by omega
      have : 4 * D ≤ 16 * K * D := by
        calc 4 * D ≤ 16 * D := by omega
          _ = 16 * 1 * D := by ring
          _ ≤ 16 * K * D := by gcongr
      omega
    obtain ⟨ht_le, ht_spec, ht_2v, ht_lt_n1, ht_max, ht_lb⟩ := peakT_bounds hD3 hn4D
    have hband := twoTermTarget_band hD3 (by omega : n - 1 + 1 ≤ n) ht_le
    refine ⟨hband.1, hband.2, ?_⟩
    have hhk_D : D + 1 ≤ n - 1 := by omega
    have h2_sub : n ≤ 2 * v * (n - peakT D n) := by
      have h1 : 2 * v * peakT D n + 1 ≤ (2 * v - 1) * n := ht_2v
      have hsub : (2 * v - 1) * n + n = 2 * v * n := by
        calc (2 * v - 1) * n + n = ((2 * v - 1) + 1) * n := by ring
          _ = 2 * v * n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * v)]
      have hmul_sub : 2 * v * (n - peakT D n) + 2 * v * peakT D n = 2 * v * n := by
        rw [← mul_add, Nat.sub_add_cancel (by omega : peakT D n ≤ n)]
      omega
    have hsub_ge : n / (2 * v) ≤ n - peakT D n := by
      have hm : 2 * v * (n / (2 * v)) ≤ 2 * v * (n - peakT D n) :=
        le_trans (Nat.mul_div_le n (2 * v)) h2_sub
      exact Nat.le_of_mul_le_mul_left hm (by omega)
    have h3_div : 2 * (n / K) + D + 2 ≤ n / (2 * v) := by
      have hmul : 2 * v * (2 * (n / K) + D + 2) ≤ n := by
        have h1' : 2 * v * (2 * (n / K)) ≤ n / 2 := by
          have hK2 : 8 * v * (n / K) ≤ n := by
            have : 8 * v * (n / K) ≤ K * (n / K) := Nat.mul_le_mul_right _ (by omega)
            exact le_trans this (Nat.mul_div_le n K)
          have hmul_eq : 2 * (2 * v * (2 * (n / K))) = 8 * v * (n / K) := by ring
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
            (by rw [mul_comm, hmul_eq]; exact hK2)
        have h2' : 2 * v * (D + 2) ≤ n / 2 := by
          have hvD : v ≤ D := by omega
          have hD2 : D + 2 ≤ 2 * D := by omega
          have h1'' : 2 * (2 * v * (D + 2)) ≤ 8 * D * D := by
            calc 2 * (2 * v * (D + 2)) = 4 * (v * (D + 2)) := by ring
              _ ≤ 4 * (D * (2 * D)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hvD hD2)
              _ = 8 * D * D := by ring
          have h2'' : 8 * D * D ≤ 16 * K * D := by
            have hKD : 8 * D ≤ 16 * K := by
              have : 16 * D ≤ K := by dsimp [K]; omega
              omega
            calc 8 * D * D = (8 * D) * D := rfl
              _ ≤ (16 * K) * D := Nat.mul_le_mul_right D hKD
              _ = 16 * K * D := rfl
          have h3'' : 16 * K * D ≤ n :=
            le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hn_g)
          have h4mul : 2 * (2 * v * (D + 2)) ≤ n := le_trans (le_trans h1'' h2'') h3''
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by rw [mul_comm]; exact h4mul)
        rw [add_assoc (2 * (n / K)) D 2, mul_add]
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * v)).mpr (by rw [mul_comm]; exact hmul)
    have htk : peakT D n + 2 * (n / K) + 1 ≤ n - 1 := by omega
    have hs_le : n / K ≤ peakT D n := by
      have h1 : n / K ≤ n / (2 * v) := Nat.div_le_div_left (by omega : 2 * v ≤ K) (by omega)
      exact le_trans h1 ht_lb
    have ht_h_le : peakT D n + h ≤ n - 1 - n / K := by omega
    have hb_ge_n : n / (8 * v) ≤ (n - 1 - 2 * (n / K) - n / K) / v := by
      have h1 : n / 2 ≤ n - 1 - 2 * (n / K) - n / K := by
        have hK3 : 3 * (n / K) ≤ n / 4 := by
          have : 12 * (n / K) ≤ K * (n / K) := Nat.mul_le_mul_right _ (by omega)
          have hKm := le_trans this (Nat.mul_div_le n K)
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr (by omega)
        have hm2 := Nat.mul_div_le n 2
        have hm4 := Nat.mul_div_le n 4
        omega
      have h2 : n / (8 * v) ≤ (n / 2) / v := by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left (by omega) (by omega)
      exact le_trans h2 (Nat.div_le_div_right h1)
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hn_12
    have hα_ge : (3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
        ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)) ≤ ((n - 1 : ℕ) : ℚ) / (n : ℚ) := by
      have hnat : 3 * (3 * n + K * (shiftBound D + D + 2)) ≤ K * (n - 1) := by
        have hK1 : 16 * D ≤ K := by dsimp [K]; omega
        have h1 : 9 * n ≤ K * n / 2 := by
          have : 18 ≤ K := by omega
          have h18 : 18 * n ≤ K * n := Nat.mul_le_mul_right n this
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by rw [mul_comm]; omega)
        have h2 : 3 * K * (shiftBound D + D + 2) ≤ K * n / 3 := by
          have h9_n : 9 * (shiftBound D + D + 2) ≤ n := by
            have h8K : 8 * K * (shiftBound D + D + 4) ≤ n := by dsimp [N_guard] at hn_g; omega
            have h9 : 9 * (shiftBound D + D + 2) ≤ 8 * K * (shiftBound D + D + 4) :=
              Nat.mul_le_mul (by omega : 9 ≤ 8 * K) (by omega)
            exact le_trans h9 h8K
          have h9K : 9 * K * (shiftBound D + D + 2) ≤ K * n := by
            calc 9 * K * (shiftBound D + D + 2) = K * (9 * (shiftBound D + D + 2)) := by ring
              _ ≤ K * n := Nat.mul_le_mul_left K h9_n
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mpr (by
            rw [mul_comm]
            calc 3 * (3 * K * (shiftBound D + D + 2)) =
                9 * K * (shiftBound D + D + 2) := by ring
              _ ≤ K * n := h9K)
        have h3 : K ≤ K * n / 6 := by
          have : 6 ≤ n := by omega
          have h6K : 6 * K ≤ K * n := by
            calc 6 * K = K * 6 := Nat.mul_comm 6 K
              _ ≤ K * n := Nat.mul_le_mul_left K this
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 6)).mpr (by rw [mul_comm]; exact h6K)
        have hd2 := Nat.mul_div_le (K * n) 2
        have hd3 := Nat.mul_div_le (K * n) 3
        have hd6 := Nat.mul_div_le (K * n) 6
        have hKn : K * (n - 1) = K * n - K := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [show 3 * (3 * n + K * (shiftBound D + D + 2)) =
          9 * n + 3 * K * (shiftBound D + D + 2) by ring]
        omega
      refine le_of_mul_le_mul_left ?_ (mul_pos hK_pos hn_pos)
      have hq : ((3 * (3 * n + K * (shiftBound D + D + 2)) : ℕ) : ℚ) ≤
          ((K * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      calc (K : ℚ) * (n : ℚ) * ((3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
            ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)))
          = ((3 * (3 * n + K * (shiftBound D + D + 2)) : ℕ) : ℚ) := by
            push_cast; field_simp
        _ ≤ ((K * (n - 1) : ℕ) : ℚ) := hq
        _ = (K : ℚ) * (n : ℚ) * (((n - 1 : ℕ) : ℚ) / (n : ℚ)) := by
            rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
    set τ : ℚ := (peakT D n : ℚ) / (n : ℚ)
    set α : ℚ := ((n - 1 : ℕ) : ℚ) / (n : ℚ)
    set η : ℚ := 3 / (K : ℚ) + ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)
    set δ₀ : ℚ := (errConst D : ℚ) * η
    have hτ_lb_rat : 1 / (4 * (v : ℚ)) ≤ τ := by
      dsimp [τ]
      rw [div_le_div_iff₀ (by positivity) hn_pos, one_mul]
      have h1 : n ≤ 4 * v * peakT D n := by
        have h2v_pos : 0 < 2 * v :=
          Nat.mul_pos (by decide) (Nat.le_sub_of_add_le (le_trans (by decide : 1 + 1 ≤ 3) hD3))
        have hdiv := Nat.div_add_mod n (2 * v)
        have hml := Nat.mod_lt n h2v_pos
        have h2v_le : 2 * v ≤ n := by omega
        have hdiv1 : 1 ≤ n / (2 * v) := Nat.div_pos h2v_le h2v_pos
        have hle1 : 2 * v ≤ 2 * v * (n / (2 * v)) := Nat.le_mul_of_pos_right _ hdiv1
        calc n = 2 * v * (n / (2 * v)) + n % (2 * v) := hdiv.symm
          _ ≤ 2 * v * (n / (2 * v)) + 2 * v := by omega
          _ ≤ 2 * v * (n / (2 * v)) + 2 * v * (n / (2 * v)) := Nat.add_le_add_left hle1 _
          _ = 4 * v * (n / (2 * v)) := by ring
          _ ≤ 4 * v * peakT D n := Nat.mul_le_mul_left _ ht_lb
      calc (n : ℚ) ≤ ((4 * v * peakT D n : ℕ) : ℚ) := by exact_mod_cast h1
        _ = (peakT D n : ℚ) * (4 * (v : ℚ)) := by push_cast; ring
    have hτv_lb : 1 / (4 * (v : ℚ)) ^ v ≤ τ ^ v := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hτ_lb_rat v
    have hδ₀_le_gap : δ₀ ≤ gap_pos := by
      have hK_part : (errConst D : ℚ) * (3 / (K : ℚ)) ≤ gap_pos / 2 := by
        have hK_gt : 6 * ((errConst D : ℕ) : ℚ) / gap_pos < (K : ℚ) :=
          lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right (16 * D) K₀)
        have hmul := (div_lt_iff₀ hgap_pos).mp hK_gt
        have hmul' : (errConst D : ℚ) * 6 < gap_pos * (K : ℚ) := by
          calc (errConst D : ℚ) * 6 = 6 * ((errConst D : ℕ) : ℚ) := by ring
            _ < (K : ℚ) * gap_pos := hmul
            _ = gap_pos * (K : ℚ) := by ring
        have herr_nn : (0 : ℚ) ≤ (errConst D : ℚ) := Nat.cast_nonneg _
        have hle : (errConst D : ℚ) * 3 ≤ gap_pos * (K : ℚ) / 2 := by
          linarith only [hmul', herr_nn]
        calc (errConst D : ℚ) * (3 / (K : ℚ)) = ((errConst D : ℚ) * 3) / (K : ℚ) := by ring
          _ ≤ (gap_pos * (K : ℚ) / 2) / (K : ℚ) := div_le_div_of_nonneg_right hle hK_pos.le
          _ = (gap_pos / 2) * ((K : ℚ) / (K : ℚ)) := by ring
          _ = gap_pos / 2 := by rw [div_self hK_pos.ne', mul_one]
      have hn_part : (errConst D : ℚ) * (((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)) ≤
          gap_pos / 2 := by
        have hN_gt : Ctop_n / gap_pos < (n : ℚ) := by
          have h1 : Cex_n < (n : ℚ) :=
            lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_n (by exact_mod_cast hn_n))
          exact lt_of_le_of_lt (le_max_left _ _) h1
        have hmul := (div_lt_iff₀ hgap_pos).mp hN_gt
        have hle : (errConst D : ℚ) * ((shiftBound D + D + 2 : ℕ) : ℚ) ≤
            gap_pos * (n : ℚ) / 2 := by
          dsimp [Ctop_n] at hmul
          rw [mul_comm (n : ℚ) gap_pos, mul_assoc 2] at hmul
          have herr_nn : (0 : ℚ) ≤
              (errConst D : ℚ) * ((shiftBound D + D + 2 : ℕ) : ℚ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith only [hmul, herr_nn]
        calc (errConst D : ℚ) * (((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ))
            = ((errConst D : ℚ) * ((shiftBound D + D + 2 : ℕ) : ℚ)) / (n : ℚ) := by ring
          _ ≤ (gap_pos * (n : ℚ) / 2) / (n : ℚ) := div_le_div_of_nonneg_right hle hn_pos.le
          _ = (gap_pos / 2) * ((n : ℚ) / (n : ℚ)) := by ring
          _ = gap_pos / 2 := by rw [div_self hn_pos.ne', mul_one]
      dsimp [δ₀, η]
      rw [mul_add]
      linarith only [hK_part, hn_part]
    have hδ₀_nn : 0 ≤ δ₀ := by positivity
    have hδ₀_le_τv : δ₀ ≤ τ ^ v := le_trans hδ₀_le_gap (le_trans (min_le_left _ _) hτv_lb)
    have hδ₀_le_ε : (v : ℚ) ^ v * (3 : ℚ) ^ h * δ₀ ≤ ε / 2 := by
      have h1 : δ₀ ≤ ε / (2 * (v : ℚ) ^ v * (3 : ℚ) ^ h) :=
        le_trans hδ₀_le_gap (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (v : ℚ) ^ v * (3 : ℚ) ^ h)
      have heq : (v : ℚ) ^ v * (3 : ℚ) ^ h * (ε / (2 * (v : ℚ) ^ v * (3 : ℚ) ^ h)) = ε / 2 := by
        have h3p : (3 : ℚ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
        have hvp : (v : ℚ) ^ v ≠ 0 := by positivity
        calc (v : ℚ) ^ v * (3 : ℚ) ^ h * (ε / (2 * (v : ℚ) ^ v * (3 : ℚ) ^ h))
            = (ε / 2) * (((v : ℚ) ^ v * (3 : ℚ) ^ h) / ((v : ℚ) ^ v * (3 : ℚ) ^ h)) := by ring
          _ = ε / 2 := by rw [div_self (mul_ne_zero hvp h3p), mul_one]
      linarith only [hmul, heq]
    have hn_D2_s : D + 2 ≤ n := le_trans (by omega : D + 2 ≤ 4 * D) hn4D
    have hn_pos_s : 0 < n := lt_of_lt_of_le (by decide : 0 < 12) hn_12
    obtain ⟨w₀, hw₀_val, hw₀_hD, _⟩ :=
      W_twoTerm_upper hD3 hn_D2_s hhk_D ht_lt_n1 le_rfl
    have hrat_lb : τ ^ v - δ₀ ≤
        ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D (peakTarget D n) : ℚ) / (n : ℚ) ^ v := by
      refine le_delta_nest_rat hD3 hn_pos_s ⟨w₀, hw₀_val, hw₀_hD⟩ (τ ^ v - δ₀) fun w hw hx => ?_
      obtain ⟨ℓ, _, _, hℓ_n1, hcore⟩ := twoTerm_lower_rat_helper hD3 hK_16v
        hnK_s hhk_D le_rfl htk hs_le ht_h_le hb_ge_n hα_ge hw hx
      have hℓ_eq : ℓ = 1 := hℓ_n1 rfl
      rw [hℓ_eq] at hcore
      have hvτ_q : (v : ℚ) * τ ^ h ≤ α ^ h := by
        dsimp [τ, α]
        have h1 : ((v * peakT D n ^ h : ℕ) : ℚ) ≤ (((n - 1) ^ h : ℕ) : ℚ) := by
          exact_mod_cast ht_spec
        push_cast at h1
        rw [div_pow, div_pow]
        have heq : (v : ℚ) * ((peakT D n : ℚ) ^ h / (n : ℚ) ^ h) =
            ((v : ℚ) * (peakT D n : ℚ) ^ h) / (n : ℚ) ^ h := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hbr := peak_branch_ge_tau_pow hh1 hv_eq (by positivity) (by positivity) hvτ_q
      rw [Nat.cast_one] at hcore
      change min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((1 : ℚ) * α ^ h - τ ^ h) -
          (1 : ℚ) * α ^ v + τ ^ v) - (errConst D : ℚ) * η ≤ _ at hcore
      rwa [min_eq_left hbr] at hcore
    have hτ0 : 0 ≤ τ := by positivity
    have hτ1 : τ ≤ 1 := by
      dsimp [τ]; rw [div_le_one hn_pos]; exact_mod_cast (by omega : peakT D n ≤ n)
    have hτv1 : τ ^ v ≤ 1 := pow_le_one₀ hτ0 hτ1
    have hpow_h : ((τ ^ v) ^ h - (3 : ℚ) ^ h * δ₀) ≤
        (((Nat.factorial v : ℕ) : ℚ) * (delta_nest D (peakTarget D n) : ℚ) / (n : ℚ) ^ v) ^ h := by
      have h1 := rat_pow_sub_ge_of_le_one (pow_nonneg hτ0 v) hτv1 hδ₀_nn hδ₀_le_τv h
      have h2 : (τ ^ v - δ₀) ^ h ≤ (((Nat.factorial v : ℕ) : ℚ) *
          (delta_nest D (peakTarget D n) : ℚ) / (n : ℚ) ^ v) ^ h :=
        pow_le_pow_left₀ (sub_nonneg.mpr hδ₀_le_τv) hrat_lb h
      linarith only [h1, h2]
    have hid_v : (v : ℚ) ^ v * (τ ^ v) ^ h = ((v : ℚ) * τ ^ h) ^ v := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm v h]
    have hvτ_lb : 1 - ((v : ℚ) + 1) * (3 : ℚ) ^ h / (n : ℚ) ≤ (v : ℚ) * τ ^ h := by
      have hmax_q : (((n - 1 : ℕ) : ℚ) / (n : ℚ)) ^ h <
          (v : ℚ) * (τ + 1 / (n : ℚ)) ^ h := by
        have h1 : (((n - 1) ^ h : ℕ) : ℚ) < ((v * (peakT D n + 1) ^ h : ℕ) : ℚ) := by
          exact_mod_cast ht_max
        push_cast at h1
        rw [div_pow]
        have h2 : (((n - 1 : ℕ) : ℚ) ^ h) / (n : ℚ) ^ h <
            ((v : ℚ) * ((peakT D n : ℚ) + 1) ^ h) / (n : ℚ) ^ h :=
          div_lt_div_of_pos_right h1 (by positivity)
        have heq2 : ((v : ℚ) * ((peakT D n : ℚ) + 1) ^ h) / (n : ℚ) ^ h =
            (v : ℚ) * (τ + 1 / (n : ℚ)) ^ h := by
          dsimp [τ]
          rw [mul_div_assoc, ← div_pow, add_div]
        linarith only [h2, heq2]
      have h1n_le1 : 1 / (n : ℚ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
      have hpow_up := rat_pow_add_le_of_le_one hτ0 hτ1 (by positivity) h1n_le1 h
      have hpow_dn : 1 - (3 : ℚ) ^ h / (n : ℚ) ≤ (((n - 1 : ℕ) : ℚ) / (n : ℚ)) ^ h := by
        have hsub : ((n - 1 : ℕ) : ℚ) / (n : ℚ) = 1 - 1 / (n : ℚ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), sub_div, div_self hn_pos.ne']
          simp
        rw [hsub]
        have h1 := rat_pow_sub_ge_of_le_one zero_le_one le_rfl (by positivity) h1n_le1 h
        simp only [one_pow, mul_one_div] at h1
        exact h1
      have h3 : (v : ℚ) * (τ + 1 / (n : ℚ)) ^ h ≤
          (v : ℚ) * (τ ^ h + (3 : ℚ) ^ h / (n : ℚ)) := by
        have heq : (3 : ℚ) ^ h * (1 / (n : ℚ)) = (3 : ℚ) ^ h / (n : ℚ) := by ring
        rw [heq] at hpow_up
        exact mul_le_mul_of_nonneg_left hpow_up (by positivity)
      have h4 :
          1 - (3 : ℚ) ^ h / (n : ℚ) ≤ (v : ℚ) * τ ^ h + (v : ℚ) * ((3 : ℚ) ^ h / (n : ℚ)) :=
        calc 1 - (3 : ℚ) ^ h / (n : ℚ) ≤ (((n - 1 : ℕ) : ℚ) / (n : ℚ)) ^ h := hpow_dn
          _ ≤ (v : ℚ) * (τ + 1 / (n : ℚ)) ^ h := hmax_q.le
          _ ≤ (v : ℚ) * (τ ^ h + (3 : ℚ) ^ h / (n : ℚ)) := h3
          _ = (v : ℚ) * τ ^ h + (v : ℚ) * ((3 : ℚ) ^ h / (n : ℚ)) := by ring
      have heq_rhs : ((v : ℚ) + 1) * (3 : ℚ) ^ h / (n : ℚ) =
          (v : ℚ) * ((3 : ℚ) ^ h / (n : ℚ)) + (3 : ℚ) ^ h / (n : ℚ) := by ring
      linarith only [h4, heq_rhs]
    have hvτ_ge0 : 0 ≤ 1 - ((v : ℚ) + 1) * (3 : ℚ) ^ h / (n : ℚ) := by
      have hgt : 2 * ((v : ℚ) + 1) * (3 : ℚ) ^ h < (n : ℚ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN_n (by exact_mod_cast hn_n))
      rw [sub_nonneg, div_le_one hn_pos]
      have hv3_nn : 0 ≤ ((v : ℚ) + 1) * (3 : ℚ) ^ h := by positivity
      linarith only [hgt, hv3_nn]
    have hvτ_le1 : ((v : ℚ) + 1) * (3 : ℚ) ^ h / (n : ℚ) ≤ 1 := by linarith only [hvτ_ge0]
    have hvτ_pow : 1 - Ctau_n / (n : ℚ) ≤ ((v : ℚ) * τ ^ h) ^ v := by
      have h1 := rat_pow_sub_ge_of_le_one zero_le_one le_rfl (by positivity) hvτ_le1 v
      have h2 : (1 - ((v : ℚ) + 1) * (3 : ℚ) ^ h / (n : ℚ)) ^ v ≤ ((v : ℚ) * τ ^ h) ^ v :=
        pow_le_pow_left₀ hvτ_ge0 hvτ_lb v
      have heq : (3 : ℚ) ^ v * (((v : ℚ) + 1) * (3 : ℚ) ^ h / (n : ℚ)) = Ctau_n / (n : ℚ) := by
        dsimp [Ctau_n]; ring
      rw [one_pow, heq] at h1
      linarith only [h1, h2]
    have hCtau_le_ε : Ctau_n / (n : ℚ) ≤ ε / 2 := by
      have h1 : 2 * Ctau_n / ε < (n : ℚ) :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_n (by exact_mod_cast hn_n)))
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_le_iff₀ hn_pos]
      rw [mul_comm (n : ℚ) ε] at h2
      linarith only [h2]
    have hmul_pow := mul_le_mul_of_nonneg_left hpow_h (by positivity : 0 ≤ (v : ℚ) ^ v)
    rw [mul_sub, hid_v, ← mul_assoc] at hmul_pow
    dsimp [scaledExcess]
    linarith only [hmul_pow, hvτ_pow, hCtau_le_ε, hδ₀_le_ε]

theorem band_max_const_lower (D : ℕ) (hD3 : 3 ≤ D) (C : ℚ) (_hC0 : 0 < C)
    (hC : ((D - 1 : ℕ) : ℚ) ^ (D - 1) *
      (((Nat.factorial (D - 1) : ℕ) : ℚ) * C) ^ (D - 2) < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x : ℕ,
      N_binom D (n - 1) < x ∧ x ≤ N_binom D n ∧ C * (n : ℚ) ^ (D - 1) < (delta_nest D x : ℚ) := by
  let v := D - 1
  let h := D - 2
  have hh1 : 1 ≤ h := by omega
  let crat : ℚ := (v : ℚ) ^ v * (((Nat.factorial v : ℕ) : ℚ) * C) ^ h
  set ε : ℚ := (1 - crat) / 2
  have hε : 0 < ε := by dsimp [ε, crat, v, h]; linarith
  obtain ⟨N, hN⟩ := (sharpBandLaw_all_D D hD3).2 ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨hx1, hx2, hsc⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨peakTarget D n, hx1, hx2, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    exact_mod_cast (le_trans (le_max_right N 1) hn : 1 ≤ n)
  have hlt : crat < scaledExcess D n (peakTarget D n) := by
    dsimp [ε] at hsc; linarith
  dsimp [crat, scaledExcess] at hlt
  have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
  have hv_pow_pos : (0 : ℚ) < (v : ℚ) ^ v := pow_pos hv_pos v
  have hpow_lt := lt_of_mul_lt_mul_left hlt hv_pow_pos.le
  have hratio_lt : ((Nat.factorial v : ℕ) : ℚ) * C <
      ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D (peakTarget D n) : ℚ) / (n : ℚ) ^ v := by
    by_contra hle
    push_neg at hle
    have := pow_le_pow_left₀ (by positivity) hle h
    linarith
  have hv_fac_pos : (0 : ℚ) < ((Nat.factorial v : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos v
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := by positivity
  rw [lt_div_iff₀ hnv_pos] at hratio_lt
  have hmul : ((Nat.factorial v : ℕ) : ℚ) * (C * (n : ℚ) ^ v) <
      ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D (peakTarget D n) : ℚ) := by
    linarith
  exact lt_of_mul_lt_mul_left hmul hv_fac_pos.le

theorem rationalPeak4_lower_limit :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      N_binom 4 (n - 1) < rationalPeak4 n ∧ rationalPeak4 n ≤ N_binom 4 n ∧
        (32 : ℚ) / 1029 - ε ≤ (delta_nest 4 (rationalPeak4 n) : ℚ) / (n : ℚ) ^ 3 := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 * ((errConst 4 : ℕ) : ℚ) / ε)
  set K := max 64 K₀
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  let N_guard : ℕ :=
    4 * (3 : ℕ).factorial * K * (2 * K) ^ 3 +
      K ^ 3 * (3 : ℕ).factorial * (2 ^ 2 + (2 * K + 4 + 4) ^ 3 * 4 * K) +
      8 * K * (shiftBound 4 + 4 + 4) + 64 * K + 200
  let Ctot : ℚ := 4 * ((errConst 4 : ℕ) : ℚ) * ((shiftBound 4 + 6 : ℕ) : ℚ) + 32
  obtain ⟨N_n, hN_n⟩ := exists_nat_gt (Ctot / ε)
  refine ⟨max N_guard N_n, fun n hn => ?_⟩
  have hn_g : N_guard ≤ n := le_trans (le_max_left _ _) hn
  have hn_n : N_n ≤ n := le_trans (le_max_right _ _) hn
  have hn_200 : 200 ≤ n := le_trans (Nat.le_add_left _ _) hn_g
  have hn_K_4 :
      4 * (4 - 1).factorial * K * (2 * K) ^ (4 - 1) +
        K ^ (4 - 1) * (4 - 1).factorial *
          (2 ^ (4 - 2) + (2 * K + 4 + 4) ^ (4 - 1) * 4 * K) +
        8 * K * (shiftBound 4 + 4 + 4) ≤ n :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hn_g)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hn_200
  set t₀ := 4 * (n - 1) / 7
  have hband := twoTermTarget_band (D := 4) (i := n) (u := n - 1) (v := t₀) (by omega)
    (by omega) (by dsimp [t₀]; omega)
  refine ⟨hband.1, hband.2, ?_⟩
  have hK_16v : 16 * (4 - 1) ≤ K := by dsimp [K]; omega
  have htk : t₀ + 2 * (n / K) + 1 ≤ n - 1 := by
    have hK_le : n / K ≤ n / 64 := Nat.div_le_div_left (by dsimp [K]; omega) (by omega)
    omega
  have hs_le : n / K ≤ t₀ := by
    have hK_le : n / K ≤ n / 64 := Nat.div_le_div_left (by dsimp [K]; omega) (by omega)
    omega
  have ht_h_le : t₀ + (4 - 2) ≤ n - 1 - n / K := by omega
  have hb_ge_n : n / (8 * (4 - 1)) ≤ (n - 1 - 2 * (n / K) - n / K) / (4 - 1) := by
    have hK3 : 3 * (n / K) ≤ n / 20 := by
      have h64 : 64 * (n / K) ≤ K * (n / K) := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
      have hKm := le_trans h64 (Nat.mul_div_le n K)
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 20)).mpr (by omega)
    have hd8 : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
    have hd20 : 20 * (n / 20) ≤ n := Nat.mul_div_le n 20
    have h2 : n / 8 ≤ n - 1 - 2 * (n / K) - n / K := by
      have hn100 : 100 ≤ n := by omega
      omega
    calc n / (8 * (4 - 1)) = (n / 8) / 3 := by rw [Nat.div_div_eq_div_mul]
      _ ≤ (n - 1 - 2 * (n / K) - n / K) / (4 - 1) := Nat.div_le_div_right h2
  have hα_ge : (3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
      ((shiftBound 4 + 4 + 2 : ℕ) : ℚ) / (n : ℚ)) ≤ ((n - 1 : ℕ) : ℚ) / (n : ℚ) := by
    have hnat : 3 * (3 * n + K * (shiftBound 4 + 6)) ≤ K * (n - 1) := by
      have hK1 : 64 ≤ K := by dsimp [K]; omega
      have h1 : 9 * n ≤ K * n / 2 := by
        have : 18 * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by rw [mul_comm]; omega)
      have h2 : 3 * K * (shiftBound 4 + 6) ≤ K * n / 3 := by
        have h9_n : 9 * (shiftBound 4 + 6) ≤ n := by
          have h8K : 8 * K * (shiftBound 4 + 4 + 4) ≤ n := le_trans (Nat.le_add_left _ _) hn_K_4
          have h9_le : 9 * (shiftBound 4 + 6) ≤ 8 * K * (shiftBound 4 + 4 + 4) :=
            Nat.mul_le_mul (by omega : 9 ≤ 8 * K) (by omega)
          exact le_trans h9_le h8K
        have h9K : 9 * K * (shiftBound 4 + 6) ≤ K * n := by
          calc 9 * K * (shiftBound 4 + 6) = K * (9 * (shiftBound 4 + 6)) := by ring
            _ ≤ K * n := Nat.mul_le_mul_left K h9_n
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mpr (by
          rw [mul_comm]
          calc 3 * (3 * K * (shiftBound 4 + 6)) = 9 * K * (shiftBound 4 + 6) := by ring
            _ ≤ K * n := h9K)
      have h3 : K ≤ K * n / 6 := by
        have hn6 : 6 ≤ n := by omega
        have h6K : 6 * K ≤ K * n := by
          calc 6 * K = K * 6 := Nat.mul_comm 6 K
            _ ≤ K * n := Nat.mul_le_mul_left K hn6
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 6)).mpr (by rw [mul_comm]; exact h6K)
      have hd2 := Nat.mul_div_le (K * n) 2
      have hd3 := Nat.mul_div_le (K * n) 3
      have hd6 := Nat.mul_div_le (K * n) 6
      have hKn : K * (n - 1) = K * n - K := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [show 3 * (3 * n + K * (shiftBound 4 + 6)) = 9 * n + 3 * K * (shiftBound 4 + 6) by ring]
      omega
    refine le_of_mul_le_mul_left ?_ (mul_pos hK_pos hn_pos)
    have hq : ((3 * (3 * n + K * (shiftBound 4 + 6)) : ℕ) : ℚ) ≤
        ((K * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    calc (K : ℚ) * (n : ℚ) * ((3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
          ((shiftBound 4 + 4 + 2 : ℕ) : ℚ) / (n : ℚ)))
        = ((3 * (3 * n + K * (shiftBound 4 + 6)) : ℕ) : ℚ) := by
          push_cast; field_simp; ring
      _ ≤ ((K * (n - 1) : ℕ) : ℚ) := hq
      _ = (K : ℚ) * (n : ℚ) * (((n - 1 : ℕ) : ℚ) / (n : ℚ)) := by
          rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
  have ht0_n1 : t₀ + 1 ≤ n - 1 := by dsimp [t₀]; omega
  obtain ⟨w₀, hw₀_val, hw₀_hD, _⟩ :=
    W_twoTerm_upper (by omega : 3 ≤ 4) (by omega) (by omega : 4 + 1 ≤ n - 1) ht0_n1 le_rfl
  set τ : ℚ := (t₀ : ℚ) / (n : ℚ)
  set α : ℚ := ((n - 1 : ℕ) : ℚ) / (n : ℚ)
  set η : ℚ := 3 / (K : ℚ) + ((shiftBound 4 + 6 : ℕ) : ℚ) / (n : ℚ)
  have hfac_lb : τ ^ 3 - (errConst 4 : ℚ) * η ≤
      ((Nat.factorial 3 : ℕ) : ℚ) * (delta_nest 4 (rationalPeak4 n) : ℚ) / (n : ℚ) ^ 3 := by
    refine le_delta_nest_rat (D := 4) (by omega) (by omega) ⟨w₀, hw₀_val, hw₀_hD⟩ _
      fun w hw hx => ?_
    obtain ⟨ℓ, _, _, hℓ_n1, hcore⟩ := twoTerm_lower_rat_helper (D := 4) (by omega) hK_16v
      hn_K_4 (by omega) le_rfl htk hs_le ht_h_le hb_ge_n hα_ge hw hx
    rw [hℓ_n1 rfl] at hcore
    have h3τ : (3 : ℚ) * τ ^ 2 ≤ α ^ 2 := by
      dsimp [τ, α]
      have hnat : 3 * t₀ ^ 2 ≤ (n - 1) ^ 2 := by
        have h7 : 7 * t₀ ≤ 4 * (n - 1) := by dsimp [t₀]; exact Nat.mul_div_le _ 7
        have h49 : 49 * (3 * t₀ ^ 2) ≤ 49 * (n - 1) ^ 2 := by
          calc 49 * (3 * t₀ ^ 2) = 3 * (7 * t₀) ^ 2 := by ring
            _ ≤ 3 * (4 * (n - 1)) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h7 2)
            _ = 48 * (n - 1) ^ 2 := by ring
            _ ≤ 49 * (n - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_left h49 (by omega : 0 < 49)
      have hq : (3 : ℚ) * (t₀ : ℚ) ^ 2 ≤ ((n - 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast hnat
      rw [div_pow, div_pow]
      have heq : (3 : ℚ) * ((t₀ : ℚ) ^ 2 / (n : ℚ) ^ 2) =
          ((3 : ℚ) * (t₀ : ℚ) ^ 2) / (n : ℚ) ^ 2 := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right hq (by positivity)
    have hbr := peak_branch_ge_tau_pow (v := 3) (h := 2) (by omega) rfl (by positivity)
      (by positivity) h3τ
    rw [Nat.cast_one] at hcore
    change τ ^ 3 ≤ α * (3 / 2) * (1 * α ^ 2 - τ ^ 2) - 1 * α ^ 3 + τ ^ 3 at hbr
    change min (τ ^ 3) (α * (3 / 2) * (1 * α ^ 2 - τ ^ 2) - 1 * α ^ 3 + τ ^ 3) -
        (errConst 4 : ℚ) * η ≤ _ at hcore
    rwa [min_eq_left hbr] at hcore
  have hτ_lb : 4 / 7 - 2 / (n : ℚ) ≤ τ := by
    dsimp [τ]
    have h1 : 4 * n < 7 * t₀ + 14 := by
      have h7 : 4 * (n - 1) < 7 * t₀ + 7 := by
        have hdm := Nat.div_add_mod (4 * (n - 1)) 7
        have hml := Nat.mod_lt (4 * (n - 1)) (by omega : 0 < 7)
        dsimp [t₀]; omega
      omega
    have hq : 4 * (n : ℚ) ≤ 7 * (t₀ : ℚ) + 14 := by exact_mod_cast h1.le
    rw [sub_le_iff_le_add]
    calc (4 : ℚ) / 7 ≤ ((t₀ : ℚ) + 2) / (n : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) hn_pos]
          linarith only [hq]
      _ = (t₀ : ℚ) / (n : ℚ) + 2 / (n : ℚ) := add_div _ _ _
  have hτ3_lb : (4 / 7 : ℚ) ^ 3 - 54 / (n : ℚ) ≤ τ ^ 3 := by
    have h2n : 2 / (n : ℚ) ≤ 4 / 7 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have : 14 ≤ 4 * n := by omega
      exact_mod_cast this
    have hpow := rat_pow_sub_ge_of_le_one (by norm_num : (0 : ℚ) ≤ 4 / 7)
      (by norm_num : (4 / 7 : ℚ) ≤ 1) (by positivity) h2n 3
    have hpow2 : (4 / 7 - 2 / (n : ℚ)) ^ 3 ≤ τ ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr h2n) hτ_lb 3
    have heq : (3 : ℚ) ^ 3 * (2 / (n : ℚ)) = 54 / (n : ℚ) := by ring
    linarith only [hpow, hpow2, heq]
  have hdiv6 : ((64 : ℚ) / 343 - 54 / (n : ℚ) - (errConst 4 : ℚ) * η) / 6 ≤
      (delta_nest 4 (rationalPeak4 n) : ℚ) / (n : ℚ) ^ 3 := by
    have h1 := div_le_div_of_nonneg_right hfac_lb (by norm_num : (0 : ℚ) ≤ 6)
    have heq1 : ((Nat.factorial 3 : ℕ) : ℚ) * (delta_nest 4 (rationalPeak4 n) : ℚ) / (n : ℚ) ^ 3 /
        6 = (delta_nest 4 (rationalPeak4 n) : ℚ) / (n : ℚ) ^ 3 := by
      have : ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by norm_num
      rw [this]; ring
    have heq2 : (4 / 7 : ℚ) ^ 3 = 64 / 343 := by norm_num
    linarith only [h1, heq1, heq2, hτ3_lb]
  have hK_err : (errConst 4 : ℚ) * (3 / (K : ℚ)) / 6 ≤ ε / 2 := by
    have hK_gt : 4 * ((errConst 4 : ℕ) : ℚ) / ε < (K : ℚ) :=
      lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right 64 K₀)
    have hmul := (div_lt_iff₀ hε).mp hK_gt
    calc (errConst 4 : ℚ) * (3 / (K : ℚ)) / 6 = ((errConst 4 : ℕ) : ℚ) / (2 * (K : ℚ)) := by
          ring
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          rw [mul_comm ε (2 * (K : ℚ)), mul_assoc 2 (K : ℚ) ε]
          linarith only [hmul]
  have hn_err : (54 / (n : ℚ) + (errConst 4 : ℚ) * (((shiftBound 4 + 6 : ℕ) : ℚ) / (n : ℚ))) /
      6 ≤ ε / 2 := by
    have hN_gt : Ctot / ε < (n : ℚ) := lt_of_lt_of_le hN_n (by exact_mod_cast hn_n)
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    have h1 : (54 + (errConst 4 : ℚ) * ((shiftBound 4 + 6 : ℕ) : ℚ)) / 6 ≤
        ε * (n : ℚ) / 2 := by
      have hnn_err : (0 : ℚ) ≤ (errConst 4 : ℚ) * ((shiftBound 4 + 6 : ℕ) : ℚ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      dsimp [Ctot] at hmul
      rw [mul_assoc 4] at hmul
      generalize (errConst 4 : ℚ) * ((shiftBound 4 + 6 : ℕ) : ℚ) = err4 at hnn_err hmul ⊢
      linarith only [hnn_err, hmul]
    calc (54 / (n : ℚ) + (errConst 4 : ℚ) * (((shiftBound 4 + 6 : ℕ) : ℚ) / (n : ℚ))) / 6
        = ((54 + (errConst 4 : ℚ) * ((shiftBound 4 + 6 : ℕ) : ℚ)) / 6) / (n : ℚ) := by ring
      _ ≤ (ε * (n : ℚ) / 2) / (n : ℚ) := div_le_div_of_nonneg_right h1 hn_pos.le
      _ = (ε / 2) * ((n : ℚ) / (n : ℚ)) := by ring
      _ = ε / 2 := by rw [div_self hn_pos.ne', mul_one]
  have heq32 : (64 / 343 : ℚ) / 6 = 32 / 1029 := by norm_num
  dsimp [η] at hdiv6
  rw [mul_add] at hdiv6
  linarith only [hdiv6, hK_err, hn_err, heq32]

theorem delta4_rational_peak_32_1029 :
    (1 : ℚ) / 48 < 32 / 1029 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x : ℕ,
        N_binom 4 (n - 1) < x ∧ x ≤ N_binom 4 n ∧
          (32 : ℚ) / 1029 * (n : ℚ) ^ 3 < (delta_nest 4 x : ℚ) := by
  refine ⟨by norm_num, ?_⟩
  exact band_max_const_lower 4 (by omega) ((32 : ℚ) / 1029) (by norm_num) (by norm_num)

private theorem z_branch_exact (h ℓ : ℕ) (hh1 : 1 ≤ h) (hℓ1 : 1 ≤ ℓ) :
    let v := h + 1
    (1 / 4 : ℚ) ^ v ≤
      (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (1 / 2 : ℚ) ^ h - (1 / 4 : ℚ) ^ h) -
        (ℓ : ℚ) * (1 / 2 : ℚ) ^ v + (1 / 4 : ℚ) ^ v := by
  intro v
  have hh_pos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh1
  have hv_eq : (v : ℚ) = (h : ℚ) + 1 := by dsimp [v]; push_cast; ring
  have h2pow : 2 * v ≤ ℓ * 2 ^ v := by
    have h1 := two_pow_ge_add_one h
    have h2 : 2 * v ≤ 2 ^ v := by
      have : v = h + 1 := rfl
      rw [this, pow_succ']
      omega
    exact le_trans h2 (Nat.le_mul_of_pos_left _ hℓ1)
  have hdiff_nn : 0 ≤ ((ℓ : ℚ) * (2 : ℚ) ^ v - 2 * (v : ℚ)) / (h : ℚ) * (1 / 4 : ℚ) ^ v := by
    have h1 : (0 : ℚ) ≤ (ℓ : ℚ) * (2 : ℚ) ^ v - 2 * (v : ℚ) := by
      have : ((2 * v : ℕ) : ℚ) ≤ ((ℓ * 2 ^ v : ℕ) : ℚ) := by exact_mod_cast h2pow
      push_cast at this
      linarith
    exact mul_nonneg (div_nonneg h1 hh_pos.le) (by positivity)
  have hid :
      (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (1 / 2 : ℚ) ^ h - (1 / 4 : ℚ) ^ h) -
          (ℓ : ℚ) * (1 / 2 : ℚ) ^ v =
        ((ℓ : ℚ) * (2 : ℚ) ^ v - 2 * (v : ℚ)) / (h : ℚ) * (1 / 4 : ℚ) ^ v := by
    have h12 : (1 / 2 : ℚ) ^ v = (2 : ℚ) ^ v * (1 / 4 : ℚ) ^ v := by
      rw [← mul_pow]; norm_num
    have h12h : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ h = (1 / 2 : ℚ) ^ v := by
      rw [show v = h + 1 by rfl, pow_succ']
    have h14h : (1 / 4 : ℚ) ^ h = 4 * (1 / 4 : ℚ) ^ v := by
      rw [show v = h + 1 by rfl, pow_succ']; ring
    calc (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (1 / 2 : ℚ) ^ h - (1 / 4 : ℚ) ^ h) -
          (ℓ : ℚ) * (1 / 2 : ℚ) ^ v
        = (ℓ : ℚ) * ((v : ℚ) / (h : ℚ)) * ((1 / 2 : ℚ) * (1 / 2 : ℚ) ^ h) -
            (ℓ : ℚ) * (1 / 2 : ℚ) ^ v -
            (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * (1 / 4 : ℚ) ^ h := by ring
      _ = (ℓ : ℚ) * ((v : ℚ) / (h : ℚ) - 1) * (1 / 2 : ℚ) ^ v -
            2 * ((v : ℚ) / (h : ℚ)) * (1 / 4 : ℚ) ^ v := by rw [h12h, h14h]; ring
      _ = ((ℓ : ℚ) / (h : ℚ)) * ((2 : ℚ) ^ v * (1 / 4 : ℚ) ^ v) -
            (2 * (v : ℚ) / (h : ℚ)) * (1 / 4 : ℚ) ^ v := by
          have hv1 : (v : ℚ) / (h : ℚ) - 1 = 1 / (h : ℚ) := by
            rw [hv_eq]; field_simp [hh_pos.ne']; ring
          rw [hv1, h12]; ring
      _ = ((ℓ : ℚ) * (2 : ℚ) ^ v - 2 * (v : ℚ)) / (h : ℚ) * (1 / 4 : ℚ) ^ v := by ring
  linarith

theorem delta_z_limit_all_D :
    ∀ (D : ℕ), 3 ≤ D → ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ (D - 1) -
        1 / ((4 ^ (D - 1) * (D - 1).factorial : ℕ) : ℚ)| ≤ ε := by
  intro D hD3 ε hε
  let v := D - 1
  let h := D - 2
  have hv2 : 2 ≤ v := by omega
  have hh1 : 1 ≤ h := by omega
  have hv_eq : v = h + 1 := by omega
  let Cup_const : ℕ := N_binom 2 (N_binom v D + 1) + N_binom v D
  let Cup : ℚ := (3 : ℚ) ^ v * (D : ℚ) / ((Nat.factorial v : ℕ) : ℚ) + (Cup_const : ℚ)
  let Cz_err : ℕ := (shiftBound D + 1) * (6 * D * 3 ^ v + 1) + errConst D
  have hCz_pos : (0 : ℚ) < (Cz_err : ℚ) := by
    have herr1 : 1 ≤ errConst D := by
      dsimp [errConst]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hcz1 : 0 < Cz_err := by dsimp [Cz_err]; exact lt_of_lt_of_le herr1 (Nat.le_add_left _ _)
    exact_mod_cast hcz1
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (6 * (Cz_err : ℚ) / (((Nat.factorial v : ℕ) : ℚ) * ε))
  set K := max (16 * D) K₀
  have hK_16v : 16 * v ≤ K := by dsimp [K, v]; omega
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  let N_guard : ℕ :=
    4 * v.factorial * K * (2 * K) ^ v +
      K ^ v * v.factorial * (2 ^ h + (2 * K + D + 4) ^ v * 4 * K) +
      8 * K * (shiftBound D + D + 4) + 16 * K * D + 24
  let C_n_tot : ℚ := 2 * (Cz_err : ℚ) * ((shiftBound D + D + 3 : ℕ) : ℚ) /
    ((Nat.factorial v : ℕ) : ℚ)
  obtain ⟨N_n, hN_n⟩ := exists_nat_gt (max (Cup / ε) (C_n_tot / ε))
  refine ⟨max N_guard N_n, fun n hn => ?_⟩
  have hn_g : N_guard ≤ n := le_trans (le_max_left _ _) hn
  have hn_n : N_n ≤ n := le_trans (le_max_right _ _) hn
  have hn_24 : 24 ≤ n := le_trans (Nat.le_add_left _ _) hn_g
  have hKD_z : 16 * K * D ≤ n :=
    le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hn_g)
  have hnK_z :
      4 * (D - 1).factorial * K * (2 * K) ^ (D - 1) +
        K ^ (D - 1) * (D - 1).factorial *
          (2 ^ (D - 2) + (2 * K + D + 4) ^ (D - 1) * 4 * K) +
        8 * K * (shiftBound D + D + 4) ≤ n :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hn_g)
  have hn_pos_nat : 1 ≤ n := by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos_nat
  have hv_fac_pos : (0 : ℚ) < ((Nat.factorial v : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos v
  have hnv_pos : (0 : ℚ) < (n : ℚ) ^ v := by positivity
  have htgt_eq : ((4 ^ v * v.factorial : ℕ) : ℚ)⁻¹ =
      (1 / 4 : ℚ) ^ v / ((Nat.factorial v : ℕ) : ℚ) := by
    push_cast
    rw [one_div, inv_pow, div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hup_bound :
      (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v ≤
        1 / ((4 ^ v * v.factorial : ℕ) : ℚ) + ε := by
    have hK48 : 48 ≤ K := by dsimp [K]; omega
    have h48D : 16 * 48 * D ≤ n := by
      calc 16 * 48 * D ≤ 16 * K * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_left 16 hK48)
        _ ≤ n := hKD_z
    have hdiv2_u := Nat.div_add_mod n 2
    have hmod2_u := Nat.mod_lt n (by decide : 0 < 2)
    have hd4_u : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    have hk_D1 : D + 1 ≤ n / 2 := by omega
    have hn_D2_up : D + 2 ≤ n := by omega
    have hn4_tk_up : n / 4 + 1 ≤ n / 2 := by omega
    have hn2_n1_up : n / 2 ≤ n - 1 :=
      Nat.le_sub_one_of_lt (Nat.div_lt_self hn_pos_nat (by decide))
    have hn_D_up : D ≤ n := by omega
    obtain ⟨w_up, hwu_val, hwu_hD, hwu_hD1⟩ :=
      W_twoTerm_upper hD3 hn_D2_up hk_D1 hn4_tk_up hn2_n1_up
    have hdel_up : delta_nest D (z_seq D n) ≤ N_binom v (n / 4) + Cup_const * n := by
      refine delta_nest_le_of_word hwu_val hwu_hD ?_
      have h1 : N_binom 2 (N_binom v D + 1) ≤ N_binom 2 (N_binom v D + 1) * n :=
        Nat.le_mul_of_pos_right _ hn_pos_nat
      dsimp only [Cup_const, v]
      calc hD1 D w_up
          ≤ Macaulay.Phi D (z_seq D n) + N_binom (D - 1) (n / 4) +
              N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D * n := hwu_hD1
        _ ≤ Macaulay.Phi D (z_seq D n) + N_binom (D - 1) (n / 4) +
              N_binom 2 (N_binom (D - 1) D + 1) * n + N_binom (D - 1) D * n := by gcongr
        _ = Macaulay.Phi D (z_seq D n) +
              (N_binom (D - 1) (n / 4) +
                (N_binom 2 (N_binom (D - 1) D + 1) + N_binom (D - 1) D) * n) := by ring
    have hfac_n4 : v.factorial * N_binom v (n / 4) ≤ (n / 4 + v) ^ v :=
      factorial_mul_N_binom_le v (n / 4)
    have hpow_up : ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (n / 4) : ℚ) / (n : ℚ) ^ v ≤
        (1 / 4 : ℚ) ^ v + (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ)) := by
      have h1 : ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (n / 4) : ℚ) / (n : ℚ) ^ v ≤
          (((n / 4 + v : ℕ) : ℚ) / (n : ℚ)) ^ v := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hfac_n4) hnv_pos.le
      have hdiv_le : ((n / 4 + v : ℕ) : ℚ) / (n : ℚ) ≤ 1 / 4 + (D : ℚ) / (n : ℚ) := by
        have hvD : (v : ℚ) ≤ (D : ℚ) := by exact_mod_cast (by omega : v ≤ D)
        rw [Nat.cast_add, add_div]
        have h1' : ((n / 4 : ℕ) : ℚ) / (n : ℚ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num), one_mul]
          exact_mod_cast (by have := Nat.div_mul_le_self n 4; omega : (n / 4) * 4 ≤ n)
        have h2' : (v : ℚ) / (n : ℚ) ≤ (D : ℚ) / (n : ℚ) :=
          div_le_div_of_nonneg_right hvD hn_pos.le
        exact add_le_add h1' h2'
      have hD_le1 : (D : ℚ) / (n : ℚ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast hn_D_up
      have hpow2 := rat_pow_add_le_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℚ) ≤ 1) (by positivity) hD_le1 v
      have hpow1 : (((n / 4 + v : ℕ) : ℚ) / (n : ℚ)) ^ v ≤ (1 / 4 + (D : ℚ) / (n : ℚ)) ^ v :=
        pow_le_pow_left₀ (by positivity) hdiv_le v
      linarith only [h1, hpow1, hpow2]
    have hdiv_del : (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v ≤
        ((1 / 4 : ℚ) ^ v + (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ))) / ((Nat.factorial v : ℕ) : ℚ) +
          (Cup_const : ℚ) / (n : ℚ) := by
      have hq : (delta_nest D (z_seq D n) : ℚ) ≤
          (N_binom v (n / 4) : ℚ) + (Cup_const : ℚ) * (n : ℚ) := by exact_mod_cast hdel_up
      have hdiv1 : (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v ≤
          (N_binom v (n / 4) : ℚ) / (n : ℚ) ^ v + (Cup_const : ℚ) * (n : ℚ) / (n : ℚ) ^ v := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hq hnv_pos.le
      have hdiv2 : (N_binom v (n / 4) : ℚ) / (n : ℚ) ^ v ≤
          ((1 / 4 : ℚ) ^ v + (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ))) /
            ((Nat.factorial v : ℕ) : ℚ) := by
        rw [le_div_iff₀ hv_fac_pos]
        have heq : (N_binom v (n / 4) : ℚ) / (n : ℚ) ^ v * ((Nat.factorial v : ℕ) : ℚ) =
            ((Nat.factorial v : ℕ) : ℚ) * (N_binom v (n / 4) : ℚ) / (n : ℚ) ^ v := by ring
        rw [heq]
        exact hpow_up
      have hdiv3 : (Cup_const : ℚ) * (n : ℚ) / (n : ℚ) ^ v ≤ (Cup_const : ℚ) / (n : ℚ) := by
        have hnv_eq : (n : ℚ) ^ v = (n : ℚ) * (n : ℚ) ^ h := by rw [hv_eq, pow_succ']
        rw [hnv_eq, mul_comm (Cup_const : ℚ) (n : ℚ), mul_div_mul_left _ _ hn_pos.ne']
        refine div_le_div_of_nonneg_left (by positivity) hn_pos ?_
        calc (n : ℚ) = (n : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℚ) ^ h := pow_le_pow_right₀ (by exact_mod_cast hn_pos_nat) hh1
      linarith only [hdiv1, hdiv2, hdiv3]
    have hCup_le : Cup / (n : ℚ) ≤ ε := by
      have hgt : Cup / ε < (n : ℚ) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_n (by exact_mod_cast hn_n))
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_le_iff₀ hn_pos, mul_comm ε (n : ℚ)]
      exact hmul.le
    have hid_cup :
        ((1 / 4 : ℚ) ^ v + (3 : ℚ) ^ v * ((D : ℚ) / (n : ℚ))) / ((Nat.factorial v : ℕ) : ℚ) +
            (Cup_const : ℚ) / (n : ℚ) =
          1 / ((4 ^ v * v.factorial : ℕ) : ℚ) + Cup / (n : ℚ) := by
      conv_rhs => rw [one_div, htgt_eq]
      dsimp [Cup]
      ring
    linarith only [hdiv_del, hid_cup, hCup_le]
  have hlo_bound :
      1 / ((4 ^ v * v.factorial : ℕ) : ℚ) - ε ≤
        (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v := by
    have hK48 : 48 ≤ K := by dsimp [K]; omega
    have h48D : 16 * 48 * D ≤ n := by
      calc 16 * 48 * D ≤ 16 * K * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_left 16 hK48)
        _ ≤ n := hKD_z
    have hdiv2 := Nat.div_add_mod n 2
    have hmod2 := Nat.mod_lt n (by omega : 0 < 2)
    have hk_D1 : D + 1 ≤ n / 2 := by omega
    have hK_le : n / K ≤ n / 48 := Nat.div_le_div_left hK48 (by omega)
    have hd2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hd4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    have hd48 : 48 * (n / 48) ≤ n := Nat.mul_div_le n 48
    have htk : n / 4 + 2 * (n / K) + 1 ≤ n / 2 := by omega
    have hs_le : n / K ≤ n / 4 := Nat.div_le_div_left (by dsimp [K]; omega) (by omega)
    have ht_h_le : n / 4 + h ≤ n / 2 - n / K := by omega
    have hb_ge_n : n / (8 * v) ≤ (n / 2 - 2 * (n / K) - n / K) / v := by
      have hK3 : 3 * (n / K) ≤ n / 8 := by
        have h24 : 24 * (n / K) ≤ K * (n / K) := Nat.mul_le_mul_right _ (by omega)
        have hKm := le_trans h24 (Nat.mul_div_le n K)
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 8)).mpr (by omega)
      have hd8 : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
      have h1 : n / 4 ≤ n / 2 - 2 * (n / K) - n / K := by omega
      have h2 : n / (8 * v) ≤ (n / 4) / v := by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left (by omega) (by omega)
      exact le_trans h2 (Nat.div_le_div_right h1)
    have hα_ge : (3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
        ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)) ≤ ((n / 2 : ℕ) : ℚ) / (n : ℚ) := by
      have hnat : 3 * (3 * n + K * (shiftBound D + D + 2)) ≤ K * (n / 2) := by
        have hK1 : 16 * D ≤ K := by dsimp [K]; omega
        have h1 : 9 * n ≤ K * n / 4 := by
          have h36 : 36 ≤ K := by omega
          have h36n : 36 * n ≤ K * n := Nat.mul_le_mul_right n h36
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr (by rw [mul_comm]; omega)
        have h2 : 3 * K * (shiftBound D + D + 2) ≤ K * n / 6 := by
          have h18_n : 18 * (shiftBound D + D + 2) ≤ n := by
            have h8K : 8 * K * (shiftBound D + D + 4) ≤ n :=
              le_trans (Nat.le_add_left _ _) hnK_z
            have h18 : 18 * (shiftBound D + D + 2) ≤ 8 * K * (shiftBound D + D + 4) :=
              Nat.mul_le_mul (by omega : 18 ≤ 8 * K) (by omega)
            exact le_trans h18 h8K
          have h18K : 18 * K * (shiftBound D + D + 2) ≤ K * n := by
            calc 18 * K * (shiftBound D + D + 2) = K * (18 * (shiftBound D + D + 2)) := by ring
              _ ≤ K * n := Nat.mul_le_mul_left K h18_n
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 6)).mpr (by
            rw [mul_comm]
            calc 6 * (3 * K * (shiftBound D + D + 2)) =
                18 * K * (shiftBound D + D + 2) := by ring
              _ ≤ K * n := h18K)
        have hK2 : K * (n / 2) ≥ K * n / 2 - K := by
          have hle2 : n ≤ 2 * (n / 2) + 1 := by omega
          have hmul : K * n ≤ 2 * (K * (n / 2)) + K := by
            calc K * n ≤ K * (2 * (n / 2) + 1) := Nat.mul_le_mul_left K hle2
              _ = 2 * (K * (n / 2)) + K := by ring
          omega
        have hK_small : K ≤ K * n / 12 := by
          have hn12 : 12 ≤ n := by omega
          have h12K : 12 * K ≤ K * n := by
            calc 12 * K = K * 12 := Nat.mul_comm 12 K
              _ ≤ K * n := Nat.mul_le_mul_left K hn12
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 12)).mpr (by rw [mul_comm]; exact h12K)
        have hd4' := Nat.mul_div_le (K * n) 4
        have hd6' := Nat.mul_div_le (K * n) 6
        have hd12' := Nat.mul_div_le (K * n) 12
        have hd2' := Nat.mul_div_le (K * n) 2
        rw [show 3 * (3 * n + K * (shiftBound D + D + 2)) =
          9 * n + 3 * K * (shiftBound D + D + 2) by ring]
        omega
      refine le_of_mul_le_mul_left ?_ (mul_pos hK_pos hn_pos)
      have hq : ((3 * (3 * n + K * (shiftBound D + D + 2)) : ℕ) : ℚ) ≤
          ((K * (n / 2) : ℕ) : ℚ) := by exact_mod_cast hnat
      calc (K : ℚ) * (n : ℚ) * ((3 : ℚ) * ((3 : ℚ) / (K : ℚ) +
            ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)))
          = ((3 * (3 * n + K * (shiftBound D + D + 2)) : ℕ) : ℚ) := by
            push_cast; field_simp
        _ ≤ ((K * (n / 2) : ℕ) : ℚ) := hq
        _ = (K : ℚ) * (n : ℚ) * (((n / 2 : ℕ) : ℚ) / (n : ℚ)) := by
            rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
    have hn_D2 : D + 2 ≤ n := by omega
    have hn4_tk : n / 4 + 1 ≤ n / 2 := by omega
    have hn2_n1 : n / 2 ≤ n - 1 := Nat.le_sub_one_of_lt (Nat.div_lt_self hn_pos_nat (by omega))
    obtain ⟨w₀, hw₀_val, hw₀_hD, _⟩ :=
      W_twoTerm_upper hD3 hn_D2 hk_D1 hn4_tk hn2_n1
    set η : ℚ := 3 / (K : ℚ) + ((shiftBound D + D + 2 : ℕ) : ℚ) / (n : ℚ)
    set η' : ℚ := 3 / (K : ℚ) + ((shiftBound D + D + 3 : ℕ) : ℚ) / (n : ℚ)
    have hη_le : η ≤ η' := by
      dsimp [η, η']
      refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hn_pos.le)
      exact_mod_cast (by omega : shiftBound D + D + 2 ≤ shiftBound D + D + 3)
    have hη'0 : 0 ≤ η' := by positivity
    have hrat_lb : (1 / 4 : ℚ) ^ v - (Cz_err : ℚ) * η' ≤
        ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v := by
      refine le_delta_nest_rat hD3 hn_pos_nat ⟨w₀, hw₀_val, hw₀_hD⟩ _ fun w hw hx => ?_
      obtain ⟨ℓ, hℓ1, hℓ_sh, _, hcore⟩ := twoTerm_lower_rat_helper hD3 hK_16v
        hnK_z hk_D1 hn2_n1 htk hs_le ht_h_le hb_ge_n hα_ge hw hx
      set α : ℚ := ((n / 2 : ℕ) : ℚ) / (n : ℚ)
      set τ : ℚ := ((n / 4 : ℕ) : ℚ) / (n : ℚ)
      have hδ1 : 1 / (n : ℚ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num), one_mul, one_mul]
        exact_mod_cast (by omega : 2 ≤ n)
      have h1n_le14 : 1 / (n : ℚ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num), one_mul, one_mul]
        exact_mod_cast (by omega : 4 ≤ n)
      have hα_lb : 1 / 2 - 1 / (n : ℚ) ≤ α := by
        dsimp [α]
        have h1 : n ≤ 2 * (n / 2) + 1 := by omega
        have hq : (n : ℚ) ≤ 2 * ((n / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast h1
        rw [sub_le_iff_le_add]
        calc (1 / 2 : ℚ) ≤ (((n / 2 : ℕ) : ℚ) + 1) / (n : ℚ) := by
              rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith only [hq]
          _ = ((n / 2 : ℕ) : ℚ) / (n : ℚ) + 1 / (n : ℚ) := add_div _ _ _
      have hα_ub : α ≤ 1 / 2 := by
        dsimp [α]
        rw [div_le_div_iff₀ hn_pos (by norm_num), one_mul]
        exact_mod_cast (by have := Nat.div_mul_le_self n 2; omega : (n / 2) * 2 ≤ n)
      have hτ_lb : 1 / 4 - 1 / (n : ℚ) ≤ τ := by
        dsimp [τ]
        have h1 : n ≤ 4 * (n / 4) + 3 := by omega
        have hq : (n : ℚ) ≤ 4 * ((n / 4 : ℕ) : ℚ) + 3 := by exact_mod_cast h1
        rw [sub_le_iff_le_add]
        calc (1 / 4 : ℚ) ≤ (((n / 4 : ℕ) : ℚ) + 1) / (n : ℚ) := by
              rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith only [hq]
          _ = ((n / 4 : ℕ) : ℚ) / (n : ℚ) + 1 / (n : ℚ) := add_div _ _ _
      have hτ_ub : τ ≤ 1 / 4 := by
        dsimp [τ]
        rw [div_le_div_iff₀ hn_pos (by norm_num), one_mul]
        exact_mod_cast (by have := Nat.div_mul_le_self n 4; omega : (n / 4) * 4 ≤ n)
      have hτv_lb : (1 / 4 : ℚ) ^ v - (3 : ℚ) ^ v / (n : ℚ) ≤ τ ^ v := by
        have hp := rat_pow_sub_ge_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℚ) ≤ 1) (by positivity) h1n_le14 v
        have hp2 : (1 / 4 - 1 / (n : ℚ)) ^ v ≤ τ ^ v :=
          pow_le_pow_left₀ (sub_nonneg.mpr h1n_le14) hτ_lb v
        have heq : (3 : ℚ) ^ v * (1 / (n : ℚ)) = (3 : ℚ) ^ v / (n : ℚ) := by ring
        linarith only [hp, hp2, heq]
      have hα_sub_nn : 0 ≤ 1 / 2 - 1 / (n : ℚ) := by linarith only [hδ1]
      have hαh_lb : (1 / 2 : ℚ) ^ h - (3 : ℚ) ^ h / (n : ℚ) ≤ α ^ h := by
        have hp := rat_pow_sub_ge_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℚ) ≤ 1) (by positivity) hδ1 h
        have hp2 : (1 / 2 - 1 / (n : ℚ)) ^ h ≤ α ^ h := pow_le_pow_left₀ hα_sub_nn hα_lb h
        have heq : (3 : ℚ) ^ h * (1 / (n : ℚ)) = (3 : ℚ) ^ h / (n : ℚ) := by ring
        linarith only [hp, hp2, heq]
      have hαv_ub : α ^ v ≤ (1 / 2 : ℚ) ^ v := pow_le_pow_left₀ (by positivity) hα_ub v
      have hdiff_nn_α : 0 ≤ (ℓ : ℚ) * α ^ h - τ ^ h := by
        have h1 : τ ^ h ≤ α ^ h := pow_le_pow_left₀ (by positivity) (by
          calc τ ≤ 1 / 4 := hτ_ub
            _ ≤ 1 / 2 - 1 / (n : ℚ) := by linarith only [h1n_le14]
            _ ≤ α := hα_lb) h
        have h2 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ1
        have hαh0 : 0 ≤ α ^ h := by positivity
        have hmulℓ : α ^ h ≤ (ℓ : ℚ) * α ^ h := le_mul_of_one_le_left hαh0 h2
        linarith only [hmulℓ, h1]
      have hdiff_le_α : (ℓ : ℚ) * α ^ h - τ ^ h ≤ (ℓ : ℚ) := by
        have h1 : α ^ h ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [hα_ub] : α ≤ 1)
        have h2 : (ℓ : ℚ) * α ^ h ≤ (ℓ : ℚ) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 0 ≤ τ ^ h := by positivity
        linarith only [h2, h3]
      have hterm1_cmp :
          (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (1 / 2 : ℚ) ^ h - (1 / 4 : ℚ) ^ h) -
              ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h) / (n : ℚ) ≤
            α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) := by
        have hvh_nn : 0 ≤ (v : ℚ) / (h : ℚ) := by positivity
        have hvh_le : (v : ℚ) / (h : ℚ) ≤ (v : ℚ) :=
          div_le_self (by positivity) (by exact_mod_cast hh1 : (1 : ℚ) ≤ (h : ℚ))
        have hA : (1 / 2 - 1 / (n : ℚ)) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) ≤
            α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_lb hvh_nn) hdiff_nn_α
        have hB : (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
            (v : ℚ) * (ℓ : ℚ) / (n : ℚ) ≤
            (1 / 2 - 1 / (n : ℚ)) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) := by
          have hsub : 1 / (n : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) ≤
              (v : ℚ) * (ℓ : ℚ) / (n : ℚ) := by
            have ha : ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) ≤ (v : ℚ) * (ℓ : ℚ) :=
              mul_le_mul hvh_le hdiff_le_α hdiff_nn_α (by positivity)
            calc 1 / (n : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h)
                = (((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h)) / (n : ℚ) := by ring
              _ ≤ ((v : ℚ) * (ℓ : ℚ)) / (n : ℚ) :=
                  div_le_div_of_nonneg_right ha hn_pos.le
          linarith only [hsub]
        have hτh_ub : τ ^ h ≤ (1 / 4 : ℚ) ^ h := pow_le_pow_left₀ (by positivity) hτ_ub h
        have hC : (ℓ : ℚ) * (1 / 2 : ℚ) ^ h - (1 / 4 : ℚ) ^ h -
            (ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ) ≤ (ℓ : ℚ) * α ^ h - τ ^ h := by
          have hmulℓ : (ℓ : ℚ) * ((1 / 2 : ℚ) ^ h - (3 : ℚ) ^ h / (n : ℚ)) ≤ (ℓ : ℚ) * α ^ h :=
            mul_le_mul_of_nonneg_left hαh_lb (by positivity)
          rw [mul_sub, mul_div_assoc'] at hmulℓ
          linarith only [hmulℓ, hτh_ub]
        have hD_term :
            (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (1 / 2 : ℚ) ^ h - (1 / 4 : ℚ) ^ h) -
              (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ) ≤
              (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) := by
          have hnn_vh : 0 ≤ (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) := by positivity
          have hm := mul_le_mul_of_nonneg_left hC hnn_vh
          have hdrop : (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ)) ≤
              (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ) := by
            have hvh2 : (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) ≤ (v : ℚ) := by
              linarith only [hvh_le, hvh_nn]
            calc (1 / 2 : ℚ) * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ))
                ≤ (v : ℚ) * ((ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ)) :=
                  mul_le_mul_of_nonneg_right hvh2 (by positivity)
              _ = (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ) := by ring
          linarith only [hm, hdrop]
        have heq_sub : ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h) / (n : ℚ) =
            (v : ℚ) * (ℓ : ℚ) / (n : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h / (n : ℚ) := by
          ring
        linarith only [hA, hB, hD_term, heq_sub]
      have hbr2_cmp :
          (1 / 4 : ℚ) ^ v -
              ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ) ≤
            α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) - (ℓ : ℚ) * α ^ v + τ ^ v := by
        have hz := z_branch_exact h ℓ hh1 hℓ1
        dsimp only at hz
        rw [← hv_eq] at hz
        have hℓv : (ℓ : ℚ) * α ^ v ≤ (ℓ : ℚ) * (1 / 2 : ℚ) ^ v :=
          mul_le_mul_of_nonneg_left hαv_ub (by positivity)
        have heq_sub :
            ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ) =
              ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h) / (n : ℚ) +
                (3 : ℚ) ^ v / (n : ℚ) := by ring
        linarith only [hz, hterm1_cmp, hℓv, hτv_lb, heq_sub]
      have hmin_cmp :
          (1 / 4 : ℚ) ^ v -
              ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ) ≤
            min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
              (ℓ : ℚ) * α ^ v + τ ^ v) := by
        refine le_min ?_ hbr2_cmp
        have hnn : 0 ≤ ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h) / (n : ℚ) := by
          positivity
        have heq :
            ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ) =
              ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h) / (n : ℚ) +
                (3 : ℚ) ^ v / (n : ℚ) := by ring
        linarith only [hτv_lb, hnn, heq]
      have htot_err :
          ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ) +
              (errConst D : ℚ) * η ≤
            (Cz_err : ℚ) * η' := by
        have h1 : (v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v ≤
            ((shiftBound D + 1) * (6 * D * 3 ^ v + 1) : ℕ) := by
          have hnat : v * ℓ + v * ℓ * 3 ^ h + 3 ^ v ≤
              (shiftBound D + 1) * (6 * D * 3 ^ v + 1) := by
            have h3h : 3 ^ h ≤ 3 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
            have hvD : v ≤ D := by omega
            have h3p : 1 ≤ 3 ^ v := Nat.one_le_pow _ _ (by omega)
            have hℓ1' : ℓ ≤ shiftBound D + 1 := by omega
            have h1' : v * ℓ ≤ (shiftBound D + 1) * (D * 3 ^ v) := by
              have hD_le : D ≤ D * 3 ^ v := Nat.le_mul_of_pos_right D (by omega)
              calc v * ℓ ≤ D * (shiftBound D + 1) := Nat.mul_le_mul hvD hℓ1'
                _ ≤ (D * 3 ^ v) * (shiftBound D + 1) := Nat.mul_le_mul_right _ hD_le
                _ = (shiftBound D + 1) * (D * 3 ^ v) := by ring
            have h2' : v * ℓ * 3 ^ h ≤ (shiftBound D + 1) * (D * 3 ^ v) := by
              calc v * ℓ * 3 ^ h ≤ D * (shiftBound D + 1) * 3 ^ v := by gcongr
                _ = (shiftBound D + 1) * (D * 3 ^ v) := by ring
            have h3' : 3 ^ v ≤ (shiftBound D + 1) * (D * 3 ^ v + 1) := by
              have h3_le1 : 3 ^ v ≤ D * 3 ^ v + 1 :=
                le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D)) (Nat.le_add_right _ 1)
              calc 3 ^ v = 1 * 3 ^ v := (one_mul _).symm
                _ ≤ (shiftBound D + 1) * (D * 3 ^ v + 1) :=
                    Nat.mul_le_mul (Nat.le_add_left 1 _) h3_le1
            calc v * ℓ + v * ℓ * 3 ^ h + 3 ^ v
                ≤ (shiftBound D + 1) * (D * 3 ^ v) + (shiftBound D + 1) * (D * 3 ^ v) +
                    (shiftBound D + 1) * (D * 3 ^ v + 1) := by omega
              _ = (shiftBound D + 1) * (3 * D * 3 ^ v + 1) := by ring
              _ ≤ (shiftBound D + 1) * (6 * D * 3 ^ v + 1) := by gcongr; omega
          exact_mod_cast hnat
        have h1n_le_η' : 1 / (n : ℚ) ≤ η' := by
          dsimp [η']
          have h1' : (1 : ℚ) ≤ ((shiftBound D + D + 3 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 1 ≤ shiftBound D + D + 3)
          have h2' : 0 ≤ 3 / (K : ℚ) := div_nonneg (by norm_num) hK_pos.le
          have h3' := div_le_div_of_nonneg_right h1' hn_pos.le
          linarith only [h2', h3']
        have hterm1 :
            ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ) ≤
              (((shiftBound D + 1) * (6 * D * 3 ^ v + 1) : ℕ) : ℚ) * η' := by
          calc ((v : ℚ) * (ℓ : ℚ) + (v : ℚ) * (ℓ : ℚ) * (3 : ℚ) ^ h + (3 : ℚ) ^ v) / (n : ℚ)
              ≤ (((shiftBound D + 1) * (6 * D * 3 ^ v + 1) : ℕ) : ℚ) * (1 / (n : ℚ)) := by
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right h1 hn_pos.le
            _ ≤ (((shiftBound D + 1) * (6 * D * 3 ^ v + 1) : ℕ) : ℚ) * η' :=
                mul_le_mul_of_nonneg_left h1n_le_η' (Nat.cast_nonneg _)
        have hterm2 : (errConst D : ℚ) * η ≤ (errConst D : ℚ) * η' :=
          mul_le_mul_of_nonneg_left hη_le (Nat.cast_nonneg _)
        have hCz_eq : (Cz_err : ℚ) =
            (((shiftBound D + 1) * (6 * D * 3 ^ v + 1) : ℕ) : ℚ) + (errConst D : ℚ) := by
          dsimp [Cz_err]; push_cast; ring
        rw [hCz_eq, add_mul]
        linarith only [hterm1, hterm2]
      change min (τ ^ v) (α * ((v : ℚ) / (h : ℚ)) * ((ℓ : ℚ) * α ^ h - τ ^ h) -
          (ℓ : ℚ) * α ^ v + τ ^ v) - (errConst D : ℚ) * η ≤
        ((Nat.factorial v : ℕ) : ℚ) * (wordDeficit D w : ℚ) / (n : ℚ) ^ v at hcore
      linarith only [hcore, hmin_cmp, htot_err]
    have hdiv_vfac : ((1 / 4 : ℚ) ^ v - (Cz_err : ℚ) * η') / ((Nat.factorial v : ℕ) : ℚ) ≤
        (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v := by
      have h1 := div_le_div_of_nonneg_right hrat_lb hv_fac_pos.le
      have heq : ((Nat.factorial v : ℕ) : ℚ) * (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v /
          ((Nat.factorial v : ℕ) : ℚ) = (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v := by
        rw [div_div, mul_comm ((n : ℚ) ^ v) _, mul_div_mul_left _ _ hv_fac_pos.ne']
      linarith only [h1, heq]
    have hK_err : (Cz_err : ℚ) * (3 / (K : ℚ)) / ((Nat.factorial v : ℕ) : ℚ) ≤ ε / 2 := by
      have hK_gt : 6 * (Cz_err : ℚ) / (((Nat.factorial v : ℕ) : ℚ) * ε) < (K : ℚ) :=
        lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right (16 * D) K₀)
      have hmul := (div_lt_iff₀ (mul_pos hv_fac_pos hε)).mp hK_gt
      have h1 : 3 * (Cz_err : ℚ) ≤ (K : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * ε / 2) := by
        have h2 :
            2 * (3 * (Cz_err : ℚ)) ≤ 2 * ((K : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * ε / 2)) := by
          calc 2 * (3 * (Cz_err : ℚ)) = 6 * (Cz_err : ℚ) := by ring
            _ ≤ (K : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * ε) := hmul.le
            _ = 2 * ((K : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * ε / 2)) := by ring
        linarith only [h2]
      calc (Cz_err : ℚ) * (3 / (K : ℚ)) / ((Nat.factorial v : ℕ) : ℚ)
          = (3 * (Cz_err : ℚ)) / ((K : ℚ) * ((Nat.factorial v : ℕ) : ℚ)) := by ring
        _ ≤ ((K : ℚ) * (((Nat.factorial v : ℕ) : ℚ) * ε / 2)) /
              ((K : ℚ) * ((Nat.factorial v : ℕ) : ℚ)) :=
            div_le_div_of_nonneg_right h1 (mul_nonneg hK_pos.le hv_fac_pos.le)
        _ = (ε / 2) * (((K : ℚ) * ((Nat.factorial v : ℕ) : ℚ)) /
              ((K : ℚ) * ((Nat.factorial v : ℕ) : ℚ))) := by ring
        _ = ε / 2 := by rw [div_self (mul_ne_zero hK_pos.ne' hv_fac_pos.ne'), mul_one]
    have hn_err : (Cz_err : ℚ) * (((shiftBound D + D + 3 : ℕ) : ℚ) / (n : ℚ)) /
        ((Nat.factorial v : ℕ) : ℚ) ≤ ε / 2 := by
      have hN_gt : C_n_tot / ε < (n : ℚ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN_n (by exact_mod_cast hn_n))
      have hmul := (div_lt_iff₀ hε).mp hN_gt
      have h1 : (Cz_err : ℚ) * ((shiftBound D + D + 3 : ℕ) : ℚ) /
          ((Nat.factorial v : ℕ) : ℚ) ≤ ε * (n : ℚ) / 2 := by
        dsimp [C_n_tot] at hmul
        have h2 : 2 * ((Cz_err : ℚ) * ((shiftBound D + D + 3 : ℕ) : ℚ) /
            ((Nat.factorial v : ℕ) : ℚ)) ≤ 2 * (ε * (n : ℚ) / 2) := by
          calc 2 * ((Cz_err : ℚ) * ((shiftBound D + D + 3 : ℕ) : ℚ) /
                ((Nat.factorial v : ℕ) : ℚ))
              = 2 * (Cz_err : ℚ) * ((shiftBound D + D + 3 : ℕ) : ℚ) /
                  ((Nat.factorial v : ℕ) : ℚ) := by ring
            _ ≤ ε * (n : ℚ) := by rw [mul_comm ε _]; exact hmul.le
            _ = 2 * (ε * (n : ℚ) / 2) := by ring
        linarith only [h2]
      calc (Cz_err : ℚ) * (((shiftBound D + D + 3 : ℕ) : ℚ) / (n : ℚ)) /
            ((Nat.factorial v : ℕ) : ℚ)
          = ((Cz_err : ℚ) * ((shiftBound D + D + 3 : ℕ) : ℚ) /
              ((Nat.factorial v : ℕ) : ℚ)) / (n : ℚ) := by ring
        _ ≤ (ε * (n : ℚ) / 2) / (n : ℚ) := div_le_div_of_nonneg_right h1 hn_pos.le
        _ = (ε / 2) * ((n : ℚ) / (n : ℚ)) := by ring
        _ = ε / 2 := by rw [div_self hn_pos.ne', mul_one]
    have hlo_all :
        1 / ((4 ^ v * v.factorial : ℕ) : ℚ) - (Cz_err : ℚ) * η' / ((Nat.factorial v : ℕ) : ℚ) =
          ((1 / 4 : ℚ) ^ v - (Cz_err : ℚ) * η') / ((Nat.factorial v : ℕ) : ℚ) := by
      conv_lhs => rw [one_div, htgt_eq]
      ring
    have hη_split :
        (Cz_err : ℚ) * η' / ((Nat.factorial v : ℕ) : ℚ) =
          (Cz_err : ℚ) * (3 / (K : ℚ)) / ((Nat.factorial v : ℕ) : ℚ) +
            (Cz_err : ℚ) * (((shiftBound D + D + 3 : ℕ) : ℚ) / (n : ℚ)) /
              ((Nat.factorial v : ℕ) : ℚ) := by
      dsimp [η']
      ring
    calc 1 / ((4 ^ v * v.factorial : ℕ) : ℚ) - ε
        ≤ 1 / ((4 ^ v * v.factorial : ℕ) : ℚ) -
            (Cz_err : ℚ) * η' / ((Nat.factorial v : ℕ) : ℚ) := by
          have hsum : (Cz_err : ℚ) * η' / ((Nat.factorial v : ℕ) : ℚ) ≤ ε := by
            rw [hη_split]
            calc _ ≤ ε / 2 + ε / 2 := add_le_add hK_err hn_err
              _ = ε := add_halves ε
          exact sub_le_sub_left hsum _
      _ = ((1 / 4 : ℚ) ^ v - (Cz_err : ℚ) * η') / ((Nat.factorial v : ℕ) : ℚ) := hlo_all
      _ ≤ (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ v := hdiv_vfac
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · calc -ε = 1 / ((4 ^ v * v.factorial : ℕ) : ℚ) - ε -
          1 / ((4 ^ v * v.factorial : ℕ) : ℚ) := by ring
      _ ≤ (delta_nest D (z_seq D n) : ℚ) / (n : ℚ) ^ (D - 1) -
            1 / ((4 ^ (D - 1) * (D - 1).factorial : ℕ) : ℚ) :=
          sub_le_sub_right hlo_bound _
  · rw [sub_le_iff_le_add, add_comm ε]
    exact hup_bound

end OpenProb1BandConst
end CbsLean

