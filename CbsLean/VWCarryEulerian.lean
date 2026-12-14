import CbsLean.VWNumerator

/-!
# VW Carry-Eulerian Bijections and Generalized Eulerian Ascent Identity

This module establishes the carry-ascent bijection between mixed-radix vectors `b ∈ digitBox K`
and negative-remainder coordinates `e_i = (-A_i(b)) mod k_i` (`negModMap`), proving:

* Exact `ℤ`-modular correspondence `negMod_eq_int_emod_toNat`.
* Explicit triangular bijection `negModEquiv` (`invNegModMap_negModMap`, `negModMap_invNegModMap`)
  on `digitBox K` for any positive width vector `K` (`∀ i : Fin K.length, 0 < K.get i`).
* Pointwise exponent identity `closedExponent_eq_ascK`:
  `digitBoxClosedExponent startWidth restWidths b = ascK K (negModMap K b)`.
* Exact separation between `digitBoxClosedExponent` and uncorrected `digitBoxCarryCount`
  (`closedExponent_eq_carryCount_add_mod_ne_zero`, accounting for boundary `w_m ∤ A_m`).
* Fiber-cardinality identity `hStarCoeff_eq_card_ascK` (`h*_K(j)` counts `ascK K e = j`).
* Constant-width `k ≥ 2` cyclic chain bijection `cyclicChain` / `cyclicDiff` identifying
  `digitBoxClosedExponent k (List.replicate m k) b` with `listDesc (cyclicChain k b)`.
-/

open Finset

namespace CbsLean
namespace VWEulerian

/-! ### Negative-remainder coordinates and triangular mixed-radix bijection -/

/-- Negative residue `(-x) mod k` on `ℕ`, taking values in `0, ..., k - 1` when `0 < k`. -/
def negMod (k x : ℕ) : ℕ := (k - x % k) % k

/-- Bridge from `Fin K.length` positivity to `List.Forall (0 < ·) K`. -/
theorem forall_pos_of_fin_pos {K : List ℕ}
    (hk : ∀ i : Fin K.length, 0 < K.get i) :
    List.Forall (fun w => 0 < w) K := by
  rw [List.forall_iff_forall_mem]
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
  exact hk ⟨i, hi⟩

theorem negMod_lt {k : ℕ} (hk : 0 < k) (x : ℕ) : negMod k x < k :=
  Nat.mod_lt _ hk

theorem negMod_add_mod {k : ℕ} (hk : 0 < k) (x : ℕ) :
    (x + negMod k x) % k = 0 := by
  unfold negMod
  have hmod : x % k < k := Nat.mod_lt x hk
  rcases Nat.eq_zero_or_pos (x % k) with h0 | hpos
  · simp [h0]
  · have hlt : k - x % k < k := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_eq_of_lt hlt]
    rw [show x % k + (k - x % k) = k by omega, Nat.mod_self]

private theorem div_mul_add_lt {k q r : ℕ} (hk : 0 < k) (hr : r < k) :
    (k * q + r) / k = q := by
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem closedExponent_mul_add_negMod {k : ℕ} (hk : 0 < k) (x : ℕ) :
    x + negMod k x = k * closedExponent k x := by
  unfold closedExponent negMod
  have hmod : x % k < k := Nat.mod_lt x hk
  obtain ⟨q, r, hqr, hxeq⟩ : ∃ q r, r < k ∧ x = k * q + r :=
    ⟨x / k, x % k, hmod, (Nat.div_add_mod x k).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [Nat.add_zero] at hxeq
    subst hxeq
    rw [Nat.mul_mod_right, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    rw [show k * q + k - 1 = k * q + (k - 1) by omega,
        div_mul_add_lt hk (by omega : k - 1 < k)]
  · subst hxeq
    have hrmod : (k * q + r) % k = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqr]
    have hlt : k - r < k := by omega
    rw [hrmod, Nat.mod_eq_of_lt hlt]
    rw [show k * q + r + k - 1 = k * (q + 1) + (r - 1) by rw [Nat.mul_succ]; omega,
        div_mul_add_lt hk (by omega : r - 1 < k), Nat.mul_succ]
    omega

theorem negMod_eq_int_emod_toNat {k : ℕ} (hk : 0 < k) (x : ℕ) :
    negMod k x = (Int.emod (-(x : ℤ)) (k : ℤ)).toNat := by
  have hmod : x % k < k := Nat.mod_lt x hk
  obtain ⟨q, r, hqr, hxeq⟩ : ∃ q r, r < k ∧ x = k * q + r :=
    ⟨x / k, x % k, hmod, (Nat.div_add_mod x k).symm⟩
  subst hxeq
  have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  change negMod k _ = ((-(k * q + r : ℕ) : ℤ) % (k : ℤ)).toNat
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · unfold negMod
    rw [Nat.add_zero, Nat.mul_mod_right, Nat.sub_zero, Nat.mod_self]
    have heq : -((k * q : ℕ) : ℤ) = (0 : ℤ) + (k : ℤ) * (-(q : ℤ)) := by push_cast; ring
    rw [heq, Int.add_mul_emod_self_left, Int.zero_emod]
    rfl
  · unfold negMod
    have hrmod : (k * q + r) % k = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqr]
    rw [hrmod, Nat.mod_eq_of_lt (by omega : k - r < k)]
    have heq : -((k * q + r : ℕ) : ℤ) = ((k - r : ℕ) : ℤ) + (k : ℤ) * (-((q + 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (by omega : r ≤ k)]
      push_cast
      ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast (k - r)

theorem negMod_eq_of_add_mod_zero {k x e : ℕ} (hk : 0 < k) (he : e < k)
    (hmod : (x + e) % k = 0) : negMod k x = e := by
  have h1 : (x + negMod k x) % k = 0 := negMod_add_mod hk x
  have h2 : negMod k x < k := negMod_lt hk x
  obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
  · have hle : q1 + 1 ≤ q2 := hlt
    have : k * (q1 + 1) ≤ k * q2 := Nat.mul_le_mul_left k hle
    have : k * (q1 + 1) = k * q1 + k := Nat.mul_succ k q1
    omega
  · omega
  · have hle : q2 + 1 ≤ q1 := hgt
    have : k * (q2 + 1) ≤ k * q1 := Nat.mul_le_mul_left k hle
    have : k * (q2 + 1) = k * q2 + k := Nat.mul_succ k q2
    omega

/-- Auxiliary forward recurrence computing negative remainders `e_i = (-A_i) mod k_i`. -/
def negModAux (prevWidth prevVal : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (k, b) :: rest =>
      let nextVal := mixedRadixStep prevWidth prevVal k b
      negMod k nextVal :: negModAux k nextVal rest

/-- Forward negative-remainder map `b ↦ (negMod k_i A_i(b))` on `digitBox K`. -/
def negModMap (K b : List ℕ) : List ℕ :=
  negModAux 1 0 (widthDigitPairs K b)

/-- Auxiliary inverse recurrence recovering digits `b_i` from negative remainders `e_i`. -/
def invNegModAux (prevWidth prevE : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (k, e) :: rest =>
      let t := (k * prevE) / prevWidth
      ((t % k) + negMod k e) % k :: invNegModAux k e rest

/-- Explicit inverse of the triangular map `negModMap` on `digitBox K`. -/
def invNegModMap (K e : List ℕ) : List ℕ :=
  invNegModAux 1 0 (widthDigitPairs K e)

/-- Helper: `ceilScaled prevWidth acc k + (k * negMod prevWidth acc) / prevWidth` equals
`k * closedExponent prevWidth acc`. -/
theorem ceilScaled_add_div_negMod {prevWidth : ℕ} (hprev : 0 < prevWidth) (acc k : ℕ) :
    ceilScaled prevWidth acc k + (k * negMod prevWidth acc) / prevWidth =
      k * closedExponent prevWidth acc := by
  set e := negMod prevWidth acc
  set h := closedExponent prevWidth acc
  have he : e < prevWidth := negMod_lt hprev acc
  have hsum : acc + e = prevWidth * h := closedExponent_mul_add_negMod hprev acc
  have hmul : k * acc + k * e = (k * h) * prevWidth := by
    calc k * acc + k * e = k * (acc + e) := (Nat.mul_add k acc e).symm
      _ = k * (prevWidth * h) := by rw [hsum]
      _ = (k * h) * prevWidth := by ring
  obtain ⟨q, r, hqr, hke⟩ : ∃ q r, r < prevWidth ∧ k * e = prevWidth * q + r :=
    ⟨(k * e) / prevWidth, (k * e) % prevWidth, Nat.mod_lt _ hprev,
      (Nat.div_add_mod (k * e) prevWidth).symm⟩
  have hdiv : (k * e) / prevWidth = q := by rw [hke]; exact div_mul_add_lt hprev hqr
  unfold ceilScaled
  have hmul_c : k * h * prevWidth = prevWidth * (k * h) := Nat.mul_comm _ _
  have hmul_q : prevWidth * q = q * prevWidth := Nat.mul_comm _ _
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [Nat.add_zero] at hke
    have hqle : q ≤ k * h := by nlinarith
    have hka : k * acc = prevWidth * (k * h - q) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hka, show prevWidth * (k * h - q) + prevWidth - 1 =
        prevWidth * (k * h - q) + (prevWidth - 1) by omega,
        div_mul_add_lt hprev (by omega : prevWidth - 1 < prevWidth), hdiv]
    omega
  · have hq1_le : q + 1 ≤ k * h := by nlinarith
    have hka : k * acc + prevWidth - 1 =
        prevWidth * (k * h - (q + 1) + 1) + (prevWidth - r - 1) := by
      have hcomm1 : prevWidth * (k * h) = k * (prevWidth * h) := by ring
      have hcomm2 : prevWidth * q = q * prevWidth := Nat.mul_comm _ _
      have hsub_le : prevWidth * q + prevWidth ≤ k * (prevWidth * h) := by
        rw [← hcomm1, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left prevWidth hq1_le
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
      omega
    rw [hka, div_mul_add_lt hprev (by omega : prevWidth - r - 1 < prevWidth), hdiv]
    omega

private theorem negModAux_mem_digitBox_aux
    {prevWidth prevVal : ℕ} (K b : List ℕ)
    (hlen : b.length = K.length)
    (hk : List.Forall (fun w => 0 < w) K) :
    negModAux prevWidth prevVal (widthDigitPairs K b) ∈ digitBox K := by
  induction K generalizing prevWidth prevVal b with
  | nil =>
    cases b with
    | nil => simp [widthDigitPairs, negModAux, digitBox]
    | cons => simp at hlen
  | cons k ks ih =>
    cases b with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.forall_cons] at hk
      simp only [widthDigitPairs, List.zip_cons_cons, negModAux]
      rw [digitBox, Finset.mem_image]
      refine ⟨(negMod k (mixedRadixStep prevWidth prevVal k x),
        negModAux k (mixedRadixStep prevWidth prevVal k x) (widthDigitPairs ks xs)),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (negMod_lt hk.1 _), ih xs hlen hk.2⟩, rfl⟩

theorem negModMap_mem_digitBox {K b : List ℕ}
    (hk : ∀ i : Fin K.length, 0 < K.get i) (hb : b ∈ digitBox K) :
    negModMap K b ∈ digitBox K :=
  negModAux_mem_digitBox_aux K b (mem_digitBox_length hb) (forall_pos_of_fin_pos hk)

private theorem invNegModAux_mem_digitBox_aux
    {prevWidth prevE : ℕ} (K e : List ℕ)
    (hlen : e.length = K.length)
    (hk : List.Forall (fun w => 0 < w) K) :
    invNegModAux prevWidth prevE (widthDigitPairs K e) ∈ digitBox K := by
  induction K generalizing prevWidth prevE e with
  | nil =>
    cases e with
    | nil => simp [widthDigitPairs, invNegModAux, digitBox]
    | cons => simp at hlen
  | cons k ks ih =>
    cases e with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.forall_cons] at hk
      simp only [widthDigitPairs, List.zip_cons_cons, invNegModAux]
      rw [digitBox, Finset.mem_image]
      refine ⟨(((k * prevE) / prevWidth % k + negMod k y) % k,
        invNegModAux k y (widthDigitPairs ks ys)),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hk.1), ih ys hlen hk.2⟩, rfl⟩

theorem invNegModMap_mem_digitBox {K e : List ℕ}
    (hk : ∀ i : Fin K.length, 0 < K.get i) (he : e ∈ digitBox K) :
    invNegModMap K e ∈ digitBox K :=
  invNegModAux_mem_digitBox_aux K e (mem_digitBox_length he) (forall_pos_of_fin_pos hk)

private theorem invNegModAux_negModAux_aux
    {prevWidth prevVal : ℕ} (hprev : 0 < prevWidth) (K b : List ℕ)
    (hk : List.Forall (fun w => 0 < w) K)
    (hb : List.Forall₂ (fun d w => d < w) b K) :
    invNegModAux prevWidth (negMod prevWidth prevVal)
      (widthDigitPairs K (negModAux prevWidth prevVal (widthDigitPairs K b))) = b := by
  induction K generalizing prevWidth prevVal b with
  | nil =>
    cases hb
    rfl
  | cons k ks ih =>
    cases b with
    | nil => cases hb
    | cons x xs =>
      cases hb with
      | cons hxk hxs =>
        rw [List.forall_cons] at hk
        simp only [widthDigitPairs, List.zip_cons_cons, negModAux, invNegModAux]
        congr 1
        · set nextVal := mixedRadixStep prevWidth prevVal k x
          set e := negMod k nextVal
          set t := (k * negMod prevWidth prevVal) / prevWidth
          have hc := ceilScaled_add_div_negMod hprev prevVal k
          change ceilScaled prevWidth prevVal k + t = k * closedExponent prevWidth prevVal at hc
          have hstep : nextVal + t = k * closedExponent prevWidth prevVal + x := by
            dsimp only [nextVal, mixedRadixStep]
            omega
          obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero (negMod_add_mod hk.1 nextVal)
          obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero (negMod_add_mod hk.1 e)
          have hrel : k * q1 + (t + negMod k e) =
              k * (closedExponent prevWidth prevVal + q2) + x := by
            rw [Nat.mul_add]
            omega
          have hmod := congrArg (· % k) hrel
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hxk] at hmod
          rw [Nat.add_mod t (negMod k e) k, Nat.mod_eq_of_lt (negMod_lt hk.1 e)] at hmod
          exact hmod
        · exact ih hk.1 xs hk.2 hxs

theorem invNegModMap_negModMap {K b : List ℕ}
    (hk : ∀ i : Fin K.length, 0 < K.get i) (hb : b ∈ digitBox K) :
    invNegModMap K (negModMap K b) = b := by
  have h1 : negMod 1 0 = 0 := by decide
  unfold invNegModMap negModMap
  rw [← h1]
  exact invNegModAux_negModAux_aux (by omega : 0 < 1) K b
    (forall_pos_of_fin_pos hk) (mem_digitBox_forall₂_lt hb)

private theorem negModAux_invNegModAux_aux
    {prevWidth prevVal : ℕ} (hprev : 0 < prevWidth) (K e : List ℕ)
    (hk : List.Forall (fun w => 0 < w) K)
    (he : List.Forall₂ (fun d w => d < w) e K) :
    negModAux prevWidth prevVal
      (widthDigitPairs K
        (invNegModAux prevWidth (negMod prevWidth prevVal) (widthDigitPairs K e))) = e := by
  induction K generalizing prevWidth prevVal e with
  | nil =>
    cases he
    rfl
  | cons k ks ih =>
    cases e with
    | nil => cases he
    | cons y ys =>
      cases he with
      | cons hyk hys =>
        rw [List.forall_cons] at hk
        simp only [widthDigitPairs, List.zip_cons_cons, invNegModAux, negModAux]
        set t := (k * negMod prevWidth prevVal) / prevWidth
        set x := (t % k + negMod k y) % k
        set nextVal := mixedRadixStep prevWidth prevVal k x
        have hc := ceilScaled_add_div_negMod hprev prevVal k
        change ceilScaled prevWidth prevVal k + t = k * closedExponent prevWidth prevVal at hc
        have hstep : nextVal + t = k * closedExponent prevWidth prevVal + x := by
          dsimp only [nextVal, mixedRadixStep]
          omega
        have hx_mod : x = (t + negMod k y) % k := by
          dsimp only [x]
          rw [Nat.add_mod t (negMod k y) k, Nat.mod_eq_of_lt (negMod_lt hk.1 y)]
        obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero (negMod_add_mod hk.1 y)
        have hdiv_x : t + negMod k y = k * ((t + negMod k y) / k) + x := by
          rw [hx_mod]
          exact (Nat.div_add_mod (t + negMod k y) k).symm
        have hmul_sum : nextVal + y + k * ((t + negMod k y) / k) =
            k * (closedExponent prevWidth prevVal + q2) := by
          rw [Nat.mul_add]
          omega
        have hzero : (nextVal + y) % k = 0 := by
          have h := congrArg (· % k) hmul_sum
          dsimp only at h
          rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at h
          exact h
        have hne : negMod k nextVal = y := negMod_eq_of_add_mod_zero hk.1 hyk hzero
        rw [List.cons.injEq]
        refine ⟨hne, ?_⟩
        change negModAux k nextVal
          (widthDigitPairs ks (invNegModAux k y (widthDigitPairs ks ys))) = ys
        rw [← hne]
        exact ih hk.1 ys hk.2 hys

theorem negModMap_invNegModMap {K e : List ℕ}
    (hk : ∀ i : Fin K.length, 0 < K.get i) (he : e ∈ digitBox K) :
    negModMap K (invNegModMap K e) = e := by
  have h1 : negMod 1 0 = 0 := by decide
  unfold negModMap invNegModMap
  rw [← h1]
  exact negModAux_invNegModAux_aux (by omega : 0 < 1) K e
    (forall_pos_of_fin_pos hk) (mem_digitBox_forall₂_lt he)

/-- Explicit bijection `b ↦ negModMap K b` on `digitBox K` with inverse `invNegModMap K`. -/
def negModEquiv (K : List ℕ) (hk : ∀ i : Fin K.length, 0 < K.get i) :
    {b : List ℕ // b ∈ digitBox K} ≃ {e : List ℕ // e ∈ digitBox K} where
  toFun b := ⟨negModMap K b.1, negModMap_mem_digitBox hk b.2⟩
  invFun e := ⟨invNegModMap K e.1, invNegModMap_mem_digitBox hk e.2⟩
  left_inv b := Subtype.ext (invNegModMap_negModMap hk b.2)
  right_inv e := Subtype.ext (negModMap_invNegModMap hk e.2)

/-! ### Generalized Eulerian ascent statistic `ascK` and pointwise carry-ascent identity -/

/-- Auxiliary ascent counter along `(k, e)` pairs from virtual prefix `(prevWidth, prevVal)`. -/
def ascAux (prevWidth prevVal : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, e) :: rest => (if prevVal * k < e * prevWidth then 1 else 0) + ascAux k e rest

/-- Savage–Schuster `s`-Eulerian ascent statistic on `digitBox K` (virtual prefix `(1, 0)`). -/
def ascK (K e : List ℕ) : ℕ :=
  ascAux 1 0 (widthDigitPairs K e)

/-- One-step identity for `closedExponent`:
advancing `h_i = h_{i-1} + [e_{i-1} * k_i < e_i * k_{i-1}]`. -/
theorem closedExponent_step_eq_add_ascent
    {prevWidth prevVal k x : ℕ} (hprev : 0 < prevWidth) (hk : 0 < k) (hx : x < k) :
    closedExponent k (mixedRadixStep prevWidth prevVal k x) =
      closedExponent prevWidth prevVal +
        if negMod prevWidth prevVal * k <
            negMod k (mixedRadixStep prevWidth prevVal k x) * prevWidth
        then 1 else 0 := by
  set h0 := closedExponent prevWidth prevVal
  set e0 := negMod prevWidth prevVal
  set t := (k * e0) / prevWidth
  set nextVal := mixedRadixStep prevWidth prevVal k x
  set h1 := closedExponent k nextVal
  set e1 := negMod k nextVal
  have he0_lt : e0 < prevWidth := negMod_lt hprev prevVal
  have hsum0 : prevVal + e0 = prevWidth * h0 := closedExponent_mul_add_negMod hprev prevVal
  have hc := ceilScaled_add_div_negMod hprev prevVal k
  change ceilScaled prevWidth prevVal k + t = k * h0 at hc
  have hstep : nextVal + t = k * h0 + x := by
    dsimp only [nextVal, mixedRadixStep]
    omega
  have ht_lt : t < k := by
    have hke : k * e0 < k * prevWidth := Nat.mul_lt_mul_of_pos_left he0_lt hk
    set r := (k * e0) % prevWidth
    have hr_lt : r < prevWidth := Nat.mod_lt _ hprev
    have hdiv : prevWidth * t + r = k * e0 := Nat.div_add_mod (k * e0) prevWidth
    nlinarith
  have hmul_div : prevWidth * t ≤ e0 * k ∧ e0 * k < prevWidth * (t + 1) := by
    have hdiv := Nat.div_add_mod (k * e0) prevWidth
    have hrem := Nat.mod_lt (k * e0) hprev
    have hcomm : k * e0 = e0 * k := Nat.mul_comm k e0
    have hmul_succ : prevWidth * (t + 1) = prevWidth * t + prevWidth := Nat.mul_succ prevWidth t
    change prevWidth * t + (k * e0) % prevWidth = k * e0 at hdiv
    omega
  change closedExponent k nextVal =
    closedExponent prevWidth prevVal + if e0 * k < e1 * prevWidth then 1 else 0
  rcases le_or_gt x t with hxt | htx
  · rcases eq_or_lt_of_le hxt with rfl | hxt_lt
    · have hnext_eq : nextVal = k * h0 := by omega
      have hh1 : h1 = h0 := by
        dsimp only [h1]
        rw [hnext_eq]
        rcases Nat.eq_zero_or_pos h0 with hh0 | hh0pos
        · rw [hh0, Nat.mul_zero]
          simp [closedExponent, hk]
        · refine (closedExponent_eq_iff_interval_of_pos hk hh0pos).2 ⟨?_, (Nat.mul_comm k h0).le⟩
          rw [Nat.sub_mul, Nat.one_mul]
          have hle : k ≤ h0 * k := by
            have := Nat.mul_le_mul_right k hh0pos
            simpa [Nat.one_mul] using this
          have hk0 : k * h0 = h0 * k := Nat.mul_comm k h0
          omega
      have he1 : e1 = 0 := by
        dsimp only [e1]
        rw [hnext_eq]
        exact negMod_eq_of_add_mod_zero hk hk (by rw [Nat.add_zero, Nat.mul_mod_right])
      change h1 = h0 + if e0 * k < e1 * prevWidth then 1 else 0
      rw [hh1, he1, Nat.zero_mul, if_neg (by omega), Nat.add_zero]
    · have ht_pos : 0 < t := by omega
      have he0_pos : 0 < e0 := by
        by_contra hcon
        have he0z : e0 = 0 := by omega
        have ht0 : t = 0 := by
          dsimp only [t]
          rw [he0z, Nat.mul_zero, Nat.zero_div]
        omega
      have hh0_pos : 0 < h0 := by
        by_contra hcon
        have hh0z : h0 = 0 := by omega
        have hsumz : prevVal + e0 = 0 := by rw [hsum0, hh0z, Nat.mul_zero]
        omega
      have hh1 : h1 = h0 := by
        dsimp only [h1]
        refine (closedExponent_eq_iff_interval_of_pos hk hh0_pos).2 ⟨?_, ?_⟩
        · have hsub1 : (h0 - 1) * k + k = k * h0 := by
            calc (h0 - 1) * k + k = k * (h0 - 1) + k := by rw [Nat.mul_comm]
              _ = k * (h0 - 1 + 1) := (Nat.mul_succ _ _).symm
              _ = k * h0 := by rw [Nat.sub_add_cancel hh0_pos]
          omega
        · rw [Nat.mul_comm]; omega
      have he1 : e1 = t - x := by
        dsimp only [e1]
        refine negMod_eq_of_add_mod_zero hk (by omega) ?_
        have : nextVal + (t - x) = k * h0 := by omega
        rw [this, Nat.mul_mod_right]
      have hfalse : ¬ (e0 * k < e1 * prevWidth) := by
        rw [he1]
        have hle : (t - x) * prevWidth ≤ t * prevWidth := Nat.mul_le_mul_right prevWidth (by omega)
        rw [Nat.mul_comm t prevWidth] at hle
        omega
      change h1 = h0 + if e0 * k < e1 * prevWidth then 1 else 0
      rw [hh1, if_neg hfalse, Nat.add_zero]
  · have hh1 : h1 = h0 + 1 := by
      dsimp only [h1]
      have hnext_le : nextVal ≤ k * h0 + x :=
        le_trans (Nat.le_add_right nextVal t) (le_of_eq hstep)
      refine (closedExponent_eq_iff_interval_of_pos hk (by omega : 0 < h0 + 1)).2 ⟨?_, ?_⟩
      · rw [Nat.add_sub_cancel, Nat.mul_comm]; omega
      · have hsucc_k : (h0 + 1) * k = k * h0 + k := by
          calc (h0 + 1) * k = h0 * k + 1 * k := Nat.add_mul _ _ _
            _ = k * h0 + k := by rw [Nat.one_mul, Nat.mul_comm]
        omega
    have he1 : e1 = k - (x - t) := by
      dsimp only [e1]
      refine negMod_eq_of_add_mod_zero hk (by omega) ?_
      have hxt_le : t ≤ x := le_of_lt htx
      have hxk_t : x - t ≤ k := le_trans (Nat.sub_le x t) (le_of_lt hx)
      have hnext_sum : nextVal + (k - (x - t)) = k * (h0 + 1) := by
        rw [Nat.mul_succ]; omega
      rw [hnext_sum, Nat.mul_mod_right]
    have htrue : e0 * k < e1 * prevWidth := by
      rw [he1]
      have hge : t + 1 ≤ k - (x - t) := by omega
      have hmul_le : (t + 1) * prevWidth ≤ (k - (x - t)) * prevWidth :=
        Nat.mul_le_mul_right prevWidth hge
      rw [Nat.mul_comm (t + 1) prevWidth] at hmul_le
      omega
    change h1 = h0 + if e0 * k < e1 * prevWidth then 1 else 0
    rw [hh1, if_pos htrue]

private theorem closedExponent_eq_ascK_aux
    {prevWidth prevVal : ℕ} (hprev : 0 < prevWidth) (K b : List ℕ)
    (hk : List.Forall (fun w => 0 < w) K)
    (hb : List.Forall₂ (fun d w => d < w) b K) :
    closedExponent (finalWidth prevWidth (widthDigitPairs K b))
      (mixedRadixAux prevWidth prevVal (widthDigitPairs K b)) =
    closedExponent prevWidth prevVal +
      ascAux prevWidth (negMod prevWidth prevVal)
        (widthDigitPairs K (negModAux prevWidth prevVal (widthDigitPairs K b))) := by
  induction K generalizing prevWidth prevVal b with
  | nil =>
    cases hb
    simp [widthDigitPairs, finalWidth, mixedRadixAux, ascAux]
  | cons k ks ih =>
    cases b with
    | nil => cases hb
    | cons x xs =>
      cases hb with
      | cons hxk hxs =>
        rw [List.forall_cons] at hk
        change closedExponent (finalWidth prevWidth ((k, x) :: widthDigitPairs ks xs))
            (mixedRadixAux prevWidth prevVal ((k, x) :: widthDigitPairs ks xs)) =
          closedExponent prevWidth prevVal +
            ascAux prevWidth (negMod prevWidth prevVal)
              (widthDigitPairs (k :: ks) (negModAux prevWidth prevVal
                ((k, x) :: widthDigitPairs ks xs)))
        simp only [finalWidth, mixedRadixAux, negModAux]
        change _ = closedExponent prevWidth prevVal +
          ascAux prevWidth (negMod prevWidth prevVal)
            ((k, negMod k (mixedRadixStep prevWidth prevVal k x)) ::
              widthDigitPairs ks (negModAux k (mixedRadixStep prevWidth prevVal k x)
                (widthDigitPairs ks xs)))
        simp only [ascAux]
        have hstep := closedExponent_step_eq_add_ascent hprev hk.1 hxk (prevVal := prevVal)
        have hrec := ih hk.1 (prevVal := mixedRadixStep prevWidth prevVal k x) xs hk.2 hxs
        omega

theorem closedExponent_eq_ascK {startWidth : ℕ} {restWidths b : List ℕ}
    (hk : ∀ i : Fin (startWidth :: restWidths).length, 0 < (startWidth :: restWidths).get i)
    (hb : b ∈ digitBox (startWidth :: restWidths)) :
    digitBoxClosedExponent startWidth restWidths b =
      ascK (startWidth :: restWidths) (negModMap (startWidth :: restWidths) b) := by
  have hpos := forall_pos_of_fin_pos hk
  have hlt := mem_digitBox_forall₂_lt hb
  cases b with
  | nil => simp [digitBox] at hb
  | cons b0 bs =>
    cases hlt with
    | cons hb0 hbs =>
      rw [List.forall_cons] at hpos
      have hlen : bs.length = restWidths.length := by
        have := mem_digitBox_length hb
        simpa [List.length_cons] using this
      have hfinal : finalWidthOfWidths startWidth restWidths =
          finalWidth startWidth (widthDigitPairs restWidths bs) := by
        clear hb hb0 hbs hpos hk
        induction restWidths generalizing startWidth bs with
        | nil => simp [finalWidthOfWidths, widthDigitPairs, finalWidth]
        | cons w ws ih =>
          cases bs with
          | nil => simp at hlen
          | cons d ds =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simpa [finalWidthOfWidths, widthDigitPairs, finalWidth] using ih ds hlen
      have hstep0 : closedExponent startWidth b0 =
          closedExponent 1 0 +
            if negMod 1 0 * startWidth < negMod startWidth b0 * 1 then 1 else 0 := by
        simpa [mixedRadixStep, ceilScaled] using
          (closedExponent_step_eq_add_ascent (by omega : 0 < 1) hpos.1 hb0 (prevVal := 0))
      have hclosed10 : closedExponent 1 0 = 0 := by decide
      have hneg10 : negMod 1 0 = 0 := by decide
      have hm0 : mixedRadixStep 1 0 startWidth b0 = b0 := by
        simp [mixedRadixStep, ceilScaled]
      have hrec := closedExponent_eq_ascK_aux hpos.1 (prevVal := b0) restWidths bs hpos.2 hbs
      simp only [digitBoxClosedExponent, digitBoxLastValue, mixedRadixValue,
        ascK, negModMap]
      change _ = ascAux 1 0 (widthDigitPairs (startWidth :: restWidths)
        (negModAux 1 0 ((startWidth, b0) :: widthDigitPairs restWidths bs)))
      simp only [negModAux, hm0]
      change _ = ascAux 1 0 ((startWidth, negMod startWidth b0) ::
        widthDigitPairs restWidths (negModAux startWidth b0 (widthDigitPairs restWidths bs)))
      simp only [ascAux]
      rw [hfinal, hrec, hstep0, hclosed10, hneg10]
      simp only [Nat.zero_add]

theorem closedExponent_eq_carryCount_add_mod_ne_zero {startWidth : ℕ} {restWidths b : List ℕ}
    (hk : ∀ i : Fin (startWidth :: restWidths).length, 0 < (startWidth :: restWidths).get i)
    (hb : b ∈ digitBox (startWidth :: restWidths)) :
    digitBoxClosedExponent startWidth restWidths b =
      digitBoxCarryCount startWidth restWidths b +
        if digitBoxLastValue startWidth restWidths b % finalWidthOfWidths startWidth restWidths = 0
        then 0 else 1 := by
  have hpos := forall_pos_of_fin_pos hk
  have hwpos : 0 < finalWidthOfWidths startWidth restWidths :=
    finalWidthOfWidths_pos_of_forall_pos hpos
  have hhalf := digitBoxHalfOpenExponent_eq_one_add_digitBoxCarryCount_of_mem hpos hb
  cases b with
  | nil => simp [digitBox] at hb
  | cons b0 bs =>
    simp only [digitBoxClosedExponent, digitBoxLastValue, digitBoxHalfOpenExponent,
      digitBoxCarryCount] at hhalf ⊢
    set w := finalWidthOfWidths startWidth restWidths
    set L := mixedRadixValue (startWidth :: restWidths) (b0 :: bs)
    have hdiv : L / w = carryCountValue (startWidth :: restWidths) (b0 :: bs) := by
      unfold halfOpenExponent at hhalf
      omega
    change closedExponent w L = carryCountValue (startWidth :: restWidths) (b0 :: bs) +
      if L % w = 0 then 0 else 1
    rw [← hdiv]
    unfold closedExponent
    have hmod_lt : L % w < w := Nat.mod_lt L hwpos
    have hL : L = w * (L / w) + L % w := (Nat.div_add_mod L w).symm
    rcases Nat.eq_zero_or_pos (L % w) with h0 | hpos_mod
    · rw [if_pos h0, Nat.add_zero]
      rw [h0, Nat.add_zero] at hL
      nth_rw 1 [hL]
      rw [show w * (L / w) + w - 1 = w * (L / w) + (w - 1) by omega,
          div_mul_add_lt hwpos (by omega : w - 1 < w)]
    · rw [if_neg (by omega : L % w ≠ 0)]
      nth_rw 1 [hL]
      rw [show w * (L / w) + L % w + w - 1 = w * (L / w + 1) + (L % w - 1) by
            rw [Nat.mul_succ]; omega,
          div_mul_add_lt hwpos (by omega : L % w - 1 < w)]

theorem hStarCoeff_eq_card_ascK {startWidth : ℕ} {restWidths : List ℕ}
    (hk : ∀ i : Fin (startWidth :: restWidths).length, 0 < (startWidth :: restWidths).get i)
    (j : ℕ) :
    hStarCoeff startWidth restWidths j =
      ((digitBox (startWidth :: restWidths)).filter fun e =>
        ascK (startWidth :: restWidths) e = j).card := by
  unfold hStarCoeff
  refine Finset.card_bij
    (fun b _ => negModMap (startWidth :: restWidths) b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨negModMap_mem_digitBox hk hb.1, by rw [← closedExponent_eq_ascK hk hb.1, hb.2]⟩
  · intro b1 hb1 b2 hb2 hEq
    simp only [Finset.mem_filter] at hb1 hb2
    dsimp only at hEq
    have h1 := invNegModMap_negModMap hk hb1.1
    have h2 := invNegModMap_negModMap hk hb2.1
    rw [hEq] at h1
    exact h1.symm.trans h2
  · intro e he
    simp only [Finset.mem_filter] at he
    refine ⟨invNegModMap (startWidth :: restWidths) e, ?_, negModMap_invNegModMap hk he.1⟩
    simp only [Finset.mem_filter]
    have hmem := invNegModMap_mem_digitBox hk he.1
    exact ⟨hmem, by rw [closedExponent_eq_ascK hk hmem, negModMap_invNegModMap hk he.1, he.2]⟩

/-! ### Constant-width `k ≥ 2` cyclic chain bijection and multi-valued descent identity -/

/-- Auxiliary scan building `f_{i+1} = (f_i + b_i) % k`. -/
def cyclicScanAux (k curr : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs =>
      let nxt := (curr + b) % k
      nxt :: cyclicScanAux k nxt bs

/-- Cyclic chain encoding `b ↦ (k - 1, (k - 1 + b_0) % k, ...)` (`k ≥ 2`). -/
def cyclicChain (k : ℕ) (b : List ℕ) : List ℕ :=
  (k - 1) :: cyclicScanAux k (k - 1) b

/-- Auxiliary modular difference recovering `b_i = (f_{i+1} - f_i) mod k`. -/
def cyclicDiffAux (k prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | cur :: fs => ((cur + k - prev % k) % k) :: cyclicDiffAux k cur fs

/-- Inverse of `cyclicChain` on valid chains starting with `k - 1` and entries `< k`. -/
def cyclicDiff (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | f0 :: fs => cyclicDiffAux k f0 fs

/-- Strict descent count `|{i : f_{i+1} < f_i}|` of a list `f`. -/
def listDesc : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b < a then 1 else 0) + listDesc (b :: rest)

private theorem cyclicScanAux_spec (k curr : ℕ) (hk : 0 < k) (hcurr : curr < k) (bs : List ℕ) :
    (cyclicScanAux k curr bs).length = bs.length ∧
      ∀ x ∈ cyclicScanAux k curr bs, x < k := by
  induction bs generalizing curr with
  | nil => simp [cyclicScanAux]
  | cons b bs ih =>
    simp only [cyclicScanAux, List.length_cons, List.mem_cons]
    have hnxt : (curr + b) % k < k := Nat.mod_lt _ hk
    have hrec := ih ((curr + b) % k) hnxt
    refine ⟨congrArg Nat.succ hrec.1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact hnxt
    · exact hrec.2 x hx

theorem cyclicChain_mem {k m : ℕ} (hk : 2 ≤ k) {b : List ℕ}
    (hb : b ∈ digitBox (List.replicate (m + 1) k)) :
    (cyclicChain k b).length = m + 2 ∧
      (cyclicChain k b).head? = some (k - 1) ∧
      ∀ x ∈ cyclicChain k b, x < k := by
  have hlen : b.length = m + 1 := by
    simpa [List.length_replicate] using mem_digitBox_length hb
  have hscan := cyclicScanAux_spec k (k - 1) (by omega) (by omega) b
  refine ⟨?_, rfl, ?_⟩
  · simp [cyclicChain, hscan.1, hlen]
  · intro x hx
    simp only [cyclicChain, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact hscan.2 x hx

private theorem forall_lt_of_mem_digitBox_replicate {k m : ℕ} {b : List ℕ}
    (hb : b ∈ digitBox (List.replicate m k)) : ∀ x ∈ b, x < k := by
  have hlt := mem_digitBox_forall₂_lt hb
  clear hb
  induction m generalizing b with
  | zero =>
    cases hlt
    intro x hx; simp at hx
  | succ m ih =>
    cases b with
    | nil => cases hlt
    | cons x xs =>
      cases hlt with
      | cons hx hxs =>
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact ih hxs z hz

private theorem cyclicDiffAux_scan_aux (k curr : ℕ) (hk : 0 < k) (hcurr : curr < k)
    (bs : List ℕ) (hbs : ∀ x ∈ bs, x < k) :
    cyclicDiffAux k curr (cyclicScanAux k curr bs) = bs := by
  induction bs generalizing curr with
  | nil => rfl
  | cons b bs ih =>
    have hb_lt : b < k := hbs b (List.mem_cons_self)
    have hbs' : ∀ x ∈ bs, x < k := fun x hx => hbs x (List.mem_cons_of_mem b hx)
    set nxt := (curr + b) % k
    have hnxt_lt : nxt < k := Nat.mod_lt _ hk
    simp only [cyclicScanAux, cyclicDiffAux]
    congr 1
    · rw [Nat.mod_eq_of_lt hcurr]
      obtain ⟨q, hq⟩ : ∃ q, curr + b = k * q + nxt :=
        ⟨(curr + b) / k, (Nat.div_add_mod (curr + b) k).symm⟩
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · have hsum : curr + b = nxt := by omega
        have heq : nxt + k - curr = k + b := by omega
        rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb_lt]
      · have hq1 : q = 1 := by nlinarith
        subst hq1
        have heq : nxt + k - curr = b := by omega
        rw [heq, Nat.mod_eq_of_lt hb_lt]
    · exact ih nxt hnxt_lt hbs'

theorem cyclicDiff_cyclicChain {k m : ℕ} (hk : 2 ≤ k) {b : List ℕ}
    (hb : b ∈ digitBox (List.replicate (m + 1) k)) :
    cyclicDiff k (cyclicChain k b) = b :=
  cyclicDiffAux_scan_aux k (k - 1) (by omega) (by omega) b
    (forall_lt_of_mem_digitBox_replicate hb)

private theorem cyclicScanAux_diff_aux (k prev : ℕ) (hprev : prev < k)
    (fs : List ℕ) (hfs : ∀ x ∈ fs, x < k) :
    cyclicScanAux k prev (cyclicDiffAux k prev fs) = fs := by
  induction fs generalizing prev with
  | nil => rfl
  | cons cur fs ih =>
    have hcur_lt : cur < k := hfs cur (List.mem_cons_self)
    have hfs' : ∀ x ∈ fs, x < k := fun x hx => hfs x (List.mem_cons_of_mem cur hx)
    simp only [cyclicDiffAux, cyclicScanAux]
    congr 1
    · rw [Nat.mod_eq_of_lt hprev]
      have hmod : (prev + (cur + k - prev) % k) % k = (prev + (cur + k - prev)) % k :=
        Nat.add_mod_mod _ _ _
      rw [hmod, show prev + (cur + k - prev) = k + cur by omega,
          Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hcur_lt]
    · have hnxt_eq : (prev + (cur + k - prev % k) % k) % k = cur := by
        rw [Nat.mod_eq_of_lt hprev]
        have hmod : (prev + (cur + k - prev) % k) % k = (prev + (cur + k - prev)) % k :=
          Nat.add_mod_mod _ _ _
        rw [hmod, show prev + (cur + k - prev) = k + cur by omega,
            Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hcur_lt]
      rw [hnxt_eq]
      exact ih cur hcur_lt hfs'

theorem cyclicChain_cyclicDiff {k m : ℕ} (hk : 2 ≤ k) {f : List ℕ}
    (hlen : f.length = m + 2) (hhead : f.head? = some (k - 1)) (hlt : ∀ x ∈ f, x < k) :
    cyclicChain k (cyclicDiff k f) = f := by
  cases f with
  | nil => simp at hlen
  | cons f0 fs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hfs : ∀ x ∈ fs, x < k := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [cyclicDiff, cyclicChain]
    congr 1
    exact cyclicScanAux_diff_aux k (k - 1) (by omega) fs hfs

private theorem mixedRadixAux_const_width {k : ℕ} (hk : 0 < k)
    (acc : ℕ) (m : ℕ) (bs : List ℕ) (hlen : bs.length = m) :
    mixedRadixAux k acc (widthDigitPairs (List.replicate m k) bs) = acc + bs.sum := by
  induction bs generalizing acc m with
  | nil =>
    cases m with
    | zero => simp [widthDigitPairs, mixedRadixAux]
    | succ => simp at hlen
  | cons x xs ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.replicate_succ, widthDigitPairs, List.zip_cons_cons, mixedRadixAux]
      have hceil : ceilScaled k acc k = acc := by
        unfold ceilScaled
        rw [show k * acc + k - 1 = k * acc + (k - 1) by omega,
            div_mul_add_lt hk (by omega : k - 1 < k)]
      have hm : mixedRadixStep k acc k x = acc + x := by
        simp [mixedRadixStep, hceil, Nat.add_comm]
      have hrec := ih (acc + x) m hlen
      unfold widthDigitPairs at hrec
      rw [hm, hrec, List.sum_cons]
      omega

private theorem finalWidthOfWidths_replicate (k m : ℕ) :
    finalWidthOfWidths k (List.replicate m k) = k := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, finalWidthOfWidths] using ih

private theorem constWidth_desc_step {k acc x : ℕ} (hk : 2 ≤ k) (hx : x < k) :
    let e0 := negMod k acc
    let e1 := negMod k (acc + x)
    (k - 1 - e0 + x) % k = k - 1 - e1 ∧
      closedExponent k (acc + x) =
        closedExponent k acc + (if k - 1 - e1 < k - 1 - e0 then 1 else 0) := by
  have hkpos : 0 < k := by omega
  set e0 := negMod k acc
  set e1 := negMod k (acc + x)
  have he0_lt : e0 < k := negMod_lt hkpos acc
  have he1_lt : e1 < k := negMod_lt hkpos (acc + x)
  have hsum0 : acc + e0 = k * closedExponent k acc := closedExponent_mul_add_negMod hkpos acc
  have hcur_mod : (k - 1 - e0 + x) % k = k - 1 - e1 := by
    have ha0 := negMod_add_mod hkpos acc
    have ha1 := negMod_add_mod hkpos (acc + x)
    obtain ⟨q0, hq0⟩ := Nat.dvd_of_mod_eq_zero ha0
    obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero ha1
    set c := (k - 1 - e0 + x) % k
    have hc_lt : c < k := Nat.mod_lt _ hkpos
    obtain ⟨qc, hqc⟩ : ∃ qc, k - 1 - e0 + x = k * qc + c :=
      ⟨(k - 1 - e0 + x) / k, (Nat.div_add_mod _ k).symm⟩
    have hrel : c + e1 + k * qc + k * q0 = k - 1 + k * q1 := by omega
    have hmod := congrArg (· % k) hrel
    dsimp only at hmod
    rw [show c + e1 + k * qc + k * q0 = (c + e1) + k * (qc + q0) by ring,
        Nat.add_mul_mod_self_left,
        show k - 1 + k * q1 = (k - 1) + k * q1 by rfl,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hmod
    have hsum_le : c + e1 ≤ 2 * k - 2 := by omega
    have hce_lt : c + e1 < k := by
      by_contra hcon
      have hge : k ≤ c + e1 := by omega
      have hsub : c + e1 = k + (c + e1 - k) := by omega
      rw [hsub, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : c + e1 - k < k)] at hmod
      omega
    rw [Nat.mod_eq_of_lt hce_lt] at hmod
    omega
  refine ⟨hcur_mod, ?_⟩
  change closedExponent k (acc + x) =
    closedExponent k acc + if k - 1 - e1 < k - 1 - e0 then 1 else 0
  rcases le_or_gt x e0 with hxe | hex
  · have hh1 : closedExponent k (acc + x) = closedExponent k acc := by
      rcases eq_or_lt_of_le hxe with rfl | hxe_lt
      · rcases Nat.eq_zero_or_pos (closedExponent k acc) with hh0 | hh0
        · rw [hh0, Nat.mul_zero] at hsum0
          have hacc0 : acc = 0 := by omega
          rw [hacc0, show e0 = 0 by omega, Nat.add_zero]
        · rw [hsum0]
          exact (closedExponent_eq_iff_interval_of_pos hkpos hh0).2
            ⟨by
              have hsub1 : (closedExponent k acc - 1) * k + k = k * closedExponent k acc := by
                calc (closedExponent k acc - 1) * k + k = k * (closedExponent k acc - 1) + k := by
                      rw [Nat.mul_comm]
                  _ = k * (closedExponent k acc - 1 + 1) := (Nat.mul_succ _ _).symm
                  _ = k * closedExponent k acc := by rw [Nat.sub_add_cancel hh0]
              omega, (Nat.mul_comm k (closedExponent k acc)).le⟩
      · have he0_pos : 0 < e0 := by omega
        have hh0 : 0 < closedExponent k acc := by
          by_contra hcon
          have hh0z : closedExponent k acc = 0 := by omega
          have hsumz : acc + e0 = 0 := by rw [hsum0, hh0z, Nat.mul_zero]
          omega
        refine (closedExponent_eq_iff_interval_of_pos hkpos hh0).2 ⟨?_, ?_⟩
        · have hsub1 : (closedExponent k acc - 1) * k + k = k * closedExponent k acc := by
            calc (closedExponent k acc - 1) * k + k = k * (closedExponent k acc - 1) + k := by
                  rw [Nat.mul_comm]
              _ = k * (closedExponent k acc - 1 + 1) := (Nat.mul_succ _ _).symm
              _ = k * closedExponent k acc := by rw [Nat.sub_add_cancel hh0]
          omega
        · rw [Nat.mul_comm]; omega
    have he1_eq : e1 = e0 - x := by
      refine negMod_eq_of_add_mod_zero hkpos (by omega) ?_
      rw [show acc + x + (e0 - x) = k * closedExponent k acc by omega, Nat.mul_mod_right]
    rw [hh1, he1_eq, if_neg (by omega), Nat.add_zero]
  · have hh1 : closedExponent k (acc + x) = closedExponent k acc + 1 := by
      refine (closedExponent_eq_iff_interval_of_pos hkpos (by omega)).2 ⟨?_, ?_⟩
      · rw [Nat.add_sub_cancel, Nat.mul_comm]; omega
      · have hsucc : (closedExponent k acc + 1) * k = k * closedExponent k acc + k := by
          calc (closedExponent k acc + 1) * k
              = closedExponent k acc * k + 1 * k := Nat.add_mul _ _ _
            _ = k * closedExponent k acc + k := by rw [Nat.one_mul, Nat.mul_comm]
        omega
    have he1_eq : e1 = k - (x - e0) := by
      refine negMod_eq_of_add_mod_zero hkpos (by omega) ?_
      have hxe_le : e0 ≤ x := by omega
      have hxk_e : x - e0 ≤ k := by omega
      rw [show acc + x + (k - (x - e0)) = k * (closedExponent k acc + 1) by
        rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
    rw [hh1, he1_eq, if_pos (by omega)]

private theorem listDesc_cyclicScanAux_eq
    {k acc : ℕ} (hk : 2 ≤ k) (bs : List ℕ) (hbs : ∀ x ∈ bs, x < k) :
    listDesc ((k - 1 - negMod k acc) :: cyclicScanAux k (k - 1 - negMod k acc) bs) +
      closedExponent k acc = closedExponent k (acc + bs.sum) := by
  induction bs generalizing acc with
  | nil => simp [cyclicScanAux, listDesc]
  | cons x xs ih =>
    have hx : x < k := hbs x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < k := fun y hy => hbs y (List.mem_cons_of_mem x hy)
    have hstep := constWidth_desc_step (acc := acc) hk hx
    simp only [cyclicScanAux, List.sum_cons]
    have hcurr_eq : (k - 1 - negMod k acc + x) % k = k - 1 - negMod k (acc + x) := hstep.1
    rw [hcurr_eq]
    have hdesc : listDesc ((k - 1 - negMod k acc) :: (k - 1 - negMod k (acc + x)) ::
        cyclicScanAux k (k - 1 - negMod k (acc + x)) xs) =
        (if k - 1 - negMod k (acc + x) < k - 1 - negMod k acc then 1 else 0) +
          listDesc ((k - 1 - negMod k (acc + x)) ::
            cyclicScanAux k (k - 1 - negMod k (acc + x)) xs) := rfl
    have hrec := ih (acc := acc + x) hxs
    rw [hdesc, ← Nat.add_assoc]
    omega

theorem constWidth_dec_eq_closedExponent {k m : ℕ} (hk : 2 ≤ k) {b : List ℕ}
    (hb : b ∈ digitBox (List.replicate (m + 1) k)) :
    listDesc (cyclicChain k b) =
      digitBoxClosedExponent k (List.replicate m k) b := by
  have hkpos : 0 < k := by omega
  have hlt := forall_lt_of_mem_digitBox_replicate hb
  cases b with
  | nil => exact absurd hb (by simp [List.replicate_succ, digitBox])
  | cons b0 bs =>
    have hlen : bs.length = m := by
      have := mem_digitBox_length hb
      simp only [List.length_replicate, List.length_cons, Nat.add_right_cancel_iff] at this
      exact this
    have hval : digitBoxLastValue k (List.replicate m k) (b0 :: bs) = (b0 :: bs).sum := by
      simp only [digitBoxLastValue, mixedRadixValue]
      rw [mixedRadixAux_const_width hkpos b0 m bs hlen, List.sum_cons]
    have hmain := listDesc_cyclicScanAux_eq (acc := 0) hk (b0 :: bs) hlt
    have h0 : negMod k 0 = 0 := by unfold negMod; simp
    have hc0 : closedExponent k 0 = 0 := by
      unfold closedExponent
      exact Nat.div_eq_of_lt (by omega : 0 + k - 1 < k)
    rw [h0, Nat.sub_zero, hc0, Nat.add_zero, Nat.zero_add] at hmain
    rw [digitBoxClosedExponent, finalWidthOfWidths_replicate, hval]
    exact hmain

/-! ### Anti-vacuity sanity checks (`rfl` / `decide`) -/

/-- `K = [2, 3, 5]` Eulerian vector `[1, 13, 15, 1]` matches `ascK` fiber cardinalities. -/
example : (List.range 4).map (hStarCoeff 2 [3, 5]) = [1, 13, 15, 1] ∧
    (List.range 4).map
      (fun j => ((digitBox [2, 3, 5]).filter fun e => ascK [2, 3, 5] e = j).card) =
      [1, 13, 15, 1] := by decide

/-- Boundary check: `digitBoxCarryCount` vs `digitBoxClosedExponent` on `K=[2,3,4], b=[0,0,1]`. -/
example : digitBoxCarryCount 2 [3, 4] [0, 0, 1] = 0 ∧
    digitBoxClosedExponent 2 [3, 4] [0, 0, 1] = 1 := by decide

/-- Constant-width `K = [3, 3]` has `h* = [1, 7, 1]` matching `listDesc ∘ cyclicChain 3`. -/
example : (List.range 3).map (hStarCoeff 3 [3]) = [1, 7, 1] ∧
    ∀ b ∈ digitBox [3, 3], listDesc (cyclicChain 3 b) = digitBoxClosedExponent 3 [3] b := by decide

end VWEulerian
end CbsLean
