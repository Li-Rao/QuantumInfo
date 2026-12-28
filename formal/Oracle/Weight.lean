import Oracle.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-! Bounds on the total variation of interpolation at the square nodes.
We work with natural indices in `range (k+1)` to use finite product identities. -/
namespace Oracle
namespace Square
open Finset
noncomputable section

/-- Factorials in the ground field. -/
def fac (n : ℕ) : ℝ := ∏ j ∈ range n, ((j : ℝ) + 1)

lemma fac_pos (n : ℕ) : 0 < fac n := by
  apply prod_pos
  intros
  positivity

lemma fac_succ (n : ℕ) : fac (n + 1) = fac n * (n + 1 : ℝ) :=
  prod_range_succ _ _

lemma fac_shift (n m : ℕ) :
    fac (n + m) = fac n * ∏ j ∈ range m, ((n : ℝ) + j + 1) := by
  unfold fac
  rw [prod_range_add]
  simp only [Nat.cast_add]

lemma fac_convex (k i : ℕ) (h : i ≤ k) :
    fac k ^ 2 ≤ fac (k-i) * fac (k+i) := by
  have cmp : (∏ j ∈ range i, ((↑(k-i) : ℝ) + j + 1)) ≤
      ∏ j ∈ range i, ((k : ℝ) + j + 1) := by
    refine prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
    have hn : (↑(k-i) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith
  have split := fac_shift (k-i) i
  rw [Nat.sub_add_cancel h] at split
  rw [sq, fac_shift k i, ← mul_assoc, mul_comm (fac (k-i)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (split.le.trans
    (mul_le_mul_of_nonneg_left cmp (fac_pos _).le)) (fac_pos _).le

def denom (k i : ℕ) : ℝ :=
  ∏ j ∈ (range (k+1)).erase i, |(j : ℝ)^2 - (i : ℝ)^2|

private lemma reflect_prod (i : ℕ) :
    (∏ j ∈ range i, ((i : ℝ) - j)) = fac i := by
  unfold fac
  rw [← prod_range_reflect (fun j : ℕ => (j : ℝ) + 1) i]
  refine prod_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ i-1), Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  ring

private lemma shift_prod (i : ℕ) (hi : 0 < i) :
    2 * (∏ j ∈ range i, ((i : ℝ) + j)) = ∏ j ∈ range i, ((i : ℝ) + j + 1) := by
  have e := (prod_range_succ (fun j : ℕ => (i : ℝ) + j) i).symm.trans
      (prod_range_succ' (fun j : ℕ => (i : ℝ) + j) i)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at e
  apply mul_right_cancel₀ (by positivity : (i : ℝ) ≠ 0)
  rw [← e]
  ring

lemma denom_diag (i : ℕ) (hi : 0 < i) : 2 * denom i i = fac (i + i) := by
  unfold denom
  rw [range_add_one, erase_insert not_mem_range_self]
  have split : (∏ j ∈ range i, |(j : ℝ)^2 - (i : ℝ)^2|) =
      ∏ j ∈ range i, ((i : ℝ) - j) * ((i : ℝ) + j) := by
    refine prod_congr rfl ?_
    intro j hj
    have le : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) le _))]
    ring
  rw [split, prod_mul_distrib, reflect_prod, fac_shift, ← shift_prod i hi]
  ring

/-- Exact denominator for every nonzero index, including the last node. -/
lemma denom_exact (k i : ℕ) (hi : 0 < i) (h : i ≤ k) :
    2 * denom k i = fac (k - i) * fac (k + i) := by
  induction k, h using Nat.le_induction with
  | base => simp [denom_diag i hi, fac]
  | succ k h ih =>
    have step : denom (k+1) i =
        ((k + 1 : ℝ)^2 - (i : ℝ)^2) * denom k i := by
      have le : (i : ℝ) ≤ ((k+1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      unfold denom
      rw [range_add_one, erase_insert_of_ne (by omega : k+1 ≠ i),
          prod_insert (by simp), abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) le _))]
      simp
    rw [step, mul_left_comm, ih, show k+1-i = (k-i)+1 by omega,
        show k+1+i = (k+i)+1 by omega, fac_succ, fac_succ (k+i), Nat.cast_sub h, Nat.cast_add]
    ring

lemma denom_zero (k : ℕ) : denom k 0 = fac k ^ 2 := by
  have e : (∏ j ∈ (range (k+1)).erase 0, (j : ℝ)^2) =
      ∏ j ∈ range k, ((j : ℝ) + 1)^2 := by
    let f (j : ℕ) : ℝ := if j = 0 then 1 else (j : ℝ)^2
    have e₁ := prod_erase_mul (range (k+1)) f (by simp : 0 ∈ range (k+1))
    have e₂ : (∏ j ∈ (range (k+1)).erase 0, f j) =
        ∏ j ∈ (range (k+1)).erase 0, (j : ℝ)^2 :=
      prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [e₂, prod_range_succ'] at e₁
    simpa [f] using e₁
  unfold denom fac
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    abs_of_nonneg (sq_nonneg (_ : ℝ))]
  rw [e, prod_pow]

/-- Product of shifted squares, excluding the zero node. -/
def numer (k : ℕ) : ℝ := ∏ j ∈ range k, (((j : ℝ) + 1)^2 + 1/48)

private lemma numer_step (x : ℝ) (hx : 0 ≤ x) :
    (24 - 1/(x+1)) * ((x+1)^2 + 1/48) ≤ (24 - 1/(x+1+1)) * (x+1)^2 := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg x]

/-- The factor retained in the induction hypothesis pays for the next square. -/
lemma numer_est (k : ℕ) :
    23 * numer k ≤ (24 - 1 / ((k : ℝ)+1)) * fac k ^ 2 := by
  induction k with
  | zero => norm_num [numer, fac]
  | succ k ih =>
    have step : numer (k+1) = numer k * (((k : ℝ) + 1)^2 + 1/48) :=
      prod_range_succ _ _
    rw [step, ← mul_assoc, fac_succ, Nat.cast_succ, mul_pow]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have e := mul_le_mul_of_nonneg_right (numer_step (k : ℝ) (by positivity)) (sq_nonneg (fac k))
    linarith only [e]

lemma numer_bound (k : ℕ) : 23 * numer k ≤ 24 * fac k ^ 2 := by
  exact (numer_est k).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (by positivity)) (sq_nonneg _))

/-- The same finite telescoping estimate controls the sum over the nonzero nodes. -/
lemma inv_sq_sum (k : ℕ) :
    (∑ j ∈ range k, 1 / ((j : ℝ)+1)^2) ≤ 2 - 2 / ((k : ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_right ih _).trans ?_
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg (α := ℝ) k), sq_nonneg (k : ℝ)]

/-- Lagrange coefficients after cancelling the common mesh factor. -/
def weight (k i : ℕ) : ℝ :=
  ∏ j ∈ (range (k+1)).erase i, ((j : ℝ)^2 + 1/48) / ((j : ℝ)^2 - (i : ℝ)^2)

lemma denom_pos (k i : ℕ) (h : i ≤ k) : 0 < denom k i := by
  by_cases hi : i = 0
  · rw [hi, denom_zero]
    exact pow_pos (fac_pos k) _
  · have hh := denom_exact k i (Nat.pos_of_ne_zero hi) h
    linarith only [hh, mul_pos (fac_pos (k-i)) (fac_pos (k+i))]

/-- Every coefficient has the same numerator after multiplication by the
omitted shifted square. This formulation also covers i = 0. -/
lemma weight_identity (k i : ℕ) (h : i ≤ k) :
    |weight k i| * denom k i * ((i : ℝ)^2 + 1/48) = numer k * (1/48) := by
  have pos : 0 ≤ ∏ j ∈ (range (k+1)).erase i, ((j : ℝ)^2 + 1/48) :=
    prod_nonneg (fun _ _ => by positivity)
  have he : |weight k i| =
      (∏ j ∈ (range (k+1)).erase i, ((j : ℝ)^2 + 1/48)) / denom k i := by
    unfold weight denom
    rw [prod_div_distrib, abs_div, abs_of_nonneg pos, abs_prod]
  rw [he, div_mul_cancel₀ _ (denom_pos k i h).ne',
    prod_erase_mul _ (fun j : ℕ => (j : ℝ)^2 + 1/48) (mem_range.mpr (Nat.lt_succ_of_le h)),
    prod_range_succ']
  simp [numer]

lemma weight_zero (k : ℕ) : |weight k 0| ≤ 24/23 := by
  have hi := weight_identity k 0 (Nat.zero_le _)
  rw [denom_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hi
  apply (mul_le_mul_right (pow_pos (fac_pos k) 2)).mp
  linarith only [hi, numer_bound k]

lemma weight_other (k i : ℕ) (hi : 0 < i) (h : i ≤ k) :
    |weight k i| ≤ (1 / (i : ℝ)^2) / 23 := by
  have hd := denom_pos k i h
  have hf : fac k ^ 2 ≤ 2 * denom k i :=
    (fac_convex k i h).trans_eq (denom_exact k i hi h).symm
  have h₁ := weight_identity k i h
  have h₂ := mul_nonneg (abs_nonneg (weight k i)) hd.le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 23)).mpr
  apply (le_div_iff₀ (by positivity : 0 < (i : ℝ)^2)).mpr
  apply (mul_le_mul_right hd).mp
  linarith only [hf, h₁, h₂, numer_bound k]

/-- Total variation bound at every order, including k = 0. -/
theorem variation (k : ℕ) : (∑ i ∈ range (k+1), |weight k i|) ≤ 26/23 := by
  rw [sum_range_succ']
  have cmp : (∑ i ∈ range k, |weight k (i+1)|) ≤
      ∑ i ∈ range k, (1 / ((i : ℝ)+1)^2) / 23 := by
    refine sum_le_sum ?_
    intro i hi
    simpa using weight_other k (i+1) (Nat.succ_pos _) (mem_range.mp hi)
  rw [← sum_div] at cmp
  have pos : 0 ≤ 2 / ((k : ℝ) + 1) := by positivity
  linarith only [cmp, inv_sq_sum k, pos, weight_zero k]

end
end Square
end Oracle
