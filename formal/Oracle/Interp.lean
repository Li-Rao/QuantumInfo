import Oracle.Weight
import Mathlib.LinearAlgebra.Lagrange

/-! A common linear functional for extrapolating every real polynomial of
degree at most k from the square nodes to -1. -/
namespace Oracle
open Finset Polynomial
namespace Square

noncomputable def node (i : ℕ) : ℝ := 4 + 240*(i : ℝ)^2

lemma node_strict : StrictMono node := by
  intro i j hij
  have lt : (i : ℝ) < j := Nat.cast_lt.mpr hij
  have hsq := sq_lt_sq' (show -(j : ℝ) < (i : ℝ) by
    linarith [(Nat.cast_nonneg (α := ℝ) i)]) lt
  unfold node
  linarith only [hsq]

lemma eval_basis (k i : ℕ) :
    (Lagrange.basis (range (k+1)) node i).eval (-1) = weight k i := by
  rw [Lagrange.basis, eval_prod, weight]
  apply prod_congr rfl
  intro j _
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, ← div_eq_inv_mul]
  have e₁ : -1 - node j = -240 * ((j : ℝ)^2 + 1/48) := by unfold node; ring
  have e₂ : node i - node j = -240 * ((j : ℝ)^2 - (i : ℝ)^2) := by unfold node; ring
  rw [e₁, e₂, mul_div_mul_left _ _ (by norm_num : (-240 : ℝ) ≠ 0)]

lemma interpolate (k : ℕ) (q : Polynomial ℝ) (hq : q.natDegree ≤ k) :
    q.eval (-1) = ∑ i ∈ range (k+1), weight k i * q.eval (node i) := by
  have hdeg : q.degree < ↑(range (k+1)).card := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
  have eq := Lagrange.eq_interpolate node_strict.injective.injOn hdeg
  refine (congrArg (eval (-1)) eq).trans ?_
  rw [Lagrange.interpolate_apply, eval_finset_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [eval_mul, eval_C, eval_basis, mul_comm]

end Square

/-- Uniform extrapolation at -1 on the nodes 4 + 240 i², with a bound on
the total variation that is independent of the order. -/
theorem squareInterpolation (k : ℕ) :
    ∃ L : Fin (k+1) → ℝ, (∑ i, |L i|) ≤ 26/23 ∧
      ∀ q : Polynomial ℝ, q.natDegree ≤ k →
        q.eval (-1) = ∑ i, L i * q.eval (4 + 240*(i.val : ℝ)^2) := by
  refine ⟨fun i => Square.weight k i.val, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => |Square.weight k i|)]
    exact Square.variation k
  · intro q hq
    rw [Fin.sum_univ_eq_sum_range
      (fun i => Square.weight k i * q.eval (4 + 240*(i : ℝ)^2))]
    exact Square.interpolate k q hq

end Oracle

#print axioms Oracle.squareInterpolation
