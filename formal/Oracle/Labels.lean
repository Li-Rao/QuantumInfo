import Oracle.Transfer
import Mathlib.LinearAlgebra.Lagrange

/-! A common linear combination of no distributions works for *all*
    monomials. Each monomial may use its own polynomial, but the same
    polynomial must work at every label, including -1. -/
namespace Oracle
noncomputable section
open Finset
variable {B J X : Type} [Fintype X] [Fintype J] [Fintype B] [DecidableEq B]

def blend (L : J → ℝ) (ν : J → X → ℝ) (x : X) := ∑ i, L i * ν i x

theorem exp_blend (L : J → ℝ) (ν : J → X → ℝ) (p : X → ℝ) :
    expVal (blend L ν) p = ∑ j, L j * expVal (ν j) p := by
  simp only [expVal, blend, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]

theorem blend_cost (L : J → ℝ) (ν : J → X → ℝ) {N : X → Prop}
    (hν : ∀ i, ProbOn N (ν i)) :
    ∑ x, |blend L ν x| ≤ ∑ j, |L j| := by
  calc
    _ ≤ ∑ x, ∑ i, |L i * ν i x| := sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp_rw [abs_mul, abs_of_nonneg ((hν i).nonneg _)]
      rw [← mul_sum, (hν i).mass, mul_one]

def Labels (t k : ℕ) (ε : ℝ) (η : Finset B → ℝ) (ν : ℕ → Finset B → ℝ) (m : ℕ) : Prop :=
  ∀ s : Finset B, s.card ≤ t → ∃ q : Polynomial ℝ,
    q.natDegree ≤ k ∧ |expVal η (mono s) - q.eval (-1)| ≤ ε ∧
    ∀ d : ℕ, 4 ≤ d → d ≤ m → |expVal (ν d) (mono s) - q.eval (d : ℝ)| ≤ ε

/-- All hypotheses apart from the one-block polynomial estimate are finite
    scalar inequalities, a support statement and the interpolation rule. -/
theorem approxSigned {t k m : ℕ} {ε : ℝ} {η : Finset B → ℝ}
    {ν : ℕ → Finset B → ℝ} {N : Finset B → Prop}
    (hn : ∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d))
    (hl : Labels t k ε η ν m) (hε : 0 ≤ ε) (hm : 4 + 240*k^2 ≤ m)
    (hi : ∃ L : Fin (k+1) → ℝ, (∑ i, |L i|) ≤ 26/23 ∧
      ∀ q : Polynomial ℝ, q.natDegree ≤ k →
      q.eval (-1) = ∑ i, L i * q.eval (4 + 240*(i.val : ℝ)^2)) :
    ∃ w : Finset B → ℝ, (∀ x, ¬ N x → w x = 0) ∧ (∑ x, |w x|) ≤ 26/23 ∧
      ∀ s : Finset B, s.card ≤ t →
        |expVal η (mono s) - expVal w (mono s)| ≤ (49/23)*ε := by
  obtain ⟨L, hL, interp⟩ := hi
  let node := fun i : Fin (k+1) => 4 + 240*i.val^2
  have lb (i) : 4 ≤ node i := Nat.le_add_right _ _
  have ub (i) : node i ≤ m := le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt_succ i.isLt) _)) _) hm
  let v := fun i => ν (node i)
  have hv : ∀ i, ProbOn N (v i) := fun i => hn _ (lb i) (ub i)
  refine ⟨blend L v, ?_, (blend_cost L v hv).trans hL, ?_⟩
  · intro x hx
    exact sum_eq_zero fun i _ => by rw [(hv i).support x hx, mul_zero]
  intro s hs
  obtain ⟨q, hq, ey, en⟩ := hl s hs
  have ip : q.eval (-1) = ∑ i, L i * q.eval (node i : ℝ) := by
    simpa [node] using interp q hq
  have h : |q.eval (-1) - expVal (blend L v) (mono s)| ≤ (26/23)*ε := by
    rw [ip, exp_blend, ← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right hL hε)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (en _ (lb i) (ub i)) (abs_nonneg _)
  apply le_trans (abs_sub_le _ (q.eval (-1)) _)
  linarith only [ey, h]

theorem parameter_nodes {ℓ m : ℕ} (hm : 4 ≤ m) (h : (64*ℓ)^2 ≤ m+1) :
    4 + 240*(4*ℓ)^2 ≤ m := by
  by_cases h0 : ℓ = 0
  · simpa [h0] using hm
  have h1 : 1 ≤ ℓ^2 := Nat.one_le_pow _ _ (by omega)
  nlinarith
end
end Oracle
