import Oracle.BitLayout
import Oracle.Scales

/-! Address widths and query counts for the three-table Boolean encoding. -/
namespace Oracle.Neg
open Filter

/-- The auxiliary register and the three tables fit this common size bound. -/
theorem width_card (n s : ℕ) :
    1 + 2 * Fintype.card (Bits (2^n) (Fin (2^s))) ≤ 2^(s+n+4) := by
  have hs : 2^s ≤ 2^(s+n) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hn : 2^n ≤ 2^(s+n) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hp : 1 ≤ 2^(s+n) := Nat.one_le_two_pow
  rw [bits_card, Fintype.card_fin, pow_add 2 (s+n) 4]
  omega

theorem width_depth (n s q : ℕ) (h : (2048*(s+n+4)*q)^4 ≤ 2^n) :
    q ≤ depthAt (Bits (2^n) (Fin (2^s))) (2^n) := by
  have hN : 2 ≤ groupSize (2^n) := by
    unfold groupSize
    have hsq : 1 ≤ ((2^n : ℕ) : ℝ)^2 :=
      one_le_pow₀ (by exact_mod_cast (Nat.one_le_two_pow (n := n)))
    linarith only [hsq]
  apply parameter_depth (Bits (2^n) (Fin (2^s))) (lt_of_lt_of_le (by norm_num) hN) _ h
  exact le_trans (by exact_mod_cast width_card n s) (pow_le_pow_left₀ (by norm_num) hN (s+n+4))

private theorem eventually_poly_le_two_pow (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * (n+1)^k ≤ 2^n := by
  have ho := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((ho.const_mul_left (2 * c)).bound zero_lt_one)
  refine eventually_atTop.mpr ⟨m, fun n hn => ?_⟩
  have hp := hm (n+1) (Nat.le_succ_of_le hn)
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity : 0 ≤
      (2 : ℝ) * c * (↑(n+1 : ℕ) : ℝ)^k), abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^(n+1))] at hp
  have he : 2 * c * (n+1)^k ≤ 2^(n+1) := by exact_mod_cast hp
  rw [mul_assoc, pow_succ, mul_comm (2^n)] at he
  exact Nat.le_of_mul_le_mul_left he (by decide)

/-- One threshold in n works for every address width and query count
bounded by the given polynomial. -/
theorem width_eventually (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s q : ℕ, s ≤ c*(n+1)^k → q ≤ c*(n+1)^k →
      (2048*(s+n+4)*q)^4 ≤ 2^n := by
  refine (eventually_poly_le_two_pow ((2048*(c+4)*c)^4) ((k+1+k)*4)).mono ?_
  intro n hn s q hs hq
  have hw : s+n+4 ≤ (c+4)*(n+1)^(k+1) := by
    have h₁ : s ≤ c*(n+1)^(k+1) := hs.trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)))
    have h₂ : n+1 ≤ (n+1)^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
    rw [add_mul]
    omega
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2048 hw) hq) 4) ?_
  rw [pow_mul, pow_add (n+1) (k+1) k, ← mul_pow] at hn
  convert hn using 1
  congr 1
  ring

theorem width_depth_eventually (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s q : ℕ, s ≤ c*(n+1)^k → q ≤ c*(n+1)^k →
      q ≤ depthAt (Bits (2^n) (Fin (2^s))) (2^n) :=
  (width_eventually c k).mono fun n hn s q hs hq => width_depth n s q (hn s q hs hq)

end Oracle.Neg
