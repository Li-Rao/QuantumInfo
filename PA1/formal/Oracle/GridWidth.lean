import Oracle.Width

/-! The entry grid uses three tables whose combined length is bounded by
a constant times the sixth power of the witness dimension. -/
namespace Oracle.Neg
open Filter

private theorem grid_size (x : ℕ) (hx : 1 ≤ x) :
    1 + 2 * (3 * ((4*x^2)^2 * 2 * (1024*(4*x^2)+1)) + x) ≤ x^6 * 2^24 := by
  have h₁ : x ≤ x^6 := Nat.le_self_pow (by decide) _
  have h₄ : x^4 ≤ x^6 := Nat.pow_le_pow_right hx (by decide)
  calc
    _ = 1 + 2*x + 192*x^4 + 786432*x^6 := by ring
    _ ≤ _ := by omega

theorem grid_width (n : ℕ) {T : Type} [Fintype T]
    (ht : Fintype.card T = (4*(2^n)^2)^2 * 2 * (1024*(4*(2^n)^2)+1)) :
    1 + 2 * Fintype.card (Bits (2^n) T) ≤ 2^(6*n+24) := by
  rw [bits_card, ht, pow_add, mul_comm 6 n, pow_mul]
  exact grid_size (2^n) Nat.one_le_two_pow

theorem grid_depth (n q : ℕ) {T : Type} [Fintype T]
    (ht : Fintype.card T = (4*(2^n)^2)^2 * 2 * (1024*(4*(2^n)^2)+1))
    (h : (2048*(6*n+24)*q)^4 ≤ 2^n) :
    q ≤ depthAt (Bits (2^n) T) (2^n) := by
  have hN : 2 ≤ groupSize (2^n) := by
    unfold groupSize
    have hsq : 1 ≤ ((2^n : ℕ) : ℝ)^2 :=
      one_le_pow₀ (by exact_mod_cast (Nat.one_le_two_pow (n := n)))
    linarith only [hsq]
  apply parameter_depth (Bits (2^n) T) (lt_of_lt_of_le (by norm_num) hN) _ h
  exact le_trans (by exact_mod_cast grid_width n ht)
    (pow_le_pow_left₀ (by norm_num) hN (6*n+24))

/-- Every fixed polynomial query budget eventually fits the grid depth,
uniformly over index types of the specified cardinality. -/
theorem grid_depth_eventually (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ c*(n+1)^k → ∀ T : Type, ∀ [Fintype T],
      Fintype.card T = (4*(2^n)^2)^2 * 2 * (1024*(4*(2^n)^2)+1) →
      q ≤ depthAt (Bits (2^n) T) (2^n) := by
  refine (width_eventually (c+24) (k+1)).mono ?_
  intro n hn q hq T _ ht
  have hs : 5*n+20 ≤ (c+24)*(n+1)^(k+1) := by
    have hp : n+1 ≤ (n+1)^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
    rw [add_mul]
    omega
  have hq' : q ≤ (c+24)*(n+1)^(k+1) :=
    hq.trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)))
  apply grid_depth n q ht
  rw [show 6*n+24 = 5*n+20+n+4 by omega]
  exact hn (5*n+20) q hs hq'

end Oracle.Neg
