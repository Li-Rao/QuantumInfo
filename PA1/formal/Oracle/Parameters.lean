import Oracle.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit floors and logarithms in the quantitative hypotheses of
`finiteSeparation`. The real parameter N is the unitary dimension. -/
namespace Oracle
noncomputable section

/-- Order of the single-table polynomial approximation. -/
def labelOrder (m : ℕ) : ℕ := ⌊Real.sqrt ((m : ℝ) + 1) / 64⌋₊

/-- Query depth at the prescribed size of a Boolean block. -/
def queryDegree (B : Type) [Fintype B] (ℓ : ℕ) (N : ℝ) : ℕ :=
  ⌊(ℓ : ℝ) * Real.log N / (32 * Real.log (1 + 2 * (Fintype.card B : ℝ)))⌋₊

theorem labelOrder_sq (m : ℕ) : (64 * labelOrder m)^2 ≤ m+1 := by
  have hf : (labelOrder m : ℝ) ≤ Real.sqrt ((m : ℝ)+1) / 64 :=
    Nat.floor_le (by positivity)
  have he : (64 * (labelOrder m : ℝ))^2 ≤ (m : ℝ) + 1 :=
    (Real.le_sqrt (by positivity) (by positivity)).mp (by linarith only [hf])
  exact_mod_cast he

theorem parameter_nodes_floor {m : ℕ} (hm : 4 ≤ m) :
    4 + 240*(4 * labelOrder m)^2 ≤ m :=
  parameter_nodes hm (labelOrder_sq m)

variable (B : Type) [Fintype B] [Nonempty B] (ℓ : ℕ) {N : ℝ}

private theorem log_block_pos :
    0 < Real.log (1 + 2 * (Fintype.card B : ℝ)) := by
  have hb : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  exact Real.log_pos (by linarith)

theorem queryDegree_le (hN : 1 < N) :
    (queryDegree B ℓ N : ℝ) * (32 * Real.log (1 + 2 * (Fintype.card B : ℝ))) ≤
      (ℓ : ℝ) * Real.log N := by
  have hd := log_block_pos B
  have hn := Real.log_pos hN
  apply (le_div_iff₀ (by positivity)).mp
  exact Nat.floor_le (by positivity)

/-- A finite lower-bound criterion for the depth, with no rounding loss. -/
theorem le_queryDegree {q : ℕ}
    (h : (q : ℝ) * (32 * Real.log (1 + 2 * (Fintype.card B : ℝ))) ≤
      (ℓ : ℝ) * Real.log N) :
    q ≤ queryDegree B ℓ N := by
  have hd := log_block_pos B
  exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr h)

/-- The low-weight correction has cost at most 1/100 at the stated depth. -/
theorem parameter_budget (hN : 1 < N)
    (hlarge : 32 * Real.log 100 ≤ (ℓ : ℝ) * Real.log N) :
    Budget B (queryDegree B ℓ N) (N ^ (-(ℓ : ℝ) / 16)) := by
  have hn : 0 < N := by linarith
  have hb : 0 < 1 + 2 * (Fintype.card B : ℝ) := by positivity
  have he := Real.rpow_pos_of_pos hn (-(ℓ : ℝ) / 16)
  unfold Budget
  apply (Real.log_le_log_iff (mul_pos (pow_pos hb _) he) (by norm_num)).mp
  rw [Real.log_mul (pow_pos hb _).ne' he.ne', Real.log_pow, Real.log_rpow hn,
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  linarith only [queryDegree_le B ℓ hN, hlarge]

/-- For N = 4K² and K ≤ |B|, the query bound is at most ℓ/16. -/
theorem queryDegree_small (hN : 1 < N)
    (hub : N ≤ (1 + 2 * (Fintype.card B : ℝ))^2) :
    16 * queryDegree B ℓ N ≤ ℓ := by
  have hn : 0 < N := by linarith
  have hl := (Real.log_le_log_iff hn (by positivity)).mpr hub
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) ℓ)
  have hr : 16 * (queryDegree B ℓ N : ℝ) ≤ (ℓ : ℝ) := by
    apply (mul_le_mul_right (log_block_pos B)).mp
    linarith only [h, queryDegree_le B ℓ hN]
  exact_mod_cast hr

/-- The parameter range used in the paper. The bound K ≥ 2^32 gives
m ≥ 65536, ℓ ≥ 4, and N ≥ 100^8. These suffice for the stricter
1/100 correction budget. No growth assumption on the block length is
needed for these upper bounds. -/
theorem parameter_bounds {K : ℕ} (hK : 2^32 ≤ K) (hB : K ≤ Fintype.card B) :
    let m := ⌊Real.sqrt (K : ℝ)⌋₊
    let ℓ := labelOrder m
    let N := 4 * (K : ℝ)^2
    let t := queryDegree B ℓ N
    let ε := N ^ (-(ℓ : ℝ) / 16)
    0 ≤ ε ∧ Budget B t ε ∧ 4 + 240*(4*ℓ)^2 ≤ m ∧ 16*t ≤ K ∧ t < K := by
  intro m ℓ N t ε
  have hk : (2 : ℝ)^32 ≤ K := by exact_mod_cast hK
  have hm : 65536 ≤ m := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    norm_num at hk ⊢
    exact hk
  have hmk : m ≤ K := by
    have le : (m : ℝ) ≤ Real.sqrt (K : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsq := (Real.le_sqrt (by positivity) (by positivity)).mp le
    have msq : m^2 ≤ K := by exact_mod_cast hsq
    nlinarith
  have hl : 4 ≤ ℓ := by
    have hmr : (65536 : ℝ) ≤ m := by exact_mod_cast hm
    apply Nat.le_floor
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hnode : 4 + 240*(4*ℓ)^2 ≤ m := parameter_nodes_floor (by omega)
  have hlo : (100 : ℝ)^8 ≤ N := by
    calc
      _ ≤ 4 * ((2 : ℝ)^32)^2 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2) (by norm_num)
  have hn : 1 < N := by linarith only [hlo]
  have hlarge : 32 * Real.log 100 ≤ (ℓ : ℝ) * Real.log N := by
    have he := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 100^8)
      (by linarith : 0 < N)).mpr hlo
    rw [Real.log_pow, Nat.cast_ofNat] at he
    have hlr : (4 : ℝ) ≤ ℓ := by exact_mod_cast hl
    linarith only [he, mul_le_mul_of_nonneg_right hlr (Real.log_pos hn).le]
  have hup : N ≤ (1 + 2 * (Fintype.card B : ℝ))^2 := by
    have hb : (K : ℝ) ≤ Fintype.card B := Nat.cast_le.mpr hB
    have he : 2 * (K : ℝ) ≤ 1 + 2 * (Fintype.card B : ℝ) := by linarith
    unfold N
    nlinarith only [pow_le_pow_left₀ (by positivity) he 2]
  have ht : 16*t ≤ K := by
    have htl : 16*t ≤ ℓ := queryDegree_small B ℓ hn hup
    have hlm : ℓ ≤ m := by nlinarith
    exact htl.trans (hlm.trans hmk)
  exact ⟨(Real.rpow_pos_of_pos (by linarith : 0 < N) _).le, parameter_budget B ℓ hn hlarge,
    hnode, ht, by omega⟩

theorem le_labelOrder {a K : ℕ} (h : (64*a)^4 ≤ K) :
    a ≤ labelOrder ⌊Real.sqrt (K : ℝ)⌋₊ := by
  let m := ⌊Real.sqrt (K : ℝ)⌋₊
  have hm : (64*a)^2 ≤ m := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    have e : ((64*a)^2)^2 ≤ K := by rw [← pow_mul]; exact h
    exact_mod_cast e
  apply Nat.le_floor
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
  apply Real.le_sqrt_of_sq_le
  have he : (64 * (a : ℝ))^2 ≤ (m : ℝ) := by exact_mod_cast hm
  change ((a : ℝ) * 64)^2 ≤ (m : ℝ) + 1
  linarith only [he]

/-- A finite criterion for covering q queries, useful when the address
width is polynomially bounded. It retains the full fourth-root scaling. -/
theorem parameter_depth {q d K : ℕ} (hN : 1 < N)
    (hB : 1 + 2 * (Fintype.card B : ℝ) ≤ N^d)
    (hK : (2048*d*q)^4 ≤ K) :
    q ≤ queryDegree B (labelOrder ⌊Real.sqrt (K : ℝ)⌋₊) N := by
  have hl : 32*d*q ≤ labelOrder ⌊Real.sqrt (K : ℝ)⌋₊ := by
    apply le_labelOrder
    rw [show 64 * (32*d*q) = 2048*d*q by ring]
    exact hK
  have hlr : 32 * (d : ℝ) * (q : ℝ) ≤ (labelOrder ⌊Real.sqrt (K : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast hl
  have hn : 0 < N := by linarith
  have hb := (Real.log_le_log_iff (by positivity) (pow_pos hn d)).mpr hB
  rw [Real.log_pow] at hb
  apply le_queryDegree
  linarith only [mul_le_mul_of_nonneg_right hlr (Real.log_pos hN).le,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) q)]

end
end Oracle

#print axioms Oracle.parameter_nodes_floor
#print axioms Oracle.parameter_budget
#print axioms Oracle.queryDegree_small
#print axioms Oracle.parameter_bounds
#print axioms Oracle.parameter_depth
