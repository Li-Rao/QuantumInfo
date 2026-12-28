import Oracle.Parameters

namespace Oracle
noncomputable section

def maxLabel (D : ℕ) := ⌊Real.sqrt (D : ℝ)⌋₊
def cutoff (D : ℕ) := labelOrder (maxLabel D)
def groupSize (D : ℕ) : ℝ := 4 * (D : ℝ)^2
def radius (D : ℕ) := groupSize D ^ (-(cutoff D : ℝ) / 16)
def gapSize (D : ℕ) := groupSize D ^ ((cutoff D : ℝ) / 8)
def depthAt (B : Type) [Fintype B] (D : ℕ) := queryDegree B (cutoff D) (groupSize D)

theorem labelFits (D : ℕ) : maxLabel D * maxLabel D ≤ D := by
  have H : (maxLabel D : ℝ) ≤ Real.sqrt (D : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have he := (Real.le_sqrt (by positivity) (by positivity)).mp H
  rw [sq] at he
  exact_mod_cast he

theorem scales {D : ℕ} (hD : 2^32 ≤ D) :
    1 ≤ cutoff D ∧ cutoff D ≤ D ∧ 0 < gapSize D ∧ 0 < radius D ∧
      1 ≤ gapSize D * radius D ^ 2 := by
  have hm : 65536 ≤ maxLabel D := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show 65536^2 ≤ D by norm_num at hD ⊢; exact hD)
  have hl : 1 ≤ cutoff D := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    apply Real.le_sqrt_of_sq_le
    have H : (65536 : ℝ) ≤ maxLabel D := by exact_mod_cast hm
    norm_num
    linarith
  have hu : cutoff D ≤ D := by
    have h := labelFits D
    have e : (64 * cutoff D)^2 ≤ maxLabel D + 1 := labelOrder_sq _
    nlinarith
  have hn : 0 < groupSize D := by
    have hpos : 0 < D := by omega
    unfold groupSize
    positivity
  refine ⟨hl,hu,Real.rpow_pos_of_pos hn _,Real.rpow_pos_of_pos hn _,?_⟩
  unfold gapSize radius
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
  norm_num
  rw [show (cutoff D : ℝ)/8 + -(cutoff D : ℝ)/16 * 2 = 0 by ring, Real.rpow_zero]

end
end Oracle
