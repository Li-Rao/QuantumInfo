import Oracle.Mass

/-! The Euclidean operator norm of a rectangular error matrix.
Its uniform bound is expressed in the coordinates of the verifier. -/
namespace Oracle.Neg
open Matrix
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq κ]

theorem error_iff (M : Matrix κ ι ℂ) :
    ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ (1/128 : ℝ) ↔
      ∀ v, sqMass (M *ᵥ v) ≤ (1/128 : ℝ)^2 * sqMass v := by
  rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
  apply (WithLp.equiv 2 (ι → ℂ)).forall_congr
  intro v
  have hs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b ↔ a^2 ≤ b^2 := by
    rw [sq_le_sq, abs_of_nonneg ha, abs_of_nonneg hb]
  rw [hs (norm_nonneg _) (by positivity), mul_pow, LinearMap.coe_toContinuousLinearMap',
    Matrix.toEuclideanLin_apply]
  simp only [PiLp.norm_sq_eq_of_L2, sqMass, Complex.normSq_eq_norm_sq]
  rfl

theorem error_cont :
    Continuous (fun M : Matrix κ ι ℂ => ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖) := by
  let L : Matrix κ ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  exact L.toLinearMap.continuous_of_finiteDimensional.norm

end
end Oracle.Neg
