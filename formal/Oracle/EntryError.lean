import Oracle.Fresh

/-! A sufficient coordinate precision for clean synthesis, including
the case of a one-dimensional work register. -/
namespace Oracle.Neg
open Matrix Finset
noncomputable section

variable {D : ℕ}

private theorem row_bound {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    Complex.normSq (v ⬝ᵥ w) ≤ sqMass v * sqMass w := by
  have hn := norm_sum_le univ (fun j => v j * w j)
  simp only [norm_mul] at hn
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => ‖v j‖) (fun j => ‖w j‖)
  simpa only [Matrix.dotProduct, sqMass, Complex.normSq_eq_norm_sq] using
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

theorem entry_error (hd : 0 < D) (A B : G D)
    (h : ∀ i j, ‖entry A i j - entry B i j‖ ≤ 1 / (128 * (Fintype.card (Index D) : ℝ))) :
    ‖(Matrix.toEuclideanLin (A.val.val - B.val.val)).toContinuousLinearMap‖ ≤ (1/128 : ℝ) := by
  let n : ℝ := Fintype.card (Index D)
  have hn : 0 < n := by
    unfold n
    rw [card_index]
    positivity
  let M := A.val.val - B.val.val
  let b := 1 / (128 * n)
  have hm (i : Index D) : sqMass (M i) ≤ n * b^2 := by
    calc
      _ ≤ ∑ _ : Index D, b^2 := by
        refine sum_le_sum fun j _ => ?_
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = n * b^2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [error_iff]
  intro v
  calc
    _ ≤ ∑ _ : Index D, n * b^2 * sqMass v :=
      sum_le_sum fun i _ =>
        (row_bound (M i) v).trans (mul_le_mul_of_nonneg_right (hm i) (sqMass_nonneg v))
    _ = n * (n * b^2 * sqMass v) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = (1/128 : ℝ)^2 * sqMass v := by
      unfold b
      field_simp
      ring

/-- Extend the data unitary by the identity on the unique work state. -/
def withUnit (A : G D) : Matrix.unitaryGroup (Index D × Unit) ℂ :=
  ⟨blockDiagonal (fun _ : Unit => A.val.val), by
    rw [Matrix.mem_unitaryGroup_iff']
    change (blockDiagonal (fun _ : Unit => A.val.val))ᴴ * _ = 1
    have hu : (fun _ : Unit => A.val.valᴴ * A.val.val) = 1 := funext fun _ => special_unitary A
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, hu, blockDiagonal_one]⟩

theorem entry_synthesis (hd : 0 < D) (A B : G D)
    (h : ∀ i j, ‖entry A i j - entry B i j‖ ≤ 1 / (128 * (Fintype.card (Index D) : ℝ))) :
    synthesisError () (withUnit A) B.val ≤ 1/128 := by
  have hw : (withUnit A).val * appendZero () = appendZero () * A.val.val := by
    ext ⟨i,⟨⟩⟩ j
    simp [withUnit, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, appendZero,
      Matrix.one_apply]
  rw [synthesisError, hw, ← Matrix.mul_sub, error_iff]
  intro v
  rw [← Matrix.mulVec_mulVec, append_mass]
  exact (error_iff _).mp (entry_error hd A B h) v

end
end Oracle.Neg
