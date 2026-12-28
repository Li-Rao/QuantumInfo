import Oracle.Readout
import Oracle.Effects

/-! Real linearity of the acceptance probability in the joint density
matrix of the two proofs. The three fresh work outputs are summed
incoherently, retaining the spare qubit in each branch. -/
namespace Oracle.Neg
open Matrix Finset
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def branchForm (M : Matrix κ ι ℂ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun X := (M * X * Mᴴ).trace.re
  map_add' X Y := by
    dsimp only
    rw [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
  map_smul' a X := by
    dsimp only [RingHom.id_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.smul_re]

private theorem branchForm_apply (M : Matrix κ ι ℂ) (v : ι → ℂ) :
    branchForm M (vecMulVec v (star v)) = sqMass (M *ᵥ v) := by
  have h : M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
    rw [Matrix.star_mulVec]
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, Matrix.vecMul,
      Matrix.dotProduct, sum_mul, mul_sum, mul_assoc]
  change (M * vecMulVec v (star v) * Mᴴ).trace.re = _
  rw [h, Matrix.trace, sqMass, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, vecMulVec_apply, mul_comm, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

variable {D : ℕ} {W : Type} [Fintype W]

private def prepareLin : (Fin D × Fin D → ℂ) →ₗ[ℂ] Index D → ℂ where
  toFun v x := if x.2 then 0 else v x.1.1 / (Real.sqrt 2 : ℂ)
  map_add' v w := by
    funext x
    cases h : x.2 <;> simp [h, add_div]
  map_smul' a v := by
    funext x
    cases h : x.2 <;> simp [h, mul_div_assoc]

private def minusLin : (Index D → ℂ) →ₗ[ℂ] (Fin D × Fin D) × Bool → ℂ where
  toFun := minusKet
  map_add' v w := by
    funext x
    simp only [minusKet, Pi.add_apply]
    ring
  map_smul' a v := by
    funext x
    simp only [minusKet, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The factor r can include the auxiliary check and the verifier's coin. -/
theorem born_linear (A B C : Layer (Index D) W) (r : ℝ) :
    ∃ L : ProjectorMatrix D →ₗ[ℝ] ℝ, ∀ p : ProofPair D,
      L (Matrix.vecMulVec (splitKet p.1.val p.2.val) (star (splitKet p.1.val p.2.val))) =
        r * C.pull (B.pull (A.pull (fun v => sqMass (minusKet v)))) (prepareKet p) := by
  let M (k j i : W) : Matrix ((Fin D × Fin D) × Bool) (Fin D × Fin D) ℂ :=
    Matrix.toLin'.symm (minusLin (D := D)) * A.slice i * B.slice j * C.slice k *
      Matrix.toLin'.symm (prepareLin (D := D))
  refine ⟨r • (∑ k, ∑ j, ∑ i, branchForm (M k j i)), ?_⟩
  intro p
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, branchForm_apply, M,
    ← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply (Matrix.toLin'.symm _),
    LinearEquiv.apply_symm_apply, Layer.pull]
  rfl

end
end Oracle.Neg
