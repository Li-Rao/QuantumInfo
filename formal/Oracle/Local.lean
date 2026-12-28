import Oracle.UnitaryPower

/-! Local conjugation of the two proofs in their ambient dimension. -/
namespace Oracle.Neg
open Matrix
noncomputable section

variable {D : ℕ}

def localMatrix (V W : U D) : ProjectorMatrix D :=
  Matrix.of fun x y => V x.1 y.1 * W x.2 y.2

def localConj (V W : U D) (P : ProjectorMatrix D) : ProjectorMatrix D :=
  localMatrix V W * P * localMatrix V⁻¹ W⁻¹

theorem localMatrix_one (D : ℕ) : localMatrix (1 : U D) 1 = 1 := by
  ext x y
  change (1 : Matrix (Fin D) (Fin D) ℂ) x.1 y.1 *
    (1 : Matrix (Fin D) (Fin D) ℂ) x.2 y.2 = _
  simp only [Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem localMatrix_mul (V W V' W' : U D) :
    localMatrix (V * V') (W * W') = localMatrix V W * localMatrix V' W' := by
  ext x y
  change (V.val * V'.val) x.1 y.1 * (W.val * W'.val) x.2 y.2 = _
  simp only [Matrix.mul_apply, localMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem localMatrix_adj (V W : U D) :
    (localMatrix V W)ᴴ = localMatrix V⁻¹ W⁻¹ := by
  ext x y
  rw [Matrix.conjTranspose_apply, localMatrix, Matrix.of_apply, StarMul.star_mul, mul_comm]
  rfl

theorem localMatrix_cancel (V W : U D) : localMatrix V⁻¹ W⁻¹ * localMatrix V W = 1 := by
  rw [← localMatrix_mul, inv_mul_cancel, inv_mul_cancel, localMatrix_one]

theorem localConj_adj (V W : U D) {P : ProjectorMatrix D} (h : Pᴴ = P) :
    (localConj V W P)ᴴ = localConj V W P := by
  simp only [localConj, Matrix.conjTranspose_mul, localMatrix_adj, inv_inv, h, Matrix.mul_assoc]

theorem localConj_square (V W : U D) {P : ProjectorMatrix D} (h : P * P = P) :
    localConj V W P * localConj V W P = localConj V W P := by
  rw [localConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (localMatrix V⁻¹ W⁻¹), localMatrix_cancel, Matrix.mul_one,
    Matrix.mul_assoc _ P P, h]

theorem local_split (V W : U D) (v w : Fin D → ℂ) :
    localMatrix V W *ᵥ splitKet v w = splitKet (V.val *ᵥ v) (W.val *ᵥ w) := by
  funext x
  simp only [Matrix.mulVec, Matrix.dotProduct, localMatrix, Matrix.of_apply, splitKet]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem unitary_mass (V : U D) (v : Fin D → ℂ) :
    ∑ i, Complex.normSq ((V.val *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
  have he (f : Fin D → ℂ) :
      ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) = star f ⬝ᵥ f := by
    rw [Matrix.dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self
  have hv : V.valᴴ * V.val = 1 := V.property.1
  apply Complex.ofReal_injective
  rw [he, he, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hv, Matrix.one_mulVec]

/-- Pull a local conjugation back to the two witnesses. -/
theorem local_form (V W : U D) (P : ProjectorMatrix D) (v : Fin D × Fin D → ℂ) :
    star v ⬝ᵥ (localConj V W P *ᵥ v) =
    star (localMatrix V⁻¹ W⁻¹ *ᵥ v) ⬝ᵥ (P *ᵥ (localMatrix V⁻¹ W⁻¹ *ᵥ v)) := by
  rw [localConj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, localMatrix_adj, inv_inv, inv_inv]

theorem ProductBound.localConj {P : ProjectorMatrix D} (h : ProductBound P) (V W : U D) :
    ProductBound (localConj V W P) := by
  intro v w
  rw [local_form, local_split]
  simpa only [unitary_mass] using h ((V⁻¹).val *ᵥ v) ((W⁻¹).val *ᵥ w)

theorem local_yes (V W : U D) (a b : Fin D) :
    ∃ v w : Fin D → ℂ, (∑ i, Complex.normSq (v i)) = 1 ∧
      (∑ i, Complex.normSq (w i)) = 1 ∧
      star (splitKet v w) ⬝ᵥ (localConj V W (rankOne ℂ a b) *ᵥ splitKet v w) = 1 := by
  refine ⟨V.val *ᵥ basis a, W.val *ᵥ basis b, ?_, ?_, ?_⟩
  · rw [unitary_mass, basis_unit]
  · rw [unitary_mass, basis_unit]
  · rw [← local_split, local_form, Matrix.mulVec_mulVec, localMatrix_cancel,
      Matrix.one_mulVec, rankOne_overlap]

theorem rankOne_adj (a b : Fin D) : (rankOne ℂ a b)ᴴ = rankOne ℂ a b := by
  ext x y
  rw [Matrix.conjTranspose_apply, rankOne_outer, rankOne_outer, StarMul.star_mul,
    star_star]

theorem rankOne_square (a b : Fin D) : rankOne ℂ a b * rankOne ℂ a b = rankOne ℂ a b := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx : x = (a,b) <;> by_cases hy : y = (a,b) <;>
    simp [rankOne, hx, hy]

theorem local_yes_projector (V W : U D) (a b : Fin D) :
    (localConj V W (rankOne ℂ a b))ᴴ = localConj V W (rankOne ℂ a b) ∧
    localConj V W (rankOne ℂ a b) * localConj V W (rankOne ℂ a b) =
      localConj V W (rankOne ℂ a b) :=
  ⟨localConj_adj V W (rankOne_adj a b), localConj_square V W (rankOne_square a b)⟩

end
end Oracle.Neg
