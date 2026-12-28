import Oracle.ProductDensity

/-! Measuring the first register of a two-register state in the computational
basis. The second register may be entangled with the measured register. -/
namespace Oracle.Neg
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {D : ℕ}

abbrev IndexedState (D : ℕ) :=
  {ρ : ProjectorMatrix D // ρ.PosSemidef ∧ ρ.trace = 1}

def indexBlock (ρ : IndexedState D) (i : Fin D) : Matrix (Fin D) (Fin D) ℂ :=
  ρ.val.submatrix (Prod.mk i) (Prod.mk i)

def outcome (ρ : IndexedState D) (i : Fin D) : ℝ := (indexBlock ρ i).trace.re

theorem indexBlock_pos (ρ : IndexedState D) (i : Fin D) :
    (indexBlock ρ i).PosSemidef :=
  ρ.property.1.submatrix (Prod.mk i)

private theorem diag_nonneg {A : Matrix (Fin D) (Fin D) ℂ}
    (h : A.PosSemidef) (j : Fin D) : 0 ≤ A j j := by
  simpa only [← Pi.single_star, star_one, Matrix.single_dotProduct, Matrix.mulVec_single,
    mul_one, one_mul] using h.2 (Pi.single j 1)

private theorem trace_nonneg (ρ : IndexedState D) (i : Fin D) :
    0 ≤ (indexBlock ρ i).trace :=
  sum_nonneg fun j _ => diag_nonneg (indexBlock_pos ρ i) j

theorem outcome_nonneg (ρ : IndexedState D) (i : Fin D) : 0 ≤ outcome ρ i :=
  (Complex.nonneg_iff.mp (trace_nonneg ρ i)).1

theorem outcome_cast (ρ : IndexedState D) (i : Fin D) :
    (outcome ρ i : ℂ) = (indexBlock ρ i).trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp (trace_nonneg ρ i)).2

theorem outcome_sum (ρ : IndexedState D) : ∑ i, outcome ρ i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← ρ.property.2]
  simp only [outcome_cast, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    indexBlock, Matrix.submatrix_apply]

private theorem normalized_block (ρ : IndexedState D) (i : Fin D)
    (h : outcome ρ i ≠ 0) :
    ((outcome ρ i)⁻¹ • indexBlock ρ i).PosSemidef ∧
      ((outcome ρ i)⁻¹ • indexBlock ρ i).trace = 1 := by
  have hp := indexBlock_pos ρ i
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hp.1.eq]
  · intro x
    rw [Matrix.smul_mulVec_assoc, Matrix.dotProduct_smul]
    exact smul_nonneg (inv_nonneg.mpr (outcome_nonneg ρ i)) (hp.2 x)
  · rw [Matrix.trace_smul, ← outcome_cast, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h)]

/-- The default for an impossible outcome is a computational basis state. -/
def residual (ρ : IndexedState D) (i : Fin D) : DensityState D :=
  if h : outcome ρ i = 0 then pureDensity ⟨basis i, basis_unit i⟩
  else ⟨(outcome ρ i)⁻¹ • indexBlock ρ i, normalized_block ρ i h⟩

theorem residual_of_ne_zero (ρ : IndexedState D) (i : Fin D) (h : outcome ρ i ≠ 0) :
    (residual ρ i).val = (outcome ρ i)⁻¹ • indexBlock ρ i := by
  rw [residual, dif_neg h]

/-- The unnormalized block is recovered even for zero-probability outcomes. -/
theorem outcome_smul_residual (ρ : IndexedState D) (i : Fin D) :
    outcome ρ i • (residual ρ i).val = indexBlock ρ i := by
  by_cases h : outcome ρ i = 0
  · have hp := indexBlock_pos ρ i
    have ht : (indexBlock ρ i).trace = 0 := by rw [← outcome_cast, h, Complex.ofReal_zero]
    rw [h, zero_smul]
    ext j k
    have hd : indexBlock ρ i k k = 0 :=
      (sum_eq_zero_iff_of_nonneg (f := fun a => indexBlock ρ i a a)
        (fun a _ => diag_nonneg hp a)).mp ht k (mem_univ k)
    have hz : indexBlock ρ i *ᵥ Pi.single k 1 = 0 := by
      apply (hp.dotProduct_mulVec_zero_iff _).mp
      simp only [← Pi.single_star, star_one, Matrix.single_dotProduct, Matrix.mulVec_single,
        hd, mul_one, one_mul]
    simpa only [Matrix.mulVec_single, mul_one, Pi.zero_apply, Matrix.zero_apply] using
      congrFun hz.symm j
  · rw [residual_of_ne_zero ρ i h, smul_inv_smul₀ h]

/-- Appending a fixed classical label to any density operator leaves its
second register unchanged after measurement. -/
theorem fixed_index (i : Fin D) (σ : DensityState D) :
    ∃ ρ : IndexedState D, (∀ j, outcome ρ j = if j = i then 1 else 0) ∧
      residual ρ i = σ := by
  let A : Matrix (Fin D × Fin D) (Fin D) ℂ :=
    Matrix.of fun x k => if x.1 = i then (1 : Matrix (Fin D) (Fin D) ℂ) x.2 k else 0
  let M := A * σ.val * Aᴴ
  have hM (j a b : Fin D) : M (j,a) (j,b) = if j = i then σ.val a b else 0 := by
    by_cases hj : j = i
    · simp [M, A, hj, Matrix.mul_apply, Matrix.one_apply]
    · simp [M, A, hj, Matrix.mul_apply]
  have ht : M.trace = 1 := by
    rw [Matrix.trace, Fintype.sum_prod_type, sum_eq_single i]
    · simpa only [Matrix.diag_apply, hM, if_pos rfl] using σ.property.2
    · intro j _ hj
      simp [hM, hj]
    · simp
  let ρ : IndexedState D := ⟨M, σ.property.1.mul_mul_conjTranspose_same A, ht⟩
  have hb (j : Fin D) : indexBlock ρ j = if j = i then σ.val else 0 := by
    ext a b
    change M (j,a) (j,b) = _
    rw [hM]
    split <;> rfl
  have ho (j : Fin D) : outcome ρ j = if j = i then 1 else 0 := by
    rw [outcome, hb]
    split <;> simp [σ.property.2]
  refine ⟨ρ, ho, Subtype.ext ?_⟩
  have hi : outcome ρ i = 1 := by simp [ho]
  rw [residual_of_ne_zero ρ i (by simp [hi]), hi, inv_one, one_smul, hb, if_pos rfl]

theorem honest_index (i : Fin D) (p : Witness D) :
    ∃ ρ : IndexedState D, (∀ j, outcome ρ j = if j = i then 1 else 0) ∧
      residual ρ i = pureDensity p :=
  fixed_index i (pureDensity p)

end
end Oracle.Neg
