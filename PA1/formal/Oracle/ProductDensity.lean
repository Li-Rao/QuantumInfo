import Oracle.Attainment
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Products of density operators. Independent spectral decompositions express
the score of a real-linear measurement as an average of pure product scores. -/
namespace Oracle.Neg
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {D : ℕ}

abbrev DensityState (D : ℕ) :=
  {ρ : Matrix (Fin D) (Fin D) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

def tensorState (ρ σ : DensityState D) : ProjectorMatrix D :=
  Matrix.of fun i j => ρ.val i.1 j.1 * σ.val i.2 j.2

/-- The unit vector gives a positive outer product of trace one. -/
def pureDensity (p : Witness D) : DensityState D := by
  refine ⟨Matrix.vecMulVec p.val (star p.val), ?_, ?_⟩
  · let A : Matrix (Fin D) Unit ℂ := Matrix.of fun i _ => p.val i
    have he : Matrix.vecMulVec p.val (star p.val) = A * Aᴴ := by
      ext i j
      simp [A, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [he]
    exact Matrix.posSemidef_self_mul_conjTranspose A
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      p.property, Complex.ofReal_one]

/-- The columns of the diagonalizing unitary supply normalized witnesses,
including on the kernel of the density matrix. -/
theorem density_spectral (ρ : DensityState D) :
    ∃ (p : Fin D → Witness D) (w : Fin D → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, ρ.val *ᵥ (p i).val = w i • (p i).val) ∧
      ρ.val = ∑ i, w i • (pureDensity (p i)).val := by
  let H := ρ.property.1.isHermitian
  let V := H.eigenvectorUnitary
  let w := H.eigenvalues
  have hn (i : Fin D) : (∑ j, Complex.normSq (V.val j i)) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have h : star V.val * V.val = 1 := V.property.1
    simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
      Matrix.one_apply_eq, Complex.normSq_eq_conj_mul_self] using
      congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i i) h
  let p : Fin D → Witness D := fun i => ⟨fun j => V.val j i, hn i⟩
  have he : ρ.val = ∑ i, w i • (pureDensity (p i)).val := by
    refine H.spectral_theorem.trans ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Matrix.smul_apply, Complex.real_smul]
    change V.val i k * (w k : ℂ) * star (V.val j k) =
      (w k : ℂ) * (V.val i k * star (V.val j k))
    rw [mul_comm (V.val i k), mul_assoc]
  refine ⟨p, w, ρ.property.1.eigenvalues_nonneg, ?_,
    fun i => H.mulVec_eigenvectorBasis i, he⟩
  apply Complex.ofReal_injective
  have ht := ρ.property.2
  rw [he, Matrix.trace_sum] at ht
  simpa only [Matrix.trace_smul, (pureDensity _).property.2, Complex.real_smul,
    mul_one, Complex.ofReal_sum, Complex.ofReal_one] using ht

theorem tensorState_pure (a b : Witness D) :
    tensorState (pureDensity a) (pureDensity b) =
      Matrix.vecMulVec (splitKet a.val b.val) (star (splitKet a.val b.val)) := by
  ext i j
  simp only [tensorState, pureDensity, Matrix.of_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, splitKet, StarMul.star_mul]
  ring

/-- The two spectral indices remain independent after forming the tensor product. -/
theorem tensorState_decomposition (ρ σ : DensityState D)
    (a b : Fin D → Witness D) (r s : Fin D → ℝ)
    (hρ : ρ.val = ∑ i, r i • (pureDensity (a i)).val)
    (hσ : σ.val = ∑ j, s j • (pureDensity (b j)).val) :
    tensorState ρ σ =
      ∑ i, ∑ j, (r i * s j) • tensorState (pureDensity (a i)) (pureDensity (b j)) := by
  ext x y
  simp only [tensorState, Matrix.of_apply, hρ, hσ, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_mul]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem density_maximum (L : ProjectorMatrix D →ₗ[ℝ] ℝ) (f : ProofPair D → ℝ)
    (hf : ∀ p : ProofPair D, L (Matrix.vecMulVec (splitKet p.1.val p.2.val)
      (star (splitKet p.1.val p.2.val))) = f p)
    {v : ℝ} (h : IsGreatest (Set.range f) v) :
    IsGreatest (Set.range (fun p : DensityState D × DensityState D =>
      L (tensorState p.1 p.2))) v := by
  have hp (a b : Witness D) :
      L (tensorState (pureDensity a) (pureDensity b)) = f (a, b) := by
    rw [tensorState_pure]
    exact hf (a, b)
  constructor
  · obtain ⟨p, he⟩ := h.1
    exact ⟨(pureDensity p.1, pureDensity p.2), (hp p.1 p.2).trans he⟩
  · rintro _ ⟨⟨ρ, σ⟩, rfl⟩
    obtain ⟨a, r, hr, hr₁, _, hρ⟩ := density_spectral ρ
    obtain ⟨b, s, hs, hs₁, _, hσ⟩ := density_spectral σ
    change L (tensorState ρ σ) ≤ v
    rw [tensorState_decomposition ρ σ a b r s hρ hσ]
    simp only [map_sum, _root_.map_smul, hp, smul_eq_mul]
    exact (pair_mixture_maximum h).2 (independent_mixture_mem f a b r s hr hs hr₁ hs₁)

end
end Oracle.Neg
