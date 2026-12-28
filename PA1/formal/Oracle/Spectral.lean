import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Oracle

open scoped RealInnerProductSpace InnerProductSpace
open Module.End

variable {G V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {D : ℝ}

/-- If every nonzero invariant subspace has dimension at least D, a symmetric
commuting operator with trace at most one on every compression has quadratic
form bounded by the squared norm divided by D. -/
theorem spectralBound (R : G → V → V)
    (gap : ∀ F : Submodule ℝ V, F ≠ ⊥ → (∀ g x, x ∈ F → R g x ∈ F) →
      D ≤ (Module.finrank ℝ F : ℝ))
    (A : V →ₗ[ℝ] V) (symm : A.IsSymmetric)
    (comm : ∀ g x, A (R g x) = R g (A x))
    (lin : ∀ g (c : ℝ) x, R g (c • x) = c • R g x)
    (budget : ∀ F : Submodule ℝ V, ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F,
      ∑ i, ⟪A (b i : V), (b i : V)⟫_ℝ ≤ 1)
    (hD : 0 < D) (x : V) : D * ⟪A x, x⟫_ℝ ≤ ‖x‖^2 := by
  have bound (μ : ℝ) (hμ : HasEigenvalue A μ) : D * μ ≤ 1 := by
    rcases le_total μ 0 with hn | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos hD.le hn).trans zero_le_one
    let F := eigenspace A μ
    have dim : D ≤ (Module.finrank ℝ F : ℝ) := by
      apply gap F hμ
      intro g y hy
      rw [mem_eigenspace_iff, comm, mem_eigenspace_iff.mp hy, lin]
    let b := stdOrthonormalBasis ℝ F
    have entry (i) : ⟪A (b i : V), (b i : V)⟫_ℝ = μ := by
      rw [mem_eigenspace_iff.mp (b i).property, real_inner_smul_left,
        real_inner_self_eq_norm_sq, Submodule.norm_coe, b.orthonormal.1 i, one_pow, mul_one]
    apply (mul_le_mul_of_nonneg_right dim hp).trans
    simpa only [entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using budget F b
  let e := symm.eigenvectorBasis rfl
  rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner (A x) x,
    ← e.sum_inner_mul_inner x x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hev : A (e i) = symm.eigenvalues rfl i • e i := symm.apply_eigenvectorBasis rfl i
  have hμ := bound (symm.eigenvalues rfl i) (symm.hasEigenvalue_eigenvalues rfl i)
  rw [symm x (e i), hev, real_inner_smul_right, real_inner_comm x (e i),
    ← mul_assoc, ← mul_assoc, mul_assoc (D * _)]
  exact mul_le_of_le_one_left (mul_self_nonneg _) hμ

end Oracle
