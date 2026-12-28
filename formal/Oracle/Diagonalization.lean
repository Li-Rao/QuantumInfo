import Oracle.Target
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Spectral coordinates in the concrete determinant-one unitary group.
We diagonalize the two commuting Hermitian parts in succession. A single
column phase then corrects the determinant without changing the conjugation
action on diagonal matrices. -/

namespace Oracle.Neg
open Matrix Module.End
noncomputable section

/-- Diagonalize the second operator on each eigenspace of the first, then
collect the resulting orthonormal bases using the requested index type. -/
theorem joint_orthonormal_basis {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (hd : Module.finrank ℂ E = Fintype.card ι)
    {A B : Module.End ℂ E} (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hc : Commute A B) :
    ∃ (e : OrthonormalBasis ι ℂ E) (x y : ι → ℂ),
      (∀ j, A (e j) = x j • e j) ∧ (∀ j, B (e j) = y j • e j) := by
  classical
  let S (a : Eigenvalues A) := eigenspace A a
  have inv (a : Eigenvalues A) (v : E) (hv : v ∈ S a) : B v ∈ S a :=
    mapsTo_genEigenspace_of_comm hc a 1 hv
  have symm (a : Eigenvalues A) := hb.restrict_invariant (inv a)
  let J := Σ a : Eigenvalues A, Fin (Module.finrank ℂ (S a))
  let f (a : Eigenvalues A) := (symm a).eigenvectorBasis rfl
  let b : OrthonormalBasis J ℂ E :=
    ha.direct_sum_isInternal.collectedOrthonormalBasis ha.orthogonalFamily_eigenspaces' f
  let g : J ≃ ι :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b.toBasis).symm.trans hd)
  have he (k : J) : b k = (f k.1 k.2 : E) := by
    simp [b, DirectSum.IsInternal.collectedOrthonormalBasis,
      DirectSum.IsInternal.collectedBasis_coe, J]
  refine ⟨b.reindex g, fun j => (g.symm j).1,
    fun j => (symm (g.symm j).1).eigenvalues rfl (g.symm j).2, ?_, ?_⟩
  · intro j
    rw [OrthonormalBasis.reindex_apply, he]
    exact mem_eigenspace_iff.mp (f _ _).property
  · intro j
    rw [OrthonormalBasis.reindex_apply, he]
    exact congrArg (fun v : S (g.symm j).1 => (v : E))
      ((symm (g.symm j).1).apply_eigenvectorBasis rfl (g.symm j).2)

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000 in
/-- Every complex normal matrix admits an orthonormal eigenbasis. -/
theorem normal_eigenbasis (M : Matrix ι ι ℂ) (hm : Commute M Mᴴ) :
    ∃ (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (z : ι → ℂ),
      ∀ j, M *ᵥ ⇑(e j) = z j • ⇑(e j) := by
  let X := M + Mᴴ
  let Y := Complex.I • (M - Mᴴ)
  have hx : X.IsHermitian := Matrix.isHermitian_add_transpose_self _
  have hy : Y.IsHermitian := by
    change Yᴴ = Y
    simp [Y, Complex.star_def, neg_smul, ← smul_neg]
  have hc : Commute X Y :=
    ((Commute.add_left (Commute.refl M) hm.symm).sub_right
        (hm.add_left (Commute.refl Mᴴ))).smul_right Complex.I
  have hc' : Commute (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin Y) := by
    rw [Matrix.toEuclideanLin_eq_toLin]
    apply Commute.map hc (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ ι))
  obtain ⟨e,x,y,hxe,hye⟩ := joint_orthonormal_basis (ι := ι) finrank_euclideanSpace
    (Matrix.isHermitian_iff_isSymmetric.mp hx)
    (Matrix.isHermitian_iff_isSymmetric.mp hy) hc'
  have hM : M = (1/2 : ℂ) • (X - Complex.I • Y) := by
    rw [show Complex.I • Y = -(M - Mᴴ) by simp only [Y, smul_smul,
      Complex.I_mul_I, neg_one_smul]]
    ext i j
    simp only [X, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  refine ⟨e,fun j => (1/2 : ℂ) * (x j - Complex.I * y j),fun j => ?_⟩
  have h : Matrix.toEuclideanLin M (e j) = (1/2 * (x j - Complex.I * y j)) • e j := by
    rw [hM, _root_.map_smul, _root_.map_sub, _root_.map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, hxe, hye, smul_smul, ← sub_smul, smul_smul]
  exact congrArg (fun v : EuclideanSpace ℂ ι => ⇑v) h

/-- The basis-change matrix intertwines a normal operator with its diagonal. -/
theorem normal_rotation (M : Matrix ι ι ℂ) (hm : Commute M Mᴴ) :
    ∃ (U : Matrix.unitaryGroup ι ℂ) (z : ι → ℂ), M * U.val = U.val * diagonal z := by
  obtain ⟨e,z,he⟩ := normal_eigenbasis M hm
  let b := EuclideanSpace.basisFun ι ℂ
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨b.toBasis.toMatrix e.toBasis, b.toMatrix_orthonormalBasis_mem_unitary e⟩
  refine ⟨U,z,?_⟩
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (he j) i

end General

/-- Correct one column phase to obtain a special unitary representative of
the same action on the full diagonal algebra. This also covers dimension zero. -/
theorem special_rotation {D : ℕ} (U : Matrix.unitaryGroup (Index D) ℂ) :
    ∃ V : G D, ∀ z : Index D → ℂ,
      V.val.val * diagonal z * V.val.valᴴ = U.val * diagonal z * U.valᴴ := by
  cases isEmpty_or_nonempty (Index D) with
  | inl he =>
    letI := he
    exact ⟨⟨U,Matrix.det_isEmpty⟩,fun _ => rfl⟩
  | inr hn =>
    obtain ⟨i⟩ := hn
    let d (j : Index D) : ℂ := if i = j then star U.val.det else 1
    have hu := Matrix.det_of_mem_unitary U.property
    have hdd (j : Index D) : d j * star (d j) = 1 := by
      by_cases h : i = j
      · simpa only [d, if_pos h, star_star] using hu.1
      · simp [d, h]
    have hdiag : diagonal d ∈ Matrix.unitaryGroup (Index D) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      simp only [Pi.star_apply, hdd, Matrix.diagonal_one]
    let W : Matrix.unitaryGroup (Index D) ℂ := ⟨diagonal d,hdiag⟩
    have hd : (U.val * diagonal d).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, show (∏ j, d j) = star U.val.det from
        Fintype.prod_ite_eq i (fun _ => star U.val.det)]
      exact hu.2
    refine ⟨⟨U * W,hd⟩,fun z => ?_⟩
    change U.val * diagonal d * diagonal z * (U.val * diagonal d)ᴴ = _
    have hc : diagonal d * diagonal z = diagonal z * diagonal d := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
    have hw : diagonal d * (diagonal d)ᴴ = 1 := hdiag.2
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ (diagonal d) (diagonal z), hc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (diagonal d) (diagonal d)ᴴ,
      hw, Matrix.mul_one]


variable {D : ℕ}

/-- Spectral coordinates of a special unitary in a special unitary frame. -/
theorem special_diagonalization (A : G D) :
    ∃ (V : G D) (z : Index D → ℂ),
      (∀ i, ‖z i‖ = 1) ∧ (∏ i, z i) = 1 ∧ (V⁻¹ * A * V).val.val = diagonal z := by
  have ha : Commute A.val.val A.val.valᴴ :=
    Eq.trans A.val.property.2 (special_unitary A).symm
  obtain ⟨U,z,hu⟩ := normal_rotation A.val.val ha
  obtain ⟨V,hv⟩ := special_rotation U
  have he : V.val.val * diagonal z * V.val.valᴴ = A.val.val := by
    have hu' : U.val * U.valᴴ = 1 := U.property.2
    rw [hv, ← hu, Matrix.mul_assoc, hu', Matrix.mul_one]
  have hdiag : (V⁻¹ * A * V).val.val = diagonal z := by
    change V.val.valᴴ * A.val.val * V.val.val = _
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, special_unitary, Matrix.one_mul,
      Matrix.mul_assoc, special_unitary, Matrix.mul_one]
  refine ⟨V,z,?_,?_,hdiag⟩
  · intro i
    have h := special_unitary (V⁻¹ * A * V)
    rw [hdiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at h
    have hi : star (z i) * z i = 1 := by
      simpa only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq] using
        congrArg (fun M => M i i) h
    exact CStarRing.norm_of_mem_unitary ⟨hi,(mul_comm _ _).trans hi⟩
  · have h := special_det (V⁻¹ * A * V)
    rwa [hdiag, Matrix.det_diagonal] at h

/-- All permutations of diagonal entries are inner, with one and the same
special unitary implementing a given permutation for every diagonal. -/
theorem special_permute_diagonal (σ : Equiv.Perm (Index D)) :
    ∃ V : G D, ∀ z : Index D → ℂ,
      V.val.val * diagonal z * V.val.valᴴ = diagonal (z ∘ σ) := by
  let P : TargetMatrix D := Matrix.of fun i j => if σ i = j then 1 else 0
  have hp : P * Pᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq, Matrix.one_apply, σ.injective.eq_iff]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  let U : Matrix.unitaryGroup (Index D) ℂ := ⟨P, Matrix.mem_unitaryGroup_iff.mpr hp⟩
  obtain ⟨V,hv⟩ := special_rotation U
  refine ⟨V,fun z => ?_⟩
  have hc : P * diagonal z = diagonal (z ∘ σ) * P := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : σ i = j
    · simp [P, ← h]
    · simp [P, h]
  rw [hv]
  change P * diagonal z * Pᴴ = _
  rw [hc, Matrix.mul_assoc, hp, Matrix.mul_one]

end
end Oracle.Neg
