import Oracle.Verifier

/-! A unitary which forces the spare qubit to one while the control exits
in the minus state. Recording just the spare-zero component would miss it. -/
namespace Oracle.Neg
noncomputable section
open Matrix Equiv Equiv.Perm
variable {D : ℕ}

private def toggle (D : ℕ) : Perm (Index D) :=
  prodCongrRight fun _ => Equiv.swap false true

private theorem toggle_even (D : ℕ) : sign (toggle D) = 1 := by
  simp only [toggle, sign_prodCongrRight, Fintype.prod_prod_type, Fintype.prod_bool,
    Int.units_mul_self, Finset.prod_const_one]

private def flip (D : ℕ) : G D := by
  let σ := toggle D
  let A := (1 : TargetMatrix D).submatrix σ id
  have ha : A ∈ Matrix.unitaryGroup (Index D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change A * Aᴴ = 1
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq,
      σ.injective.eq_iff]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨⟨A,ha⟩,?_⟩
  change A.det = 1
  simp [A,σ,Matrix.det_permute,toggle_even]

private theorem flip_mul (A : G D) (i j : Index D) :
    entry (flip D * A) i j = entry A (toggle D i) j := by
  rw [entry_mul]
  have hs (k : Index D) : entry (flip D) i k = if toggle D i = k then 1 else 0 :=
    Matrix.one_apply
  simp only [hs, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

/-- On the explicit SU element that applies Z to the control and X to
the spare, every unit product proof gives minus probability one. -/
theorem spareRegression (p : ProofPair D) :
    ∃ A : G D, minusBranch A = 0 ∧ spareOne A = 1 ∧ idealMinus A p = 1 := by
  let M := (1 : ProjectorMatrix D)
  let A := flip D * target M
  have ht : Mᴴ = M := Matrix.conjTranspose_one
  have hq : M*M = M := one_mul _
  have h0 : minusBranch A = 0 := by
    apply Eq.trans _ (spareOne_target ht hq)
    ext i j
    simp only [A, minusBranch, spareOne, Matrix.of_apply, flip_mul]
    rfl
  have h1 : spareOne A = 1 := by
    apply Eq.trans _ (minus_target ht hq)
    ext i j
    simp only [A, minusBranch, spareOne, Matrix.of_apply, flip_mul]
    rfl
  refine ⟨A,h0,h1,?_⟩
  simp only [idealMinus,h0,h1,Matrix.one_mulVec,Matrix.zero_mulVec,
    Matrix.dotProduct_zero,Complex.zero_re,zero_add]
  have E (x : Fin D × Fin D → ℂ) : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
    have H : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
      rw [Matrix.dotProduct, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self.symm
    rw [H, Complex.ofReal_re]
  rw [E, Fintype.sum_prod_type]
  simp only [splitKet, Complex.normSq_mul, ← Finset.mul_sum,
    p.2.property, mul_one, p.1.property]

end
end Oracle.Neg
