import Oracle.Verifier
import Oracle.Mass

/-! Preparation of the product proof with control |+⟩ and spare |0⟩,
followed by restriction to the minus outcome on the control alone. -/
namespace Oracle.Neg
open Matrix Finset
noncomputable section

variable {D : ℕ}

def prepareKet (p : ProofPair D) (x : Index D) : ℂ :=
  if x.2 then 0 else splitKet p.1.val p.2.val x.1.1 / (Real.sqrt 2 : ℂ)

def minusKet (v : Index D → ℂ) (x : (Fin D × Fin D) × Bool) : ℂ :=
  (v ((x.1,false),x.2) - v ((x.1,true),x.2)) / (Real.sqrt 2 : ℂ)

private theorem half_mass (z : ℂ) :
    Complex.normSq (z / (Real.sqrt 2 : ℂ)) = Complex.normSq z / 2 := by
  rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

theorem prepare_mass (p : ProofPair D) : sqMass (prepareKet p) = 1 := by
  have h (z : ℝ) : z / 2 + z / 2 = z := by ring
  simp only [sqMass, Fintype.sum_prod_type, Fintype.sum_bool, prepareKet, if_true,
    Bool.false_eq_true, if_false, map_zero, zero_add, half_mass, h, splitKet,
    Complex.normSq_mul, ← mul_sum, p.2.property, mul_one, p.1.property]

private theorem minus_bound (z w : ℂ) :
    Complex.normSq ((z - w) / (Real.sqrt 2 : ℂ)) ≤
      Complex.normSq z + Complex.normSq w := by
  have h := Complex.normSq_nonneg (z + w)
  rw [Complex.normSq_add] at h
  rw [half_mass, Complex.normSq_sub]
  linarith only [h]

theorem minus_contract (v : Index D → ℂ) : sqMass (minusKet v) ≤ sqMass v := by
  simp only [sqMass, Fintype.sum_prod_type, Fintype.sum_bool, minusKet]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [minus_bound (v (((i,j),false),true)) (v (((i,j),true),true)),
    minus_bound (v (((i,j),false),false)) (v (((i,j),true),false))]

theorem minus_sub (v w : Index D → ℂ) : minusKet (v - w) = minusKet v - minusKet w := by
  funext x
  simp only [minusKet, Pi.sub_apply]
  ring

private def readoutBranch (A : G D) (s : Bool) : ProjectorMatrix D :=
  Matrix.of fun i j =>
    (entry A ((i,false),s) ((j,false),false) +
     entry A ((i,false),s) ((j,true),false) -
     entry A ((i,true),s) ((j,false),false) -
     entry A ((i,true),s) ((j,true),false)) / 2

private theorem readout_apply (A : G D) (p : ProofPair D) (i : Fin D × Fin D) (s : Bool) :
    minusKet (A.val.val *ᵥ prepareKet p) (i,s) =
      (readoutBranch A s *ᵥ splitKet p.1.val p.2.val) i := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [minusKet, Matrix.mulVec, Matrix.dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool, prepareKet, if_true, Bool.false_eq_true, if_false, mul_zero,
    zero_add, ← sum_sub_distrib, sum_div, readoutBranch, Matrix.of_apply, entry]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [← mul_div_assoc, div_add_div_same, div_sub_div_same, div_div, hs]
  ring

theorem minus_ideal (A : G D) (p : ProofPair D) :
    sqMass (minusKet (A.val.val *ᵥ prepareKet p)) = idealMinus A p := by
  have he (f : Fin D × Fin D → ℂ) :
      star f ⬝ᵥ f = ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) := by
    rw [Matrix.dotProduct, Complex.ofReal_sum]
    exact sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self.symm
  rw [sqMass, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, readout_apply, sum_add_distrib, idealMinus, he,
    Complex.ofReal_re]
  rw [add_comm]
  rfl

theorem prepare_cont : Continuous (prepareKet (D := D)) := by
  apply continuous_pi
  rintro ⟨⟨⟨i,j⟩,b⟩,s⟩
  cases s
  · have h : Continuous (fun p : Witness D => p.val) := continuous_subtype_val
    exact (((continuous_apply i).comp (h.comp continuous_fst)).mul
      ((continuous_apply j).comp (h.comp continuous_snd))).div_const _
  · exact continuous_const

theorem minus_cont : Continuous (minusKet (D := D)) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply ((x.1,false),x.2)).sub
    (continuous_apply ((x.1,true),x.2))).div_const _

end
end Oracle.Neg
