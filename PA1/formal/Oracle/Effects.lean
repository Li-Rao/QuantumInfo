import Oracle.Mass

/-! A measurement pulled back through a fresh isometry.
All bounds are homogeneous in the input, including a zero branch. -/
namespace Oracle.Neg
noncomputable section
open Finset Matrix

variable {ι W : Type} [Fintype ι] [Fintype W]

theorem sqMass_zero : sqMass (0 : ι → ℂ) = 0 := by simp [sqMass]

theorem sqMass_nonneg (v : ι → ℂ) : 0 ≤ sqMass v :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sqMass_cont : Continuous (sqMass (ι := ι)) :=
  continuous_finset_sum _ (fun i _ => Complex.continuous_normSq.comp (continuous_apply i))

theorem sqMass_unitary [DecidableEq ι] (V : Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    sqMass (V.val *ᵥ v) = sqMass v := by
  unfold sqMass
  have he (f : ι → ℂ) :
      ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) = star f ⬝ᵥ f := by
    rw [Matrix.dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self
  have hv : V.valᴴ * V.val = 1 := V.property.1
  apply Complex.ofReal_injective
  rw [he, he, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hv, Matrix.one_mulVec]

private theorem real_sq_diff (x y : ℝ) :
    x*x - y*y ≤ (x*x + y*y)/256 + 128*((x-y)*(x-y)) := by
  nlinarith only [sq_nonneg (256*(x-y)-(x+y)), sq_nonneg (x-y)]

private theorem mass_diff_le (x y : ι → ℂ) :
    sqMass x - sqMass y ≤ (sqMass x + sqMass y)/256 + 128*sqMass (x-y) := by
  unfold sqMass
  rw [← sum_sub_distrib, ← sum_add_distrib, sum_div, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith only [real_sq_diff (x i).re (y i).re, real_sq_diff (x i).im (y i).im]

theorem mass_diff (x y : ι → ℂ) :
    |sqMass x - sqMass y| ≤ (sqMass x + sqMass y)/256 + 128*sqMass (x-y) := by
  have he : sqMass (y-x) = sqMass (x-y) := by
    rw [← neg_sub x y]
    simp only [sqMass, Pi.neg_apply, Complex.normSq_neg]
  have h := mass_diff_le y x
  rw [he] at h
  exact abs_le.mpr ⟨by linarith only [h], mass_diff_le x y⟩

/-- Each slice gives the unnormalized data amplitude at one work output. -/
structure Layer (ι W : Type) [Fintype ι] [Fintype W] where
  slice : W → Matrix ι ι ℂ
  norm : ∀ v, ∑ j, sqMass (slice j *ᵥ v) = sqMass v

/-- A bound on a probability together with its quadratic variation. -/
structure TestEffect (f : (ι → ℂ) → ℝ) : Prop where
  cont : Continuous f
  range : ∀ x, 0 ≤ f x ∧ f x ≤ sqMass x
  variation : ∀ x y, |f x - f y| ≤ (sqMass x + sqMass y)/256 + 128*sqMass (x-y)

theorem TestEffect.zero {f : (ι → ℂ) → ℝ} (hf : TestEffect f) : f 0 = 0 := by
  have h := hf.range 0
  rw [sqMass_zero] at h
  exact le_antisymm h.2 h.1

namespace Layer
def pull (L : Layer ι W) (f : (ι → ℂ) → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ j, f (L.slice j *ᵥ x)

/-- Exactly the squared, homogeneous single-call error. -/
def Close (L K : Layer ι W) : Prop :=
  ∀ x, ∑ j, sqMass ((L.slice j *ᵥ x) - (K.slice j *ᵥ x)) ≤ (1/128:ℝ)^2 * sqMass x

variable {f g : (ι → ℂ) → ℝ} {L K : Layer ι W}

theorem difference (hf : TestEffect f) (L K : Layer ι W) (x y : ι → ℂ) :
    |L.pull f x - K.pull f y| ≤ (sqMass x + sqMass y)/256 +
      128 * ∑ j, sqMass ((L.slice j *ᵥ x) - (K.slice j *ᵥ y)) := by
  unfold pull
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs =>
    lhs
    rw [← L.norm x, ← K.norm y, ← sum_add_distrib, sum_div]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => hf.variation _ _

theorem effect (L : Layer ι W) (hf : TestEffect f) : TestEffect (L.pull f) := by
  constructor
  · exact continuous_finset_sum _ fun j _ =>
      hf.cont.comp (continuous_const.matrix_mulVec continuous_id)
  · intro x
    exact ⟨sum_nonneg (fun _ _ => (hf.range _).1),
      (sum_le_sum (fun j _ => (hf.range (L.slice j *ᵥ x)).2)).trans_eq (L.norm x)⟩
  · intro x y
    have h := difference hf L L x y
    simp_rw [← Matrix.mulVec_sub, L.norm] at h
    exact h

end Layer

def ProbClose (f g : (ι → ℂ) → ℝ) : Prop :=
  ∀ x, |f x - g x| ≤ (1/64:ℝ) * sqMass x

theorem Layer.Close.replace {f : (ι → ℂ) → ℝ} {L K : Layer ι W}
    (h : L.Close K) (hf : TestEffect f) : ProbClose (L.pull f) (K.pull f) := by
  intro x
  exact (Layer.difference hf L K x x).trans (by linarith only [h x])

theorem ProbClose.pull {f g : (ι → ℂ) → ℝ} (h : ProbClose f g) (L : Layer ι W) :
    ProbClose (L.pull f) (L.pull g) := by
  intro x
  unfold Layer.pull
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← L.norm x, mul_sum]
  exact sum_le_sum fun _ _ => h _

end
end Oracle.Neg
