import Oracle.Effects
import Oracle.EuclideanError

/-! Initializing a fresh workspace and retaining every output amplitude.
An error bound compares the full isometries on clean inputs. -/
namespace Oracle.Neg
noncomputable section
open Matrix Finset

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-- The basis state o designates the initially clean workspace. -/
def appendZero (o : W) : Matrix (ι × W) ι ℂ :=
  Matrix.of fun i j => if i.2 = o then (1 : Matrix ι ι ℂ) i.1 j else 0

omit [Fintype W] in
theorem append_apply (o : W) (v : ι → ℂ) (i : ι) (j : W) :
    (appendZero o *ᵥ v) (i,j) = if j = o then v i else 0 := by
  by_cases h : j = o
  · have hi := congrFun (Matrix.one_mulVec v) i
    simpa [Matrix.mulVec,appendZero,h] using hi
  · simp [Matrix.mulVec,appendZero,h]

theorem append_mass (o : W) (v : ι → ℂ) : sqMass (appendZero o *ᵥ v) = sqMass v := by
  simp [sqMass,Fintype.sum_prod_type,append_apply,apply_ite Complex.normSq]

/-- A rectangular matrix is split at the work output, without postselection. -/
def fromIso (M : Matrix (ι × W) ι ℂ) (h : ∀ v, sqMass (M *ᵥ v) = sqMass v) :
    Layer ι W where
  slice j := Matrix.of fun a b => M (a,j) b
  norm v := by
    have H := h v
    unfold sqMass at H
    rw [Fintype.sum_prod_type_right] at H
    exact H

omit [DecidableEq ι] [DecidableEq W] in
theorem slice_apply (M : Matrix (ι × W) ι ℂ) (h) (v : ι → ℂ) (j : W) :
    (fromIso M h).slice j *ᵥ v = fun a => (M *ᵥ v) (a,j) := rfl

def actualLayer (o : W) (C : Matrix.unitaryGroup (ι × W) ℂ) : Layer ι W :=
  fromIso (C.val * appendZero o) (fun v => by
    rw [← Matrix.mulVec_mulVec, sqMass_unitary, append_mass])

def idealLayer (o : W) (A : Matrix.unitaryGroup ι ℂ) : Layer ι W :=
  fromIso (appendZero o * A.val) (fun v => by
    rw [← Matrix.mulVec_mulVec, append_mass, sqMass_unitary])

theorem ideal_pull (o : W) (A : Matrix.unitaryGroup ι ℂ) {f : (ι → ℂ) → ℝ}
    (hf : TestEffect f) (x : ι → ℂ) :
    (idealLayer o A).pull f x = f (A.val *ᵥ x) := by
  have E (w : W) : (idealLayer o A).slice w *ᵥ x =
      if w = o then A.val *ᵥ x else 0 := by
    rw [idealLayer,slice_apply,← Matrix.mulVec_mulVec]
    funext i
    rw [append_apply]
    split <;> rfl
  simp [Layer.pull,E,apply_ite f,hf.zero]

/-- The Euclidean operator norm on clean inputs, with every output row. -/
def synthesisError (o : W) (C : Matrix.unitaryGroup (ι × W) ℂ)
    (A : Matrix.unitaryGroup ι ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin (C.val * appendZero o - appendZero o * A.val)).toContinuousLinearMap‖

theorem synthesis_iff (o : W) (C : Matrix.unitaryGroup (ι × W) ℂ)
    (A : Matrix.unitaryGroup ι ℂ) :
    synthesisError o C A ≤ 1/128 ↔ (actualLayer o C).Close (idealLayer o A) := by
  rw [synthesisError, error_iff]
  apply forall_congr'
  intro v
  rw [Matrix.sub_mulVec]
  unfold sqMass
  rw [Fintype.sum_prod_type_right]
  rfl

theorem synthesis_cont (o : W) (C : Matrix.unitaryGroup (ι × W) ℂ) :
    Continuous (synthesisError o C) := by
  apply error_cont.comp
  exact continuous_const.sub (continuous_const.matrix_mul continuous_subtype_val)

end
end Oracle.Neg
