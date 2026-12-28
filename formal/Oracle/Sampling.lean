import Oracle.Observable
import Oracle.Results

namespace Oracle.Haar
noncomputable section
open MeasureTheory Finset

variable {X Y L G : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace L] [MeasurableSpace G]
  {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

theorem finiteBM (a : Z → ℝ) : BM a := by
  refine ⟨measurable_of_finite a, ∑ z, |a z|, fun z => ?_⟩
  exact single_le_sum (f := fun z => |a z|) (fun _ _ => abs_nonneg _) (mem_univ z)

variable (μ : Measure G) [IsProbabilityMeasure μ]

/-- Integrating one bounded Borel observable leaves a bounded Borel
function of the remaining parameters. -/
theorem marginal {F : Y → G → ℝ} (h : BM (Function.uncurry F)) :
    BM (fun y => ∫ x, F y x ∂μ) := BM.av μ h

theorem twoBM {F : X → G → G → ℝ}
    (h : BM (fun t : (X × G) × G => F t.1.1 t.1.2 t.2)) :
    BM (fun u => ∫ y, ∫ x, F u y x ∂μ ∂μ) := by
  apply marginal
  exact marginal μ (F := fun (t : X × G) x => F t.1 t.2 x) h

variable (b : X → G → G → Z)
    (hb : Measurable (fun t : (X × G) × G => b t.1.1 t.2 t.1.2))

theorem sampleBM (a : Z → ℝ) (h : Measurable (fun t : (X × G) × G => b t.1.1 t.2 t.1.2)) :
    BM (fun u => ∫ y, ∫ x, a (b u x y) ∂μ ∂μ) :=
  twoBM μ (F := fun u y x => a (b u x y)) ((finiteBM a).comp h)

/-- The first integral really is a linear map on the whole finite cube. -/
def factorLaw (hb : Measurable (fun t : (X × G) × G => b t.1.1 t.2 t.1.2)) (u : X) :
    (Z → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∫ y, ∫ x, a (b u x y) ∂μ ∂μ
  map_add' a c := by
    have H (a : Z → ℝ) : BM (fun t : G × G => a (b u t.2 t.1)) :=
      (finiteBM a).comp (hb.comp ((measurable_const.prod_mk measurable_fst).prod_mk measurable_snd))
    have K (a : Z → ℝ) (y : G) : Integrable (fun x => a (b u x y)) μ :=
      ((H a).comp (measurable_const.prod_mk measurable_id)).int μ
    have J (a : Z → ℝ) : Integrable (fun y => ∫ x, a (b u x y) ∂μ) μ :=
      (marginal μ (F := fun y x => a (b u x y)) (H a)).int μ
    simp only [Pi.add_apply, integral_add (K a _) (K c _), integral_add (J a) (J c)]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, scaleAv, RingHom.id_apply]

variable (ν : Measure L) [IsProbabilityMeasure ν]

def push (hb : Measurable (fun t : (X × G) × G => b t.1.1 t.2 t.1.2))
    (U : L → X) (hu : Measurable U) (ν : Measure L) [IsProbabilityMeasure ν] :
    (Z → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∫ l, factorLaw μ b hb (U l) a ∂ν
  map_add' a c := by
    simp only [map_add]
    exact integral_add (((sampleBM μ b a hb).comp hu).int ν)
      (((sampleBM μ b c hb).comp hu).int ν)
  map_smul' r a := by
    simp only [_root_.map_smul, smul_eq_mul, scaleAv, RingHom.id_apply]

def weights [DecidableEq Z] (A : (Z → ℝ) →ₗ[ℝ] ℝ) (z : Z) :=
  A (fun w => if z = w then 1 else 0)

omit [MeasurableSpace Z] [MeasurableSingletonClass Z] in
theorem weights_eq [DecidableEq Z] (A : (Z → ℝ) →ₗ[ℝ] ℝ) (a : Z → ℝ) :
    expVal (weights A) a = A a := by
  have H : (∑ z, a z • (fun w => if z = w then (1:ℝ) else 0)) = a := by
    ext w
    simp [Finset.sum_apply]
  have HE := congrArg A H
  simp only [map_sum, _root_.map_smul, smul_eq_mul] at HE
  simpa only [expVal, weights, mul_comm] using HE

include hb in
theorem push_prob [DecidableEq Z] (U : L → X) (hu : Measurable U)
    {Y : Z → Prop} (hy : ∀ l x y, Y (b (U l) x y)) :
    ProbOn Y (weights (push μ b hb U hu ν)) := by
  constructor
  · intro z
    apply integral_nonneg
    intro l
    apply integral_nonneg
    intro y
    apply integral_nonneg
    intro x
    change 0 ≤ if z = b (U l) x y then (1:ℝ) else 0
    split <;> norm_num
  · have H := weights_eq (push μ b hb U hu ν) (fun _ => 1)
    simp only [expVal, mul_one] at H
    rw [H]
    change (∫ _ : L, ∫ _ : G, ∫ _ : G, (1:ℝ) ∂μ ∂μ ∂ν) = 1
    simp
  · intro z hz
    have H (l x y) : z ≠ b (U l) x y := by
      intro he
      exact hz (he.symm ▸ hy l x y)
    change (∫ l, ∫ y, ∫ x, (if z = b (U l) x y then (1:ℝ) else 0) ∂μ ∂μ ∂ν) = 0
    simp [H]

end
end Oracle.Haar
