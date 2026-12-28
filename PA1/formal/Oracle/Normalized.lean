import Oracle.Target
import Mathlib.MeasureTheory.Group.Prod

/-! Probability Haar measure on the special unitary target group. -/
namespace Oracle.Neg
noncomputable section

open MeasureTheory
open scoped Pointwise

/-- On any measurable group, a left-invariant probability measure is
invariant under inversion. The measure-preserving change of variables
(x,y) ↦ (y x, x⁻¹) sends the second marginal to the inverse of the first. -/
theorem probability_inv {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    [MeasurableInv H] (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.IsInvInvariant := by
  constructor
  ext s hs
  have hp := measurePreserving_mul_prod_inv μ μ
  have he := congrArg (fun ν : Measure (H × H) => ν (Set.univ ×ˢ s)) hp.map_eq
  have hpre : (fun z : H × H => (z.2 * z.1, z.1⁻¹)) ⁻¹' (Set.univ ×ˢ s) =
      s⁻¹ ×ˢ Set.univ := by
    ext z
    simp
  dsimp only at he
  rw [Measure.map_apply hp.measurable (MeasurableSet.univ.prod hs), hpre] at he
  simpa only [Measure.inv_apply, Measure.prod_prod, measure_univ, one_mul, mul_one] using he

theorem right_of_inv {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H]
    [MeasurableInv H] (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsInvInvariant] :
    μ.IsMulRightInvariant := by
  rw [← Measure.inv_eq_self μ]
  infer_instance

/-- Haar measure normalized on the entire compact special unitary group. -/
def haar (D : ℕ) : Measure (G D) := Measure.haarMeasure ⊤

variable {D : ℕ}

instance : IsProbabilityMeasure (haar D) where
  measure_univ := Measure.haarMeasure_self (K₀ := ⊤)

instance : (haar D).IsHaarMeasure := by
  unfold haar
  infer_instance

instance : (haar D).Regular := by
  unfold haar
  infer_instance

private theorem weak_of_regular {H : Type} [TopologicalSpace H] [T2Space H]
    [MeasurableSpace H] (μ : Measure H) [μ.Regular] : μ.WeaklyRegular :=
  Measure.Regular.weaklyRegular

instance : (haar D).WeaklyRegular := weak_of_regular _

instance : (haar D).IsInvInvariant := probability_inv _

instance : (haar D).IsMulRightInvariant := right_of_inv _

end
end Oracle.Neg
