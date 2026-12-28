import Oracle.Observable
import Oracle.Twirl

/-! The normalized right Haar law used in the twirl agrees on all
bounded Borel tests with sampling the two local bases independently. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory

private theorem productAverage {K L : Type} [Group K] [Group L]
    [MeasurableSpace K] [MeasurableSpace L] [MeasurableMul₂ K] [MeasurableMul₂ L]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure L) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (j : K × K →* L) (hj : Measurable j) (surj : Function.Surjective j)
    (F : L → ℝ) (hf : BM F) :
    (∫ l, F l ∂ν) = ∫ a, ∫ b, F (j (a,b)) ∂μ ∂μ := by
  let c := fun p : K × K => fun l : L => F (l * j p)
  have hc : BM (Function.uncurry c) :=
    hf.comp (measurable_snd.mul (hj.comp measurable_fst))
  have g (p : K × K) : (∫ l, c p l ∂ν) = ∫ l, F l ∂ν :=
    integral_mul_right_eq_self F (j p)
  have f (l : L) : (∫ p, c p l ∂μ.prod μ) = ∫ a, ∫ b, F (j (a,b)) ∂μ ∂μ := by
    obtain ⟨⟨x,y⟩,rfl⟩ := surj l
    have H : BM (fun p => c p (j (x,y))) :=
      hc.comp (measurable_id.prod_mk measurable_const)
    rw [integral_prod _ (H.int _)]
    simp only [c, ← j.map_mul, Prod.mk_mul_mk]
    rw [← integral_mul_left_eq_self (μ := μ) (fun a => ∫ b, F (j (a,b)) ∂μ) x]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
      integral_mul_left_eq_self (μ := μ) (fun b => F (j (x*a,b))) y)
  have H := integral_integral_swap (μ := μ.prod μ) (ν := ν) (f := c) (hc.int _)
  simp only [g,f] at H
  simpa using H

section
variable {D : ℕ}

local instance unitaryBorels : MeasurableSpace (U D) := borel _
local instance : BorelSpace (U D) := ⟨rfl⟩
local instance : SecondCountableTopology (U D) := by
  letI : SecondCountableTopology (Matrix (Fin D) (Fin D) ℂ) := by
    change SecondCountableTopology (Fin D → Fin D → ℂ)
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology _

def singleHaar (D : ℕ) : Measure (U D) := Measure.haarMeasure ⊤

local instance : IsProbabilityMeasure (singleHaar D) where
  measure_univ := Measure.haarMeasure_self (K₀ := ⊤)

local instance : (singleHaar D).IsMulLeftInvariant := by
  unfold singleHaar
  infer_instance

private theorem onPair {K L : Type} [Group K] [Group L]
    [TopologicalSpace K] [TopologicalSpace L] [TopologicalGroup K] [TopologicalGroup L]
    [SecondCountableTopology K] [SecondCountableTopology L]
    [MeasurableSpace K] [MeasurableSpace L] [BorelSpace K] [BorelSpace L]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure L) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (j : K × K →* L) (hj : Continuous j) (surj : Function.Surjective j)
    (F : L → ℝ) (hf : BM F) :
    (∫ l, F l ∂ν) = ∫ a, ∫ b, F (j (a,b)) ∂μ ∂μ :=
  productAverage μ ν j hj.measurable surj F hf

theorem independentHaar (F : LocalGroup D → ℝ) (hf : BM F) :
    (∫ l, F l ∂localHaar D) =
      ∫ a, ∫ b, F (a,b) ∂singleHaar D ∂singleHaar D :=
  onPair (singleHaar D) (localHaar D) (MonoidHom.id _) continuous_id
    Function.surjective_id F hf

end
end
end Oracle.Neg
