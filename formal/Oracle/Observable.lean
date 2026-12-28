import Oracle.Covariance
import Mathlib.MeasureTheory.Integral.Prod

namespace Oracle.Haar
noncomputable section
open MeasureTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f g : X → ℝ} (μ : Measure X) [IsProbabilityMeasure μ]

structure BM (f : X → ℝ) : Prop where
  meas : Measurable f
  bd : ∃ c : ℝ, ∀ x, |f x| ≤ c

structure UnitObs (f : X → ℝ) : Prop where
  meas : Measurable f
  bd : ∀ x, |f x| ≤ 1

theorem UnitObs.bm (hf : UnitObs f) : BM f := ⟨hf.meas, 1, hf.bd⟩
theorem UnitObs.comp (hf : UnitObs f) {p : Y → X} (hp : Measurable p) :
    UnitObs (fun y => f (p y)) := ⟨hf.meas.comp hp, fun _ => hf.bd _⟩
theorem BM.comp (hf : BM f) {p : Y → X} (hp : Measurable p) :
    BM (fun y => f (p y)) := by
  obtain ⟨c,h⟩ := hf.bd
  exact ⟨hf.meas.comp hp, c, fun _ => h _⟩
theorem BM.const (a : ℝ) : BM (fun _ : X => a) := ⟨measurable_const, |a|, fun _ => le_rfl⟩
theorem BM.mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨c,hc⟩ := hf.bd
  obtain ⟨d,hd⟩ := hg.bd
  refine ⟨hf.meas.mul hg.meas, c*d, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x) (hd x) (abs_nonneg _) ((abs_nonneg _).trans (hc x))
theorem BM.sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  obtain ⟨c,hc⟩ := hf.bd
  obtain ⟨d,hd⟩ := hg.bd
  exact ⟨hf.meas.sub hg.meas, c+d, fun x => (abs_sub _ _).trans (add_le_add (hc x) (hd x))⟩
theorem BM.sq (hf : BM f) : BM (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf
theorem BM.abs (hf : BM f) : BM (fun x => |f x|) := by
  obtain ⟨c,hc⟩ := hf.bd
  exact ⟨continuous_abs.measurable.comp hf.meas, c, fun x => by simpa using hc x⟩
theorem bmCont [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    (hf : Continuous f) : BM f := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, c, fun x => by simpa only [Real.norm_eq_abs] using hc x (Set.mem_univ _)⟩

theorem BM.int (hf : BM f) : Integrable f μ := by
  obtain ⟨c,hc⟩ := hf.bd
  exact (integrable_const c).mono' hf.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc x)

omit [IsProbabilityMeasure μ] in
theorem absAv (f : X → ℝ) : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f

theorem avLe {c : ℝ} (h : ∀ x, |f x| ≤ c) : |∫ x, f x ∂μ| ≤ c := by
  apply (absAv μ _).trans
  have H := integral_mono_of_nonneg (μ := μ) (f := fun x => |f x|)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const c)
    (Filter.Eventually.of_forall h)
  simpa using H

theorem BM.av {F : Y → X → ℝ} (h : BM (Function.uncurry F)) :
    BM (fun y => ∫ x, F y x ∂μ) := by
  obtain ⟨c,hc⟩ := h.bd
  exact ⟨(h.meas.stronglyMeasurable.integral_prod_right).measurable,
    c, fun y => avLe μ fun x => hc (y,x)⟩

omit [IsProbabilityMeasure μ] in
theorem scaleAv (c : ℝ) (f : X → ℝ) :
    (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ := integral_smul c f

theorem l1 {r : ℝ} (hr : 0 < r) (hf : BM f)
    (h : (∫ x, f x ^ 2 ∂μ) ≤ r^2) : (∫ x, |f x| ∂μ) ≤ r := by
  have H := integral_mono (μ := μ) (f := fun x => 2*r*|f x|)
    (((BM.const _).mul hf.abs).int μ) ((hf.sq.int μ).add (integrable_const (r^2)))
    (fun x => by
      change 2*r*|f x| ≤ f x ^ 2 + r^2
      nlinarith [sq_abs (f x), sq_nonneg (|f x| - r)])
  simp only [Pi.add_apply] at H
  rw [scaleAv, integral_add (hf.sq.int μ) (integrable_const (r^2))] at H
  simp at H
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * r)
  nlinarith

theorem weightedLe (hf : BM f) (hg : UnitObs g) :
    |∫ x, g x * f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  apply (absAv μ _).trans
  apply integral_mono ((hg.bm.mul hf).abs.int μ) (hf.abs.int μ)
  intro x
  simp only [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg.bd x)

end
end Oracle.Haar
