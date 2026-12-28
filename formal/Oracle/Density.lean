import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace Oracle.Haar

open MeasureTheory

variable {G : Type} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
  [T2Space G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] [μ.WeaklyRegular]

/-- Stone–Weierstrass density passes through the continuous map into real L². -/
theorem densityLp (S : Subalgebra ℝ C(G, ℝ)) (hS : S.SeparatesPoints) :
    Dense ((ContinuousMap.toLp 2 μ ℝ) '' (S : Set C(G, ℝ))) := by
  have h : Dense (S : Set C(G, ℝ)) :=
    fun p => ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints S hS p
  apply (ContinuousMap.toLp_denseRange ℝ μ ℝ (p := 2) (by simp)).dense_image _ h
  exact (ContinuousMap.toLp 2 μ ℝ).continuous

/-- A bounded real observable admits arbitrarily accurate mean-square
approximations in any point-separating real subalgebra. -/
theorem density (S : Subalgebra ℝ C(G, ℝ)) (hS : S.SeparatesPoints)
    (f : G → ℝ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ p ∈ S, (∫ x, (f x - p x)^2 ∂μ) ≤ δ^2 := by
  have hf₂ : Memℒp f 2 μ := Memℒp.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bf x)
  obtain ⟨_, hdist, p, hp, rfl⟩ :=
    Metric.dense_iff.mp (densityLp μ S hS) (hf₂.toLp f) δ hd
  refine ⟨p, hp, ?_⟩
  let g := hf₂.toLp f - ContinuousMap.toLp 2 μ ℝ p
  have hnorm : ‖g‖ < δ := by
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist
  have hg : (g : G → ℝ) =ᵐ[μ] fun x => f x - p x :=
    (Lp.coeFn_sub _ _).trans (hf₂.coeFn_toLp.sub (ContinuousMap.coeFn_toLp μ p))
  calc
    (∫ x, (f x - p x)^2 ∂μ) = ∫ x, (g x)^2 ∂μ := by
      exact integral_congr_ae (hg.symm.mono fun _ h => congrArg (· ^ 2) h)
    _ = ‖g‖^2 := by
      rw [Lp.norm_def, (Lp.memℒp g).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
        ← one_div, ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      exact (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (g x))).symm
    _ ≤ δ^2 := pow_le_pow_left₀ (norm_nonneg g) hnorm.le 2

end Oracle.Haar
