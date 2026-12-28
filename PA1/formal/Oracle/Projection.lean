import Oracle.Covariance

namespace Oracle.Haar
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

variable {G : Type} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Full support makes the integral pairing positive definite on continuous
functions, without passing to almost-everywhere equivalence classes. -/
def l2core (W : Submodule ℝ (G → ℝ)) (hc : ∀ a ∈ W, Continuous a) :
    InnerProductSpace.Core ℝ W where
  inner a b := ∫ x, a.val x * b.val x ∂μ
  conj_symm a b := by
    change (∫ x, b.val x * a.val x ∂μ) = ∫ x, a.val x * b.val x ∂μ
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  nonneg_re a := integral_nonneg fun _ => mul_self_nonneg _
  add_left a b c := by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (ci μ ((hc _ a.property).mul (hc _ c.property)))
      (ci μ ((hc _ b.property).mul (hc _ c.property)))
  smul_left a b r := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_mul_left r _
  definite a h := by
    apply Subtype.ext
    funext x
    change a.val x = 0
    by_contra hx
    have hcont := (hc _ a.property).mul (hc _ a.property)
    exact (integral_pos_of_integrable_nonneg_nonzero (x := x) hcont (ci μ hcont)
      (fun _ => mul_self_nonneg _) (mul_ne_zero hx hx)).ne' h

private theorem represent {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] ℝ) :
    ∃ p : V, ∀ a : V, L a = ⟪p, a⟫ := by
  let b := stdOrthonormalBasis ℝ V
  refine ⟨∑ i, L (b i) • b i, fun a => ?_⟩
  have h := congrArg L (b.sum_repr' a)
  simp only [map_sum, _root_.map_smul, smul_eq_mul] at h
  rw [← h, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_comm]

omit [μ.IsOpenPosMeasure] in
private theorem errorExpand (f a : G → ℝ) (hf : Integrable (fun x => f x ^ 2) μ)
    (ha : Continuous a) (hfa : Integrable (fun x => f x * a x) μ) :
    (∫ x, (f x - a x)^2 ∂μ) =
      (∫ x, f x^2 ∂μ) - 2 * (∫ x, f x * a x ∂μ) + (∫ x, a x^2 ∂μ) := by
  simp_rw [sub_sq, mul_assoc]
  have hdiff : Integrable (fun x => f x ^ 2 - 2 * (f x * a x)) μ := hf.sub (hfa.const_mul 2)
  rw [integral_add hdiff (ci μ (ha.pow 2)),
    integral_sub hf (hfa.const_mul 2), integral_mul_left]

/-- Orthogonal projection onto a finite-dimensional family of continuous
functions preserves all its moments and minimizes mean-square error. -/
theorem fit (W : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ W]
    (hc : ∀ a ∈ W, Continuous a) (f : G → ℝ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    ∃ p ∈ W, (∀ a ∈ W, (∫ x, f x * a x ∂μ) = ∫ x, p x * a x ∂μ) ∧
      (∫ x, (p x)^2 ∂μ) ≤ 1 ∧ ∀ a ∈ W,
      (∫ x, (f x - p x)^2 ∂μ) ≤ ∫ x, (f x - a x)^2 ∂μ := by
  letI := l2core μ W hc
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := W)
  letI := InnerProductSpace.ofCore (l2core μ W hc)
  have hb (x : G) : ‖f x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using bf x
  have hfa (a : G → ℝ) (ha : a ∈ W) : Integrable (fun x => f x * a x) μ :=
    (ci μ (hc _ ha)).bdd_mul hf.aestronglyMeasurable ⟨1, hb⟩
  let L : W →ₗ[ℝ] ℝ := {
    toFun := fun a => ∫ x, f x * a.val x ∂μ
    map_add' := fun a b => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add (hfa _ a.property) (hfa _ b.property)
    map_smul' := fun c a => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_left_comm (f _) c]
      exact integral_mul_left c _
  }
  obtain ⟨p, hp⟩ := represent L
  have mom (a : G → ℝ) (ha : a ∈ W) :
      (∫ x, f x * a x ∂μ) = ∫ x, p.val x * a x ∂μ := hp ⟨a, ha⟩
  have hf₂ : Memℒp f 2 μ := Memℒp.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hb)
  have cp := hc _ p.property
  have err : (∫ x, (f x - p.val x)^2 ∂μ) =
      (∫ x, f x^2 ∂μ) - (∫ x, p.val x^2 ∂μ) := by
    rw [errorExpand μ f _ hf₂.integrable_sq cp (hfa _ p.property), mom _ p.property]
    simp only [← sq]
    ring
  refine ⟨p.val, p.property, mom, ?_, ?_⟩
  · have hpos : 0 ≤ ∫ x, (f x - p.val x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [err] at hpos
    apply (sub_nonneg.mp hpos).trans
    have h1 : (∫ _ : G, (1 : ℝ) ∂μ) = 1 := by simp
    refine le_trans ?_ h1.le
    apply integral_mono hf₂.integrable_sq (integrable_const _)
    intro x
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2
  · intro a ha
    have hpos : 0 ≤ ∫ x, (p.val x - a x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [errorExpand μ p.val a (ci μ (cp.pow 2)) (hc _ ha) (ci μ (cp.mul (hc _ ha)))] at hpos
    rw [err, errorExpand μ f a hf₂.integrable_sq (hc _ ha) (hfa _ ha), mom a ha]
    linarith only [hpos]

end
end Oracle.Haar
