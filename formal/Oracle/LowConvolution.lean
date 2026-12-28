import Oracle.Observable
import Oracle.Projection

/-! Average right translates over the two free variables. Evaluation at
each fixed output commutes with the finite-dimensional Bochner integral. -/
namespace Oracle.Haar
noncomputable section
open MeasureTheory TopologicalSpace
variable {G : Type} [Group G] [TopologicalSpace G] [TopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

private theorem weightedOrbit {X I V : Type} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] (I → ℝ)) (hL : Function.Injective L)
    (R : X → V) (hR : ∀ i, Continuous fun x => L (R x) i)
    {a : X → ℝ} (ha : BM a) :
    ∃ q : V, ∀ i, L q i = ∫ x, a x * L (R x) i ∂ν := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)
  have hc : Continuous R :=
    he.isEmbedding.isInducing.continuous_iff.mpr (continuous_pi hR)
  have hb : Memℒp R ⊤ ν := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact Memℒp.of_bound hc.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ _))
  have hi : Integrable (a • R) ν := (ha.int _).smul_of_top_left hb
  refine ⟨∫ x, (a • R) x ∂ν, fun i => ?_⟩
  let ev : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj (φ := fun _ : I => ℝ) i).comp L)
  change ev (∫ x, (a • R) x ∂ν) = _
  rw [← ev.integral_comp_comm hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change ev (a x • R x) = _
  rw [_root_.map_smul]
  rfl

omit [μ.IsMulRightInvariant] [T2Space G] in
theorem lowClosed (P : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ P]
    (hc : ∀ a ∈ P, Continuous a)
    (hr : ∀ a ∈ P, ∀ y, (fun x => a (x*y)) ∈ P)
    {p g h : G → ℝ} (hp : p ∈ P) (hg : UnitObs g) (hh : UnitObs h) :
    (fun u => ∫ y, ∫ x, p x * g y * h (y⁻¹ * x⁻¹ * u) ∂μ ∂μ) ∈ P := by
  letI := l2core μ P hc
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := P)
  letI := InnerProductSpace.ofCore (l2core μ P hc)
  let a : G × G → ℝ := fun t => g t.1 * h t.2
  let b : G × G → G := fun t => (t.1 * t.2)⁻¹
  let R : G × G → P := fun t => ⟨fun u => p (u * b t), hr p hp (b t)⟩
  have ha : BM a := (hg.bm.comp measurable_fst).mul (hh.bm.comp measurable_snd)
  have cb : Continuous b := (continuous_fst.mul continuous_snd).inv

  obtain ⟨q,hq⟩ := weightedOrbit (μ.prod μ) P.subtype Subtype.val_injective R
    (fun u => (hc p hp).comp (continuous_const.mul cb)) ha
  suffices q.val = fun u => ∫ y, ∫ x, p x * g y * h (y⁻¹ * x⁻¹ * u) ∂μ ∂μ by
    rw [← this]
    exact q.property
  funext u
  have hi : BM (fun t => a t * p (u * b t)) :=
    ha.mul (bmCont ((hc p hp).comp (continuous_const.mul cb)))
  refine (hq u).trans ((integral_prod _ (hi.int (μ.prod μ))).trans ?_)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  let F : G → ℝ := fun x => p x * g y * h (y⁻¹ * x⁻¹ * u)
  change (∫ z, g y * h z * p (u * (y * z)⁻¹) ∂μ) = ∫ x, F x ∂μ
  rw [← integral_mul_left_eq_self F u,
    ← integral_inv_eq_self (fun x => F (u * x)) μ,
    ← integral_mul_left_eq_self (fun x => F (u * x⁻¹)) y]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [F, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  ring

end
end Oracle.Haar
