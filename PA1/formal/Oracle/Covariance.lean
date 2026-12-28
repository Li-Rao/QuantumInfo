import Oracle.Spectral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The covariance operator of an orbit under Haar measure. -/
namespace Oracle.Haar
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset
open scoped RealInnerProductSpace InnerProductSpace

variable {G V : Type} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

theorem ci {E : Type} [NormedAddCommGroup E] {f : G → E} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure Action (G V : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  R : G → V →ₗᵢ[ℝ] V
  mul : ∀ g h v, R (g*h) v = R g (R h v)
  cont : ∀ v, Continuous (fun g => R g v)

def Action.Gap (ρ : Action G V) (D : ℝ) : Prop :=
  ∀ F : Submodule ℝ V, F ≠ ⊥ → (∀ g x, x ∈ F → ρ.R g x ∈ F) →
    D ≤ (Module.finrank ℝ F : ℝ)

variable (ρ : Action G V) (v : V)

def cov : V →ₗ[ℝ] V where
  toFun x := ∫ g, ⟪ρ.R g v, x⟫ • ρ.R g v ∂μ
  map_add' x y := by
    simp only [inner_add_right, add_smul]
    exact integral_add (ci μ (((ρ.cont v).inner continuous_const).smul (ρ.cont v)))
      (ci μ (((ρ.cont v).inner continuous_const).smul (ρ.cont v)))
  map_smul' c x := by
    simp only [real_inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul _ _

theorem cov_pair (x y : V) :
    ⟪cov μ ρ v x, y⟫ = ∫ g, ⟪ρ.R g v, x⟫ * ⟪ρ.R g v, y⟫ ∂μ := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  change ⟪∫ g, ⟪ρ.R g v, x⟫ • ρ.R g v ∂μ, y⟫ = _
  rw [real_inner_comm, ← integral_inner
    (ci μ (((ρ.cont v).inner (continuous_const (y := x))).smul (ρ.cont v)))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
    simp only [real_inner_smul_right, real_inner_comm y (ρ.R g v)])

theorem cov_symm : (cov μ ρ v).IsSymmetric := by
  intro x y
  rw [real_inner_comm _ x, cov_pair, cov_pair]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem cov_comm [MeasurableMul G] [μ.IsMulLeftInvariant] (h : G) (x : V) :
    cov μ ρ v (ρ.R h x) = ρ.R h (cov μ ρ v x) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  change (∫ g, ⟪ρ.R g v, ρ.R h x⟫ • ρ.R g v ∂μ) =
    ρ.R h (∫ g, ⟪ρ.R g v, x⟫ • ρ.R g v ∂μ)
  rw [← integral_mul_left_eq_self (μ := μ)
    (fun g => ⟪ρ.R g v, ρ.R h x⟫ • ρ.R g v) h,
    ← (ρ.R h).integral_comp_comm]
  simp only [ρ.mul, LinearIsometry.inner_map_map, _root_.map_smul]

theorem cov_budget (hv : ‖v‖ ≤ 1) (F : Submodule ℝ V)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F) :
    ∑ i, ⟪cov μ ρ v (b i : V), (b i : V)⟫ ≤ 1 := by
  let u := fun i => (b i : V)
  let a := fun i g => ⟪ρ.R g v, u i⟫ * ⟪ρ.R g v, u i⟫
  have ha (i) : Integrable (a i) μ := ci μ
    (((ρ.cont v).inner continuous_const).mul ((ρ.cont v).inner continuous_const))
  simp only [cov_pair]
  rw [← integral_finset_sum (f := a) univ (fun i _ => ha i)]
  have he : (∫ _ : G, (1 : ℝ) ∂μ) = 1 := by simp
  refine le_trans ?_ he.le
  apply integral_mono (integrable_finset_sum _ (fun i _ => ha i)) (integrable_const _)
  intro g
  have ho : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry F.subtypeₗᵢ
  have h := ho.sum_inner_products_le (s := univ) (ρ.R g v)
  simp only [Real.norm_eq_abs, sq_abs, real_inner_comm (ρ.R g v) _,
    LinearIsometry.norm_map] at h
  simp only [a, ← sq]
  have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  exact h.trans h1

/-- An orbit coefficient has small mean square in the high subspace. -/
theorem energy [MeasurableMul G] [μ.IsMulLeftInvariant] {D : ℝ} (hd : 0 < D) (gap : ρ.Gap D)
    (hv : ‖v‖ ≤ 1) (w : V) :
    D * (∫ g, ⟪ρ.R g v, w⟫ ^ 2 ∂μ) ≤ ‖w‖ ^ 2 := by
  have h := Oracle.spectralBound (fun g x => ρ.R g x) gap (cov μ ρ v)
    (cov_symm μ ρ v) (cov_comm μ ρ v) (fun g c x => _root_.map_smul (ρ.R g) c x)
    (cov_budget μ ρ v hv) hd w
  simpa only [cov_pair, sq] using h

end
end Oracle.Haar
