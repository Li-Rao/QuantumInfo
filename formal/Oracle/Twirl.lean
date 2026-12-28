import Oracle.Local
import Oracle.Schur
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Haar averaging on the two local unitary groups. -/
namespace Oracle.Neg
noncomputable section

open MeasureTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {D r : ℕ}

abbrev LocalGroup (D : ℕ) := U D × U D

scoped instance unitaryCompact : CompactSpace (U D) := by
  letI : ProperSpace (Matrix (Fin D) (Fin D) ℂ) := FiniteDimensional.proper ℂ _
  have hclosed : IsClosed {A : Matrix (Fin D) (Fin D) ℂ | A ∈ U D} := by
    simp only [U, Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix (Fin D) (Fin D) ℂ) 1).of_isClosed_subset hclosed
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary hA

scoped instance unitaryTopGroup : TopologicalGroup (U D) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.star

scoped instance localMeasurable : MeasurableSpace (LocalGroup D) := borel _
scoped instance localBorel : BorelSpace (LocalGroup D) := ⟨rfl⟩

/-- Normalized right Haar measure on the product group. -/
def localHaar (D : ℕ) : Measure (LocalGroup D) := (Measure.haarMeasure ⊤).inv

instance : (localHaar D).IsMulRightInvariant := by
  unfold localHaar
  infer_instance

instance : IsProbabilityMeasure (localHaar D) where
  measure_univ := by
    rw [localHaar, Measure.inv_apply]
    exact Measure.haarMeasure_self (K₀ := ⊤)

theorem ambientTensor_mul (r : ℕ) (A B : ProjectorMatrix D) :
    ambientTensor r (A * B) = ambientTensor r A * ambientTensor r B := by
  ext x y
  simp only [ambientTensor, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin D) (Fin D) (Fin r)) _ _
    (fun _ => rfl)

/-- The tensor representation with all Alice wires placed before Bob's. -/
def joint (r : ℕ) : LocalGroup D →* PairedMatrix r D where
  toFun g := paired r g.1 g.2
  map_one' := paired_one r D
  map_mul' g h := paired_mul r g.1 g.2 h.1 h.2

theorem joint_cont (r D : ℕ) : Continuous (joint r (D := D)) := by
  have hc : Continuous (fun V : U D => V.val) := continuous_subtype_val
  apply continuous_matrix
  intro x y
  exact (continuous_finset_prod Finset.univ fun i _ =>
    ((hc.comp continuous_fst).matrix_elem (x.1 i) (y.1 i))).mul
    (continuous_finset_prod Finset.univ fun i _ =>
      ((hc.comp continuous_snd).matrix_elem (x.2 i) (y.2 i)))

def moved (M : PairedMatrix r D) (g : LocalGroup D) : PairedMatrix r D :=
  joint r g⁻¹ * M * joint r g

theorem moved_cont (M : PairedMatrix r D) : Continuous (moved M) :=
  (((joint_cont r D).comp continuous_inv).mul continuous_const).mul (joint_cont r D)

theorem moved_shift (M : PairedMatrix r D) (g h : LocalGroup D) :
    moved M g * joint r h = joint r h * moved M (g * h) := by
  rw [moved, moved, mul_inv_rev, map_mul, map_mul]
  simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [map_mul, mul_assoc]

variable (μ : Measure (LocalGroup D)) [IsFiniteMeasure μ]

def twirl (M : PairedMatrix r D) : PairedMatrix r D := ∫ g, moved M g ∂μ

theorem moved_integrable (M : PairedMatrix r D) : Integrable (moved M) μ :=
  (moved_cont M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Right invariance of the measure implies that averaging the coefficient
matrix gives a simultaneous intertwiner for both local groups. -/
theorem twirl_commutes [μ.IsMulRightInvariant] (M : PairedMatrix r D) :
    CommutesLocal (twirl μ M) := by
  intro V W
  let h : LocalGroup D := (V,W)
  letI : CompleteSpace (PairedMatrix r D) := FiniteDimensional.complete ℂ _
  calc
    twirl μ M * joint r h = ∫ g, moved M g * joint r h ∂μ :=
      ((LinearMap.mulRight ℂ (joint r h)).toContinuousLinearMap.integral_comp_comm
        (moved_integrable μ M)).symm
    _ = ∫ g, joint r h * moved M (g * h) ∂μ := by simp_rw [moved_shift]
    _ = ∫ g, joint r h * moved M g ∂μ :=
      integral_mul_right_eq_self (fun g => joint r h * moved M g) h
    _ = joint r h * twirl μ M :=
      (LinearMap.mulLeft ℂ (joint r h)).toContinuousLinearMap.integral_comp_comm
        (moved_integrable μ M)

theorem twirl_trace (M N : PairedMatrix r D) :
    (∫ g, (moved M g * N).trace ∂μ) = (twirl μ M * N).trace := by
  letI : CompleteSpace (PairedMatrix r D) := FiniteDimensional.complete ℂ _
  exact ((Matrix.traceLinearMap _ ℂ ℂ).comp (LinearMap.mulRight ℂ N)).toContinuousLinearMap.integral_comp_comm
    (moved_integrable μ M)

theorem tensor_local (r : ℕ) (g : LocalGroup D) :
    ambientTensor r (localMatrix g.1 g.2) = joint r g := by
  ext x y
  simp only [ambientTensor, localMatrix, Matrix.of_apply, Finset.prod_mul_distrib]
  rfl

theorem localMatrix_cont (D : ℕ) :
    Continuous (fun g : LocalGroup D => localMatrix g.1 g.2) := by
  have hc : Continuous (fun V : U D => V.val) := continuous_subtype_val
  apply continuous_matrix
  intro x y
  exact ((hc.comp continuous_fst).matrix_elem x.1 y.1).mul
    ((hc.comp continuous_snd).matrix_elem x.2 y.2)

theorem localConj_cont (P : ProjectorMatrix D) :
    Continuous (fun g : LocalGroup D => localConj g.1 g.2 P) :=
  ((localMatrix_cont D).mul continuous_const).mul ((localMatrix_cont D).comp continuous_inv)

theorem tensor_conjugate (r : ℕ) (g : LocalGroup D) (P : ProjectorMatrix D) :
    ambientTensor r (localConj g.1 g.2 P) =
      joint r g * ambientTensor r P * joint r g⁻¹ := by
  rw [localConj, ambientTensor_mul, ambientTensor_mul, tensor_local r g,
    ← tensor_local r g⁻¹]
  rfl

theorem trace_conjugate (M : PairedMatrix r D) (g : LocalGroup D) (P : ProjectorMatrix D) :
    (M * ambientTensor r (localConj g.1 g.2 P)).trace =
      (moved M g * ambientTensor r P).trace := by
  rw [tensor_conjugate, ← mul_assoc, Matrix.trace_mul_comm _ (joint r g⁻¹)]
  simp only [moved, mul_assoc]

/-- Average over a single fixed pair of local groups in ambient dimension D. -/
def avg (Q : ProjectorMatrix D → ℝ) (P : ProjectorMatrix D) : ℝ :=
  ∫ g : LocalGroup D, Q (localConj g.1 g.2 P) ∂localHaar D

variable {I : Type} [Fintype I] (s : I → ℕ) (M : ∀ i, PairedMatrix (s i) D)

def tensorTest (P : ProjectorMatrix D) : ℝ :=
  (∑ i, (M i * ambientTensor (s i) P).trace).re

theorem avg_tensorTest (P : ProjectorMatrix D) :
    avg (tensorTest s M) P =
      (∑ i, (twirl (localHaar D) (M i) * ambientTensor (s i) P).trace).re := by
  let F (i : I) (g : LocalGroup D) := (moved (M i) g * ambientTensor (s i) P).trace
  have h (i : I) : Integrable (F i) (localHaar D) :=
    ((moved_cont (M i)).mul (continuous_const (y := ambientTensor (s i) P))).matrix_trace
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [avg, tensorTest, trace_conjugate]
  change (∫ g, RCLike.re (∑ i, F i g) ∂localHaar D) = _
  rw [integral_re (integrable_finset_sum _ (fun i _ => h i)),
    integral_finset_sum _ (fun i _ => h i)]
  simp only [F, twirl_trace]
  rfl

/-- All terms use one ambient Haar measure, so the resulting coefficients
work simultaneously for every projector and every embedded dimension. -/
theorem tensorTest_span {ℓ : ℕ} (hs : ∀ i, s i ≤ ℓ) (hD : ℓ ≤ D) :
    TraceSpan D ℓ (avg (tensorTest s M)) := by
  choose c hc using fun i => schur ((hs i).trans hD)
    (twirl (localHaar D) (M i)) (twirl_commutes _ _)
  let J := Σ i : I, Equiv.Perm (Fin (s i)) × Equiv.Perm (Fin (s i))
  refine ⟨J, inferInstance, fun j => s j.1, fun j => j.2.1, fun j => j.2.2,
    fun j => c j.1 j.2, fun j => hs j.1, fun P => ?_⟩
  dsimp only [J]
  rw [avg_tensorTest, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  simp only [hc, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, ambientTrace]

end
end Oracle.Neg
