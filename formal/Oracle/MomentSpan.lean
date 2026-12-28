import Oracle.ToricDensity

/-! No classification of torus representations is assumed. The moment map
from continuous functions is onto and sends a dense span to weight vectors. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory Finset
open scoped RealInnerProductSpace

variable {D : ℕ} {W : Submodule ℝ (G D → ℝ)} (hw : Stable W)

theorem moment_surjective : Function.Surjective (moment hw) := by
  letI := hw.fd
  letI := l2core (haar D) W hw.cont
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := W)
  letI := InnerProductSpace.ofCore (l2core (haar D) W hw.cont)
  let b := stdOrthonormalBasis ℝ W
  let p (i) : C(G D,ℂ) := ⟨fun x => ((b i).val x : ℂ),
    Complex.continuous_ofReal.comp (hw.cont _ (b i).property)⟩
  have he (i) (a : W) : moment hw (p i) a = (⟪b i,a⟫ : ℂ) := by
    change (∫ x, ((b i).val x : ℂ) * (a.val x : ℂ) ∂haar D) =
      ((∫ x, (b i).val x * a.val x ∂haar D : ℝ) : ℂ)
    simp only [← Complex.ofReal_mul]
    exact integral_ofReal
  intro L
  refine ⟨∑ i, L (b i) • p i, ?_⟩
  apply LinearMap.ext
  intro a
  have h := congrArg L (b.sum_repr' a)
  simp only [map_sum, _root_.map_smul,Complex.real_smul] at h
  simp only [map_sum, _root_.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he,
    smul_eq_mul]
  exact (sum_congr rfl fun i _ => mul_comm _ _).trans h

theorem moment_cont (a : W) : Continuous (fun q => moment hw q a) := by
  let L : C(G D,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun q => moment hw q a
    map_add' := fun p q => by dsimp only; rw [map_add,LinearMap.add_apply]
    map_smul' := fun r p => by dsimp only; rw [_root_.map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hw.cont _ a.property).continuousOn
  have bound (q : C(G D,ℂ)) : ‖L q‖ ≤ C * ‖q‖ := by
    have H (x : G D) : ‖q x * (a.val x : ℂ)‖ ≤ C * ‖q‖ := by
      rw [norm_mul,Complex.norm_real,mul_comm]
      exact mul_le_mul (hC x (Set.mem_univ _)) (q.norm_coe_le_norm x)
        (norm_nonneg _) ((norm_nonneg _).trans (hC x (Set.mem_univ _)))
    have HH := norm_integral_le_of_norm_le_const (μ := haar D)
      (f := fun x => q x * (a.val x : ℂ)) (Filter.Eventually.of_forall H)
    simpa using HH
  exact (L.mkContinuous C bound).continuous

theorem weight_span :
    Submodule.span ℂ {v | ∃ w, Weight (contragredient hw) w v} = ⊤ := by
  letI := hw.fd
  let S := Submodule.span ℂ {v | ∃ w, Weight (contragredient hw) w v}
  have sub : ∀ q ∈ harmonics D, moment hw q ∈ S := by
    intro q hq
    refine Submodule.span_induction (p := fun p _ => moment hw p ∈ S) ?_
      (by simp [S]) (fun x y _ _ h k => by simpa only [map_add] using S.add_mem h k)
      (fun r x _ h => by simpa only [_root_.map_smul] using S.smul_mem r h) hq
    rintro p ⟨w,hp⟩
    exact Submodule.subset_span ⟨w, moment_weight hw hp⟩
  let b := Module.finBasis ℝ W
  let e : (Fin (Module.finrank ℝ W) → ℂ) ≃ₗ[ℂ] Tests W := b.constr ℂ
  have cont : Continuous (fun q => e.symm (moment hw q)) := by
    have he (L : Tests W) : e.symm L = fun i => L (b i) := by
      apply e.symm_apply_eq.mpr
      exact (b.constr_self ℂ L).symm
    simp_rw [he]
    exact continuous_pi fun i => moment_cont hw (b i)
  have hc := (S.map e.symm.toLinearMap).closed_of_finiteDimensional.preimage cont
  apply eq_top_iff.mpr
  intro L _
  obtain ⟨q,rfl⟩ := moment_surjective hw L
  have inc : (harmonics D : Set C(G D,ℂ)) ⊆
      (fun p => e.symm (moment hw p)) ⁻¹' (S.map e.symm.toLinearMap : Set _) :=
    fun p hp => ⟨_,sub p hp,rfl⟩
  obtain ⟨a,ha,he⟩ := closure_minimal inc hc (harmonics_dense D q)
  exact (e.symm.injective he) ▸ ha

end
end Oracle.Neg
