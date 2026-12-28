import Oracle.Projection
import Oracle.Observable

/-! The representation-theoretic hypothesis speaks only about dimensions of
right-invariant spaces of ordinary continuous functions. -/
namespace Oracle.Haar
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]

structure Stable (W : Submodule ℝ (G → ℝ)) : Prop where
  fd : FiniteDimensional ℝ W
  cont : ∀ a ∈ W, Continuous a
  right : ∀ a ∈ W, ∀ y, (fun x => a (x*y)) ∈ W

variable [MeasurableSpace G] (μ : Measure G) (P : Submodule ℝ (G → ℝ))

def Away (W : Submodule ℝ (G → ℝ)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ P, (∫ x, a x * b x ∂μ) = 0

def DimensionGap (D : ℝ) : Prop :=
  ∀ W : Submodule ℝ (G → ℝ), Stable W → Away μ P W → W ≠ ⊥ →
    D ≤ (Module.finrank ℝ W : ℝ)

variable [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  {W : Submodule ℝ (G → ℝ)}

def high {T : Submodule ℝ (G → ℝ)} (ht : Stable T) (hp : Stable P) :
    Submodule ℝ (G → ℝ) where
  carrier := {a | a ∈ T ∧ ∀ b ∈ P, (∫ x, a x * b x ∂μ) = 0}
  zero_mem' := ⟨T.zero_mem, fun _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    refine ⟨T.add_mem ha hb, fun c hc => ?_⟩
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (ci μ ((ht.cont _ ha).mul (hp.cont _ hc)))
      (ci μ ((ht.cont _ hb).mul (hp.cont _ hc))), h _ hc, k _ hc, add_zero]
  smul_mem' := by
    rintro r a ⟨ha,h⟩
    refine ⟨T.smul_mem r ha, fun c hc => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [scaleAv, h _ hc, mul_zero]

variable [TopologicalGroup G] [μ.IsMulRightInvariant]

theorem highStable {T : Submodule ℝ (G → ℝ)} (ht : Stable T) (hp : Stable P) :
    Stable (high μ P ht hp) := by
  haveI := ht.fd
  have hle : high μ P ht hp ≤ T := fun _ h => h.1
  refine ⟨FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle), fun _ h => ht.cont _ h.1, ?_⟩
  intro a ha y
  refine ⟨ht.right _ ha.1 y, ?_⟩
  intro b hb
  have h := ha.2 _ (hp.right _ hb y⁻¹)
  rw [← integral_mul_right_eq_self (μ := μ) (fun x => a x * b (x*y⁻¹)) y] at h
  simpa only [mul_inv_cancel_right] using h

omit [MeasurableSpace G] [Group G] [CompactSpace G] [TopologicalGroup G] [BorelSpace G] in
theorem orbitContinuous {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] (G → ℝ)) (hL : Function.Injective L)
    (r : G → V) (hc : ∀ i, Continuous fun g => L (r g) i) : Continuous r := by
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)
  exact he.isEmbedding.isInducing.continuous_iff.mpr (continuous_pi hc)

variable [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]

/-- Matrix coefficient estimate for the actual translations of functions.
Averaging against any bounded Borel test h gives a coefficient with the
same estimate since its projection has norm at most one. -/
theorem translated {D : ℝ} (hd : 0 < D) (gap : DimensionGap μ P D)
    (hw : Stable W) (ho : Away μ P W) {v h : G → ℝ}
    (hv : v ∈ W) (nv : (∫ x, v x ^ 2 ∂μ) ≤ 1) (hh : UnitObs h) :
    D * (∫ y, (∫ z, h z * v (z*y) ∂μ)^2 ∂μ) ≤ 1 := by
  letI := hw.fd
  obtain ⟨p,hp,mom,np,_⟩ := fit μ W hw.cont h hh.meas hh.bd
  letI := l2core μ W hw.cont
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := W)
  letI := InnerProductSpace.ofCore (l2core μ W hw.cont)
  have pair (a b : W) : ⟪a,b⟫ = ∫ x, a.val x * b.val x ∂μ := rfl
  have norm (a : W) : ‖a‖^2 = ∫ x, a.val x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, pair]
    simp only [sq]
  let R (y : G) : W →ₗᵢ[ℝ] W := {
    toFun := fun a => ⟨fun x => a.val (x*y), hw.right _ a.property y⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := by
      intro a
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm, norm]
      exact integral_mul_right_eq_self (μ := μ) (fun x => a.val x ^ 2) y
  }
  let ρ : Action G W := {
    R := R
    mul := fun g k a => Subtype.ext (funext fun x => congrArg a.val (mul_assoc x g k).symm)
    cont := by
      intro a
      apply orbitContinuous W.subtype Subtype.val_injective
      intro i
      exact (hw.cont _ a.property).comp (continuous_const.mul continuous_id)
  }
  have gx : ρ.Gap D := by
    intro F hn hi
    rw [← Submodule.finrank_map_subtype_eq W F]
    apply gap
    · refine ⟨inferInstance, ?_, ?_⟩
      · rintro _ ⟨a,_,rfl⟩
        exact hw.cont _ a.property
      · rintro _ ⟨a,ha,rfl⟩ y
        exact ⟨ρ.R y a, hi y a ha, rfl⟩
    · rintro _ ⟨a,_,rfl⟩
      exact ho _ a.property
    · intro he
      apply hn
      apply eq_bot_iff.mpr
      intro a ha
      have hmem : a.val ∈ F.map W.subtype := ⟨a,ha,rfl⟩
      rw [he] at hmem
      exact Subtype.ext (show a.val = 0 from hmem)
  let a : W := ⟨v,hv⟩
  let b : W := ⟨p,hp⟩
  have na : ‖a‖ ≤ 1 := by
    have hh1 : ‖a‖^2 ≤ 1 := (norm a).le.trans nv
    nlinarith
  have hb : ‖b‖^2 ≤ 1 := (norm b).le.trans np
  have eq (y : G) : (∫ z, h z * v (z*y) ∂μ) = ⟪ρ.R y a,b⟫ := by
    rw [real_inner_comm, pair]
    exact mom _ (hw.right _ hv y)
  simp_rw [eq]
  exact (energy μ ρ a hd gx na b).trans hb

end
end Oracle.Haar
