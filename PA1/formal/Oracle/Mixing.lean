import Oracle.Convolution
import Oracle.LowConvolution
import Oracle.Orbits

/-! A pointwise form of three-factor mixing, for the real Borel observables
used in the Boolean transfer. The sole representation-theoretic input is
a dimension lower bound. No uniform convergence of the Borel factors is used. -/
namespace Oracle.Haar
noncomputable section
open MeasureTheory MeasureTheory.Measure

variable {G : Type} [Group G] [TopologicalSpace G] [TopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.WeaklyRegular]
  {P : Submodule ℝ (G → ℝ)} {f g h : G → ℝ} {D ε : ℝ}

structure LowSpace (P : Submodule ℝ (G → ℝ)) : Prop where
  toStable : Stable P
  one : 1 ∈ P
  sep : Set.SeparatesPoints (P : Set (G → ℝ))

/-- The lower projection is fixed before the output point or accuracy is chosen. -/
theorem mixing (hp : LowSpace P) (hd : 0 < D) (gap : DimensionGap μ P D)
    (he : 0 < ε) (hde : 1 ≤ D * ε^2)
    (hf : UnitObs f) (hg : UnitObs g) (hh : UnitObs h) :
    ∃ Q ∈ P, ∀ u, |triple μ f g h u - Q u| ≤ ε := by
  letI := hp.toStable.fd
  obtain ⟨p,hp',mom,_,_⟩ := fit μ P hp.toStable.cont f hf.meas hf.bd
  refine ⟨triple μ p g h, lowClosed μ P hp.toStable.cont hp.toStable.right hp' hg hh, fun u => ?_⟩
  apply le_of_forall_pos_le_add
  intro r hr
  obtain ⟨T,ht,le,a,ha,da⟩ := finiteApprox μ hp.toStable hp.one hp.sep hf hr
  letI := ht.fd
  obtain ⟨b,hb,mt,nb,best⟩ := fit μ T ht.cont f hf.meas hf.bd
  have H := highStable μ P ht hp.toStable
  let W := high μ P ht hp.toStable
  have orth : Away μ P W := fun _ h => h.2
  have hv : b-p ∈ W := by
    refine ⟨T.sub_mem hb (le hp'), fun c hc => ?_⟩
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (ci μ ((ht.cont _ hb).mul (hp.toStable.cont _ hc)))
      (ci μ ((hp.toStable.cont _ hp').mul (hp.toStable.cont _ hc))), ← mt _ (le hc), ← mom _ hc, sub_self]
  have cp := hp.toStable.cont _ hp'
  have cv := H.cont _ hv
  have nv : (∫ x, ((b-p) x)^2 ∂μ) ≤ 1 := by
    have eq (x) : (b x)^2 = ((b-p) x)^2 + (p x)^2 + 2 * ((b-p) x * p x) := by
      simp only [Pi.sub_apply]
      ring
    simp_rw [eq] at nb
    rw [integral_add (ci μ ((cv.pow 2).add (cp.pow 2)))
      ((ci μ (cv.mul cp)).const_mul 2), integral_add (ci μ (cv.pow 2)) (ci μ (cp.pow 2)),
      scaleAv, orth _ hv _ hp', mul_zero, add_zero] at nb
    exact (le_add_of_nonneg_right (integral_nonneg (μ := μ)
      (f := fun x => (p x)^2) fun _ => sq_nonneg _)).trans nb
  have hv' := highBound μ hd gap H orth hv nv hg hh he hde u
  have rem := remainder μ (hf.bm.sub (bmCont (ht.cont _ hb))) hg hh hr
    ((best a ha).trans da) u
  rw [triple_sub μ (bmCont (ht.cont _ hb)) (bmCont cp) hg.bm hh.bm] at hv'
  change |triple μ (f-b) g h u| ≤ r at rem
  rw [triple_sub μ hf.bm (bmCont (ht.cont _ hb)) hg.bm hh.bm] at rem
  apply le_trans (abs_sub_le _ (triple μ b g h u) _)
  rw [add_comm]
  exact add_le_add hv' rem

end
end Oracle.Haar
