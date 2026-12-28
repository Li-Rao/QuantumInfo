import Oracle.Translations

namespace Oracle.Haar
noncomputable section
open MeasureTheory MeasureTheory.Measure

variable {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G)
  {f g h : G → ℝ}

def coeff (f h : G → ℝ) (u y : G) :=
  ∫ x, h (y⁻¹ * x⁻¹ * u) * f x ∂μ

def triple (f g h : G → ℝ) (u : G) :=
  ∫ y, ∫ x, f x * g y * h (y⁻¹ * x⁻¹ * u) ∂μ ∂μ

theorem triple_eq (f g h : G → ℝ) (u : G) :
    triple μ f g h u = ∫ y, g y * coeff μ f h u y ∂μ := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [coeff, ← scaleAv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

variable [IsProbabilityMeasure μ] [MeasurableMul₂ G] [MeasurableInv G]

theorem coeffBM (hf : BM f) (hh : BM h) (u : G) : BM (coeff μ f h u) := by
  apply BM.av
  exact (hh.comp ((measurable_fst.inv.mul measurable_snd.inv).mul measurable_const)).mul
    (hf.comp measurable_snd)

theorem triple_sub {p : G → ℝ} (hf : BM f) (hp : BM p)
    (hg : BM g) (hh : BM h) (u : G) :
    triple μ (f - p) g h u = triple μ f g h u - triple μ p g h u := by
  have E (y : G) : coeff μ (f-p) h u y = coeff μ f h u y - coeff μ p h u y := by
    have H := hh.comp (show Measurable (fun x : G => y⁻¹ * x⁻¹ * u) from
      (measurable_const.mul measurable_inv).mul measurable_const)
    simp only [coeff, Pi.sub_apply, mul_sub]
    exact integral_sub ((H.mul hf).int μ) ((H.mul hp).int μ)
  simp only [triple_eq, E, mul_sub]
  exact integral_sub ((hg.mul (coeffBM μ hf hh u)).int μ)
    ((hg.mul (coeffBM μ hp hh u)).int μ)

theorem remainder (hf : BM f) (hg : UnitObs g) (hh : UnitObs h) {r : ℝ} (hr : 0 < r)
    (he : (∫ x, f x ^ 2 ∂μ) ≤ r^2) (u : G) : |triple μ f g h u| ≤ r := by
  rw [triple_eq]
  apply avLe
  intro y
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hg.bd y)).trans
  exact (weightedLe μ hf (hh.comp
    (show Measurable (fun x : G => y⁻¹ * x⁻¹ * u) from
      (measurable_const.mul measurable_inv).mul measurable_const))).trans (l1 μ hr hf he)

variable [μ.IsMulRightInvariant]

omit [IsProbabilityMeasure μ] [MeasurableInv G] in
theorem changeXY (v h : G → ℝ) (u y : G) :
    coeff μ v h u y = ∫ z, h (z⁻¹ * u) * v (z*y⁻¹) ∂μ := by
  rw [← integral_mul_right_eq_self (μ := μ) (fun z => h (z⁻¹ * u) * v (z*y⁻¹)) y]
  simp only [coeff, mul_inv_rev, mul_inv_cancel_right]

section High
variable [TopologicalSpace G] [TopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

theorem highBound {P W : Submodule ℝ (G → ℝ)} {D ε : ℝ} (hd : 0 < D)
    (gap : DimensionGap μ P D) (hw : Stable W) (ho : Away μ P W)
    (hf : f ∈ W) (nf : (∫ x, f x ^ 2 ∂μ) ≤ 1) (hg : UnitObs g) (hh : UnitObs h)
    (he : 0 < ε) (hde : 1 ≤ D * ε^2) (u : G) : |triple μ f g h u| ≤ ε := by
  let k := fun z : G => h (z⁻¹ * u)
  have hk : UnitObs k := hh.comp (measurable_inv.mul measurable_const)
  have hf' := bmCont (hw.cont _ hf)
  rw [triple_eq]
  have C := coeffBM μ hf' hh.bm u
  apply (weightedLe μ C hg).trans
  apply l1 μ he C
  apply le_of_mul_le_mul_left _ hd
  apply le_trans _ hde
  simp_rw [changeXY]
  rw [integral_inv_eq_self (fun y => (∫ z, k z * f (z*y) ∂μ)^2) μ]
  exact translated μ P hd gap hw ho hf nf hk
end High
end
end Oracle.Haar
