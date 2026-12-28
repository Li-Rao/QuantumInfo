import Oracle.Translations
import Oracle.Density
import Mathlib.RingTheory.Finiteness.Subalgebra

namespace Oracle.Haar
noncomputable section
open MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G]
  {P Q : Submodule ℝ (G → ℝ)}

theorem Stable.sup (hp : Stable P) (hq : Stable Q) : Stable (P ⊔ Q) := by
  letI := hp.fd
  letI := hq.fd
  refine ⟨inferInstance, ?_, ?_⟩
  · intro a ha
    obtain ⟨p,h,q,k,rfl⟩ := Submodule.mem_sup.mp ha
    exact (hp.cont p h).add (hq.cont q k)
  · intro a ha y
    obtain ⟨p,h,q,k,rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨_,hp.right p h y,_,hq.right q k y,rfl⟩

theorem Stable.mul (hp : Stable P) (hq : Stable Q) : Stable (P * Q) := by
  have hf : (P * Q).FG := (Module.Finite.iff_fg.mp hp.fd).mul (Module.Finite.iff_fg.mp hq.fd)
  refine ⟨Module.Finite.iff_fg.mpr hf, ?_, ?_⟩
  · intro a ha
    exact Submodule.mul_induction_on (C := Continuous) ha
      (fun p h q k => (hp.cont p h).mul (hq.cont q k)) (fun _ _ h k => h.add k)
  · intro a ha y
    exact Submodule.mul_induction_on (C := fun a => (fun x => a (x*y)) ∈ P * Q) ha
      (fun p h q k => Submodule.mul_mem_mul (hp.right p h y) (hq.right q k y))
      (fun _ _ h k => (P*Q).add_mem h k)

/-- All functions whose right translates span a finite-dimensional space.
The space P supplies constants and separates points. -/
def orbitAlgebra (hp : Stable P) (one : 1 ∈ P) : Subalgebra ℝ C(G, ℝ) where
  carrier := {a | ∃ W, Stable W ∧ (a : G → ℝ) ∈ W}
  zero_mem' := ⟨P,hp,P.zero_mem⟩
  one_mem' := ⟨P,hp,one⟩
  add_mem' := by
    rintro a b ⟨W,hw,ha⟩ ⟨V,hv,hb⟩
    exact ⟨_,hw.sup hv,Submodule.mem_sup.mpr ⟨_,ha,_,hb,rfl⟩⟩
  mul_mem' := by
    rintro a b ⟨W,hw,ha⟩ ⟨V,hv,hb⟩
    exact ⟨_,hw.mul hv,Submodule.mul_mem_mul ha hb⟩
  algebraMap_mem' := by
    intro r
    refine ⟨P,hp,?_⟩
    convert P.smul_mem r one using 1
    ext x
    change r = r * 1
    simp

variable [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.WeaklyRegular]

theorem finiteApprox (hp : Stable P) (one : 1 ∈ P)
    (sep : Set.SeparatesPoints (P : Set (G → ℝ))) {f : G → ℝ} (hf : UnitObs f)
    {r : ℝ} (hr : 0 < r) :
    ∃ T : Submodule ℝ (G → ℝ), Stable T ∧ P ≤ T ∧
      ∃ a ∈ T, (∫ x, (f x - a x)^2 ∂μ) ≤ r^2 := by
  have hs : (orbitAlgebra hp one).SeparatesPoints := by
    intro x y h
    obtain ⟨a,ha,ne⟩ := sep h
    exact ⟨a,⟨⟨a,hp.cont _ ha⟩,⟨P,hp,ha⟩,rfl⟩,ne⟩
  obtain ⟨a,⟨W,hw,ha⟩,h⟩ := density μ (orbitAlgebra hp one) hs f hf.meas hf.bd hr
  exact ⟨_, hp.sup hw, le_sup_left, a, Submodule.mem_sup_right ha, h⟩

end
end Oracle.Haar
