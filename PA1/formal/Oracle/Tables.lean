import Oracle.Sampling
import Oracle.Mixing

namespace Oracle.Haar
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset

variable {G B : Type} [MeasurableSpace G] [Fintype B] [DecidableEq B]
  [MeasurableSpace (Finset B)] [MeasurableSingletonClass (Finset B)]

/-- Use the first successful table in a fixed ordered list.
The default value is unreachable if a correct table exists. -/
def firstCode (good : Finset B → Set G) [∀ t, DecidablePred (· ∈ good t)] :
    List (Finset B) → G → Finset B
  | [], _ => ∅
  | t::ts, x => if x ∈ good t then t else firstCode good ts x

section Select
variable (good : Finset B → Set G) [∀ t, DecidablePred (· ∈ good t)]

omit [Fintype B] [DecidableEq B] [MeasurableSingletonClass (Finset B)] in
theorem firstCode_meas (h : ∀ t, MeasurableSet (good t)) (l : List (Finset B)) :
    Measurable (firstCode good l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact Measurable.ite (h a) measurable_const ih

omit [MeasurableSpace G] [Fintype B] [DecidableEq B] [MeasurableSpace (Finset B)]
    [MeasurableSingletonClass (Finset B)] in
theorem firstCode_correct (l : List (Finset B)) (x : G) (hx : ∃ t ∈ l, x ∈ good t) :
    x ∈ good (firstCode good l x) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [firstCode]
    split
    · assumption
    · apply ih
      obtain ⟨t,ht,hy⟩ := hx
      rcases List.mem_cons.mp ht with rfl | hl
      · contradiction
      exact ⟨t,hl,hy⟩

end Select

structure Encoding (G B : Type) [MeasurableSpace G] [MeasurableSpace (Finset B)] where
  d : B → Slot
  first : G → Finset B
  second : G → Finset B
  third : G → Finset B
  aux : Finset B
  m1 : Measurable first
  m2 : Measurable second
  m3 : Measurable third

variable [Group G] (e : Encoding G B)

def Encoding.block (u x y : G) : Finset B :=
  pack e.d (e.first x) (e.second y) (e.third (y⁻¹*x⁻¹*u)) e.aux

omit [MeasurableSingletonClass (Finset B)] in
theorem Encoding.aux_eq (u x y : G) :
    part e.d (e.block u x y) .aux = part e.d e.aux .aux := by
  ext i
  by_cases hi : e.d i = .aux
  · simp [part, Encoding.block, pack, hi, Slot.select]
  · simp [part, hi]

variable [MeasurableMul₂ G] [MeasurableInv G]

theorem Encoding.meas :
    Measurable (fun t : (G × G) × G => e.block t.1.1 t.2 t.1.2) := by
  let k := fun t : Finset B × Finset B × Finset B => pack e.d t.1 t.2.1 t.2.2 e.aux
  exact (measurable_of_finite k).comp ((e.m1.comp measurable_snd).prod_mk
    ((e.m2.comp measurable_fst.snd).prod_mk
      (e.m3.comp ((measurable_fst.snd.inv.mul measurable_snd.inv).mul measurable_fst.fst))))

variable (μ : Measure G) [IsProbabilityMeasure μ]

def Encoding.A := factorLaw μ e.block e.meas

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem monoObs {E : G → Finset B} (h : Measurable E) (s : Finset B) :
    UnitObs (fun x => mono s (E x)) := by
  refine ⟨(measurable_of_finite (mono s)).comp h,fun x => ?_⟩
  unfold mono
  split <;> norm_num

variable [TopologicalSpace G] [TopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G] [μ.IsOpenPosMeasure]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.WeaklyRegular]
  {P : Submodule ℝ (G → ℝ)} {D ε : ℝ}

theorem averagedMono (hp : LowSpace P) (hd : 0 < D) (gap : DimensionGap μ P D)
    (he : 0 < ε) (hde : 1 ≤ D * ε^2) (s : Finset B) :
    ∃ Q ∈ P, ∀ u, |e.A μ u (mono s) - Q u| ≤ ε := by
  by_cases ha : part e.d s .aux ⊆ e.aux
  · obtain ⟨Q,hq,h⟩ := mixing μ hp hd gap he hde
      (monoObs e.m1 (part e.d s .first)) (monoObs e.m2 (part e.d s .second))
      (monoObs e.m3 (part e.d s .third))
    refine ⟨Q,hq,fun u => ?_⟩
    have H : mono (part e.d s .aux) e.aux = 1 := if_pos ha
    change |(∫ y, ∫ x, mono s (e.block u x y) ∂μ ∂μ) - Q u| ≤ ε
    simpa only [Encoding.block, mono_pack, H, one_mul, triple] using h u
  · refine ⟨0,P.zero_mem,fun u => ?_⟩
    have H : mono (part e.d s .aux) e.aux = 0 := if_neg ha
    change |(∫ y, ∫ x, mono s (e.block u x y) ∂μ ∂μ) - 0| ≤ ε
    simpa only [Encoding.block, mono_pack, H, zero_mul, integral_zero, sub_zero, abs_zero] using he.le

set_option maxHeartbeats 1000000 in
/-- Proposition 4 for the Haar distribution of three actual encoded factors. -/
theorem haarProposition4 (hp : LowSpace P) (hd : 0 < D) (gap : DimensionGap μ P D)
    (he : 0 < ε) (hde : 1 ≤ D * ε^2)
    (p : MvPolynomial B ℝ) {t : ℕ} (ht : p.totalDegree ≤ t) {M : ℝ}
    (hM : ∀ x : Finset B, x.card ≤ t → |cubeEval p x| ≤ M) :
    ∃ Q ∈ P, ∀ u, |e.A μ u (cubeEval p) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t * ε := by
  exact proposition4 e.d e.first e.second e.third e.aux
    (fun F => ∫ y, ∫ x, F x y ∂μ ∂μ) (by simp) (e.A μ) (fun _ _ => rfl) P he.le
    (fun a b c => by
      simpa only [triple] using mixing μ hp hd gap he hde (monoObs e.m1 a) (monoObs e.m2 b)
        (monoObs e.m3 c)) p ht hM

end
end Oracle.Haar
