import Oracle.Fresh
import Oracle.BitLayout
import Oracle.Readout

/-! A table determines a unitary even when it is never selected by the
encoder. Selection enters the distributions only. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar Finset Matrix

abbrev TableUnitary (D : ℕ) (T W : Type) [Fintype W] [DecidableEq W] :=
  Finset T → Matrix.unitaryGroup (Index D × W) ℂ

variable {D : ℕ} {W T : Type} [Fintype W] [DecidableEq W]
  (o : W) (C : TableUnitary D T W)

/-- The only approximation assumption, restricted to the required targets. -/
def Covers : Prop :=
  ∀ A : G D, ∃ t : Finset T, synthesisError o (C t) A.val ≤ 1/128

def goodTables (t : Finset T) : Set (G D) :=
  {A | synthesisError o (C t) A.val ≤ 1/128}

theorem good_closed (t : Finset T) : IsClosed (goodTables o C t) :=
  isClosed_le ((synthesis_cont o (C t)).comp continuous_subtype_val) continuous_const

theorem select_code [Fintype T] (h : Covers o C) :
    ∃ code : G D → Finset T, (∀ s, MeasurableSet (code ⁻¹' {s})) ∧
      ∀ A : G D, (actualLayer o (C (code A))).Close (idealLayer o A.val) := by
  classical
  letI : MeasurableSpace (Finset T) := ⊤
  let l := (univ : Finset (Finset T)).toList
  have hm := firstCode_meas (goodTables o C) (fun t => (good_closed o C t).measurableSet) l
  refine ⟨firstCode (goodTables o C) l, fun s => hm MeasurableSpace.measurableSet_top, ?_⟩
  intro A
  obtain ⟨t,ht⟩ := h A
  apply (synthesis_iff _ _ _).mp
  exact firstCode_correct (goodTables o C) l A ⟨t, by simp [l], ht⟩

def minusScore (x : Index D → ℂ) : ℝ := sqMass (minusKet x)

theorem minus_effect : TestEffect (minusScore (D := D)) := by
  refine ⟨sqMass_cont.comp minus_cont, fun x => ⟨sqMass_nonneg _, minus_contract x⟩, ?_⟩
  intro x y
  have H := minus_contract (x-y)
  rw [minus_sub] at H
  exact (mass_diff (minusKet x) (minusKet y)).trans
    (by linarith only [minus_contract x, minus_contract y, H])

def sequenceScore (a b c : Layer (Index D) W) := c.pull (b.pull (a.pull minusScore))

omit [DecidableEq W] in
theorem sequence_effect (a b c : Layer (Index D) W) : TestEffect (sequenceScore a b c) :=
  c.effect (b.effect (a.effect minus_effect))

theorem sequence_ideal (A B E : G D) (p : ProofPair D) :
    sequenceScore (idealLayer o A.val) (idealLayer o B.val) (idealLayer o E.val)
      (prepareKet p) = idealMinus (A*B*E) p := by
  unfold sequenceScore
  rw [ideal_pull _ _ ((idealLayer o B.val).effect ((idealLayer o A.val).effect minus_effect)),
    ideal_pull _ _ ((idealLayer o A.val).effect minus_effect), ideal_pull _ _ minus_effect,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact minus_ideal (A*B*E) p

variable [Fintype T] [DecidableEq T]

def slotLayer (i : Fin 3) : Call D (Bits D T) → Layer (Index D) W
  | .inl x => actualLayer o (C (getTable i x))
  | .inr A => idealLayer o A.val

def experiment : Test D (Bits D T) := fun a b c p =>
  sequenceScore (slotLayer o C 0 a) (slotLayer o C 1 b) (slotLayer o C 2 c) (prepareKet p)

variable [MeasurableSpace (Finset (Bits D T))] (code : G D → Finset T)
  (hc : ∀ s, MeasurableSet (code ⁻¹' {s}))

/-- The order on states is third, second, first. When a slot is replaced,
the operations after it determine an effect, and the operations before it
preserve the bound on unnormalized branches. -/
theorem experiment_trial
    (hs : ∀ A : G D, (actualLayer o (C (code A))).Close (idealLayer o A.val)) :
    Trial (layout D code hc) (experiment o C) := by
  constructor
  · intro a b c p
    have H := (sequence_effect (slotLayer o C 0 a) (slotLayer o C 1 b)
      (slotLayer o C 2 c)).range (prepareKet p)
    rw [prepare_mass] at H
    exact H
  · exact sequence_ideal o
  · intro x b c p
    have H := (((hs x).replace minus_effect).pull (slotLayer o C 1 b)).pull
      (slotLayer o C 2 c) (prepareKet p)
    rw [prepare_mass, mul_one] at H
    simp only [experiment,slotLayer,get_first]
    exact H
  · intro a x c p
    have H := ((hs x).replace ((slotLayer o C 0 a).effect minus_effect)).pull
      (slotLayer o C 2 c) (prepareKet p)
    rw [prepare_mass, mul_one] at H
    simp only [experiment,slotLayer,get_second]
    exact H
  · intro a b x p
    have H := (hs x).replace ((slotLayer o C 1 b).effect
      ((slotLayer o C 0 a).effect minus_effect)) (prepareKet p)
    rw [prepare_mass, mul_one] at H
    simp only [experiment,slotLayer,get_third]
    exact H

end
end Oracle.Neg
