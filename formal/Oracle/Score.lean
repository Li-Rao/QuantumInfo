import Oracle.Device
import Oracle.Born
import Oracle.ProductDensity

/-! The verifier is run on every Boolean block. The encoder used to sample
the hard instances is absent from both the score and its optimum. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar Finset Matrix

variable {D : ℕ} {W T : Type} [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
  (o : W) (C : TableUnitary D T W)

def passRate (x : Finset (Bits D T)) : ℝ :=
  ((univ.filter fun i : Fin D => Sum.inr i ∈ x).card : ℝ) / D

def score (x : Finset (Bits D T)) (p : ProofPair D) : ℝ :=
  passRate x * (3/4) * sequenceScore
    (actualLayer o (C (getTable 0 x))) (actualLayer o (C (getTable 1 x)))
    (actualLayer o (C (getTable 2 x))) (prepareKet p)

def value (x : Finset (Bits D T)) := sSup (Set.range (score o C x))

theorem score_cont (x : Finset (Bits D T)) : Continuous (score o C x) :=
  continuous_const.mul ((sequence_effect _ _ _).cont.comp prepare_cont)

theorem score_max (hd : 0 < D) (x : Finset (Bits D T)) :
    IsGreatest (Set.range (score o C x)) (value o C x) := by
  obtain ⟨v,hv⟩ := pair_maximum hd _ (score_cont o C x)
  rw [value, hv.csSup_eq]
  exact hv

theorem score_range (hd : 0 < D) (x : Finset (Bits D T)) (p : ProofPair D) :
    0 ≤ score o C x p ∧ score o C x p ≤ 3/4 := by
  have h := (sequence_effect (actualLayer o (C (getTable 0 x)))
    (actualLayer o (C (getTable 1 x))) (actualLayer o (C (getTable 2 x)))).range (prepareKet p)
  rw [prepare_mass] at h
  have hr : 0 ≤ passRate x := by unfold passRate; positivity
  have hu : passRate x ≤ 1 := by
    rw [passRate, div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < D), one_mul]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (by simp))
  unfold score
  exact ⟨mul_nonneg (by positivity) h.1,
    by simpa using (mul_le_mul (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 3/4) hu)
      h.2 h.1 (by norm_num))⟩

/-- For every table, a real-linear measurement on joint density matrices
agrees with the pure score and has the same maximum on mixed products. -/
theorem score_density (hd : 0 < D) (x : Finset (Bits D T)) :
    ∃ L : ProjectorMatrix D →ₗ[ℝ] ℝ,
      (∀ p : ProofPair D, L (vecMulVec (splitKet p.1.val p.2.val)
        (star (splitKet p.1.val p.2.val))) = score o C x p) ∧
      IsGreatest (Set.range (fun p : DensityState D × DensityState D =>
        L (tensorState p.1 p.2))) (value o C x) := by
  obtain ⟨L,hL⟩ := born_linear (actualLayer o (C (getTable 0 x)))
    (actualLayer o (C (getTable 1 x))) (actualLayer o (C (getTable 2 x))) (passRate x * (3/4))
  exact ⟨L,hL,density_maximum L (score o C x) hL (score_max o C hd x)⟩

variable [MeasurableSpace (Finset (Bits D T))]

theorem score_eq (code : G D → Finset T) (hc : ∀ s, MeasurableSet (code ⁻¹' {s}))
    (x : Finset (Bits D T)) :
    acceptPair (layout D code hc) (experiment o C) x = score o C x := by
  funext p
  have hr : auxRate (layout D code hc) x = passRate x := by
    change ((part bitSlot x .aux).card : ℝ) / D = _
    rw [bitSlot_aux]
    rfl
  simp only [acceptPair, hr, runTables, experiment, slotLayer,
    getTable_part_first, getTable_part_second, getTable_part_third, score]

theorem realizes (hd : 0 < D) (h : Covers o C) :
    ∃ code : G D → Finset T, ∃ hc : ∀ s, MeasurableSet (code ⁻¹' {s}),
      Verifier (layout D code hc) (value o C) := by
  obtain ⟨code,hc,hs⟩ := select_code o C h
  refine ⟨code,hc,hd,layout_size D code hc, layout_full D code hc,
    experiment o C,experiment_trial o C code hc hs,fun x => ?_⟩
  rw [score_eq]
  exact score_max o C hd x

end
end Oracle.Neg
