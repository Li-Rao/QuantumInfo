import Oracle.Coordinates
import Oracle.Normalized
import Oracle.OrbitLaw
import Oracle.Scales
import Oracle.Verifier

/-! Conditional finite lower bounds for the concrete special unitary
group and the actual Haar laws. The dimension gap and the verifier
hypotheses are named arguments. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory

variable {B : Type} [Fintype B] [DecidableEq B]
  [MeasurableSpace (Finset B)] [MeasurableSingletonClass (Finset B)]
  {D : ℕ} (e : Encoding (G D) B) {v : Finset B → ℝ}

def GapAt (D ℓ : ℕ) :=
  DimensionGap (haar D) (coords D ℓ) (groupSize D ^ ((ℓ : ℝ) / 8))

def Yes (v : Finset B → ℝ) (x : Finset B) := 2/3 ≤ v x
def No (v : Finset B → ℝ) (x : Finset B) := v x ≤ 1/3

omit [Fintype B] [DecidableEq B] [MeasurableSpace (Finset B)]
    [MeasurableSingletonClass (Finset B)] in
theorem exclusive {x : Finset B} (h : Yes v x) : ¬ No v x := by
  intro hn
  unfold Yes at h
  unfold No at hn
  linarith

omit [Fintype B] [DecidableEq B] [MeasurableSpace (Finset B)]
    [MeasurableSingletonClass (Finset B)] in
theorem exclusiveOR {I : Type} {x : I → Finset B} (h : OrYes (Yes v) (No v) x) :
    ¬ OrNo (No v) x := by
  obtain ⟨i,hi⟩ := h.2
  exact fun hn => exclusive hi (hn i)

set_option maxHeartbeats 1000000 in
/-- Lemma 3 on the required real Borel observables, with the exponent
of the paper. -/
theorem threeFactors {ℓ : ℕ} (hd : 0 < D) (hl : 1 ≤ ℓ) (gap : GapAt D ℓ)
    {f g h : G D → ℝ} (hf : UnitObs f) (hg : UnitObs g) (hh : UnitObs h) :
    ∃ Q ∈ coords D ℓ, ∀ u, |triple (haar D) f g h u - Q u| ≤
      groupSize D ^ (-(ℓ : ℝ) / 16) := by
  have hn : 0 < groupSize D := by unfold groupSize; positivity
  apply mixing (haar D) (coords_low D hl) (Real.rpow_pos_of_pos hn _) gap
    (Real.rpow_pos_of_pos hn _) _ hf hg hh
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
  norm_num
  rw [show (ℓ : ℝ)/8 + -(ℓ : ℝ)/16 * 2 = 0 by ring, Real.rpow_zero]

set_option maxHeartbeats 1000000 in
theorem concreteProposition4 {ℓ : ℕ} (hd : 0 < D) (hl : 1 ≤ ℓ) (gap : GapAt D ℓ)
    (p : MvPolynomial B ℝ) {t : ℕ} (ht : p.totalDegree ≤ t) {M : ℝ}
    (hM : ∀ x : Finset B, x.card ≤ t → |cubeEval p x| ≤ M) :
    ∃ Q ∈ coords D ℓ, ∀ u, |e.A (haar D) u (cubeEval p) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t * groupSize D ^ (-(ℓ : ℝ) / 16) := by
  have hn : 0 < groupSize D := by unfold groupSize; positivity
  apply haarProposition4 e (haar D) (coords_low D hl) (Real.rpow_pos_of_pos hn _) gap
    (Real.rpow_pos_of_pos hn _) _ p ht hM
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
  norm_num
  rw [show (ℓ : ℝ)/8 + -(ℓ : ℝ)/16 * 2 = 0 by ring, Real.rpow_zero]

set_option maxHeartbeats 1000000 in
/-- No label interpolation or table approximation is assumed. -/
theorem concreteLabels (hd : 2^32 ≤ D) (gap : GapAt D (cutoff D))
    (a b : Fin D) (t : ℕ) :
    Labels t (4*cutoff D) (radius D) (yesLaw e (haar D) a b)
      (noLaw e (haar D)) (maxLabel D) := by
  obtain ⟨hl,hu,hg,he,hge⟩ := scales hd
  apply orbit_labels e (haar D) a b (labelFits D) hu
  intro s
  have H := coords_low D hl
  obtain ⟨q,hq,err⟩ := averagedMono e (haar D) H hg gap he hge s
  exact ⟨q,H.toStable.cont _ hq,coords_target hq,err⟩

set_option maxHeartbeats 1500000 in
/-- Theorems 7 and 8 and the majority-tree obstruction at a fixed size.
The two probability laws in the OR statement work for all polynomials
simultaneously. The single-block law is fixed even before the OR tests. -/
theorem concreteBounds (hd : 2^32 ≤ D) (gap : GapAt D (cutoff D))
    (hv : Verifier e v) (a b : Fin D) :
    ProbOn (Yes v) (yesLaw e (haar D) a b) ∧
    (∀ d, 4 ≤ d → d ≤ maxLabel D → ProbOn (No v) (noLaw e (haar D) d)) ∧
    (∀ x : Fin D → Finset B, OrYes (Yes v) (No v) x → ¬ OrNo (No v) x) ∧
    Conclusions (Fin D) (depthAt B D) (Yes v) (No v) (yesLaw e (haar D) a b) := by
  have hy : ProbOn (Yes v) (yesLaw e (haar D) a b) :=
    law_prob e _ _ _ (fun l x y => hv.yes a b l.1 l.2 x y)
  have hn (d : ℕ) (_ : 4 ≤ d) (h : d ≤ maxLabel D) :
      ProbOn (No v) (noLaw e (haar D) d) := by
    have H := (Nat.mul_le_mul h h).trans (labelFits D)
    rw [noLaw, dif_pos H]
    exact law_prob e _ _ _ (fun l x y => hv.no (firstPairs H) l.1 l.2 x y)
  have hB : D ≤ Fintype.card B := hv.size.symm.le.trans (Finset.card_le_univ _)
  letI : Nonempty B := Fintype.card_pos_iff.mp (hv.positive.trans_le hB)
  exact ⟨hy,hn,fun _ => exclusiveOR,
    paperBounds hd hB hy hv.ball hn (concreteLabels e hd gap a b _)⟩

end
end Oracle.Neg
