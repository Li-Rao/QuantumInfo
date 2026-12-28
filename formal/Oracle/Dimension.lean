import Oracle.Main
import Oracle.GapTrace

/-! The representation dimension bound, proved directly for every
special unitary group used by the verifier. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar

variable {D ℓ : ℕ}

/-- A nonzero real right-stable space orthogonal to coordinate degree
ℓ has dimension at least the number of (ℓ+1)-subsets. -/
theorem binomialGap (hn : 16 ≤ 4*D^2) (hl : 1 ≤ ℓ) (hsize : 3*(ℓ+1) ≤ 4*D^2) :
    DimensionGap (haar D) (coords D ℓ) (((4*D^2).choose (ℓ+1) : ℕ) : ℝ) := by
  intro W hw away hnz
  letI := hw.fd
  letI := testsFinite (W := W)
  by_contra! h
  have hN : 16 ≤ Fintype.card (Index D) := by rwa [card_index]
  have hs : 3*(ℓ+1) ≤ Fintype.card (Index D) := by rwa [card_index]
  have hd : Module.finrank ℂ (Tests W) < (Fintype.card (Index D)).choose (ℓ+1) := by
    rw [testsDim,card_index]
    exact Nat.cast_lt.mp h
  have hspan := weight_span hw
  exact character_obstruction hw hl away hnz
    (small_character_binomial (contragredient hw) hspan hs hN hd
      (weights_split (contragredient hw) hspan hN))

/-- The power bound needed by the covariance argument. -/
theorem dimensionGap (hn : 16 ≤ 4*D^2) (hl : 1 ≤ ℓ) (hp : ℓ^4 ≤ 4*D^2) :
    GapAt D ℓ := by
  obtain ⟨hs,hc⟩ := GapCount.binomial_size hp hn
  have card : ((4 * D^2 : ℕ) : ℝ) = groupSize D := by
    unfold groupSize
    norm_cast
  rw [card] at hc
  intro W hw away hnz
  exact hc.trans (binomialGap hn hl hs W hw away hnz)

private theorem binomial_error {N k : ℕ} (h : 3*k ≤ N) :
    0 < (N.choose k : ℝ) ∧ 0 < (Real.sqrt (N.choose k : ℝ))⁻¹ ∧
    1 ≤ (N.choose k : ℝ) * ((Real.sqrt (N.choose k : ℝ))⁻¹)^2 := by
  have hd : 0 < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨hd, by positivity, ?_⟩
  rw [inv_pow, Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']

/-- The sharper three-factor estimate in the linear cutoff range. -/
theorem binomialMixing (hn : 16 ≤ 4*D^2) (hl : 1 ≤ ℓ) (hs : 3*(ℓ+1) ≤ 4*D^2)
    {f g h : G D → ℝ} (hf : UnitObs f) (hg : UnitObs g) (hh : UnitObs h) :
    ∃ Q ∈ coords D ℓ, ∀ u, |triple (haar D) f g h u - Q u| ≤
      (Real.sqrt (((4*D^2).choose (ℓ+1) : ℕ) : ℝ))⁻¹ := by
  obtain ⟨hd,he,hde⟩ := binomial_error hs
  exact mixing (haar D) (coords_low D hl) hd (binomialGap hn hl hs) he hde hf hg hh

theorem cutoffGap (hd : 2^32 ≤ D) : GapAt D (cutoff D) := by
  have d2 : 2 ≤ D := by omega
  have hn : 16 ≤ 4*D^2 := by nlinarith
  apply dimensionGap hn (scales hd).1
  have hm := labelFits D
  have hl : (64 * cutoff D)^2 ≤ maxLabel D + 1 := labelOrder_sq _
  have bound : (cutoff D)^2 ≤ 2*D := by nlinarith
  calc
    (cutoff D)^4 = ((cutoff D)^2)^2 := by ring
    _ ≤ (2*D)^2 := Nat.pow_le_pow_left bound _
    _ = _ := by ring

/-- Lemma 3 for the real Borel tests and dimensions used here. -/
theorem threeFactorsSU (hn : 16 ≤ 4*D^2) (hl : 1 ≤ ℓ) (hp : ℓ^4 ≤ 4*D^2)
    {f g h : G D → ℝ} (hf : UnitObs f) (hg : UnitObs g) (hh : UnitObs h) :
    ∃ Q ∈ coords D ℓ, ∀ u, |triple (haar D) f g h u - Q u| ≤
      groupSize D ^ (-(ℓ : ℝ) / 16) := by
  have hd : 0 < D := by
    by_contra! h
    have : D = 0 := by omega
    simp [this] at hn
  exact threeFactors hd hl (dimensionGap hn hl hp) hf hg hh

variable {B : Type} [Fintype B] [DecidableEq B]
  [MeasurableSpace (Finset B)] [MeasurableSingletonClass (Finset B)]
  (e : Encoding (G D) B) {v : Finset B → ℝ}

/-- The same binomial error applies to the Boolean transfer. -/
theorem binomialProposition4 (hn : 16 ≤ 4*D^2) (hl : 1 ≤ ℓ) (hs : 3*(ℓ+1) ≤ 4*D^2)
    (p : MvPolynomial B ℝ) {t : ℕ} (ht : p.totalDegree ≤ t) {M : ℝ}
    (hM : ∀ x : Finset B, x.card ≤ t → |cubeEval p x| ≤ M) :
    ∃ Q ∈ coords D ℓ, ∀ u, |e.A (haar D) u (cubeEval p) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t *
        (Real.sqrt (((4*D^2).choose (ℓ+1) : ℕ) : ℝ))⁻¹ := by
  obtain ⟨hd,he,hde⟩ := binomial_error hs
  exact haarProposition4 e (haar D) (coords_low D hl) hd (binomialGap hn hl hs)
    he hde p ht hM

/-- The concrete transfer to arbitrary Boolean tables uses no verifier. -/
theorem proposition4SU (hn : 16 ≤ 4*D^2) (hl : 1 ≤ ℓ) (hp : ℓ^4 ≤ 4*D^2)
    (p : MvPolynomial B ℝ) {t : ℕ} (ht : p.totalDegree ≤ t) {M : ℝ}
    (hM : ∀ x : Finset B, x.card ≤ t → |cubeEval p x| ≤ M) :
    ∃ Q ∈ coords D ℓ, ∀ u, |e.A (haar D) u (cubeEval p) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t * groupSize D ^ (-(ℓ : ℝ) / 16) := by
  have hd : 0 < D := by
    by_contra! h
    have : D = 0 := by omega
    simp [this] at hn
  exact concreteProposition4 e hd hl (dimensionGap hn hl hp) p ht hM

theorem labelsSU (hd : 2^32 ≤ D) (a b : Fin D) (t : ℕ) :
    Labels t (4*cutoff D) (radius D) (yesLaw e (haar D) a b)
      (noLaw e (haar D)) (maxLabel D) :=
  concreteLabels e hd (cutoffGap hd) a b t

/-- Theorems 7 and 8 for any experiment realizing the one-call
hypotheses. The Haar laws and representation bound are internal. -/
theorem queryBounds (hd : 2^32 ≤ D) (hv : Verifier e v) (a b : Fin D) :
    ProbOn (Yes v) (yesLaw e (haar D) a b) ∧
    (∀ d, 4 ≤ d → d ≤ maxLabel D → ProbOn (No v) (noLaw e (haar D) d)) ∧
    (∀ x : Fin D → Finset B, OrYes (Yes v) (No v) x → ¬ OrNo (No v) x) ∧
    Conclusions (Fin D) (depthAt B D) (Yes v) (No v) (yesLaw e (haar D) a b) :=
  concreteBounds e hd (cutoffGap hd) hv a b

end
end Oracle.Neg
