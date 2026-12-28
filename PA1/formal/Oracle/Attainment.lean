import Oracle.Verifier

/-! Attainment of continuous verifier scores on pairs of normalized witnesses,
and invariance of the optimum under finite probabilistic mixtures. -/
namespace Oracle.Neg
open Finset
noncomputable section

variable {D : ℕ}

/-- Every coordinate has modulus at most one. This embeds the closed
normalization level set in the unit ball for the sup norm on functions. -/
theorem witness_compact : CompactSpace (Witness D) := by
  have hc : Continuous (fun x : Fin D → ℂ => ∑ i, Complex.normSq (x i)) :=
    continuous_finset_sum univ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Fin D → ℂ) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro x hx
  change (∑ i, Complex.normSq (x i)) = 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : Complex.normSq (x i) ≤ 1 :=
    (single_le_sum (f := fun j => Complex.normSq (x j))
      (fun j _ => Complex.normSq_nonneg _) (mem_univ i)).trans_eq hx
  rw [Complex.normSq_eq_norm_sq] at hi
  simpa only [Real.sqrt_sq (norm_nonneg (x i))] using Real.sqrt_le_one.mpr hi

theorem pair_compact : CompactSpace (ProofPair D) := by
  letI : CompactSpace (Witness D) := witness_compact
  infer_instance

theorem pair_nonempty (hd : 0 < D) : Nonempty (ProofPair D) := by
  let e : Witness D := ⟨fun i => if i = ⟨0, hd⟩ then 1 else 0, by
    simp [apply_ite Complex.normSq]⟩
  exact ⟨(e, e)⟩

theorem pair_maximum (hd : 0 < D) (f : ProofPair D → ℝ) (hf : Continuous f) :
    ∃ v, IsGreatest (Set.range f) v := by
  letI : CompactSpace (ProofPair D) := pair_compact
  letI : Nonempty (ProofPair D) := pair_nonempty hd
  exact (isCompact_range hf).exists_isGreatest (Set.range_nonempty f)

/-- Expected scores from finite ensembles of pure product pairs. The two
witnesses can share a classical random index. -/
def mixtureRange (f : ProofPair D → ℝ) : Set ℝ :=
  {y | ∃ (n : ℕ) (p : Fin n → ProofPair D) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i * f (p i)) = y}

theorem mixture_mem {ι : Type*} [Fintype ι] (f : ProofPair D → ℝ)
    (p : ι → ProofPair D) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i * f (p i)) ∈ mixtureRange f := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun i => p (e i), fun i => w (e i), fun i => hw (e i),
    (e.sum_comp w).trans hs, e.sum_comp (fun i => w i * f (p i))⟩

/-- Two independently sampled witnesses give an ensemble on the product
of the two index sets. -/
theorem independent_mixture_mem {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ProofPair D → ℝ) (a : ι → Witness D) (b : κ → Witness D)
    (r : ι → ℝ) (s : κ → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hr₁ : ∑ i, r i = 1) (hs₁ : ∑ j, s j = 1) :
    (∑ i, ∑ j, r i * s j * f (a i, b j)) ∈ mixtureRange f := by
  rw [← Fintype.sum_prod_type']
  apply mixture_mem f (fun k : ι × κ => (a k.1, b k.2)) (fun k => r k.1 * s k.2)
    (fun k => mul_nonneg (hr k.1) (hs k.2))
  simp only [Fintype.sum_prod_type, ← mul_sum, hs₁, mul_one, hr₁]

/-- A maximizing pair gives a one-point ensemble. Every other ensemble
averages scores bounded by the same value. -/
theorem pair_mixture_maximum {f : ProofPair D → ℝ} {v : ℝ}
    (h : IsGreatest (Set.range f) v) : IsGreatest (mixtureRange f) v := by
  constructor
  · obtain ⟨p, hp⟩ := h.1
    exact ⟨1, fun _ => p, fun _ => 1, fun _ => zero_le_one, by simp, by simp [hp]⟩
  · rintro _ ⟨n, p, w, hw, hs, rfl⟩
    calc
      _ ≤ ∑ i, w i * v :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.2 (Set.mem_range_self (p i))) (hw i)
      _ = v := by rw [← sum_mul, hs, one_mul]

theorem Verifier.mixture_experiment {B : Type} [Fintype B] [DecidableEq B]
    [MeasurableSpace (Finset B)] {e : Oracle.Haar.Encoding (G D) B}
    {v : Finset B → ℝ} (hv : Verifier e v) :
    ∃ t : Test D B, Trial e t ∧ ∀ x,
      IsGreatest (Set.range (acceptPair e t x)) (v x) ∧
      IsGreatest (mixtureRange (acceptPair e t x)) (v x) := by
  obtain ⟨t, ht, hm⟩ := hv.experiment
  exact ⟨t, ht, fun x => ⟨hm x, pair_mixture_maximum (hm x)⟩⟩

end
end Oracle.Neg
