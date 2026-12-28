import Oracle.Labels
import Oracle.Interp
import Oracle.Delta
import Oracle.Tensor
import Oracle.Tree

/-! Finite signed interpolation, including the low-weight correction.
    The quantitative hypothesis below is only a single-monomial estimate.
    Nothing about signed extensions or multi-block distributions is assumed. -/

namespace Oracle
noncomputable section
open Finset
variable {B I : Type} [Fintype B] [DecidableEq B] {t k m : ℕ} {ε : ℝ}
  {Y N : Finset B → Prop} {η w : Finset B → ℝ} {ν : ℕ → Finset B → ℝ}

def Budget (B : Type) [Fintype B] (t : ℕ) (ε : ℝ) : Prop :=
  (1 + 2 * (Fintype.card B : ℝ)) ^ t * ε ≤ 1 / 100

/-- A signed interpolation formula need not be exact on the monomials.
    Put the error of each moment back on its own subcube. -/
theorem correct (hy : ProbOn Y η)
    (ball : ∀ x : Finset B, x.card ≤ t → N x)
    (he : 0 ≤ ε) (budget : Budget B t ε)
    (hs : ∀ x, ¬ N x → w x = 0) (hw : ∑ x, |w x| ≤ 26/23)
    (ha : ∀ s : Finset B, s.card ≤ t →
        |expVal η (mono s) - expVal w (mono s)| ≤ (49/23)*ε) :
    ∃ v, Cert t N η v := by
  let S := (univ : Finset (Finset B)).filter fun s => s.card ≤ t
  let r := fun s => expVal η (mono s) - expVal w (mono s)
  let d := fun x => ∑ s ∈ S, r s * delta s x
  let v := fun x => w x + d x
  have hd (u : Finset B) (hu : u.card ≤ t) : expVal d (mono u) = r u := by
    have hu' : u ∈ S := mem_filter.mpr ⟨mem_univ _, hu⟩
    calc
      _ = ∑ s ∈ S, r s * expVal (delta s) (mono u) := by
        simp only [d, expVal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [sum_comm]
      _ = r u := by
        simp only [delta_moment]
        rw [sum_eq_single_of_mem u hu']
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
  have matchAll (u : Finset B) (hu : u.card ≤ t) :
      expVal η (mono u) = expVal v (mono u) := by
    have eq : expVal v (mono u) = expVal w (mono u) + expVal d (mono u) := by
      simp only [expVal, v, add_mul, sum_add_distrib]
    rw [eq, hd u hu]
    unfold r
    ring
  refine ⟨v, ?_, ?_, ?_, matchAll⟩
  · intro x hn
    dsimp [v, d]
    rw [hs x hn, zero_add]
    apply sum_eq_zero
    intro s h
    have hxs : ¬ x ⊆ s := fun hsub =>
      hn (ball x (le_trans (card_le_card hsub) (mem_filter.mp h).2))
    rw [delta_zero hxs, mul_zero]
  · have hm := matchAll ∅ (by simp)
    simpa [expVal, mono, hy.mass] using hm.symm
  · have hcost : ∑ x, |d x| ≤ (49/23)*ε * (1 + 2 * (Fintype.card B : ℝ))^t := by
      calc
        _ ≤ ∑ x, ∑ s ∈ S, |r s * delta s x| := sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
        _ = ∑ s ∈ S, |r s| * ∑ x, |delta s x| := by
          rw [sum_comm]
          simp_rw [abs_mul, mul_sum]
        _ ≤ ∑ s ∈ S, ((49/23)*ε) * 2^s.card := by
          apply sum_le_sum
          intro s h
          apply mul_le_mul (ha s (mem_filter.mp h).2) (delta_cost s)
          · exact sum_nonneg fun _ _ => abs_nonneg _
          · positivity
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (weight_sum_le B t) (by positivity)
    apply le_trans (sum_le_sum (s := univ) (fun x _ => abs_add (w x) (d x)))
    rw [sum_add_distrib]
    unfold Budget at budget
    linarith only [hw, hcost, budget]

/-- The inputs from the continuous argument are exactly the label estimates.
    The NO ball is required even for non-encodings. -/
theorem certificate (hy : ProbOn Y η)
    (hn : ∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d))
    (ball : ∀ x : Finset B, x.card ≤ t → N x)
    (hl : Labels t k ε η ν m) (he : 0 ≤ ε) (budget : Budget B t ε)
    (hm : 4 + 240*k^2 ≤ m) : ∃ w, Cert t N η w := by
  obtain ⟨_, hs, hw, ha⟩ := approxSigned hn hl he hm (squareInterpolation k)
  exact correct hy ball he budget hs hw ha

theorem Cert.bound (hc : Cert t N η w) (c : Finset B → ℝ)
    (hdeg : ∀ s : Finset B, t < s.card → c s = 0)
    {M : ℝ} (hM : 0 ≤ M) (hno : ∀ x, N x → |poly c x| ≤ M) :
    |expVal η (poly c)| ≤ 13/10 * M := by
  rw [hc.agree_poly c hdeg]
  calc
    _ ≤ ∑ x, |w x * poly c x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |w x| * M := by
      apply sum_le_sum
      intro x _
      by_cases h : N x
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hno x h) (abs_nonneg _)
      · simp [hc.support x h]
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc.variation hM

/-- Theorem 7 in homogeneous form. M may be zero. -/
theorem oneBlock (hy : ProbOn Y η)
    (hn : ∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d))
    (ball : ∀ x : Finset B, x.card ≤ t → N x)
    (hl : Labels t k ε η ν m) (he : 0 ≤ ε) (budget : Budget B t ε)
    (hm : 4 + 240*k^2 ≤ m)
    (c : Finset B → ℝ) (hdeg : ∀ s : Finset B, t < s.card → c s = 0)
    {M : ℝ} (hno : ∀ x, N x → |poly c x| ≤ M) :
    |expVal η (poly c)| ≤ 13/10 * M := by
  obtain ⟨_, hw⟩ := certificate hy hn ball hl he budget hm
  exact hw.bound c hdeg ((abs_nonneg _).trans (hno ∅ (ball ∅ (by simp)))) hno

/-- No positive acceptance threshold, even if arbitrarily small, works. -/
theorem Cert.noFactorTwo (hc : Cert t N η w) (hy : ProbOn Y η)
    (c : Finset B → ℝ) (hdeg : ∀ s : Finset B, t < s.card → c s = 0)
    {θ : ℝ} (hθ : 0 < θ) (yes : ∀ x, Y x → 2 * θ ≤ poly c x)
    (no : ∀ x, N x → |poly c x| ≤ θ) : False := by
  have lower : 2 * θ ≤ expVal η (poly c) := by
    calc
      _ = ∑ x, η x * (2 * θ) := by rw [← sum_mul, hy.mass, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        by_cases h : Y x
        · exact mul_le_mul_of_nonneg_left (yes x h) (hy.nonneg x)
        · simp [hy.support x h]
  linarith only [lower, (le_abs_self _).trans (hc.bound c hdeg hθ.le no), hθ]

variable [Fintype I] [DecidableEq I]

/-- Simultaneous one-block estimate, exact matching distributions on the OR,
    sign lower bound and randomized decision-tree conclusion. -/
theorem finiteSeparation (hy : ProbOn Y η)
    (hn : ∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d))
    (ball : ∀ x : Finset B, x.card ≤ t → N x)
    (hl : Labels t k ε η ν m) (he : 0 ≤ ε) (budget : Budget B t ε)
    (hm : 4 + 240*k^2 ≤ m) (ht : t < Fintype.card I) :
    (∃ w, Cert t N η w) ∧
    (∃ u v : (I → Finset B) → ℝ,
      ProbOn (OrYes Y N) u ∧ ProbOn (OrNo N) v ∧
      ∀ p, Low t p → expVal u p = expVal v p) ∧
    (∀ p : (I → Finset B) → ℝ, Low t p → ¬ SignTest (OrYes Y N) (OrNo N) p) ∧
    (∀ (C : Type) [Fintype C] (coins : C → ℝ) (trees : C → Tree I B),
      (∀ c, (trees c).depth ≤ t) →
        ¬ Majority (OrYes Y N) (OrNo N) (acceptance coins trees)) := by
  obtain ⟨w, hw⟩ := certificate hy hn ball hl he budget hm
  obtain ⟨u, v, hu, hv, h⟩ := or_match ht hy hw
  exact ⟨⟨w, hw⟩, ⟨u, v, hu, hv, h⟩, fun p hp => noSign hu hv (h p hp),
    fun _ _ coins trees hs => excludeMajority hu hv h coins trees hs⟩
end
end Oracle
