import Oracle.Core

/-!
The finite OR construction of Theorem 8.  A signed single-block certificate
gives two honest measures on NO.  On the YES side the difference of two
products expands to a mixture over the odd subsets of blocks.
-/

namespace Oracle
open Finset

variable {X B I : Type}

/-- Normalizing the positive part of w gives μ.  The identity ν = 2μ - w
is equivalent to the negative-part formula for λ in the paper. -/
private theorem splitSigned [Fintype X] {N : X → Prop} {w : X → ℝ}
    (hsupp : ∀ z, ¬ N z → w z = 0) (hmass : ∑ z, w z = 1)
    (hvar : ∑ z, |w z| ≤ 3) :
    ∃ μ ν : X → ℝ, ProbOn N μ ∧ ProbOn N ν ∧ ∀ z, w z + ν z = 2 * μ z := by
  let p := fun z => (|w z| + w z) / 2
  let s := ∑ z, p z
  have hp (z) : 0 ≤ p z := by
    dsimp [p]
    linarith only [neg_le_abs (w z)]
  have hw (z) : w z ≤ p z := by
    dsimp [p]
    linarith only [le_abs_self (w z)]
  have hs : 0 < s := by
    have h : ∑ z, w z ≤ s := sum_le_sum fun z _ => hw z
    rw [hmass] at h
    exact lt_of_lt_of_le zero_lt_one h
  have hs' : s ≤ 2 := by
    dsimp [s, p]
    rw [← sum_div, sum_add_distrib, hmass]
    linarith only [hvar]
  let μ := fun z => p z / s
  let ν := fun z => 2 * μ z - w z
  have hμ : ProbOn N μ := by
    refine ⟨fun z => div_nonneg (hp z) hs.le, ?_, ?_⟩
    · dsimp [μ]
      rw [← sum_div]
      exact div_self hs.ne'
    · intro z hz
      simp [μ, p, hsupp z hz]
  refine ⟨μ, ν, hμ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z
    apply sub_nonneg.mpr
    calc
      w z ≤ p z := hw z
      _ = s * μ z := (mul_div_cancel₀ _ hs.ne').symm
      _ ≤ 2 * μ z := mul_le_mul_of_nonneg_right hs' (hμ.nonneg z)
  · dsimp [ν]
    rw [sum_sub_distrib, ← mul_sum, hμ.mass, hmass]
    norm_num
  · intro z hz
    simp [ν, hμ.support z hz, hsupp z hz]
  · intro z
    exact add_sub_cancel _ _

private noncomputable def tensor [Fintype I] (w : X → ℝ) (x : I → X) : ℝ :=
  ∏ i, w (x i)

private theorem tensorMass [Fintype I] [DecidableEq I] [Fintype X] (w : X → ℝ) :
    (∑ x : I → X, tensor w x) = ∏ _i : I, ∑ z, w z :=
  (Fintype.prod_sum (fun (_i : I) (z : X) => w z)).symm

private theorem tensorProb [Fintype I] [DecidableEq I] [Fintype X]
    {N : X → Prop} {μ : X → ℝ} (hμ : ProbOn N μ) :
    ProbOn (OrNo (I := I) N) (tensor μ) := by
  refine ⟨fun x => prod_nonneg fun i _ => hμ.nonneg (x i), ?_, ?_⟩
  · rw [tensorMass, hμ.mass, prod_const_one]
  · intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact prod_eq_zero (mem_univ i) (hμ.support (x i) hi)

private noncomputable def avg (ν η : X → ℝ) (z : X) : ℝ := (ν z + η z) / 2
private noncomputable def diff (ν η : X → ℝ) (z : X) : ℝ := (ν z - η z) / 2

private theorem diffMass [Fintype X] {Y N : X → Prop} {η ν : X → ℝ}
    (hy : ProbOn Y η) (hn : ProbOn N ν) : ∑ z, diff ν η z = 0 := by
  simp only [diff, ← sum_div, sum_sub_distrib, hn.mass, hy.mass, sub_self, zero_div]

private theorem oddProb [Fintype I] [DecidableEq I] [Fintype X]
    {Y N : X → Prop} {η ν : X → ℝ} (j : I) (hy : ProbOn Y η) (hn : ProbOn N ν) :
    ProbOn (OrYes (I := I) Y N) (fun x => tensor (avg ν η) x - tensor (diff ν η) x) := by
  have hdom (z) : |diff ν η z| ≤ avg ν η z := by
    unfold diff avg
    apply abs_le.mpr
    constructor <;> linarith only [hy.nonneg z, hn.nonneg z]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply sub_nonneg.mpr
    apply le_trans (le_abs_self _)
    unfold tensor
    rw [abs_prod]
    exact prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hdom (x i))
  · have ha : ∑ z, avg ν η z = 1 := by
      unfold avg
      rw [← sum_div, sum_add_distrib, hn.mass, hy.mass]
      norm_num
    have hb : (∏ _i : I, ∑ z, diff ν η z) = 0 :=
      prod_eq_zero (mem_univ j) (diffMass hy hn)
    rw [sum_sub_distrib, tensorMass, tensorMass, hb, ha, prod_const_one, sub_zero]
  · intro x hx
    by_cases h : ∀ i, Y (x i) ∨ N (x i)
    · apply sub_eq_zero.mpr
      refine prod_congr rfl fun i _ => ?_
      have hη : η (x i) = 0 := hy.support _ fun hi => hx ⟨h, i, hi⟩
      simp [avg, diff, hη]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hη := hy.support (x i) (fun hyi => hi (.inl hyi))
      have hν := hn.support (x i) (fun hni => hi (.inr hni))
      have ha : avg ν η (x i) = 0 := by simp [avg, hη, hν]
      have hb : diff ν η (x i) = 0 := by simp [diff, hη, hν]
      unfold tensor
      rw [prod_eq_zero (mem_univ i) ha, prod_eq_zero (mem_univ i) hb, sub_zero]

private theorem avgExp [Fintype X] {η ν w μ : X → ℝ} (f : X → ℝ)
    (h : ∀ z, w z + ν z = 2 * μ z) (hf : expVal η f = expVal w f) :
    expVal (avg ν η) f = expVal μ f := by
  calc
    _ = (expVal ν f + expVal η f) / 2 := by
      simp only [expVal, avg, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
    _ = expVal μ f := by
      rw [hf, add_comm]
      unfold expVal
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun z _ => ?_
      rw [← add_mul, h]
      ring

private theorem tensorExp [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (w : Finset B → ℝ) (s : I → Finset B) :
    expVal (tensor w) (multi s) = ∏ i, expVal w (mono (s i)) := by
  unfold expVal tensor multi
  rw [Fintype.prod_sum (fun (i : I) (z : Finset B) => w z * mono (s i) z)]
  exact sum_congr rfl fun x _ => prod_mul_distrib.symm

private theorem freeBlock [Fintype I] {t : ℕ} (hk : t < Fintype.card I)
    {s : I → Finset B} (hs : ∑ i, (s i).card ≤ t) : ∃ j, s j = ∅ := by
  by_contra he
  have h : Fintype.card I ≤ ∑ i, (s i).card := by
    calc
      _ = ∑ _i : I, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ =>
        Nat.one_le_iff_ne_zero.mpr fun hi => he ⟨i, card_eq_zero.mp hi⟩
  exact not_le_of_gt hk (h.trans hs)

private theorem subExp [Fintype X] (a b f : X → ℝ) :
    expVal (fun x => a x - b x) f = expVal a f - expVal b f := by
  simp only [expVal, sub_mul, sum_sub_distrib]

/-- Two fixed OR distributions agree simultaneously on all tests of total
degree at most t.  The signed product correction integrates to zero on every
such monomial because at least one of its blocks is empty. -/
theorem or_match [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {t : ℕ} {Y N : Finset B → Prop} {η w : Finset B → ℝ}
    (hk : t < Fintype.card I) (hy : ProbOn Y η) (hw : Cert t N η w) :
    ∃ u v : (I → Finset B) → ℝ, ProbOn (OrYes Y N) u ∧ ProbOn (OrNo N) v ∧
      ∀ p, Low t p → expVal u p = expVal v p := by
  obtain ⟨μ, ν, hμ, hν, hid⟩ :=
    splitSigned hw.support hw.mass (hw.variation.trans (by norm_num))
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le t) hk)
  refine ⟨_, _, oddProb i₀ hy hν, tensorProb hμ, ?_⟩
  intro p hp
  induction hp with
  | basis s hs =>
    obtain ⟨j, hj⟩ := freeBlock hk hs
    have hb : (∏ i, expVal (diff ν η) (mono (s i))) = 0 := by
      apply prod_eq_zero (mem_univ j)
      simp only [hj, expVal, mono, empty_subset, ↓reduceIte, mul_one]
      exact diffMass hy hν
    rw [subExp, tensorExp, tensorExp, hb, sub_zero, tensorExp]
    refine prod_congr rfl fun i _ => avgExp _ hid (hw.agree (s i) ?_)
    exact (single_le_sum (f := fun j => (s j).card) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans hs
  | add _ _ hf hg =>
    simp only [expVal, mul_add, sum_add_distrib]
    exact congrArg₂ (· + ·) hf hg
  | scale a _ hf =>
    simp only [expVal, mul_left_comm _ a, ← mul_sum]
    exact congrArg (a * ·) hf

end Oracle
