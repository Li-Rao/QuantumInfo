import Oracle.GapShift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

/-! Counting integer weights modulo the diagonal direction.

A union of level sets of size k gives an entire family of distinct classes,
one per k-subset. The resulting gap in the allowed sizes forces a dominant
level. Splitting a large coordinate into two nonzero coordinates then gives
an ℓ¹ bound after subtracting that level. -/
namespace Oracle.GapCount
open Finset
variable {ℓ d N : ℕ}

private lemma size_bound (hpow : ℓ^4 ≤ N) (hN : 16 ≤ N) : 4 * ℓ^2 ≤ N := by
  by_cases h : 2 ≤ ℓ
  · have hs : 4 ≤ ℓ^2 := by nlinarith
    calc
      _ ≤ ℓ^2 * ℓ^2 := Nat.mul_le_mul_right _ hs
      _ = ℓ^4 := by ring
      _ ≤ N := hpow
  · interval_cases ℓ <;> norm_num
    omega

/-- Elementary orbit threshold. We retain the spare exponent in the
intermediate estimate so the only loss in the final bound is explicit. -/
private lemma choose_bound (hpow : ℓ^4 ≤ N) (hN : 16 ≤ N) :
    (N : ℝ)^((ℓ : ℝ)/8) ≤ (N.choose ℓ : ℝ) := by
  have hs := size_bound hpow hN
  have hs' : (4 : ℝ) * (ℓ : ℝ)^2 ≤ N := by exact_mod_cast hs
  have hl : 2*ℓ ≤ N := by nlinarith
  have hroot : Real.sqrt (N : ℝ) * ℓ ≤ ((N + 1 - ℓ : ℕ) : ℝ) := by
    have hh : N ≤ 2*(N+1-ℓ) := by omega
    have hr : (N : ℝ) ≤ 2*((N + 1 - ℓ : ℕ) : ℝ) := by exact_mod_cast hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) N),
      pow_le_pow_left₀ (by positivity) hr 2]
  have hone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  calc
    _ ≤ (N : ℝ)^((1/2 : ℝ) * (ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hone (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    _ = (Real.sqrt (N : ℝ))^ℓ := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]
    _ ≤ ((N + 1 - ℓ : ℕ) : ℝ)^ℓ / ℓ.factorial := by
      apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos ℓ : (0 : ℝ) < ℓ.factorial)).mpr
      have hf : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ)^ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
      refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hroot _
    _ ≤ _ := Nat.pow_le_choose ℓ N

private lemma choose_mono_left {k : ℕ} (h : ℓ ≤ k) (hk : k ≤ N / 2) :
    N.choose ℓ ≤ N.choose k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- The binomial threshold for support ℓ+1 implies the power
threshold used in the paper. -/
theorem binomial_size (hpow : ℓ^4 ≤ N) (hN : 16 ≤ N) :
    3 * (ℓ+1) ≤ N ∧ (N : ℝ)^((ℓ : ℝ)/8) ≤ (N.choose (ℓ+1) : ℝ) := by
  have hs : 3 * (ℓ+1) ≤ N := by
    by_cases h : 2 ≤ ℓ
    · nlinarith [size_bound hpow hN]
    · omega
  exact ⟨hs, (choose_bound hpow hN).trans
    (Nat.cast_le.mpr (choose_mono_left (by omega) (by omega)))⟩

private lemma choose_interval {k : ℕ} (h : ℓ ≤ k) (hk : k + ℓ ≤ N) :
    N.choose ℓ ≤ N.choose k := by
  by_cases he : k ≤ N / 2
  · exact choose_mono_left h he
  · rw [← Nat.choose_symm (show k ≤ N by omega)]
    exact choose_mono_left (by omega) (by omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Set (ι → ℤ)}

omit [DecidableEq ι] in
/-- The sum of the coordinates fixes the representative of a class
inside a single permutation orbit. -/
private lemma orbit_eq (hN : 16 ≤ Fintype.card ι) (w : ι → ℤ) (σ τ : Equiv.Perm ι)
    (h : ShiftEq (fun i => w (σ i)) (fun i => w (τ i))) : ∀ i, w (σ i) = w (τ i) := by
  obtain ⟨c, hc⟩ := h
  have hsum : ∑ i, w (σ i) = ∑ i, (w (τ i) + c) := sum_congr rfl fun i _ => hc i
  rw [sum_add_distrib, Equiv.sum_comp σ w, Equiv.sum_comp τ w, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hzero : (Fintype.card ι : ℤ) * c = 0 := by omega
  have hcard : (Fintype.card ι : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hc' := (mul_eq_zero.mp hzero).resolve_left hcard
  intro i
  simpa [hc'] using hc i

/-- Permutations can place the coordinates with values satisfying p
at the members of any subset of the prescribed cardinality. -/
private lemma orbit_count (hN : 16 ≤ Fintype.card ι)
    (hdim : ∀ (k : ℕ) (f : Fin k → ι → ℤ), (∀ a, f a ∈ A) →
      (∀ a b, ShiftEq (f a) (f b) → a = b) → k ≤ d)
    (hperm : ∀ w ∈ A, ∀ σ : Equiv.Perm ι, (fun i => w (σ i)) ∈ A)
    {w : ι → ℤ} (hw : w ∈ A) (p : ℤ → Prop) [DecidablePred p] :
    (Fintype.card ι).choose (univ.filter fun i => p (w i)).card ≤ d := by
  let s := univ.filter fun i => p (w i)
  let t := powersetCard s.card (univ : Finset ι)
  let e : Fin ((Fintype.card ι).choose s.card) ≃ ↥t :=
    (Fintype.equivFinOfCardEq (by simp [t])).symm
  let f (a : Fin ((Fintype.card ι).choose s.card)) : ↥(e a).val ≃ ↥s :=
    Finset.equivOfCardEq (mem_powersetCard.mp (e a).property).2
  let σ (a : Fin ((Fintype.card ι).choose s.card)) := (f a).extendSubtype
  have hs : ∀ a i, i ∈ (e a).val ↔ p (w (σ a i)) := by
    intro a i
    have ht : i ∈ (e a).val ↔ σ a i ∈ s := by
      exact ⟨(f a).extendSubtype_mem i, fun hi =>
        by_contra fun hn => (f a).extendSubtype_not_mem i hn hi⟩
    simpa [s] using ht
  refine hdim _ (fun a i => w (σ a i)) (fun a => hperm w hw (σ a)) ?_
  intro a b hab
  apply e.injective
  apply Subtype.ext
  ext i
  rw [hs a i, hs b i, orbit_eq hN w (σ a) (σ b) hab i]

/-- The gap for all saturated subsets of a weight. -/
private def HasGap (ℓ : ℕ) (w : ι → ℤ) : Prop :=
  ∀ (p : ℤ → Prop) [DecidablePred p],
    (univ.filter fun i => p (w i)).card + ℓ ≤ Fintype.card ι →
    (univ.filter fun i => p (w i)).card < ℓ

private def supp (w : ι → ℤ) : Finset ι := univ.filter fun i => w i ≠ 0

/-- If every singleton fibre were small, finite unions of singleton
fibres would stay small. This is impossible for the whole range. -/
private lemma dominant (hℓ : 1 ≤ ℓ) (hsize : 3 * ℓ ≤ Fintype.card ι)
    {w : ι → ℤ} (hg : HasGap ℓ w) :
    ∃ c : ℤ, (supp (fun i => w i + -c)).card < ℓ := by
  by_contra hn
  have heq (c : ℤ) : (supp (fun i => w i + -c)) = univ.filter fun i => w i ≠ c := by
    ext i
    simp [supp, ← sub_eq_add_neg, sub_eq_zero]
  have hsing (c : ℤ) : (univ.filter fun i => w i = c).card < ℓ := by
    have hc : ℓ ≤ (univ.filter fun i => w i ≠ c).card := by
      rw [← heq]
      exact le_of_not_gt fun h => hn ⟨c, h⟩
    have ht := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset ι)) (fun i => w i = c)
    rw [card_univ] at ht
    exact hg (· = c) ((Nat.add_le_add_left hc _).trans_eq ht)
  have hall (s : Finset ℤ) : (univ.filter fun i => w i ∈ s).card < ℓ := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert c s _ ih =>
      apply hg (· ∈ insert c s)
      have hu := card_union_le (univ.filter fun i => w i = c) (univ.filter fun i => w i ∈ s)
      rw [← filter_or] at hu
      simp only [mem_insert]
      have h := hsing c
      omega
  have hi := hall (univ.image w)
  rw [filter_eq_self.mpr (fun i hi => mem_image_of_mem w hi), card_univ] at hi
  omega

omit [DecidableEq ι] in
private lemma large_coordinate {w : ι → ℤ}
    (h : (supp w).card < ∑ i, (w i).natAbs) : ∃ i, 2 ≤ (w i).natAbs := by
  by_contra hn
  have hsum : ∑ i ∈ supp w, (w i).natAbs = ∑ i, (w i).natAbs := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    have hz : w i = 0 := by simpa [supp] using hi
    simp [hz]
  have hle := sum_le_card_nsmul (supp w) (fun i => (w i).natAbs) 1
    (fun i _ => Nat.le_of_lt_succ (lt_of_not_ge fun hi => hn ⟨i, hi⟩))
  rw [hsum] at hle
  exact (not_le_of_gt h) (by simpa using hle)

omit [DecidableEq ι] in
private lemma zero_coordinate {w : ι → ℤ} (h : (supp w).card < Fintype.card ι) :
    ∃ i, w i = 0 := by
  by_contra hn
  exact (card_lt_iff_ne_univ _).mp h
    (filter_eq_self.mpr fun i _ hi => hn ⟨i, hi⟩)

/-- The split increases the support by one and preserves or increases
the sum of absolute values even if the new entries have different signs. -/
private lemma split_step {w v : ι → ℤ} {i j : ι} (hi : 2 ≤ (w i).natAbs)
    (hj : w j = 0) (hvi : v i ≠ 0) (hvj : v j ≠ 0) (hv : v i + v j = w i)
    (hrest : ∀ k, k ≠ i → k ≠ j → v k = w k) :
    (supp v).card = (supp w).card + 1 ∧
    (∑ k, (w k).natAbs) ≤ ∑ k, (v k).natAbs := by
  have hwi : w i ≠ 0 := by omega
  have hij : i ≠ j := by rintro rfl; contradiction
  have hs : supp v = insert j (supp w) := by
    ext k
    by_cases hkj : k = j
    · simp [supp, hkj, hvj]
    by_cases hki : k = i
    · simp [supp, hki, hvi, hwi]
    simp [supp, hkj, hrest k hki hkj]
  constructor
  · rw [hs, card_insert_of_not_mem (by simp [supp, hj])]
  · have hjmem : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have hsum : ∑ k ∈ (univ.erase i).erase j, (w k).natAbs =
        ∑ k ∈ (univ.erase i).erase j, (v k).natAbs := by
      refine sum_congr rfl ?_
      intro k hk
      obtain ⟨hkj,hk⟩ := mem_erase.mp hk
      rw [hrest k (mem_erase.mp hk).1 hkj]
    rw [← sum_erase_add univ (fun k => (w k).natAbs) (mem_univ i),
      ← sum_erase_add univ (fun k => (v k).natAbs) (mem_univ i),
      ← sum_erase_add _ (fun k => (w k).natAbs) hjmem,
      ← sum_erase_add _ (fun k => (v k).natAbs) hjmem, hsum, hj, ← hv]
    have h := Int.natAbs_add_le (v i) (v j)
    omega

/-- A weight with fewer than ℓ nonzero entries has total mass below ℓ.
Indeed, otherwise choose such a weight of greatest support. A split
increases that support, and the gap keeps it strictly below ℓ. -/
private lemma sparse_mass (hsize : 3 * ℓ ≤ Fintype.card ι)
    (hg : ∀ w ∈ A, HasGap ℓ w)
    (hsplit : ∀ w ∈ A, ∀ i j, 2 ≤ (w i).natAbs → w j = 0 →
      ∃ v ∈ A, v i ≠ 0 ∧ v j ≠ 0 ∧ v i + v j = w i ∧ ∀ k, k ≠ i → k ≠ j → v k = w k)
    {w : ι → ℤ} (hw : w ∈ A) (hs : (supp w).card < ℓ) :
    (∑ i, (w i).natAbs) < ℓ := by
  classical
  by_contra hn
  let P (k : ℕ) := ∃ v ∈ A, (supp v).card = k ∧ k < ℓ ∧ ℓ ≤ ∑ i, (v i).natAbs
  have hp : P (supp w).card := ⟨w, hw, rfl, hs, le_of_not_gt hn⟩
  obtain ⟨v,hv,hcard,hsmall,hmass⟩ := Nat.findGreatest_spec hs.le hp
  have hvs : (supp v).card < ℓ := hcard.trans_lt hsmall
  obtain ⟨i,hi⟩ := large_coordinate (hvs.trans_le hmass)
  obtain ⟨j,hj⟩ := zero_coordinate (show (supp v).card < Fintype.card ι by omega)
  obtain ⟨u,hu,hui,huj,huij,hur⟩ := hsplit v hv i j hi hj
  obtain ⟨huc, hum⟩ := split_step hi hj hui huj huij hur
  have hg' : (supp u).card < ℓ :=
    hg u hu (· ≠ 0) (show (supp u).card + ℓ ≤ Fintype.card ι by omega)
  exact Nat.findGreatest_is_greatest (P := P) (show Nat.findGreatest P ℓ < (supp u).card
    by omega) hg'.le ⟨u, hu, rfl, hg', hmass.trans hum⟩

/-- Small dimension forces a low-mass representative of every weight
class. The hypotheses on A only concern its permutation action, common
integer shifts, and the two-coordinate split. -/
theorem small_weight_binomial (hℓ : 1 ≤ ℓ) (hsize : 3 * ℓ ≤ Fintype.card ι)
    (hN : 16 ≤ Fintype.card ι) (hchoose : d < (Fintype.card ι).choose ℓ)
    (hdim : ∀ (k : ℕ) (f : Fin k → ι → ℤ), (∀ a, f a ∈ A) →
      (∀ a b, ShiftEq (f a) (f b) → a = b) → k ≤ d)
    (hperm : ∀ w ∈ A, ∀ σ : Equiv.Perm ι, (fun i => w (σ i)) ∈ A)
    (hshift : ∀ w ∈ A, ∀ c : ℤ, (fun i => w i + c) ∈ A)
    (hsplit : ∀ w ∈ A, ∀ i j, 2 ≤ (w i).natAbs → w j = 0 →
      ∃ v ∈ A, v i ≠ 0 ∧ v j ≠ 0 ∧ v i + v j = w i ∧ ∀ k, k ≠ i → k ≠ j → v k = w k)
    {w : ι → ℤ} (hw : w ∈ A) :
    ∃ v ∈ A, ShiftEq w v ∧ (∑ i, (v i).natAbs) < ℓ := by
  have hg : ∀ v ∈ A, HasGap ℓ v := by
    intro v hv p _ hk
    by_contra hn
    exact (not_le_of_gt hchoose) ((choose_interval (le_of_not_gt hn) hk).trans
      (orbit_count hN hdim hperm hv p))
  obtain ⟨c,hc⟩ := dominant hℓ hsize (hg w hw)
  have hv := hshift w hw (-c)
  exact ⟨_, hv, ⟨c, fun i => by simp⟩, sparse_mass hsize hg hsplit hv hc⟩

end Oracle.GapCount

#print axioms Oracle.GapCount.small_weight_binomial
