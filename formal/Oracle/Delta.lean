import Oracle.Core

/-! Signed weights dual to the square-free monomials on a finite Boolean cube. -/

namespace Oracle
open Finset

variable {B : Type}

noncomputable def delta [DecidableEq B] (s x : Finset B) : ℝ :=
  if x ⊆ s then (-1 : ℝ) ^ (s.card - x.card) else 0

theorem delta_zero [DecidableEq B] {s x : Finset B} (h : ¬ x ⊆ s) :
    delta s x = 0 := if_neg h

variable [Fintype B] [DecidableEq B]

/-- Every subset contributes one unit of absolute mass. -/
theorem delta_cost (s : Finset B) : ∑ x, |delta s x| ≤ (2 : ℝ) ^ s.card := by
  apply le_of_eq
  calc
    _ = ∑ x ∈ s.powerset, |delta s x| := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      rw [delta_zero (mt mem_powerset.mpr hx), abs_zero]
    _ = ∑ _x ∈ s.powerset, (1 : ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      simp [delta, mem_powerset.mp hx, abs_pow]
    _ = (2 : ℝ) ^ s.card := by simp [card_powerset]

/-- For a proper submonomial, adding a fixed missing bit preserves its value
and reverses the sign of the weight. -/
theorem delta_moment (s r : Finset B) :
    expVal (delta s) (mono r) = if r = s then 1 else 0 := by
  have hsum : expVal (delta s) (mono r) = ∑ x ∈ s.powerset, delta s x * mono r x := by
    unfold expVal
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [delta_zero (mt mem_powerset.mpr hx), zero_mul]
  rw [hsum]
  by_cases he : r = s
  · subst r
    rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))]
    · simp [delta, mono]
    · intro x hx hne
      have h : ¬ s ⊆ x := fun hs => hne (Subset.antisymm (mem_powerset.mp hx) hs)
      simp [mono, h]
  rw [if_neg he]
  by_cases hrs : r ⊆ s
  · obtain ⟨i, hi, hir⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hrs, he⟩)
    have hsplit : s.powerset = (insert i (s.erase i)).powerset := by rw [insert_erase hi]
    rw [hsplit, sum_powerset_insert (not_mem_erase i s), ← sum_add_distrib]
    apply sum_eq_zero
    intro x hx
    obtain ⟨hxs, hix⟩ := subset_erase.mp (mem_powerset.mp hx)
    have hins := insert_subset hi hxs
    have hc := card_le_card hins
    rw [card_insert_of_not_mem hix] at hc
    have hpow : s.card - x.card = s.card - (x.card + 1) + 1 := by omega
    simp only [delta, if_pos hxs, if_pos hins, mono, subset_insert_iff_of_not_mem hir,
      card_insert_of_not_mem hix, hpow, pow_succ]
    ring
  · apply sum_eq_zero
    intro x hx
    have h : ¬ r ⊆ x := fun hr => hrs (Subset.trans hr (mem_powerset.mp hx))
    simp [mono, h]

end Oracle
