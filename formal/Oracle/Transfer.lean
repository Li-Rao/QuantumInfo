import Oracle.Core
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi

namespace Oracle

open Finset
variable {B U : Type} [Fintype B] [DecidableEq B]

/-- Multilinear coefficients on the entire bit cube, including auxiliary bits. -/
noncomputable def poly (c : Finset B → ℝ) (x : Finset B) := ∑ s, c s * mono s x

theorem poly_eq_sum (c : Finset B → ℝ) (x : Finset B) :
    poly c x = ∑ s ∈ x.powerset, c s := by
  have he : x.powerset = univ.filter (fun s => s ⊆ x) := by
    ext s
    simp
  rw [he, sum_filter]
  simp [poly, mono, mul_ite]

/-- A coefficient can be recovered by differences on its own subcube. -/
theorem coeff_abs_le (c : Finset B → ℝ) (s : Finset B) {M : ℝ}
    (h : ∀ x ⊆ s, |poly c x| ≤ M) :
    |c s| ≤ M * 2 ^ s.card := by
  induction s using Finset.induction_on generalizing c M with
  | empty =>
      simpa [poly_eq_sum] using h ∅ (Subset.refl _)
  | @insert a s ha ih =>
      have hd : ∀ x ⊆ s, |poly (fun z => c (insert a z)) x| ≤ 2 * M := by
        intro x hx
        have hn : a ∉ x := fun hm => ha (hx hm)
        have he : poly (fun z => c (insert a z)) x =
            poly c (insert a x) - poly c x := by
          simp only [poly_eq_sum, sum_powerset_insert hn]
          ring
        rw [he]
        calc
          _ ≤ |poly c (insert a x)| + |poly c x| := abs_sub _ _
          _ ≤ M + M := add_le_add (h _ (insert_subset_insert a hx))
            (h _ (hx.trans (subset_insert _ _)))
          _ = 2 * M := (two_mul _).symm
      rw [card_insert_of_not_mem ha, pow_succ]
      exact (ih _ hd).trans_eq (by ring)

omit [Fintype B] in
/-- Count the subsets twice for every selected bit. Splitting on one bit gives
    a recurrence with one unrestricted branch and one lower-degree branch. -/
private theorem weight_sum_le_aux (F : Finset B) (t : ℕ) :
    (∑ s ∈ F.powerset, if s.card ≤ t then (2 : ℝ) ^ s.card else 0)
      ≤ (1 + 2 * (F.card : ℝ)) ^ t := by
  induction F using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a F ha ih =>
      cases t with
      | zero => simp
      | succ t =>
          rw [sum_powerset_insert ha, card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one]
          have he : (∑ s ∈ F.powerset, if (insert a s).card ≤ t + 1
              then (2 : ℝ) ^ (insert a s).card else 0) =
              2 * ∑ s ∈ F.powerset, if s.card ≤ t then (2 : ℝ) ^ s.card else 0 := by
            rw [mul_sum]
            refine sum_congr rfl ?_
            intro s hs
            have hn : a ∉ s := fun hm => ha ((mem_powerset.mp hs) hm)
            simp only [card_insert_of_not_mem hn, add_le_add_iff_right, pow_succ,
              ite_mul, zero_mul, mul_comm (2 : ℝ)]
          rw [he]
          refine (add_le_add (ih (t+1)) (mul_le_mul_of_nonneg_left (ih t) (by norm_num))).trans ?_
          calc
            _ = (1 + 2 * (F.card : ℝ)) ^ t * (1 + 2 * ((F.card : ℝ) + 1)) := by
              rw [pow_succ]
              ring
            _ ≤ (1 + 2 * ((F.card : ℝ) + 1)) ^ t * (1 + 2 * ((F.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by linarith) t) (by positivity)
            _ = _ := (pow_succ _ _).symm

theorem weight_sum_le (B : Type) [Fintype B] [DecidableEq B] (t : ℕ) :
    (∑ s ∈ (univ : Finset (Finset B)).filter (fun s => s.card ≤ t), (2 : ℝ) ^ s.card)
      ≤ (1 + 2 * (Fintype.card B : ℝ)) ^ t := by
  rw [sum_filter]
  simpa only [powerset_univ, card_univ] using weight_sum_le_aux (univ : Finset B) t

/-- The coefficient bound uses the whole low-weight ball. In particular it is
    independent of any later assignment of the auxiliary coordinates. -/
theorem coeff_mass_le (c : Finset B → ℝ) {t : ℕ} {M : ℝ}
    (hc : ∀ s : Finset B, t < s.card → c s = 0)
    (hM : ∀ x : Finset B, x.card ≤ t → |poly c x| ≤ M) :
    ∑ s, |c s| ≤ M * (1 + 2 * (Fintype.card B : ℝ)) ^ t := by
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅ (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sum_le B t) h0)
  rw [sum_filter, mul_sum]
  refine sum_le_sum ?_
  intro s _
  split_ifs with hs
  · exact coeff_abs_le c s fun x hx => hM x ((card_le_card hx).trans hs)
  · simp [hc s (lt_of_not_ge hs)]

theorem poly_eq_smul_sum (c : Finset B → ℝ) :
    poly c = ∑ s, c s • mono s := by
  funext x
  simp only [poly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Proposition 4, with a linear averaging functional at each target and any
    real subspace of test functions. Each approximant works for all targets. -/
theorem transfer (A : U → (Finset B → ℝ) →ₗ[ℝ] ℝ) (P : Submodule ℝ (U → ℝ))
    (c : Finset B → ℝ) {t : ℕ} {M ε : ℝ}
    (hc : ∀ s : Finset B, t < s.card → c s = 0)
    (hM : ∀ x : Finset B, x.card ≤ t → |poly c x| ≤ M)
    (hε : 0 ≤ ε)
    (hmono : ∀ s : Finset B, s.card ≤ t →
      ∃ q ∈ P, ∀ u, |A u (mono s) - q u| ≤ ε) :
    ∃ Q ∈ P, ∀ u, |A u (poly c) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t * ε := by
  have hs : ∀ s : Finset B, ∃ q ∈ P, ∀ u,
      |c s * A u (mono s) - c s * q u| ≤ |c s| * ε := by
    intro s
    by_cases h : s.card ≤ t
    · obtain ⟨q, hq, err⟩ := hmono s h
      refine ⟨q, hq, fun u => ?_⟩
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (err u) (abs_nonneg _)
    · exact ⟨0, P.zero_mem, by simp [hc s (lt_of_not_ge h)]⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice hs
  refine ⟨∑ s, c s • q s, P.sum_mem (fun s _ => P.smul_mem _ (hq s).1), ?_⟩
  intro u
  rw [poly_eq_smul_sum, map_sum, Finset.sum_apply, ← sum_sub_distrib]
  simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ s, |c s * A u (mono s) - c s * q s u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |c s| * ε := sum_le_sum fun s _ => (hq s).2 u
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coeff_mass_le c hc hM) hε

/-- A map from bit positions to these four labels describes the partition.
    None of the four sets needs to be nonempty. -/
inductive Slot
  | first | second | third | aux
  deriving DecidableEq

def Slot.select (i : Slot) (x y z a : Finset B) : Finset B :=
  match i with
  | first => x
  | second => y
  | third => z
  | aux => a

def part (d : B → Slot) (s : Finset B) (i : Slot) : Finset B :=
  s.filter (fun b => d b = i)

/-- A table can be extended arbitrarily to the other bit positions. -/
def pack (d : B → Slot) (x y z a : Finset B) : Finset B :=
  univ.filter (fun b => b ∈ (d b).select x y z a)

theorem mono_pack (d : B → Slot) (s x y z a : Finset B) :
    mono s (pack d x y z a) =
      mono (part d s .aux) a *
        (mono (part d s .first) x * mono (part d s .second) y * mono (part d s .third) z) := by
  have he : s ⊆ pack d x y z a ↔
      part d s .aux ⊆ a ∧ part d s .first ⊆ x ∧ part d s .second ⊆ y ∧
        part d s .third ⊆ z := by
    constructor
    · intro h
      have hpart : ∀ i : Slot, part d s i ⊆ i.select x y z a := by
        intro i b hb
        obtain ⟨hs, hi⟩ := mem_filter.mp hb
        exact hi ▸ (mem_filter.mp (h hs)).2
      exact ⟨hpart .aux, hpart .first, hpart .second, hpart .third⟩
    · rintro ⟨ha, hx, hy, hz⟩ b hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases hi : d b with
      | first => exact hx (mem_filter.mpr ⟨hb, hi⟩)
      | second => exact hy (mem_filter.mpr ⟨hb, hi⟩)
      | third => exact hz (mem_filter.mpr ⟨hb, hi⟩)
      | aux => exact ha (mem_filter.mpr ⟨hb, hi⟩)
  simp only [mono, he, ite_and, ite_mul, one_mul, zero_mul]

/-- Apply the transfer theorem to three separately encoded factors of a group
    product. The expectation of bounded measurable integrands is represented by
    `avg`. Only the induced average on the finite cube is required to be linear.
    The analytic input `hmix` is a uniform approximation for each triple. -/
theorem transfer_three {G : Type} [Group G] (d : B → Slot)
    (E₁ E₂ E₃ : G → Finset B) (a : Finset B)
    (avg : (G → G → ℝ) → ℝ) (h0 : avg (fun _ _ => 0) = 0)
    (A : G → (Finset B → ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ u f, A u f = avg (fun x y =>
      f (pack d (E₁ x) (E₂ y) (E₃ (y⁻¹ * x⁻¹ * u)) a)))
    (P : Submodule ℝ (G → ℝ)) (c : Finset B → ℝ) {t : ℕ} {M ε : ℝ}
    (hc : ∀ s : Finset B, t < s.card → c s = 0)
    (hM : ∀ x : Finset B, x.card ≤ t → |poly c x| ≤ M)
    (hε : 0 ≤ ε)
    (hmix : ∀ s₁ s₂ s₃ : Finset B, ∃ q ∈ P, ∀ u,
      |avg (fun x y => mono s₁ (E₁ x) * mono s₂ (E₂ y) *
        mono s₃ (E₃ (y⁻¹ * x⁻¹ * u))) - q u| ≤ ε) :
    ∃ Q ∈ P, ∀ u, |A u (poly c) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t * ε := by
  apply transfer A P c hc hM hε
  intro s _
  by_cases ha : part d s .aux ⊆ a
  · have haux : mono (part d s .aux) a = 1 := if_pos ha
    obtain ⟨q, hq, err⟩ := hmix (part d s .first) (part d s .second) (part d s .third)
    refine ⟨q, hq, fun u => ?_⟩
    rw [hA]
    simp only [mono_pack, haux, one_mul]
    exact err u
  · have haux : mono (part d s .aux) a = 0 := if_neg ha
    refine ⟨0, P.zero_mem, fun u => ?_⟩
    rw [hA]
    simpa only [mono_pack, haux, zero_mul, h0, Pi.zero_apply, sub_zero, abs_zero] using hε

/-- Finite weights, possibly signed, supply averaging functionals for
    `transfer` by taking `A u = expValLin (w u)`. -/
noncomputable def expValLin {X : Type} [Fintype X] (w : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun := expVal w
  map_add' f g := by simp only [expVal, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [expVal, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem expVal_poly (w c : Finset B → ℝ) :
    expVal w (poly c) = ∑ s, c s * expVal w (mono s) := by
  change expValLin w (poly c) = ∑ s, c s * expValLin w (mono s)
  rw [poly_eq_smul_sum, map_sum]
  simp only [LinearMap.map_smul, smul_eq_mul]

theorem Cert.agree_poly {t : ℕ} {N : Finset B → Prop} {η w : Finset B → ℝ}
    (hw : Cert t N η w) (c : Finset B → ℝ) (hc : ∀ s : Finset B, t < s.card → c s = 0) :
    expVal η (poly c) = expVal w (poly c) := by
  rw [expVal_poly, expVal_poly]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.card ≤ t
  · rw [hw.agree s hs]
  · simp [hc s (lt_of_not_ge hs)]

#print axioms transfer_three
#print axioms Cert.agree_poly

end Oracle
