import Oracle.Core
import Oracle.Transfer
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Relate the tests in the finite argument to ordinary real polynomials.
The evaluation domain is the whole Boolean cube, including off-promise inputs. -/

namespace Oracle
open Finset
noncomputable section

variable {B I : Type} {t : ℕ}

def cubeEval [DecidableEq B] (p : MvPolynomial B ℝ) (x : Finset B) : ℝ :=
  MvPolynomial.eval (fun b => if b ∈ x then 1 else 0) p

def blockEval [DecidableEq B] (p : MvPolynomial (I × B) ℝ) (x : I → Finset B) : ℝ :=
  MvPolynomial.eval (fun u : I × B => if u.2 ∈ x u.1 then 1 else 0) p

private theorem support_le_degree {p : MvPolynomial B ℝ} {d : B →₀ ℕ}
    (hd : d ∈ p.support) : d.support.card ≤ p.totalDegree := by
  apply le_trans _ (MvPolynomial.le_totalDegree hd)
  calc
    _ = ∑ _b ∈ d.support, 1 := by simp
    _ ≤ ∑ b ∈ d.support, d b :=
      sum_le_sum fun _ hb => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)

private theorem cubePower [DecidableEq B] (d : B →₀ ℕ) (x : Finset B) :
    (∏ b ∈ d.support, (if b ∈ x then (1 : ℝ) else 0) ^ d b) = mono d.support x := by
  unfold mono
  by_cases h : d.support ⊆ x
  · rw [if_pos h]
    exact prod_eq_one fun b hb => by rw [if_pos (h hb), one_pow]
  · rw [if_neg h]
    obtain ⟨b, hb, hbx⟩ := Finset.not_subset.mp h
    exact prod_eq_zero hb (by rw [if_neg hbx, zero_pow (Finsupp.mem_support_iff.mp hb)])

variable [Fintype B] [DecidableEq B]

/-- Sum the coefficients of all exponent vectors with the same support.
Replacing positive powers by the first power cannot increase total degree. -/
theorem poly_of_totalDegree (p : MvPolynomial B ℝ) (hp : p.totalDegree ≤ t) :
    ∃ c : Finset B → ℝ, (∀ s : Finset B, t < s.card → c s = 0) ∧ cubeEval p = poly c := by
  let c := fun s : Finset B =>
    ∑ d ∈ p.support, if d.support = s then MvPolynomial.coeff d p else 0
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    apply sum_eq_zero
    intro d hd
    apply if_neg
    rintro rfl
    exact not_le_of_gt hs ((support_le_degree hd).trans hp)
  · funext x
    simp only [cubeEval, MvPolynomial.eval_eq, cubePower, poly, c, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp [ite_mul]

variable [Fintype I] [DecidableEq I]

private def flatten (x : I → Finset B) : Finset (I × B) :=
  univ.filter fun u => u.2 ∈ x u.1

private def rows (s : Finset (I × B)) (i : I) : Finset B :=
  univ.filter fun b => (i, b) ∈ s

private theorem rows_card (s : Finset (I × B)) : ∑ i, (rows s i).card = s.card := by
  simp only [rows, card_filter]
  rw [← Fintype.sum_prod_type' (fun i b => if (i, b) ∈ s then (1 : ℕ) else 0)]
  change (∑ u : I × B, if u ∈ s then 1 else 0) = s.card
  rw [← card_filter]
  congr 1
  ext u
  simp

private theorem mono_flatten (s : Finset (I × B)) (x : I → Finset B) :
    mono s (flatten x) = multi (rows s) x := by
  unfold mono multi
  by_cases h : s ⊆ flatten x
  · rw [if_pos h]
    symm
    apply prod_eq_one
    intro i _
    apply if_pos
    intro b hb
    exact (mem_filter.mp (h (mem_filter.mp hb).2)).2
  · rw [if_neg h]
    obtain ⟨⟨i, b⟩, hb, hx⟩ := Finset.not_subset.mp h
    symm
    apply prod_eq_zero (mem_univ i)
    apply if_neg
    intro hi
    exact hx (mem_filter.mpr ⟨mem_univ _, hi (mem_filter.mpr ⟨mem_univ _, hb⟩)⟩)

/-- Factoring a square-free monomial by block partitions its support.
The sum of the block degrees is precisely the number of selected bits. -/
theorem low_of_totalDegree (p : MvPolynomial (I × B) ℝ) (hp : p.totalDegree ≤ t) :
    Low t (blockEval p) := by
  obtain ⟨c, hc, he⟩ := poly_of_totalDegree p hp
  have hv : blockEval p = fun x => ∑ s, c s * multi (rows s) x := by
    funext x
    have h : blockEval p x = cubeEval p (flatten x) := by
      simp [blockEval, cubeEval, flatten]
    rw [h, he]
    simp only [poly, mono_flatten]
  rw [hv]
  have hz : Low t (fun _ : I → Finset B => (0 : ℝ)) := by
    simpa only [zero_mul] using Low.scale 0
      (Low.basis (t := t) (fun _ : I => (∅ : Finset B)) (by simp))
  suffices h : ∀ S : Finset (Finset (I × B)),
      Low t (fun x => ∑ s ∈ S, c s * multi (rows s) x) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using hz
  | @insert s S hs ih =>
    simp only [sum_insert hs]
    apply Low.add _ ih
    by_cases h : s.card ≤ t
    · exact Low.scale (c s) (Low.basis (rows s) ((rows_card s).trans_le h))
    · simpa only [hc s (lt_of_not_ge h), zero_mul] using hz

end
end Oracle
