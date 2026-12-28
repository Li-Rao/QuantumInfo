import Oracle.Core
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The permutation trace identity, including singleton cycles and empty
register sets.  We index the orbits by nontrivial cycles and fixed points. -/
namespace Oracle.Neg
open Equiv Equiv.Perm Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- One index per orbit, including the singleton orbits. -/
abbrev Orbit (p : Perm α) := ↥p.cycleFactorsFinset ⊕ ↥(p.supportᶜ : Finset α)

def cycles (p : Perm α) := Fintype.card (Orbit p)

def orbit (p : Perm α) (x : α) : Orbit p :=
  if h : x ∈ p.support then
    .inl ⟨p.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else .inr ⟨x, mem_compl.mpr h⟩

theorem orbit_surjective (p : Perm α) : Function.Surjective (orbit p) := by
  rintro (⟨c, hc⟩ | ⟨x, hx⟩)
  · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    refine ⟨x, ?_⟩
    rw [orbit, dif_pos (mem_cycleFactorsFinset_support_le hc hx)]
    exact congrArg Sum.inl (Subtype.ext (cycle_is_cycleOf hx hc).symm)
  · exact ⟨x, by rw [orbit, dif_neg (mem_compl.mp hx)]⟩

theorem cycles_le (p : Perm α) : cycles p ≤ Fintype.card α :=
  Fintype.card_le_of_surjective _ (orbit_surjective p)

theorem orbit_apply (p : Perm α) (x : α) : orbit p (p x) = orbit p x := by
  by_cases hx : x ∈ p.support
  · rw [orbit, dif_pos (apply_mem_support.mpr hx), orbit, dif_pos hx]
    exact congrArg Sum.inl (Subtype.ext (SameCycle.rfl.apply_left.cycleOf_eq))
  · rw [not_mem_support.mp hx]

theorem sameCycle_of_orbit_eq {p : Perm α} {x y : α} (h : orbit p x = orbit p y) :
    p.SameCycle x y := by
  unfold orbit at h
  split_ifs at h with hx hy hy
  · have e : p.cycleOf x = p.cycleOf y := congrArg Subtype.val (Sum.inl.inj h)
    refine (mem_support_cycleOf_iff (f := p) (x := x) (y := y) |>.mp ?_).1
    rw [e]
    exact mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl, hy⟩
  · exact (congrArg Subtype.val (Sum.inr.inj h)).sameCycle p

theorem cycles_eq (p : Perm α) :
    cycles p = Multiset.card p.cycleType + (Fintype.card α - p.support.card) := by
  rw [cycles, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
    cycleType_def, Multiset.card_map]
  rfl

/-- On an even number of registers the parity is the parity of the orbit count. -/
theorem sign_cycles (p : Perm α) (he : Even (Fintype.card α)) :
    sign p = (-1 : ℤˣ) ^ cycles p := by
  rw [sign_of_cycleType, sum_cycleType, cycles_eq]
  have hs := Finset.card_le_univ p.support
  obtain ⟨k, hk⟩ := he
  let u := (-1 : ℤˣ)
  have e : p.support.card + Multiset.card p.cycleType + 2*k =
      Multiset.card p.cycleType + (Fintype.card α - p.support.card) + 2*p.support.card := by
    omega
  calc
    _ = u ^ (p.support.card + Multiset.card p.cycleType + 2*k) := by
      rw [pow_add u _ (2*k), pow_mul, Int.units_sq, one_pow, mul_one]
    _ = _ := by rw [e, pow_add, pow_mul, Int.units_sq, one_pow, mul_one]

/-- Fixed colorings of the elementary registers are exactly arbitrary
colorings of their orbits. -/
def fixedEquiv (p : Perm α) (β : Type) :
    (Orbit p → β) ≃ {x : α → β // x ∘ p = x} := by
  refine Equiv.ofBijective
    (fun y => ⟨y ∘ orbit p, funext fun i => congrArg y (orbit_apply p i)⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => (orbit_surjective p).injective_comp_right (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := (orbit_surjective p).hasRightInverse
    refine ⟨x ∘ s, Subtype.ext ?_⟩
    change (x ∘ s) ∘ orbit p = x
    funext i
    have e : p.SameCycle i (s (orbit p i)) := sameCycle_of_orbit_eq (hs _).symm
    obtain ⟨n, hlt, hn⟩ := e.exists_pow_eq'
    change x (s (orbit p i)) = x i
    rw [← hn]
    clear hn hlt
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact (congrFun hx _).trans ih

variable (R : Type) [Semiring R]

/-- Matrix permuting tensor slots. Its column at the basis string y is the
basis vector labeled by y ∘ p⁻¹. -/
def regPerm (d : ℕ) (p : Perm α) : Matrix (α → Fin d) (α → Fin d) R :=
  Matrix.of fun x y => if x ∘ p = y then 1 else 0

theorem regPerm_mul (d : ℕ) (p q : Perm α) :
    regPerm R d p * regPerm R d q = regPerm R d (p * q) := by
  ext x y
  simp only [Matrix.mul_apply, regPerm, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq]
  rfl

theorem regPerm_trace (d : ℕ) (p : Perm α) :
    (regPerm R d p).trace = (d : R) ^ cycles p := by
  have hc : Fintype.card {x : α → Fin d // x ∘ p = x} = d ^ cycles p := by
    rw [← Fintype.card_congr (fixedEquiv p (Fin d)), Fintype.card_fun, Fintype.card_fin]
    rfl
  rw [← Nat.cast_pow, ← hc, Fintype.card_subtype, card_filter]
  simp [Matrix.trace, Matrix.diag, regPerm]

end
end Oracle.Neg
