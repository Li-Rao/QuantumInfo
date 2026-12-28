import Oracle.Target
import Oracle.GapShift
import Mathlib.LinearAlgebra.Trace

namespace Oracle.Neg
noncomputable section
open Matrix Finset

variable {D : ℕ}

def Phase {ι : Type} [Fintype ι] (z : ι → ℂ) : Prop :=
  (∀ i, ‖z i‖ = 1) ∧ (∏ i,z i) = 1

theorem Phase.nz {ι : Type} [Fintype ι] {z : ι → ℂ} (hz : Phase z) (i : ι) : z i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hz.1 i]; norm_num)

def chi {ι : Type} [Fintype ι] (w : ι → ℤ) (z : ι → ℂ) : ℂ := ∏ i, z i ^ w i

theorem chi_shift {ι : Type} [Fintype ι] {w v : ι → ℤ} {z : ι → ℂ}
    (h : GapCount.ShiftEq w v) (hz : Phase z) : chi w z = chi v z := by
  obtain ⟨c,hc⟩ := h
  simp only [chi, hc, zpow_add₀ (hz.nz _), prod_mul_distrib]
  rw [Finset.prod_zpow, hz.2, one_zpow, mul_one]

def torus {z : Index D → ℂ} (hz : Phase z) : G D := by
  have hu : diagonal z ∈ Matrix.unitaryGroup (Index D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change diagonal z * (diagonal z)ᴴ = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.1]
    simp [diagonal_apply_ne _ h, Matrix.one_apply,h]
  exact ⟨⟨diagonal z, hu⟩, (Matrix.det_diagonal.trans hz.2)⟩

theorem torus_matrix {z : Index D → ℂ} (hz : Phase z) :
    (torus hz).val.val = diagonal z := rfl

theorem diag_unique {A B : G D} (h : A.val.val = B.val.val) : A = B :=
  Subtype.ext (Subtype.ext h)

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : G D →* Module.End ℂ V)

def Weight (w : Index D → ℤ) (v : V) : Prop :=
  ∀ (z : Index D → ℂ) (hz : Phase z), ρ (torus hz) v = chi w z • v

def occurs : Set (Index D → ℤ) := {w | ∃ v, v ≠ 0 ∧ Weight ρ w v}

theorem shift_occurs (w) (h : w ∈ occurs ρ) (c : ℤ) :
    (fun i => w i + c) ∈ occurs ρ := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,fun z hz => ?_⟩
  rw [he z hz, chi_shift (w := fun i => w i + c) (v := w) ⟨c,fun i => rfl⟩ hz]

end
end Oracle.Neg
