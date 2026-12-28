import Oracle.Local
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The controlled reflection as a special unitary of dimension 4D².
Basis indices list the two proofs, the control qubit and the spare qubit,
in this order. The spare factor squares the determinant. -/
namespace Oracle.Neg
open Matrix
noncomputable section

abbrev Index (D : ℕ) := ((Fin D × Fin D) × Bool) × Bool
abbrev TargetMatrix (D : ℕ) := Matrix (Index D) (Index D) ℂ

variable {D : ℕ}

theorem card_index (D : ℕ) : Fintype.card (Index D) = 4 * D^2 := by
  simp only [Index, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- The determinant-one subgroup of the full unitary group. -/
def special (D : ℕ) : Subgroup (Matrix.unitaryGroup (Index D) ℂ) where
  carrier := {A | A.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro A B hA hB
    change (A.val * B.val).det = 1
    rw [Matrix.det_mul, show A.val.det = 1 from hA, show B.val.det = 1 from hB, one_mul]
  inv_mem' := by
    intro A hA
    change A.valᴴ.det = 1
    rw [Matrix.det_conjTranspose, show A.val.det = 1 from hA, star_one]

abbrev G (D : ℕ) := ↥(special D)

def entry (A : G D) (i j : Index D) : ℂ := A.val.val i j

theorem entry_mul (A B : G D) (i j : Index D) :
    entry (A * B) i j = ∑ k, entry A i k * entry B k j :=
  Matrix.mul_apply (M := A.val.val) (N := B.val.val)

theorem entry_inv (A : G D) (i j : Index D) :
    entry A⁻¹ i j = star (entry A j i) := rfl

theorem entry_one (i j : Index D) : entry (1 : G D) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

theorem special_det (A : G D) : A.val.val.det = 1 := A.property

theorem special_unitary (A : G D) : A.val.valᴴ * A.val.val = 1 := A.val.property.1

def reflection (P : ProjectorMatrix D) : ProjectorMatrix D := 1 - (2 : ℂ) • P

def branch (P : ProjectorMatrix D) (b : Bool) : ProjectorMatrix D :=
  if b then reflection P else 1

def controlled (P : ProjectorMatrix D) : TargetMatrix D :=
  blockDiagonal fun _ : Bool => blockDiagonal (branch P)

variable {P : ProjectorMatrix D}

theorem reflection_adj (ha : Pᴴ = P) : (reflection P)ᴴ = reflection P := by
  simp [reflection, ha]

theorem reflection_square (hi : P * P = P) : reflection P * reflection P = 1 := by
  rw [reflection, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hi]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem branch_square (hi : P * P = P) (b : Bool) : branch P b * branch P b = 1 := by
  cases b <;> simp [branch, reflection_square hi]

theorem controlled_adj (ha : Pᴴ = P) : (controlled P)ᴴ = controlled P := by
  have he : (fun b => (branch P b)ᴴ) = branch P := by
    funext b
    cases b <;> simp [branch, reflection_adj ha]
  simp only [controlled, blockDiagonal_conjTranspose, he]

theorem controlled_square (hi : P * P = P) : controlled P * controlled P = 1 := by
  have he : (fun b => branch P b * branch P b) = 1 := funext (branch_square hi)
  have hc : blockDiagonal (branch P) * blockDiagonal (branch P) = 1 := by
    rw [← blockDiagonal_mul, he, blockDiagonal_one]
  rw [controlled, ← blockDiagonal_mul]
  simp only [hc]
  exact blockDiagonal_one

theorem controlled_unitary (ha : Pᴴ = P) (hi : P * P = P) :
    controlled P ∈ Matrix.unitaryGroup (Index D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change controlled P * (controlled P)ᴴ = 1
  rw [controlled_adj ha, controlled_square hi]

theorem controlled_det (hi : P * P = P) : (controlled P).det = 1 := by
  have he : (fun b => branch P b * branch P b) = 1 := funext (branch_square hi)
  rw [controlled, det_blockDiagonal, Fintype.prod_bool, ← det_mul, ← blockDiagonal_mul,
    he, blockDiagonal_one, det_one]

/-- Outside the orthogonal projectors the value is chosen to be identity. -/
def target (P : ProjectorMatrix D) : G D := by
  classical
  exact if h : Pᴴ = P ∧ P * P = P then
    ⟨⟨controlled P,controlled_unitary h.1 h.2⟩,controlled_det h.2⟩ else 1

theorem target_matrix (ha : Pᴴ = P) (hi : P * P = P) :
    (target P).val.val = controlled P := by
  rw [target, dif_pos ⟨ha,hi⟩]

theorem target_entry (ha : Pᴴ = P) (hi : P * P = P) (i j : Index D) :
    entry (target P) i j = (1 : TargetMatrix D) i j -
      (if i.2 = j.2 ∧ i.1.2 = true ∧ j.1.2 = true then (2 : ℂ) else 0) * P i.1.1 j.1.1 := by
  rw [entry, target_matrix ha hi, controlled, blockDiagonal_apply]
  rcases i with ⟨⟨x,c⟩,s⟩
  rcases j with ⟨⟨y,e⟩,t⟩
  cases c <;> cases e <;> by_cases hs : s = t <;>
    simp [blockDiagonal_apply, hs, branch, reflection, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]

section Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

scoped instance fullTopGroup : TopologicalGroup (Matrix.unitaryGroup (Index D) ℂ) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.star

scoped instance fullCompact : CompactSpace (Matrix.unitaryGroup (Index D) ℂ) := by
  letI : ProperSpace (TargetMatrix D) := FiniteDimensional.proper ℂ _
  have hclosed : IsClosed {A : TargetMatrix D | A ∈ Matrix.unitaryGroup (Index D) ℂ} := by
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : TargetMatrix D) 1).of_isClosed_subset hclosed
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entrywise_sup_norm_bound_of_unitary hA

scoped instance gCompact : CompactSpace (G D) := by
  have hclosed : IsClosed {A : Matrix.unitaryGroup (Index D) ℂ | A.val.det = 1} :=
    isClosed_eq continuous_subtype_val.matrix_det continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

scoped instance gSecondCountable : SecondCountableTopology (G D) := by
  letI : SecondCountableTopology (TargetMatrix D) := by
    change SecondCountableTopology (Index D → Index D → ℂ)
    infer_instance
  letI : SecondCountableTopology (Matrix.unitaryGroup (Index D) ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

scoped instance gMeasurable : MeasurableSpace (G D) := borel _
scoped instance gBorel : BorelSpace (G D) := ⟨rfl⟩

theorem entry_cont (i j : Index D) : Continuous (fun A : G D => entry A i j) :=
  (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j

theorem target_cont {X : Type} [TopologicalSpace X] {f : X → ProjectorMatrix D}
    (hc : Continuous f) (ha : ∀ x, (f x)ᴴ = f x) (hi : ∀ x, f x * f x = f x) :
    Continuous (fun x => target (f x)) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun x => entry (target (f x)) i j)
  simp_rw [fun x => target_entry (ha x) (hi x)]
  exact continuous_const.sub (continuous_const.mul (hc.matrix_elem _ _))

theorem target_orbit (ha : Pᴴ = P) (hi : P * P = P) :
    Continuous (fun g : U D × U D => target (localConj g.1 g.2 P)) := by
  refine target_cont (f := fun g : U D × U D => localConj g.1 g.2 P) ?_
    (fun g => localConj_adj g.1 g.2 ha) (fun g => localConj_square g.1 g.2 hi)
  have h : Continuous (fun g : U D × U D => localMatrix g.1 g.2) := by
    have hc : Continuous (fun V : U D => V.val) := continuous_subtype_val
    apply continuous_matrix
    intro x y
    exact ((hc.comp continuous_fst).matrix_elem x.1 y.1).mul
      ((hc.comp continuous_snd).matrix_elem x.2 y.2)
  simp only [localConj, ← localMatrix_adj]
  exact (h.mul continuous_const).mul h.star

end Topology

section Action

private theorem block_action {n : Type} [Fintype n] (M : Bool → Matrix n n ℂ)
    (v : n × Bool → ℂ) (i : n) (b : Bool) :
    (blockDiagonal M *ᵥ v) (i,b) = (M b *ᵥ (fun j => v (j,b))) i := by
  simp only [Matrix.mulVec, Matrix.dotProduct, Fintype.sum_prod_type, blockDiagonal_apply',
    ite_mul, zero_mul, Fintype.sum_ite_eq]

theorem target_action (ha : Pᴴ = P) (hi : P * P = P) (v : Index D → ℂ)
    (i : Fin D × Fin D) (b s : Bool) :
    ((target P).val.val *ᵥ v) ((i,b),s) =
      (branch P b *ᵥ (fun j => v ((j,b),s))) i := by
  rw [target_matrix ha hi, controlled, block_action, block_action]

/-- Matrix element between the plus and minus control states with the
spare qubit fixed to zero. Each of the two normalization factors contributes
1 / √2, giving the factor 1 / 2. -/
def minusBranch (A : G D) : ProjectorMatrix D :=
  Matrix.of fun i j =>
    (entry A ((i,false),false) ((j,false),false) +
     entry A ((i,false),false) ((j,true),false) -
     entry A ((i,true),false) ((j,false),false) -
     entry A ((i,true),false) ((j,true),false)) / 2

theorem minus_target (ha : Pᴴ = P) (hi : P * P = P) : minusBranch (target P) = P := by
  ext i j
  simp [minusBranch, target_entry ha hi, Matrix.one_apply]

theorem minus_overlap (ha : Pᴴ = P) (hi : P * P = P) (v : Fin D × Fin D → ℂ) :
    star (minusBranch (target P) *ᵥ v) ⬝ᵥ (minusBranch (target P) *ᵥ v) =
      star v ⬝ᵥ (P *ᵥ v) := by
  rw [minus_target ha hi, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ha,
    Matrix.mulVec_mulVec, hi]

end Action

end
end Oracle.Neg
