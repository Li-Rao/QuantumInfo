import Oracle.Negative
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Local unitary action on r copies, ordered by side. -/
namespace Oracle.Neg
open Matrix
noncomputable section

abbrev U (D : ℕ) := Matrix.unitaryGroup (Fin D) ℂ
abbrev Word (r D : ℕ) := Fin r → Fin D
abbrev WordMatrix (r D : ℕ) := Matrix (Word r D) (Word r D) ℂ
abbrev PairedMatrix (r D : ℕ) := Matrix (Words r D) (Words r D) ℂ

variable {D : ℕ}

def power (r : ℕ) (V : U D) : WordMatrix r D :=
  Matrix.of fun x y => ∏ i : Fin r, V (x i) (y i)

def paired (r : ℕ) (V W : U D) : PairedMatrix r D :=
  Matrix.of fun x y => power r V x.1 y.1 * power r W x.2 y.2

def CommutesLocal {r : ℕ} (T : PairedMatrix r D) : Prop :=
  ∀ V W : U D, T * paired r V W = paired r V W * T

theorem power_one (r D : ℕ) : power r (1 : U D) = 1 := by
  ext x y
  change (∏ i, (1 : Matrix (Fin D) (Fin D) ℂ) (x i) (y i)) = _
  simp only [Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, forall_const,
    ← funext_iff]

theorem power_mul (r : ℕ) (V W : U D) : power r (V*W) = power r V * power r W := by
  ext x y
  change (∏ i, (V.val * W.val) (x i) (y i)) = _
  simp only [Matrix.mul_apply, Fintype.prod_sum, power, Matrix.of_apply, Finset.prod_mul_distrib]

theorem paired_one (r D : ℕ) : paired r (1 : U D) 1 = 1 := by
  ext x y
  simp only [paired, Matrix.of_apply, power_one, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem paired_mul (r : ℕ) (V W V' W' : U D) :
    paired r (V*V') (W*W') = paired r V W * paired r V' W' := by
  ext x y
  simp only [paired, Matrix.of_apply, power_mul, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end Oracle.Neg
