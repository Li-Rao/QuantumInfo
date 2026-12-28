import Oracle.UnitaryPower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Explicit generators for the commutant calculation on tensor powers. -/
namespace Oracle.Neg
open Matrix
open scoped ComplexConjugate
noncomputable section

variable {D : ℕ}

private theorem monomialUnitary (g : Equiv.Perm (Fin D)) (c : Fin D → ℂ)
    (hc : ∀ i, c i * star (c i) = 1) :
    ∃ V : U D, ∀ i j, V i j = if g i = j then c i else 0 := by
  let A : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => if g i = j then c i else 0
  have ha : A ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change A * Aᴴ = 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply,
      ite_mul, zero_mul, Fintype.sum_ite_eq, Matrix.one_apply, g.injective.eq_iff]
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte, hc]
    · simp [h, Ne.symm h]
  exact ⟨⟨A,ha⟩, fun _ _ => rfl⟩

theorem renameUnitary (g : Equiv.Perm (Fin D)) :
    ∃ V : U D, ∀ i j, V i j = if g i = j then 1 else 0 :=
  monomialUnitary g (fun _ => 1) (by simp)

theorem phaseUnitary (b : Fin D) (n : ℕ) (hn : 0 < n) :
    ∃ (c : ℂ) (V : U D), c ^ n ≠ 1 ∧
      ∀ i j, V i j = if i=j then (if i=b then c else 1) else 0 := by
  let c := Complex.exp ((Real.pi * Complex.I) / n)
  have hc : c * star c = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [neg_div]
  have hp : c ^ n ≠ 1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'),
      Complex.exp_pi_mul_I]
    norm_num
  have hw (i : Fin D) : (if i=b then c else 1) * star (if i=b then c else 1) = 1 := by
    split
    · exact hc
    · simp
  obtain ⟨V,hV⟩ := monomialUnitary (Equiv.refl _) (fun i => if i=b then c else 1) hw
  exact ⟨c,V,hp,hV⟩

private def plane (a b : Fin D) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j =>
    if i = a then (if a = j then 3/5 else 0) + (if b = j then 4/5 else 0)
    else if i = b then (if a = j then -(4/5) else 0) + (if b = j then 3/5 else 0)
    else if i = j then 1 else 0

private theorem plane_row (a b i : Fin D) (f : Fin D → ℂ) :
    (∑ j, plane a b i j * f j) =
    if i = a then 3/5 * f a + 4/5 * f b else
    if i = b then -(4/5) * f a + 3/5 * f b else f i := by
  by_cases ha : i = a
  · simp only [plane, Matrix.of_apply, if_pos ha, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
  · simp only [plane, Matrix.of_apply, if_neg ha]
    by_cases hb : i = b <;> simp only [hb, ↓reduceIte, add_mul, ite_mul, zero_mul,
      one_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]

private theorem plane_unitary (a b : Fin D) (hab : a ≠ b) :
    plane a b ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change plane a b * (plane a b)ᴴ = 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [plane_row]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j
      norm_num [plane, hab, Ne.symm hab, Complex.star_def]
    · by_cases hj' : j = b
      · subst j
        norm_num [plane, hab, Ne.symm hab, Complex.star_def]
      · simp [plane, hab, Ne.symm hab, hj, hj', Ne.symm hj]
  · by_cases hi' : i = b
    · subst i
      by_cases hj : j = a
      · subst j
        norm_num [plane, hab, Ne.symm hab, Complex.star_def]
      · by_cases hj' : j = b
        · subst j
          norm_num [plane, hab, Ne.symm hab, Complex.star_def]
        · simp [plane, hab, Ne.symm hab, hj, hj', Ne.symm hj']
    · by_cases hj : j = a
      · subst j
        simp [plane, hi, hi', Ne.symm hi, Ne.symm hi']
      · by_cases hj' : j = b
        · subst j
          simp [plane, hi, hi', Ne.symm hi, Ne.symm hi', hab, Ne.symm hab]
        · by_cases hij : i = j
          · subst j
            simp [plane, hi, hi']
          · simp [plane, hi, hi', hj, hj', hij, Ne.symm hij]

/-- Rotate two distinguished basis vectors. Away from the omitted row b,
the remaining nonzero entries merge column b into row a. -/
theorem rotation (a b : Fin D) (hab : a ≠ b) :
    ∃ V : U D, (∀ j, V (if j=b then a else j) j ≠ 0) ∧
      (∀ i j, i ≠ b → V i j ≠ 0 → i = (if j=b then a else j)) := by
  refine ⟨⟨plane a b,plane_unitary a b hab⟩, ?_, ?_⟩
  · intro j
    change plane a b (if j=b then a else j) j ≠ 0
    by_cases hj : j = b
    · subst j
      norm_num [plane, hab]
    · by_cases ha : j = a
      · subst j
        norm_num [plane, hab, Ne.symm hab]
      · simp [plane, hj, ha]
  · intro i j hi hij
    change plane a b i j ≠ 0 at hij
    by_cases hj : j = b
    · subst j
      by_contra h
      simp only [↓reduceIte] at h
      simp [plane, hi, h] at hij
    · rw [if_neg hj]
      by_contra h
      by_cases hia : i = a
      · subst i
        simp [plane, h, Ne.symm hj] at hij
      · simp [plane, h, hia, hi] at hij

end
end Oracle.Neg
