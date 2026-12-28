import Oracle.PlaneSpec
import Oracle.Diagonalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! A two-coordinate identity inside SU. Write u = t⁻¹, where t is the
unit phase of angle π / |m|. Choose a and b real with a²(2+t+u) = 1 and
a²+b² = 1. In the chosen plane use the two frames
`[[a,b],[-b,a]]` and `[[b,at],[-au,b]]`. Their actions on diagonals give
the required conjugacy by direct multiplication. -/

namespace Oracle.Neg
open Matrix
noncomputable section

namespace Plane

theorem parameters (m : ℤ) (hm : 2 ≤ m.natAbs) :
    ∃ (t a b : ℂ), ‖t‖ = 1 ∧ t ^ m = -1 ∧ star t = t⁻¹ ∧ star a = a ∧ star b = b ∧
      a^2 + b^2 = 1 ∧ a^2 * (2 + t + t⁻¹) = 1 := by
  let θ : ℝ := Real.pi / m.natAbs
  have hn : (2 : ℝ) ≤ m.natAbs := by exact_mod_cast hm
  have hp : (0 : ℝ) < m.natAbs := lt_of_lt_of_le (by norm_num) hn
  have hc : 0 ≤ Real.cos θ := by
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨le_trans (by linarith [Real.pi_pos]) (div_nonneg Real.pi_pos.le hp.le),
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn⟩
  let t := Complex.exp (θ * Complex.I)
  have ht : ‖t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs : star t = t⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  have ht' : t ^ m.natAbs = -1 := by
    rw [show t = Complex.exp (θ * Complex.I) from rfl, ← Complex.exp_nat_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      show (m.natAbs : ℝ) * θ = Real.pi from mul_div_cancel₀ _ hp.ne', Complex.exp_pi_mul_I]
  have ht'' : t ^ m = -1 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h, zpow_natCast, ht']
    · rw [h, _root_.zpow_neg, zpow_natCast, ht', inv_neg, inv_one]
  let r : ℝ := 2 + 2 * Real.cos θ
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr' : 0 < r := zero_lt_one.trans_le hr
  let a := Real.sqrt (1/r)
  let b := Real.sqrt (1 - 1/r)
  have ha : a^2 = 1/r := Real.sq_sqrt (by positivity)
  have hb : b^2 = 1 - 1/r :=
    Real.sq_sqrt (sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le zero_lt_one hr))
  refine ⟨t,a,b,ht,ht'',hs,Complex.conj_ofReal _,Complex.conj_ofReal _,?_,?_⟩
  · exact_mod_cast (show a^2 + b^2 = 1 by rw [ha,hb]; ring)
  · have hre : 2 + t + t⁻¹ = (r : ℂ) := by
      rw [add_assoc, ← hs, Complex.star_def, Complex.add_conj,
        show t.re = Real.cos θ from Complex.exp_ofReal_mul_I_re θ]
      simp [r]
    rw [hre]
    exact_mod_cast (show a^2 * r = 1 by rw [ha,one_div,inv_mul_cancel₀ hr'.ne'])

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A matrix which acts by the given 2 by 2 block on the chosen plane. -/
def block (i j : ι) (a b c d : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k l =>
    if k = i then (if i = l then a else 0) + (if j = l then b else 0)
    else if k = j then (if i = l then c else 0) + (if j = l then d else 0)
    else if k = l then 1 else 0

theorem row (i j k : ι) (a b c d : ℂ) (f : ι → ℂ) :
    (∑ l, block i j a b c d k l * f l) =
      if k = i then a * f i + b * f j else
      if k = j then c * f i + d * f j else f k := by
  by_cases hi : k = i
  · simp only [block, Matrix.of_apply, if_pos hi, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
  · simp only [block, Matrix.of_apply, if_neg hi]
    by_cases hj : k = j <;> simp only [hj, ↓reduceIte, add_mul, ite_mul, zero_mul,
      one_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]

theorem block_mul (i j : ι) (hij : i ≠ j) (a b c d e f g h : ℂ) :
    block i j a b c d * block i j e f g h =
      block i j (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext k l
  rw [Matrix.mul_apply, row]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      simp [block, hij, Ne.symm hij]
    · by_cases hl' : l = j
      · subst l
        simp [block, hij, Ne.symm hij]
      · simp [block, hij, Ne.symm hij, Ne.symm hl, Ne.symm hl']
  · by_cases hk' : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simp [block, hij, Ne.symm hij]
      · by_cases hl' : l = j
        · subst l
          simp [block, hij, Ne.symm hij]
        · simp [block, hij, Ne.symm hij, Ne.symm hl, Ne.symm hl']
    · simp [block, hk, hk']


omit [Fintype ι] in
private theorem cases_ij (i j k : ι) :
    k = i ∨ k = j ∨ (k ≠ i ∧ k ≠ j ∧ i ≠ k ∧ j ≠ k) := by
  by_cases hi : k = i
  · exact Or.inl hi
  by_cases hj : k = j
  · exact Or.inr (Or.inl hj)
  exact Or.inr (Or.inr ⟨hi,hj,Ne.symm hi,Ne.symm hj⟩)

omit [Fintype ι] in
theorem block_adjoint (i j : ι) (hij : i ≠ j) (a b c d : ℂ) :
    (block i j a b c d)ᴴ = block i j (star a) (star c) (star b) (star d) := by
  ext k l
  rcases cases_ij i j k with hk | hk | ⟨hk,hk',hk₁,hk₂⟩ <;>
    rcases cases_ij i j l with hl | hl | ⟨hl,hl',hl₁,hl₂⟩ <;>
    simp [block, *, Ne.symm hij, Matrix.conjTranspose_apply]
  simp [eq_comm]

omit [Fintype ι] in
theorem block_one (i j : ι) (hij : i ≠ j) : block i j 1 0 0 1 = 1 := by
  ext k l
  rcases cases_ij i j k with rfl | rfl | ⟨hk,hk',hk₁,hk₂⟩ <;>
    simp [block, *, Ne.symm hij, Matrix.one_apply]

theorem block_comm (i j : ι) (hij : i ≠ j) (a b c d : ℂ) (z : ι → ℂ) (hz : z i = z j) :
    block i j a b c d * diagonal z = diagonal z * block i j a b c d := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases cases_ij i j k with rfl | rfl | ⟨hk,hk',hk₁,hk₂⟩ <;>
    simp [block, *, Ne.symm hij] <;> split_ifs <;> simp_all [mul_comm]

omit [Fintype ι] in
theorem block_eq {i j : ι} {a b c d e f g h : ℂ}
    (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    block i j a b c d = block i j e f g h := by rw [h1,h2,h3,h4]

theorem block_unitary (i j : ι) (hij : i ≠ j) (a b : ℂ) (ha : star a = a)
    (hb : a^2 + b * star b = 1) :
    block i j a b (-star b) a ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, block_adjoint i j hij,
    block_mul i j hij, star_neg, star_star, ha]
  conv_rhs => rw [← block_one i j hij]
  apply block_eq <;> first | ring1 | linear_combination hb

variable {D : ℕ}

theorem diagonal_block (i j : Index D) (hij : i ≠ j) (t : ℂ) :
    diagonal (twoPhase i j t) = block i j t 0 0 t⁻¹ := by
  ext k l
  rcases cases_ij i j k with rfl | rfl | ⟨hk,hk',hk₁,hk₂⟩ <;>
    simp [block, twoPhase, *, Ne.symm hij, Matrix.diagonal_apply]

theorem phase (i j : Index D) (hij : i ≠ j) (t : ℂ) (ht : ‖t‖ = 1) :
    Phase (twoPhase i j t) := by
  constructor
  · intro k
    unfold twoPhase
    split_ifs <;> simp [ht]
  · have he (k : Index D) : twoPhase i j t k =
        (if k = i then t else 1) * (if k = j then t⁻¹ else 1) := by
      by_cases h : k = i
      · subst k
        simp [twoPhase, hij]
      · simp [twoPhase,h]
    simp only [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [ht]; norm_num))


theorem special_block (i j : Index D) (hij : i ≠ j) (a b : ℂ) (ha : star a = a)
    (hb : a^2 + b * star b = 1) :
    ∃ V : G D, commPlane i j V ∧ ∀ z : Index D → ℂ,
      V.val.val * diagonal z * V.val.valᴴ =
        block i j a b (-star b) a * diagonal z * (block i j a b (-star b) a)ᴴ := by
  let U : Matrix.unitaryGroup (Index D) ℂ := ⟨_,block_unitary i j hij a b ha hb⟩
  obtain ⟨V,hv⟩ := special_rotation U
  refine ⟨V,?_,hv⟩
  intro z hz h
  have hc : U.val * diagonal z = diagonal z * U.val := block_comm i j hij a b _ a z h
  have hu : U.val * U.valᴴ = 1 := U.property.2
  have he : V * torus hz * V⁻¹ = torus hz := by
    apply diag_unique
    change V.val.val * diagonal z * V.val.valᴴ = diagonal z
    rw [hv, hc, Matrix.mul_assoc, hu, Matrix.mul_one]
  calc
    V * torus hz = V * torus hz * V⁻¹ * V := by rw [_root_.mul_assoc, inv_mul_cancel, mul_one]
    _ = torus hz * V := by rw [he]

theorem block_identity (i j : ι) (hij : i ≠ j) (a b t u : ℂ)
    (ha : a^2 * (2 + t + u) = 1) (hb : a^2 + b^2 = 1) (hu : t*u = 1)
    (sa : star a = a) (sb : star b = b) (st : star t = u) (su : star u = t) :
    block i j t 0 0 u * (block i j a b (-b) a * block i j t 0 0 u *
      (block i j a b (-b) a)ᴴ) =
    block i j b (a*t) (-(a*u)) b * block i j t 0 0 u * (block i j b (a*t) (-(a*u)) b)ᴴ := by
  simp only [block_adjoint i j hij, block_mul i j hij, star_neg, StarMul.star_mul,
    sa,sb,st,su, mul_zero, zero_mul, add_zero, zero_add]
  apply block_eq
  · linear_combination (t-1)*ha + (1-t)*hb + (b^2-a^2*(u+1))*hu
  · ring
  · ring
  · linear_combination (u-1)*ha + (1-u)*hb + (b^2-a^2*(t+1))*hu

end Plane

/-- A two-coordinate torus element with a prescribed integral power
admits two conjugating frames centralizing all phases equal at i and j. -/
theorem plane_trick {D : ℕ} (i j : Index D) (hij : i ≠ j) (m : ℤ)
    (hm : 2 ≤ m.natAbs) :
    ∃ (t : ℂ) (ht : Phase (twoPhase i j t)) (A B : G D),
      t^m = -1 ∧ commPlane i j A ∧ commPlane i j B ∧
        torus ht * A * torus ht * A⁻¹ = B * torus ht * B⁻¹ := by
  obtain ⟨t,a,b,ht,htm,st,sa,sb,hab,ha⟩ := Plane.parameters m hm
  have hu : t * t⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [ht]; norm_num))
  have hs : star (a*t) = a*t⁻¹ := by rw [StarMul.star_mul, sa, st, mul_comm]
  have hb : b^2 + a*t * star (a*t) = 1 := by
    rw [hs]
    linear_combination hab + a^2 * hu
  obtain ⟨A,hA,hA'⟩ := Plane.special_block i j hij a b sa (by rw [sb, ← sq, hab])
  obtain ⟨B,hB,hB'⟩ := Plane.special_block i j hij b (a*t) sb hb
  let h := Plane.phase i j hij t ht
  refine ⟨t,h,A,B,htm,hA,hB,?_⟩
  rw [_root_.mul_assoc (torus h) A, _root_.mul_assoc (torus h)]
  apply diag_unique
  let z := twoPhase i j t
  change diagonal z * (A.val.val * diagonal z * A.val.valᴴ) =
    B.val.val * diagonal z * B.val.valᴴ
  rw [hA', hB', sb, hs, show diagonal z = _ from Plane.diagonal_block i j hij t]
  exact Plane.block_identity i j hij a b t t⁻¹ ha hab hu sa sb st
    (by rw [star_inv₀, st, inv_inv])

end
end Oracle.Neg
