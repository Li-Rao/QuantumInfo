import Oracle.Local
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Abs

/-! Product-state soundness of the four-slot antisymmetrizer. The local
amplitudes may be arbitrary complex matrices, including zero and
subnormalized vectors. All index sums use the computational basis. -/
namespace Oracle.Overlap
open Oracle.Neg Equiv Equiv.Perm Finset
open scoped ComplexConjugate Matrix
noncomputable section

abbrev P := Perm (Fin 4)

private def left : P := swap 0 1
private def right : P := swap 2 3
private def cross : P := swap 0 2
private def wholeSwap : P := swap 0 2 * swap 1 3

private def rep : Fin 6 → P
  | 0 => 1
  | 1 => wholeSwap
  | 2 => cross
  | 3 => swap 1 2
  | 4 => swap 0 3
  | 5 => swap 1 3

private def slot (t : Fin 6 × Bool × Bool) : P :=
  rep t.1 * (if t.2.1 then left else 1) * (if t.2.2 then right else 1)

-- Check injectivity by comparing the four images for each pair of labels.
set_option maxHeartbeats 1500000 in
private theorem inj : Function.Injective slot := by
  intro i j h
  have H : ∀ i j : Fin 6 × Bool × Bool,
      (∀ k : Fin 4, slot i k = slot j k) → i = j := by decide
  exact H i j fun k => by rw [h]

private def decomp : (Fin 6 × Bool × Bool) ≃ P :=
  Equiv.ofBijective slot ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by norm_num [P, Fintype.card_perm, Nat.factorial]⟩)

abbrev Pair (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Word (d : ℕ) := Fin 4 → Fin d

variable {d : ℕ}

def ket (A B : Pair d) (x : Word d) : ℂ := A (x 0) (x 1) * B (x 2) (x 3)

def mass (A : Pair d) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

def reduced (A : Pair d) := A * Aᴴ

def pairing (A B : Pair d) : ℂ := ∑ i, ∑ j, conj (A i j) * B i j

def skew (A : Pair d) : Pair d := Matrix.of fun i j => (A i j - A j i) / 2

def IsSkew (A : Pair d) := ∀ i j, A i j = -A j i

theorem skew_isSkew (A : Pair d) : IsSkew (skew A) := by
  intro i j
  simp only [skew, Matrix.of_apply]
  ring

private def signed (d : ℕ) (p : P) := unitVal ℂ (sign p) • regPerm ℂ d p

private theorem signed_mul (p q : P) :
    signed d p * signed d q = signed d (p * q) := by
  rw [signed, signed, signed, Matrix.mul_smul, Matrix.smul_mul, regPerm_mul, smul_smul,
    sign_mul, map_mul, mul_comm (unitVal ℂ (sign q))]

private theorem unit_neg : unitVal ℂ (-1) = -1 := by
  change ((((-1 : ℤˣ) : ℤ)) : ℂ) = -1
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

private theorem signed_adj (p : P) : (signed d p)ᴴ = signed d p⁻¹ := by
  have he : star (unitVal ℂ (sign p)) = unitVal ℂ (sign p) := by
    rcases Int.units_eq_one_or (sign p) with h | h <;> simp [h, unit_neg]
  rw [signed, signed, Matrix.conjTranspose_smul, he, sign_inv]
  congr 1
  ext x y
  have h : y ∘ p = x ↔ x ∘ (p⁻¹ : P) = y := by
    constructor
    · intro e
      rw [← e]
      funext i
      simp
    · intro e
      rw [← e]
      funext i
      simp
  simp only [Matrix.conjTranspose_apply, regPerm, Matrix.of_apply, h]
  split <;> simp

private theorem anti_def : anti ℂ d = (24 : ℂ)⁻¹ • ∑ p : P, signed d p := rfl

theorem anti_adj : (anti ℂ d)ᴴ = anti ℂ d := by
  rw [anti_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hc : star ((24 : ℂ)⁻¹) = (24 : ℂ)⁻¹ := by simp
  rw [hc]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv P) _ _ fun p => signed_adj p

private theorem anti_signed (p : P) : anti ℂ d * signed d p = anti ℂ d := by
  rw [anti_def, Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun q => signed_mul q p

theorem anti_square : anti ℂ d * anti ℂ d = anti ℂ d := by
  have hc : Fintype.card P = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  calc
    _ = anti ℂ d * ((24 : ℂ)⁻¹ • ∑ p : P, signed d p) := by rw [← anti_def]
    _ = _ := by
      simp only [Matrix.mul_smul, Matrix.mul_sum, anti_signed, sum_const, card_univ, hc,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (24 : ℂ) ≠ 0),
        one_smul]

theorem overlap_as_mass (v : Word d → ℂ) :
    star v ⬝ᵥ (anti ℂ d *ᵥ v) =
    ((∑ x, Complex.normSq ((anti ℂ d *ᵥ v) x) : ℝ) : ℂ) := by
  calc
    _ = star (anti ℂ d *ᵥ v) ⬝ᵥ (anti ℂ d *ᵥ v) := by
      rw [Matrix.star_mulVec, anti_adj, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        anti_square]
    _ = _ := by
      rw [Matrix.dotProduct, Complex.ofReal_sum]
      apply sum_congr rfl
      intro i _
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]

private theorem signed_apply (p : P) (v : Word d → ℂ) (x : Word d) :
    (signed d p *ᵥ v) x = unitVal ℂ (sign p) * v (x ∘ p) := by
  simp only [Matrix.mulVec, Matrix.dotProduct, signed, Matrix.smul_apply, smul_eq_mul,
    regPerm, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Fintype.sum_ite_eq]

private theorem left_apply (A B : Pair d) (x : Word d) :
    (signed d left *ᵥ ket A B) x = -(A (x 1) (x 0) * B (x 2) (x 3)) := by
  rw [signed_apply, left, sign_swap (by decide), unit_neg, neg_one_mul]
  rfl

private theorem right_apply (A B : Pair d) (x : Word d) :
    (signed d right *ᵥ ket A B) x = -(A (x 0) (x 1) * B (x 3) (x 2)) := by
  rw [signed_apply, right, sign_swap (by decide), unit_neg, neg_one_mul]
  rfl

private theorem anti_avg (p : P) (v : Word d → ℂ) :
    anti ℂ d *ᵥ ((2 : ℂ)⁻¹ • (v + signed d p *ᵥ v)) = anti ℂ d *ᵥ v := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, anti_signed]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

/-- Antisymmetrizing each local proof before projecting leaves the projected
four-slot state unchanged. This avoids dividing by local projection norms. -/
theorem anti_skew (A B : Pair d) :
    anti ℂ d *ᵥ ket (skew A) (skew B) = anti ℂ d *ᵥ ket A B := by
  have ha (C : Pair d) : ket (skew A) C =
      (2 : ℂ)⁻¹ • (ket A C + signed d left *ᵥ ket A C) := by
    funext x
    rw [Pi.smul_apply, Pi.add_apply, left_apply]
    simp only [ket, skew, Matrix.of_apply, smul_eq_mul]
    ring
  have hb : ket A (skew B) =
      (2 : ℂ)⁻¹ • (ket A B + signed d right *ᵥ ket A B) := by
    funext x
    rw [Pi.smul_apply, Pi.add_apply, right_apply]
    simp only [ket, skew, Matrix.of_apply, smul_eq_mul]
    ring
  rw [ha, anti_avg, hb, anti_avg]

theorem overlap_skew (A B : Pair d) :
    star (ket A B) ⬝ᵥ (anti ℂ d *ᵥ ket A B) =
    star (ket (skew A) (skew B)) ⬝ᵥ (anti ℂ d *ᵥ ket (skew A) (skew B)) := by
  rw [overlap_as_mass, overlap_as_mass, anti_skew]

private def entry (v : Word d → ℂ) (p : P) : ℂ := star v ⬝ᵥ (signed d p *ᵥ v)

private theorem entry_sum (v : Word d → ℂ) :
    star v ⬝ᵥ (anti ℂ d *ᵥ v) = (24 : ℂ)⁻¹ * ∑ p : P, entry v p := by
  simp only [anti_def, Matrix.dotProduct, Matrix.mulVec, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, entry, Finset.sum_mul, mul_assoc]
  rw [sum_comm (f := fun p x => _)]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, sum_comm, ← mul_sum, mul_left_comm]

private theorem entry_right {v : Word d → ℂ} {s : P}
    (h : signed d s *ᵥ v = v) (p : P) : entry v (p * s) = entry v p := by
  rw [entry, entry, ← signed_mul, ← Matrix.mulVec_mulVec, h]

private theorem entry_conj {v : Word d → ℂ} {s : P}
    (h : signed d s *ᵥ v = v) (p : P) : entry v (s⁻¹ * p * s) = entry v p := by
  rw [entry_right h, entry, entry, ← signed_mul, ← Matrix.mulVec_mulVec, ← signed_adj,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, h]

private theorem six_terms {v : Word d → ℂ}
    (hl : signed d left *ᵥ v = v) (hr : signed d right *ᵥ v = v) :
    star v ⬝ᵥ (anti ℂ d *ᵥ v) =
    (entry v 1 + entry v wholeSwap + 4 * entry v cross) / 6 := by
  have he (i : Fin 6) (a b : Bool) : entry v (decomp (i,a,b)) = entry v (rep i) := by
    change entry v (slot (i,a,b)) = _
    cases a <;> cases b <;> simp [slot, entry_right hr, entry_right hl]
  have hs : ∑ p : P, entry v p = ∑ i : Fin 6, 4 * entry v (rep i) := by
    rw [← decomp.sum_comp (entry v), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, he]
    ring
  have h₃ : entry v (swap 1 2) = entry v cross := by
    rw [show (swap 1 2 : P) = left⁻¹ * cross * left from Equiv.Perm.ext (by decide)]
    exact entry_conj hl cross
  have h₄ : entry v (swap 0 3) = entry v cross := by
    rw [show (swap 0 3 : P) = right⁻¹ * cross * right from Equiv.Perm.ext (by decide)]
    exact entry_conj hr cross
  have h₅ : entry v (swap 1 3) = entry v cross := by
    rw [show (swap 1 3 : P) = right⁻¹ * swap 1 2 * right from Equiv.Perm.ext (by decide)]
    exact (entry_conj hr _).trans h₃
  rw [entry_sum, hs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (24 : ℂ)⁻¹ * (4 * entry v 1 + (4 * entry v wholeSwap + (4 * entry v cross +
    (4 * entry v (swap 1 2) + (4 * entry v (swap 0 3) + 4 * entry v (swap 1 3)))))) = _
  rw [h₃, h₄, h₅]
  ring

private theorem fixed_left {A : Pair d} (ha : IsSkew A) (B : Pair d) :
    signed d left *ᵥ ket A B = ket A B := by
  funext x
  rw [left_apply, ha (x 1) (x 0), neg_mul, neg_neg]
  rfl

private theorem fixed_right (A : Pair d) {B : Pair d} (hb : IsSkew B) :
    signed d right *ᵥ ket A B = ket A B := by
  funext x
  rw [right_apply, hb (x 3) (x 2), mul_neg, neg_neg]
  rfl

private def wordEquiv (d : ℕ) :
    (Fin d × Fin d × Fin d × Fin d) ≃ Word d where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.elim0 i

private theorem entry_formula (v : Word d → ℂ) (p : P) :
    entry v p = unitVal ℂ (sign p) *
      ∑ i, ∑ j, ∑ k, ∑ l, conj (v ![i,j,k,l]) * v (![i,j,k,l] ∘ p) := by
  rw [entry, Matrix.dotProduct, ← (wordEquiv d).sum_comp]
  simp only [Fintype.sum_prod_type, signed_apply, Pi.star_apply, Complex.star_def,
    mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm]
  rfl

private theorem entry_id (A B : Pair d) :
    entry (ket A B) 1 = ((mass A * mass B : ℝ) : ℂ) := by
  rw [entry_formula, map_one, map_one, one_mul, Complex.ofReal_mul]
  change (∑ i, ∑ j, ∑ k, ∑ l, conj (A i j * B k l) * (A i j * B k l)) = _
  simp only [mass, Complex.ofReal_sum, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [map_mul, ← Complex.mul_conj, ← Complex.mul_conj]
  ring

private theorem entry_swap (A B : Pair d) :
    entry (ket A B) wholeSwap = (Complex.normSq (pairing A B) : ℂ) := by
  rw [entry_formula, wholeSwap, sign_mul, sign_swap (by decide), sign_swap (by decide),
    neg_mul_neg, one_mul, map_one, one_mul, ← Complex.mul_conj]
  change (∑ i, ∑ j, ∑ k, ∑ l, conj (A i j * B k l) * (A k l * B i j)) = _
  simp only [pairing, map_sum, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [map_mul, map_mul, starRingEnd_self_apply]
  ring

private theorem entry_cross (A B : Pair d) :
    entry (ket A B) cross = -(reduced A * reduced B).trace := by
  rw [entry_formula, cross, sign_swap (by decide), unit_neg, neg_one_mul]
  congr 1
  change (∑ i, ∑ j, ∑ k, ∑ l, conj (A i j * B k l) * (A k j * B i l)) = _
  rw [Matrix.trace_mul_comm]
  simp only [reduced, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  ring

/-- The six-coset formula for any two alternating two-tensors, without
normalization. In the normalized case the first term is one. -/
theorem overlap_formula {A B : Pair d} (ha : IsSkew A) (hb : IsSkew B) :
    star (ket A B) ⬝ᵥ (anti ℂ d *ᵥ ket A B) =
      (((mass A * mass B : ℝ) : ℂ) + Complex.normSq (pairing A B) -
        4 * (reduced A * reduced B).trace) / 6 := by
  rw [six_terms (fixed_left ha B) (fixed_right A hb), entry_id, entry_swap, entry_cross,
    mul_neg, sub_eq_add_neg]

theorem mass_reduced (A : Pair d) : (reduced A).trace = (mass A : ℂ) := by
  simp only [mass, reduced, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

/-- Positivity of the cross contractions follows from a sum of squares. -/
theorem reduced_product_trace (A B : Pair d) :
    (reduced A * reduced B).trace = (mass (Aᴴ * B) : ℂ) := by
  rw [← mass_reduced, reduced, reduced, reduced, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc A, Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem mass_nonneg (A : Pair d) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem pairing_le (A B : Pair d) :
    Complex.normSq (pairing A B) ≤ mass A * mass B := by
  let f (z : Fin d × Fin d) := A z.1 z.2
  let g (z : Fin d × Fin d) := B z.1 z.2
  have hn := Complex.abs.sum_le univ (fun z => conj (f z) * g z)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun z => Complex.abs (f z))
    (fun z => Complex.abs (g z))
  simp only [Complex.abs.map_mul, Complex.abs_conj] at hn
  have ht := (pow_le_pow_left₀ (Complex.abs.nonneg _) hn 2).trans hc
  simpa only [pairing, mass, Complex.sq_abs, Fintype.sum_prod_type, f, g] using ht

theorem mass_skew_le (A : Pair d) : mass (skew A) ≤ mass A := by
  have hp (z w : ℂ) : Complex.normSq ((z - w) / 2) ≤
      (Complex.normSq z + Complex.normSq w) / 2 := by
    have h := Complex.normSq_nonneg (z + w)
    rw [Complex.normSq_add] at h
    rw [map_div₀, Complex.normSq_sub]
    norm_num [Complex.normSq_apply] at *
    linarith
  calc
    _ ≤ ∑ i, ∑ j, (Complex.normSq (A i j) + Complex.normSq (A j i)) / 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hp _ _
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => Complex.normSq (A j i))]
      unfold mass
      ring

theorem skew_bound {A B : Pair d} (ha : IsSkew A) (hb : IsSkew B) :
    (star (ket A B) ⬝ᵥ (anti ℂ d *ᵥ ket A B)).re ≤ mass A * mass B / 3 := by
  rw [overlap_formula ha hb, reduced_product_trace]
  have h : (((mass A * mass B : ℝ) : ℂ) + Complex.normSq (pairing A B) -
      4 * (mass (Aᴴ * B) : ℂ)) / 6 =
      (((mass A * mass B + Complex.normSq (pairing A B) - 4 * mass (Aᴴ * B)) / 6 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.ofReal_re]
  linarith only [mass_nonneg (Aᴴ * B), pairing_le A B]

theorem product_bound (A B : Pair d) :
    (star (ket A B) ⬝ᵥ (anti ℂ d *ᵥ ket A B)).re ≤ mass A * mass B / 3 := by
  rw [overlap_skew]
  refine (skew_bound (skew_isSkew A) (skew_isSkew B)).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mass_skew_le A) (mass_skew_le B) (mass_nonneg _) (mass_nonneg _))
    (by norm_num)

theorem sector_bound (d : ℕ) : SectorBound d := fun A B => product_bound A B

theorem embedded_no {D : ℕ} (e : Fin d × Fin d ↪ Fin D) :
    (embedded ℂ e)ᴴ = embedded ℂ e ∧
    embedded ℂ e * embedded ℂ e = embedded ℂ e ∧ ProductBound (embedded ℂ e) :=
  negative_ambient e anti_adj anti_square (sector_bound d)

/-- Every local conjugate in the ambient dimension is an orthogonal
projector whose squared overlap with a unit product is at most 1/3. -/
theorem local_no {D : ℕ} (e : Fin d × Fin d ↪ Fin D) (V W : U D) :
    (localConj V W (embedded ℂ e))ᴴ = localConj V W (embedded ℂ e) ∧
    localConj V W (embedded ℂ e) * localConj V W (embedded ℂ e) =
      localConj V W (embedded ℂ e) ∧ ProductBound (localConj V W (embedded ℂ e)) := by
  obtain ⟨ha, hi, hb⟩ := embedded_no e
  exact ⟨localConj_adj V W ha, localConj_square V W hi, hb.localConj V W⟩

section Extremum
variable {D : ℕ}

private theorem sqSum (f : Fin D × Fin D → ℂ) :
    star f ⬝ᵥ f = ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) := by
  rw [Matrix.dotProduct, Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self.symm

/-- The diagonal quadratic form is exactly the squared projection norm. -/
theorem proj_mass {M : ProjectorMatrix D} (ha : Mᴴ = M) (hi : M * M = M)
    (f : Fin D × Fin D → ℂ) :
    star f ⬝ᵥ (M *ᵥ f) = ((∑ i, Complex.normSq ((M *ᵥ f) i) : ℝ) : ℂ) := by
  rw [← sqSum, Matrix.star_mulVec, ha, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hi]

theorem proj_le {M : ProjectorMatrix D} (ha : Mᴴ = M) (hi : M * M = M)
    (f : Fin D × Fin D → ℂ) :
    ∑ i, Complex.normSq ((M *ᵥ f) i) ≤ ∑ i, Complex.normSq (f i) := by
  have ha' : (1 - M)ᴴ = 1 - M := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ha]
  have hi' : (1 - M) * (1 - M) = 1 - M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  have h := proj_mass ha' hi' f
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.dotProduct_sub, sqSum, proj_mass ha hi,
    ← Complex.ofReal_sub] at h
  exact sub_nonneg.mp ((Complex.ofReal_injective h).symm ▸
    (sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))

def productRange (M : ProjectorMatrix D) : Set ℝ :=
  {z | ∃ v w : Fin D → ℂ, (∑ i, Complex.normSq (v i)) = 1 ∧
    (∑ i, Complex.normSq (w i)) = 1 ∧
    (∑ i, Complex.normSq ((M *ᵥ splitKet v w) i)) = z}

theorem yes_max (V W : U D) (a b : Fin D) :
    IsGreatest (productRange (localConj V W (rankOne ℂ a b))) 1 := by
  obtain ⟨ha,hi⟩ := local_yes_projector V W a b
  constructor
  · obtain ⟨v,w,hv,hw,h⟩ := local_yes V W a b
    rw [proj_mass ha hi, ← Complex.ofReal_one] at h
    exact ⟨v,w,hv,hw,Complex.ofReal_injective h⟩
  · rintro _ ⟨v,w,hv,hw,rfl⟩
    refine (proj_le ha hi (splitKet v w)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [splitKet, Complex.normSq_mul, ← mul_sum, hw, mul_one, hv, le_refl]

theorem no_bound (e : Fin d × Fin d ↪ Fin D) (V W : U D) :
    (1 / 3 : ℝ) ∈ upperBounds (productRange (localConj V W (embedded ℂ e))) := by
  obtain ⟨ha,hi,hb⟩ := local_no e V W
  rintro _ ⟨v,w,hv,hw,rfl⟩
  have h := hb v w
  rw [proj_mass ha hi, Complex.ofReal_re, hv, hw, mul_one] at h
  exact h

end Extremum

end
end Oracle.Overlap
