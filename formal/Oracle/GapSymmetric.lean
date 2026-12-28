import Oracle.Coordinates
import Oracle.Diagonalization

/-! Symmetric Laurent polynomials on diagonal special unitaries.

Multiplying a symmetrized monomial by a power sum selects an extra index.
The old indices merge two exponents. Each new index gives the same larger
symmetrized monomial. Induction therefore expresses these monomials using
traces of integer powers, with no increase of the total absolute weight. -/

namespace Oracle.Neg
open Finset Oracle.Haar
noncomputable section

namespace Symmetric
variable {D ℓ k : ℕ}

def CCoords (ℓ : ℕ) (q : G D → ℂ) : Prop :=
  (fun A => (q A).re) ∈ coords D ℓ ∧ (fun A => (q A).im) ∈ coords D ℓ

namespace CCoords
variable {q r : G D → ℂ}

private theorem const_mem (c : ℝ) : (fun _ : G D => c) ∈ coords D ℓ := by
  have h1 : (1 : G D → ℝ) ∈ coords D ℓ := by
    cases ℓ with
    | zero =>
      unfold coords coordPower
      rw [pow_zero, Submodule.mem_one]
      exact ⟨1, map_one _⟩
    | succ n => exact (coords_low D (Nat.succ_pos n)).one
  convert (coords D ℓ).smul_mem c h1 using 1
  funext A
  simp

private theorem mul_mem {f g : G D → ℝ} (hf : f ∈ coords D ℓ) (hg : g ∈ coords D k) :
    (fun A => f A * g A) ∈ coords D (ℓ+k) := by
  unfold coords coordPower
  rw [pow_add]
  exact Submodule.mul_mem_mul hf hg

theorem const (c : ℂ) : CCoords ℓ (fun _ : G D => c) :=
  ⟨const_mem _, const_mem _⟩

theorem mul (h : CCoords ℓ q) (g : CCoords k r) :
    CCoords (ℓ+k) (fun A => q A * r A) := by
  simp only [CCoords, Complex.mul_re, Complex.mul_im]
  exact ⟨(coords D _).sub_mem (mul_mem h.1 g.1) (mul_mem h.2 g.2),
    (coords D _).add_mem (mul_mem h.1 g.2) (mul_mem h.2 g.1)⟩

theorem mono (h : CCoords ℓ q) (hle : ℓ ≤ k) : CCoords k q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa only [mul_one] using h.mul (const (ℓ := n) 1)

theorem sub (h : CCoords ℓ q) (g : CCoords ℓ r) :
    CCoords ℓ (fun A => q A - r A) := by
  simp only [CCoords, Complex.sub_re, Complex.sub_im]
  exact ⟨(coords D _).sub_mem h.1 g.1, (coords D _).sub_mem h.2 g.2⟩

theorem sum {I : Type} (s : Finset I) (f : I → G D → ℂ) (h : ∀ i ∈ s, CCoords ℓ (f i)) :
    CCoords ℓ (fun A => ∑ i ∈ s, f i A) := by
  have hr := (coords D ℓ).sum_mem
    (f := fun i A => (f i A).re) (t := s) fun i hi => (h i hi).1
  have hi := (coords D ℓ).sum_mem
    (f := fun i A => (f i A).im) (t := s) fun i hi => (h i hi).2
  simpa only [CCoords, Complex.re_sum, Complex.im_sum, Finset.sum_fn] using And.intro hr hi

theorem entry_forward (i j : Index D) : CCoords 1 (fun A : G D => entry A i j) := by
  unfold CCoords coords coordPower
  rw [pow_one]
  exact ⟨coordinate_mem _ (some (i,j,false)), coordinate_mem _ (some (i,j,true))⟩

theorem entry_backward (i j : Index D) : CCoords 1 (fun A : G D => entry A⁻¹ i j) := by
  simp only [CCoords, entry_inv, Complex.star_def, Complex.conj_re, Complex.conj_im]
  exact ⟨(entry_forward j i).1, (coords D _).neg_mem (entry_forward j i).2⟩

theorem entry_pow (g : G D → G D) (h : ∀ i j, CCoords 1 (fun A => entry (g A) i j))
    (n : ℕ) (i j : Index D) : CCoords n (fun A => entry (g A ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero]
    exact const _
  | succ n ih =>
    simp only [pow_succ, entry_mul]
    exact sum univ (fun t A => entry (g A ^ n) i t * entry (g A) t j)
      (fun t _ => (ih i t).mul (h t j))

theorem entry_zpow (m : ℤ) (i j : Index D) :
    CCoords m.natAbs (fun A : G D => entry (A ^ m) i j) := by
  letI : DivisionMonoid (G D) := Group.toDivisionMonoid
  cases m with
  | ofNat n =>
    change CCoords n (fun A : G D => entry (A ^ (n : ℤ)) i j)
    simp only [zpow_natCast]
    exact entry_pow id entry_forward n i j
  | negSucc n =>
    simp only [Int.natAbs_negSucc, zpow_negSucc, ← inv_pow]
    exact entry_pow (fun A => A⁻¹) entry_backward (n+1) i j

end CCoords

def Lifts (D ℓ : ℕ) (p : (Index D → ℂ) → ℂ) : Prop :=
  ∃ q : G D → ℂ, CCoords ℓ q ∧ (∀ U A, q (U * A * U⁻¹) = q A) ∧
    ∀ (A : G D) (z : Index D → ℂ), A.val.val = Matrix.diagonal z →
      (∀ i, z i ≠ 0) → q A = p z

namespace Lifts
open scoped Matrix
variable {p r : (Index D → ℂ) → ℂ}

theorem const (c : ℂ) : Lifts D ℓ (fun _ => c) :=
  ⟨_, CCoords.const c, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem mono (h : Lifts D ℓ p) (hle : ℓ ≤ k) : Lifts D k p := by
  obtain ⟨q,hq,hc,he⟩ := h
  exact ⟨q,hq.mono hle,hc,he⟩

theorem mul (h : Lifts D ℓ p) (g : Lifts D k r) : Lifts D (ℓ+k) (fun z => p z * r z) := by
  obtain ⟨q,hq,hc,he⟩ := h
  obtain ⟨t,ht,hd,hf⟩ := g
  exact ⟨_,hq.mul ht, fun U A => congrArg₂ (· * ·) (hc U A) (hd U A),
    fun A z ha hz => congrArg₂ (· * ·) (he A z ha hz) (hf A z ha hz)⟩

theorem sub (h : Lifts D ℓ p) (g : Lifts D ℓ r) : Lifts D ℓ (fun z => p z - r z) := by
  obtain ⟨q,hq,hc,he⟩ := h
  obtain ⟨t,ht,hd,hf⟩ := g
  exact ⟨_,hq.sub ht, fun U A => congrArg₂ (· - ·) (hc U A) (hd U A),
    fun A z ha hz => congrArg₂ (· - ·) (he A z ha hz) (hf A z ha hz)⟩

theorem scale (h : Lifts D ℓ p) (c : ℂ) : Lifts D ℓ (fun z => c * p z) := by
  simpa only [zero_add] using (const (ℓ := 0) c).mul h

theorem congr (h : Lifts D ℓ p)
    (he : ∀ z, (∀ i, z i ≠ 0) → p z = r z) : Lifts D ℓ r := by
  obtain ⟨q,hq,hc,hf⟩ := h
  exact ⟨q,hq,hc,fun A z ha hz => (hf A z ha hz).trans (he z hz)⟩

theorem sum {I : Type} (s : Finset I) (f : I → (Index D → ℂ) → ℂ)
    (h : ∀ i ∈ s, Lifts D ℓ (f i)) : Lifts D ℓ (fun z => ∑ i ∈ s, f i z) := by
  have hh (i : s) := h i i.property
  unfold Lifts at hh
  choose q hq hc he using hh
  refine ⟨_, CCoords.sum s.attach q (fun i _ => hq i), ?_, ?_⟩
  · intro U A
    exact sum_congr rfl fun i _ => hc i U A
  · intro A z ha hz
    exact (sum_congr rfl fun i _ => he i A z ha hz).trans (sum_attach s (fun i => f i z))

private theorem diagonal_pow {A : G D} {z : Index D → ℂ} (ha : A.val.val = Matrix.diagonal z)
    (n : ℕ) : (A ^ n).val.val = Matrix.diagonal fun i => z i ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one]
    rfl
  | succ n ih =>
    rw [pow_succ]
    change (A ^ n).val.val * A.val.val = _
    rw [ih, ha, Matrix.diagonal_mul_diagonal]
    simp only [pow_succ]

private theorem diagonal_zpow {A : G D} {z : Index D → ℂ} (ha : A.val.val = Matrix.diagonal z)
    (m : ℤ) : (A ^ m).val.val = Matrix.diagonal fun i => z i ^ m := by
  letI : DivisionMonoid (G D) := Group.toDivisionMonoid
  cases m with
  | ofNat n =>
    change (A ^ (n : ℤ)).val.val = Matrix.diagonal fun i => z i ^ (n : ℤ)
    simp only [zpow_natCast]
    exact diagonal_pow ha n
  | negSucc n =>
    have hu := special_unitary A
    rw [ha, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one] at hu
    have hzi : star z = fun i => (z i)⁻¹ := by
      funext i
      exact (inv_eq_of_mul_eq_one_left (congrFun (Matrix.diagonal_injective hu) i)).symm
    have hi : (A⁻¹).val.val = Matrix.diagonal (fun i => (z i)⁻¹) := by
      change A.val.valᴴ = _
      rw [ha, Matrix.diagonal_conjTranspose, hzi]
    simp only [zpow_negSucc, ← inv_pow]
    exact diagonal_pow hi (n+1)

theorem power_sum (D : ℕ) (m : ℤ) : Lifts D m.natAbs (fun z => ∑ i, z i ^ m) := by
  letI : DivisionMonoid (G D) := Group.toDivisionMonoid
  refine ⟨fun A => (A ^ m).val.val.trace, ?_, ?_, ?_⟩
  · exact CCoords.sum univ (fun i A => entry (A ^ m) i i)
      (fun i _ => CCoords.entry_zpow m i i)
  · intro U A
    have he : (U * A * U⁻¹) ^ m = U * (A ^ m) * U⁻¹ :=
      (map_zpow (MulAut.conj U) A m).symm
    change ((U * A * U⁻¹) ^ m).val.val.trace = (A ^ m).val.val.trace
    rw [he]
    change (U.val.val * (A ^ m).val.val * U.val.valᴴ).trace = _
    rw [Matrix.trace_mul_cycle, special_unitary, Matrix.one_mul]
  · intro A z ha _
    change (A ^ m).val.val.trace = _
    rw [diagonal_zpow ha, Matrix.trace_diagonal]

end Lifts

section Recursion
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def orbitSum (s : Finset ι) (w : ι → ℤ) (z : ι → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∏ i ∈ s, z (σ i) ^ w i

def merge (w : ι → ℤ) (a i j : ι) : ℤ := if j = i then w a + w i else w j

omit [Fintype ι] in
theorem merge_cost (w : ι → ℤ) (a : ι) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, (merge w a i j).natAbs) ≤ (w a).natAbs + ∑ j ∈ s, (w j).natAbs := by
  rw [← add_sum_erase s (fun j => (merge w a i j).natAbs) hi,
    ← add_sum_erase s (fun j => (w j).natAbs) hi, ← add_assoc]
  apply Nat.add_le_add
  · simpa only [merge, if_pos rfl] using Int.natAbs_add_le (w a) (w i)
  · exact le_of_eq (sum_congr rfl fun j hj => by
      rw [merge, if_neg (mem_erase.mp hj).1])

private theorem collision (w : ι → ℤ) (a : ι) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    (∑ σ : Equiv.Perm ι, z (σ i) ^ w a * ∏ j ∈ s, z (σ j) ^ w j) =
    orbitSum s (merge w a i) z := by
  apply sum_congr rfl
  intro σ _
  rw [← mul_prod_erase s (fun j => z (σ j) ^ w j) hi,
    ← mul_prod_erase s (fun j => z (σ j) ^ merge w a i j) hi, ← mul_assoc,
    ← zpow_add₀ (hz _)]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
  · simp [merge]
  · rw [merge, if_neg (mem_erase.mp hj).1]

private theorem fresh (w : ι → ℤ) {s : Finset ι} {a i : ι} (ha : a ∉ s) (hi : i ∉ s)
    (z : ι → ℂ) :
    (∑ σ : Equiv.Perm ι, z (σ i) ^ w a * ∏ j ∈ s, z (σ j) ^ w j) =
    orbitSum (insert a s) w z := by
  unfold orbitSum
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a i))
    (fun σ : Equiv.Perm ι => ∏ j ∈ insert a s, z (σ j) ^ w j)]
  apply sum_congr rfl
  intro σ _
  change _ = ∏ j ∈ insert a s, z (σ (Equiv.swap a i j)) ^ w j
  rw [prod_insert ha, Equiv.swap_apply_left]
  refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
  rw [Equiv.swap_apply_of_ne_of_ne (show j ≠ a from fun h => ha (h ▸ hj))
    (show j ≠ i from fun h => hi (h ▸ hj))]

theorem orbit_rec (w : ι → ℤ) {s : Finset ι} {a : ι} (ha : a ∉ s)
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    (∑ i, z i ^ w a) * orbitSum s w z =
      (∑ i ∈ s, orbitSum s (merge w a i) z) + (sᶜ.card : ℂ) * orbitSum (insert a s) w z := by
  let r (i : ι) (σ : Equiv.Perm ι) := z (σ i) ^ w a * ∏ j ∈ s, z (σ j) ^ w j
  calc
    _ = ∑ σ : Equiv.Perm ι, ∑ i, r i σ := by
      rw [orbitSum, mul_sum]
      apply sum_congr rfl
      intro σ _
      rw [← Equiv.sum_comp σ (fun i => z i ^ w a), sum_mul]
    _ = (∑ i ∈ s, ∑ σ, r i σ) + ∑ i ∈ sᶜ, ∑ σ, r i σ := by
      rw [sum_comm, sum_add_sum_compl]
    _ = _ := by
      apply congrArg₂ (· + ·)
      · exact sum_congr rfl fun i hi => collision w a hi z hz
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi => fresh w ha (mem_compl.mp hi) z

end Recursion

theorem lift_orbit (s : Finset (Index D)) (w : Index D → ℤ) :
    Lifts D (∑ i ∈ s, (w i).natAbs) (orbitSum s w) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine (Lifts.const (∑ _ : Equiv.Perm (Index D), (1 : ℂ))).congr ?_
    intro z _
    simp only [orbitSum, prod_empty]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have h := (Lifts.power_sum D (w a)).mul (ih w)
    have hm := Lifts.sum (ℓ := (w a).natAbs + ∑ j ∈ s, (w j).natAbs) s
      (fun i => orbitSum s (merge w a i)) fun i hi =>
        (ih _).mono (merge_cost w a hi)
    have hp : (sᶜ.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr ⟨a, mem_compl.mpr ha⟩).ne'
    refine ((h.sub hm).scale (sᶜ.card : ℂ)⁻¹).congr ?_
    intro z hz
    rw [orbit_rec w ha z hz, add_sub_cancel_left, inv_mul_cancel_left₀ hp]

end Symmetric

variable {D ℓ : ℕ}

/-- The sum over all permutations of one Laurent monomial on the torus
extends to a class function of coordinate degree at most its absolute weight. -/
theorem symm_zpow_coords (w : Index D → ℤ) (h : ∑ i, (w i).natAbs ≤ ℓ) :
    ∃ q : G D → ℂ, (fun A => (q A).re) ∈ coords D ℓ ∧
      (fun A => (q A).im) ∈ coords D ℓ ∧ (∀ U A, q (U * A * U⁻¹) = q A) ∧
      ∀ (A : G D) (z : Index D → ℂ), A.val.val = Matrix.diagonal z →
        (∀ i, z i ≠ 0) → q A = ∑ σ : Equiv.Perm (Index D), ∏ i, z (σ i) ^ w i := by
  obtain ⟨q,hq,hc,he⟩ := (Symmetric.lift_orbit univ w).mono h
  exact ⟨q,hq.1,hq.2,hc,he⟩

open scoped Matrix

/-- Symmetrization recovers a class function from any expansion on the
determinant-one torus, even when individual terms are not invariant. -/
theorem class_coords_weighted (f : G D → ℂ) (hc : ∀ U A, f (U * A * U⁻¹) = f A)
    {I : Type} [Fintype I] (w : I → Index D → ℤ) (c : I → ℂ)
    (hw : ∀ j, ∑ i, (w j i).natAbs ≤ ℓ)
    (ht : ∀ (A : G D) (z : Index D → ℂ), A.val.val = Matrix.diagonal z →
      (∀ i, ‖z i‖ = 1) → (∏ i, z i) = 1 → f A = ∑ j, c j * ∏ i, z i ^ w j i) :
    (fun A => (f A).re) ∈ coords D ℓ ∧ (fun A => (f A).im) ∈ coords D ℓ := by
  let n : ℂ := Fintype.card (Equiv.Perm (Index D))
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := Symmetric.Lifts.sum univ
    (fun j z => c j * Symmetric.orbitSum univ (w j) z)
    (fun j _ => ((Symmetric.lift_orbit univ (w j)).mono (hw j)).scale (c j))
  obtain ⟨q,hq,hqc,hqe⟩ := h.scale n⁻¹
  suffices q = f by rw [← this]; exact hq
  funext A
  obtain ⟨V,z,hz,hp,ha⟩ := special_diagonalization A
  let B := V⁻¹ * A * V
  have he (σ : Equiv.Perm (Index D)) :
      (∑ j, c j * ∏ i, z (σ i) ^ w j i) = f B := by
    obtain ⟨U,hu⟩ := special_permute_diagonal σ
    have hu' : (U * B * U⁻¹).val.val = Matrix.diagonal (z ∘ σ) := by
      change U.val.val * (V⁻¹ * A * V).val.val * U.val.valᴴ = _
      rw [ha, hu]
    exact (ht _ _ hu' (fun i => hz (σ i)) ((Equiv.prod_comp σ z).trans hp)).symm.trans (hc U B)
  have hz0 (i : Index D) : z i ≠ 0 := norm_ne_zero_iff.mp ((hz i).symm ▸ one_ne_zero)
  have hs : (∑ j, c j * Symmetric.orbitSum univ (w j) z) = n * f B := by
    simp only [Symmetric.orbitSum, mul_sum]
    rw [sum_comm]
    simp only [he, sum_const, card_univ, nsmul_eq_mul, n]
  have hqB : q B = f B :=
    (hqe B z ha hz0).trans ((congrArg (n⁻¹ * ·) hs).trans (inv_mul_cancel_left₀ hn _))
  have hu : (V⁻¹ : G D)⁻¹ = V := by
    letI : DivisionMonoid (G D) := Group.toDivisionMonoid
    exact inv_eq_of_mul_eq_one_left (mul_inv_cancel V)
  have hx := hqc V⁻¹ A
  have hy := hc V⁻¹ A
  rw [hu] at hx hy
  exact hx.symm.trans (hqB.trans hy)

/-- In particular, bounded torus weights of a character imply a coordinate
degree bound for its real part. Repeated weights encode multiplicities. -/
theorem class_coords (f : G D → ℂ) (hc : ∀ U A, f (U * A * U⁻¹) = f A)
    {I : Type} [Fintype I] (w : I → Index D → ℤ) (hw : ∀ j, ∑ i, (w j i).natAbs ≤ ℓ)
    (ht : ∀ (A : G D) (z : Index D → ℂ), A.val.val = Matrix.diagonal z →
      (∀ i, ‖z i‖ = 1) → (∏ i, z i) = 1 → f A = ∑ j, ∏ i, z i ^ w j i) :
    (fun A => (f A).re) ∈ coords D ℓ := by
  refine (class_coords_weighted f hc w (fun _ => 1) hw ?_).1
  simpa only [one_mul] using ht

end
end Oracle.Neg
