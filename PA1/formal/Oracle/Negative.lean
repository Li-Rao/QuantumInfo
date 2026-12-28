import Oracle.Cycles
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Abs
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Local permutation traces of tensor powers of the four-slot
antisymmetrizer.  Both the trace formula and evaluation at -1 hold at every
order r, including r = 0. -/
namespace Oracle.Neg
open Equiv Equiv.Perm Finset Polynomial
noncomputable section

abbrev Slots (r : ℕ) := Fin r × Fin 4
abbrev Blocks (r : ℕ) := Fin r → Perm (Fin 4)

variable {r : ℕ} (σ τ : Perm (Fin r))

/-- The first two tensor slots in each copy constitute Alice's register,
and the last two constitute Bob's register. -/
def whole : Perm (Slots r) :=
  prodCongrLeft fun k : Fin 4 => if k.val < 2 then σ else τ

theorem whole_apply (j : Fin r) (k : Fin 4) :
    whole σ τ (j,k) = ((if k.val < 2 then σ else τ) j,k) := rfl

theorem sign_whole : sign (whole σ τ) = 1 := by
  rw [whole, sign_prodCongrLeft, Fin.prod_univ_four]
  change sign σ * sign σ * sign τ * sign τ = 1
  rw [Int.units_mul_self, one_mul, Int.units_mul_self]

def blocks (π : Blocks r) : Perm (Slots r) := prodCongrRight π

theorem blocks_apply (π : Blocks r) (j : Fin r) (k : Fin 4) :
    blocks π (j,k) = (j, π j k) := rfl

theorem sign_blocks (π : Blocks r) : sign (blocks π) = ∏ j, sign (π j) :=
  sign_prodCongrRight π

theorem card_blocks (r : ℕ) : Fintype.card (Blocks r) = 24^r := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem sign_exponent (π : Blocks r) :
    (∏ j, sign (π j)) = (-1 : ℤˣ) ^ cycles (whole σ τ * blocks π) := by
  have he : Even (Fintype.card (Slots r)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ⟨2*r, by omega⟩
  rw [← sign_cycles _ he, sign_mul, sign_whole, one_mul, sign_blocks]

variable (R : Type) [Field R]

def unitVal : ℤˣ →* R := (Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)

def weight (π : Blocks r) : R := ∏ j, unitVal R (sign (π j))

theorem weight_exponent (π : Blocks r) :
    weight R π = (-1 : R) ^ cycles (whole σ τ * blocks π) := by
  have h : unitVal R (-1) = -1 := by
    change ((((-1 : ℤˣ) : ℤ)) : R) = -1
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  rw [weight, ← map_prod, sign_exponent σ τ, map_pow, h]

/-- The single-copy four-slot antisymmetrizer. -/
def anti (d : ℕ) : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) R :=
  (24 : R)⁻¹ • ∑ p : Perm (Fin 4), unitVal R (sign p) • regPerm R d p

/-- Entries of a tensor power on strings of r four-slot labels. -/
def tensor (r d : ℕ) : Matrix (Slots r → Fin d) (Slots r → Fin d) R :=
  Matrix.of fun x y => ∏ i : Fin r, anti R d (fun k => x (i,k)) (fun k => y (i,k))

theorem regPerm_blocks (π : Blocks r) (d : ℕ) (x y : Slots r → Fin d) :
    (∏ i : Fin r, regPerm R d (π i) (fun k => x (i,k)) (fun k => y (i,k))) =
    regPerm R d (blocks π) x y := by
  simp only [regPerm, Matrix.of_apply, prod_boole, mem_univ, forall_const]
  congr 1
  exact propext ⟨fun h => funext fun ⟨i,k⟩ => congrFun (h i) k,
    fun h i => funext fun k => congrFun h (i,k)⟩

theorem tensor_expand (r d : ℕ) : tensor R r d =
    ((24 : R)^r)⁻¹ • ∑ π : Blocks r, weight R π • regPerm R d (blocks π) := by
  ext x y
  simp only [tensor, Matrix.of_apply, anti, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow, Fintype.prod_sum]
  congr 1
  apply sum_congr rfl
  intro π _
  rw [prod_mul_distrib, regPerm_blocks]
  rfl

/-- A trace in the local permutation basis. -/
def traceAt (d : ℕ) : R :=
  (regPerm R d (whole σ τ) * tensor R r d).trace

theorem trace_expand (d : ℕ) : traceAt σ τ R d =
    ((24 : R)^r)⁻¹ * ∑ π : Blocks r, weight R π * (d : R)^cycles (whole σ τ * blocks π) := by
  simp only [traceAt, tensor_expand, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, regPerm_mul, regPerm_trace]

def tracePoly : Polynomial R :=
  C ((24 : R)^r)⁻¹ * ∑ π : Blocks r, C (weight R π) * X^cycles (whole σ τ * blocks π)

theorem tracePoly_degree : (tracePoly σ τ R).natDegree ≤ 4*r := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro π _
  apply (natDegree_C_mul_X_pow_le _ _).trans
  simpa only [Slots, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm r] using
    cycles_le (whole σ τ * blocks π)

theorem tracePoly_eval (d : ℕ) : (tracePoly σ τ R).eval (d : R) = traceAt σ τ R d := by
  simp only [tracePoly, eval_mul, eval_C, eval_finset_sum, eval_pow, eval_X, trace_expand]

theorem tracePoly_neg_one [CharZero R] : (tracePoly σ τ R).eval (-1) = 1 := by
  have h (π : Blocks r) : weight R π * (-1 : R)^cycles (whole σ τ * blocks π) = 1 := by
    rw [weight_exponent σ τ, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [tracePoly, eval_mul, eval_C, eval_finset_sum, eval_pow, eval_X, h,
    sum_const, card_univ, card_blocks, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel₀ (by norm_num)

abbrev localTrace (d : ℕ) : ℝ := traceAt σ τ ℝ d

/-- Real linear combinations with different tensor orders share one
polynomial at all labels. A constant is represented at order zero. -/
theorem combine {I : Type} [Fintype I] {ℓ : ℕ} (r : I → ℕ)
    (σ τ : ∀ i, Perm (Fin (r i))) (a : I → ℝ) (hr : ∀ i, r i ≤ ℓ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 4*ℓ ∧ q.eval (-1) = ∑ i, a i ∧
      ∀ d : ℕ, q.eval (d : ℝ) = ∑ i, a i * localTrace (σ i) (τ i) d := by
  refine ⟨∑ i, C (a i) * tracePoly (σ i) (τ i) ℝ, ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans ((tracePoly_degree _ _ _).trans
      (Nat.mul_le_mul_left 4 (hr i)))
  · simp only [eval_finset_sum, eval_mul, eval_C, tracePoly_neg_one, mul_one]
  · intro d
    simp only [eval_finset_sum, eval_mul, eval_C, tracePoly_eval, localTrace]

section Ambient
variable {d D : ℕ}

/-- The standard pair encoding using the first d² coordinates. -/
def firstPairs (h : d*d ≤ D) : Fin d × Fin d ↪ Fin D :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)

variable (e : Fin d × Fin d ↪ Fin D)

/-- Use the same embedding on Alice's pair and Bob's pair. -/
def encode (x : Fin 4 → Fin d) : Fin D × Fin D :=
  (e (x 0,x 1), e (x 2,x 3))

theorem encode_injective : Function.Injective (encode e) := by
  intro x y h
  have ha := e.injective (congrArg Prod.fst h)
  have hb := e.injective (congrArg Prod.snd h)
  apply funext
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨congrArg Prod.fst ha, congrArg Prod.snd ha, congrArg Prod.fst hb,
    congrArg Prod.snd hb, fun i => Fin.elim0 i⟩

/-- Extend the matrix by zero on the orthogonal complement. -/
def embedded : Matrix (Fin D × Fin D) (Fin D × Fin D) R :=
  Matrix.of fun x y => Function.extend (encode e)
    (fun u => Function.extend (encode e) (anti R d u) 0 y) 0 x

theorem embedded_apply (x y : Fin 4 → Fin d) :
    embedded R e (encode e x) (encode e y) = anti R d x y := by
  rw [embedded, Matrix.of_apply, (encode_injective e).extend_apply,
    (encode_injective e).extend_apply]

theorem embedded_row_zero {x y : Fin D × Fin D} (hx : x ∉ Set.range (encode e)) :
    embedded R e x y = 0 := by
  rw [embedded, Matrix.of_apply, Function.extend_apply' _ _ _ hx]
  rfl

theorem embedded_col_zero {x y : Fin D × Fin D} (hy : y ∉ Set.range (encode e)) :
    embedded R e x y = 0 := by
  by_cases hx : x ∈ Set.range (encode e)
  · obtain ⟨u, rfl⟩ := hx
    rw [embedded, Matrix.of_apply, (encode_injective e).extend_apply, Function.extend_apply' _ _ _ hy]
    rfl
  · exact embedded_row_zero R e hx

abbrev Words (r D : ℕ) := (Fin r → Fin D) × (Fin r → Fin D)

def pack (x : Slots r → Fin d) : Words r D :=
  (fun i => (encode e fun k => x (i,k)).1, fun i => (encode e fun k => x (i,k)).2)

theorem pack_injective : Function.Injective (pack (r := r) e) := by
  intro x y h
  funext ⟨i,k⟩
  have eq : encode e (fun k => x (i,k)) = encode e (fun k => y (i,k)) :=
    congrArg (fun w : Words r D => (w.1 i,w.2 i)) h
  exact congrFun (encode_injective e eq) k

theorem pack_range (x : Words r D) :
    x ∈ Set.range (pack e) ↔ ∀ i, (x.1 i,x.2 i) ∈ Set.range (encode e) := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨fun k => u (i,k), rfl⟩
  · intro h
    choose u hu using h
    exact ⟨fun p => u p.1 p.2, Prod.ext (funext fun i => congrArg Prod.fst (hu i))
      (funext fun i => congrArg Prod.snd (hu i))⟩

/-- Ambient permutation matrix, in tensor product order Alice then Bob. -/
def localPerm (D : ℕ) : Matrix (Words r D) (Words r D) R :=
  Matrix.of fun x y => if (x.1 ∘ σ,x.2 ∘ τ) = y then 1 else 0

theorem localPerm_apply (x y : Words r D) :
    localPerm σ τ R D x y = regPerm R D σ x.1 y.1 * regPerm R D τ x.2 y.2 := by
  simp only [localPerm, regPerm, Matrix.of_apply, Prod.ext_iff]
  split_ifs <;> simp_all

variable {R : Type} [Field R]

def ambientTensor (r : ℕ) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) R) :
    Matrix (Words r D) (Words r D) R :=
  Matrix.of fun x y => ∏ i : Fin r, P (x.1 i, x.2 i) (y.1 i, y.2 i)

def ambientTrace (P : Matrix (Fin D × Fin D) (Fin D × Fin D) R) : R :=
  (localPerm σ τ R D * ambientTensor r P).trace

theorem ambientTrace_sum (P : Matrix (Fin D × Fin D) (Fin D × Fin D) R) :
    ambientTrace σ τ P =
      ∑ x : Words r D, ∏ i, P (x.1 (σ i), x.2 (τ i)) (x.1 i, x.2 i) := by
  simp only [ambientTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, localPerm,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, ambientTensor,
    Function.comp_apply]

variable (R : Type) [Field R]

theorem ambientTrace_embedded : ambientTrace σ τ (embedded R e) = traceAt σ τ R d := by
  rw [ambientTrace_sum]
  simp only [traceAt, Matrix.trace, Matrix.diag, Matrix.mul_apply, regPerm,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, tensor]
  symm
  apply Fintype.sum_of_injective (pack e) (pack_injective e)
  · intro x hx
    rw [pack_range] at hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact prod_eq_zero (mem_univ i) (embedded_col_zero R e hi)
  · intro x
    apply prod_congr rfl
    intro i _
    exact (embedded_apply R e (fun k => (x ∘ whole σ τ) (i,k)) (fun k => x (i,k))).symm

/-- The basis product projector at the yes label. -/
def rankOne (a b : Fin D) : Matrix (Fin D × Fin D) (Fin D × Fin D) R :=
  Matrix.of fun x y => if x = (a,b) ∧ y = (a,b) then 1 else 0

theorem ambientTrace_rankOne (a b : Fin D) : ambientTrace σ τ (rankOne R a b) = 1 := by
  rw [ambientTrace_sum]
  let z : Words r D := (fun _ => a,fun _ => b)
  rw [sum_eq_single z]
  · exact prod_eq_one fun i _ => if_pos ⟨rfl,rfl⟩
  · intro x _ hx
    have h : ¬ ∀ i, (x.1 i,x.2 i) = (a,b) := fun h =>
      hx (Prod.ext (funext fun i => congrArg Prod.fst (h i))
        (funext fun i => congrArg Prod.snd (h i)))
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ i)
    exact if_neg fun h => hi h.2
  · simp

end Ambient
open scoped Matrix

section Bounds
variable {d D : ℕ} (e : Fin d × Fin d ↪ Fin D)

theorem embedded_adj (h : (anti ℂ d)ᴴ = anti ℂ d) :
    (embedded ℂ e)ᴴ = embedded ℂ e := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hx : x ∈ Set.range (encode e)
  · by_cases hy : y ∈ Set.range (encode e)
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      rw [embedded_apply, embedded_apply, ← Matrix.conjTranspose_apply, h]
    · rw [embedded_row_zero ℂ e hy, embedded_col_zero ℂ e hy, star_zero]
  · rw [embedded_col_zero ℂ e hx, embedded_row_zero ℂ e hx, star_zero]

theorem embedded_square (h : anti ℂ d * anti ℂ d = anti ℂ d) :
    embedded ℂ e * embedded ℂ e = embedded ℂ e := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx : x ∈ Set.range (encode e)
  · by_cases hy : y ∈ Set.range (encode e)
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      rw [embedded_apply, ← h, Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective (encode e) (encode_injective e)
      · intro w hw
        rw [embedded_col_zero ℂ e hw, zero_mul]
      · intro w
        rw [embedded_apply, embedded_apply]
    · simp only [embedded_col_zero ℂ e hy, mul_zero, sum_const_zero]
  · simp only [embedded_row_zero ℂ e hx, zero_mul, sum_const_zero]

theorem embedded_form (v : Fin D × Fin D → ℂ) :
    (star v ⬝ᵥ (embedded ℂ e *ᵥ v)) =
    (star (v ∘ encode e) ⬝ᵥ (anti ℂ d *ᵥ (v ∘ encode e))) := by
  simp only [Matrix.dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
  symm
  apply Fintype.sum_of_injective (encode e) (encode_injective e)
  · intro w hw
    simp only [embedded_row_zero ℂ e hw, zero_mul, sum_const_zero, mul_zero]
  · intro w
    congr 1
    apply Fintype.sum_of_injective (encode e) (encode_injective e)
    · intro z hz
      rw [embedded_col_zero ℂ e hz, zero_mul]
    · intro z
      rw [embedded_apply]

def restricted (v : Fin D → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => v (e (i,j))

theorem restricted_mass (v : Fin D → ℂ) :
    ∑ i, ∑ j, Complex.normSq (restricted e v i j) ≤ ∑ i, Complex.normSq (v i) := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => Complex.normSq (v i))
      (subset_univ (univ.map e)) (fun _ _ _ => Complex.normSq_nonneg _)
  rw [sum_map, Fintype.sum_prod_type] at h
  exact h

def splitKet (v w : Fin D → ℂ) (x : Fin D × Fin D) : ℂ := v x.1 * w x.2

def ProductBound (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : Prop :=
  ∀ v w : Fin D → ℂ,
    (star (splitKet v w) ⬝ᵥ (P *ᵥ splitKet v w)).re ≤
      (∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (w i)) / 3

/-- The premise uses sector amplitudes in the d-by-d basis and does not
require normalization. It therefore applies even to zero restrictions. -/
def SectorBound (d : ℕ) : Prop :=
  ∀ A B : Matrix (Fin d) (Fin d) ℂ,
    let v := fun x : Fin 4 → Fin d => A (x 0) (x 1) * B (x 2) (x 3)
    (star v ⬝ᵥ (anti ℂ d *ᵥ v)).re ≤
      (∑ i, ∑ j, Complex.normSq (A i j)) * (∑ i, ∑ j, Complex.normSq (B i j)) / 3

theorem embedded_product_bound (h : SectorBound d) : ProductBound (embedded ℂ e) := by
  intro v w
  rw [embedded_form]
  apply le_trans (h (restricted e v) (restricted e w))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (restricted_mass e v) (restricted_mass e w)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem negative_ambient (ha : (anti ℂ d)ᴴ = anti ℂ d)
    (hi : anti ℂ d * anti ℂ d = anti ℂ d) (h : SectorBound d) :
    (embedded ℂ e)ᴴ = embedded ℂ e ∧
    embedded ℂ e * embedded ℂ e = embedded ℂ e ∧ ProductBound (embedded ℂ e) :=
  ⟨embedded_adj e ha, embedded_square e hi, embedded_product_bound e h⟩

/-- Rank one on a literal split computational basis vector. -/
def basis (a i : Fin D) : ℂ := if i = a then 1 else 0

theorem basis_unit (a : Fin D) : ∑ i, Complex.normSq (basis a i) = 1 := by
  rw [sum_eq_single a]
  · simp [basis]
  · intro i _ hi
    simp [basis, hi]
  · simp

theorem rankOne_outer (a b : Fin D) (x y : Fin D × Fin D) :
    rankOne ℂ a b x y =
      splitKet (basis a) (basis b) x * star (splitKet (basis a) (basis b) y) := by
  simp only [rankOne, Matrix.of_apply, splitKet, basis, Prod.ext_iff]
  split_ifs <;> simp_all

theorem rankOne_overlap (a b : Fin D) :
    (star (splitKet (basis a) (basis b)) ⬝ᵥ
      (rankOne ℂ a b *ᵥ splitKet (basis a) (basis b))) = 1 := by
  simp only [Matrix.dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [sum_eq_single (a,b)]
  · rw [sum_eq_single (a,b)]
    · simp [rankOne, splitKet, basis]
    · intro x _ hx
      simp [rankOne, hx]
    · simp
  · intro x _ hx
    simp [rankOne, hx]
  · simp

end Bounds

section Span

abbrev ProjectorMatrix (D : ℕ) := Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ

/-- All coefficients refer to one ambient dimension and the same function
on matrices. They must be chosen before the local subspace is selected. -/
def TraceSpan (D ℓ : ℕ) (F : ProjectorMatrix D → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (r : I → ℕ)
    (σ τ : ∀ i, Perm (Fin (r i))) (a : I → ℂ),
    (∀ i, r i ≤ ℓ) ∧ ∀ P, F P = (∑ i, a i * ambientTrace (σ i) (τ i) P).re

theorem traceAt_complex (d : ℕ) :
    traceAt σ τ ℂ d = (localTrace σ τ d : ℂ) := by
  simp only [localTrace, trace_expand, weight_exponent σ τ, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]

/-- A single real polynomial for all split basis projectors and all
embeddings of the antisymmetric spaces in the fixed ambient dimension. -/
theorem TraceSpan.polynomial {D ℓ : ℕ} {F : ProjectorMatrix D → ℝ} (h : TraceSpan D ℓ F) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 4*ℓ ∧
      (∀ a b : Fin D, q.eval (-1) = F (rankOne ℂ a b)) ∧
      ∀ (d : ℕ) (e : Fin d × Fin d ↪ Fin D), q.eval (d : ℝ) = F (embedded ℂ e) := by
  obtain ⟨I, fint, s, p, q, c, hs, hF⟩ := h
  obtain ⟨P, hd, hy, hn⟩ := combine s p q (fun i => (c i).re) hs
  refine ⟨P, hd, ?_, ?_⟩
  · intro a b
    simp only [hy, hF, ambientTrace_rankOne, mul_one, Complex.re_sum]
  · intro d e
    simp only [hn, hF, ambientTrace_embedded, traceAt_complex, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end Span

end
end Oracle.Neg

