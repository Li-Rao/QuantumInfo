import Oracle.Twirl
import Oracle.Overlap
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin

/-! Entry polynomials on orthogonal projections and their local Haar average. -/
namespace Oracle.Neg
noncomputable section

open scoped Matrix ComplexConjugate

variable {D ℓ k : ℕ}

abbrev PairIndex (D : ℕ) := Fin D × Fin D

/-- A scalar coefficient and two lists of matrix coordinates. -/
structure EntryTerm (D : ℕ) where
  n : ℕ
  u : Fin n → PairIndex D
  v : Fin n → PairIndex D
  c : ℂ

namespace EntryTerm

def eval (m : EntryTerm D) (A : ProjectorMatrix D) : ℂ :=
  m.c * ∏ i, A (m.u i) (m.v i)

def mul (m n : EntryTerm D) : EntryTerm D :=
  ⟨m.n + n.n, Fin.append m.u n.u, Fin.append m.v n.v, m.c * n.c⟩

theorem mul_eval (m n : EntryTerm D) (A : ProjectorMatrix D) :
    (m.mul n).eval A = m.eval A * n.eval A := by
  simp only [mul, eval, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

def adj (m : EntryTerm D) : EntryTerm D := ⟨m.n, m.v, m.u, conj m.c⟩

theorem adj_eval (m : EntryTerm D) {A : ProjectorMatrix D} (h : Aᴴ = A) :
    m.adj.eval A = conj (m.eval A) := by
  have hc (i j) : conj (A i j) = A j i := by
    change star (A i j) = A j i
    rw [← Matrix.conjTranspose_apply, h]
  simp only [adj, eval, map_mul, map_prod, hc]

def word {n : ℕ} (u : Fin n → PairIndex D) : Words n D :=
  (fun i => (u i).1, fun i => (u i).2)

def test (m : EntryTerm D) : PairedMatrix m.n D :=
  Matrix.stdBasisMatrix (word m.v) (word m.u) m.c

theorem test_eval (m : EntryTerm D) (A : ProjectorMatrix D) :
    (m.test * ambientTensor m.n A).trace = m.eval A := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (word m.v)]
  · rw [Finset.sum_eq_single (word m.u)]
    · rw [test, Matrix.StdBasisMatrix.apply_same]
      rfl
    · intro j _ hj
      simp [test, Matrix.stdBasisMatrix, Ne.symm hj]
    · simp
  · intro i _ hi
    simp [test, Matrix.stdBasisMatrix, Ne.symm hi]
  · simp

end EntryTerm

/-- A finite sum of complex monomials of bounded degree, specified on the
domain of orthogonal projections. -/
def CEntryPolynomial (ℓ : ℕ) (Q : ProjectorMatrix D → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (m : I → EntryTerm D), (∀ i, (m i).n ≤ ℓ) ∧
    ∀ A, Aᴴ = A → A * A = A → Q A = ∑ i, (m i).eval A

def EntryPolynomial (ℓ : ℕ) (Q : ProjectorMatrix D → ℝ) : Prop :=
  CEntryPolynomial ℓ (fun A => (Q A : ℂ))

namespace CEntryPolynomial

variable {Q R : ProjectorMatrix D → ℂ}

theorem mono (h : CEntryPolynomial ℓ Q) (hle : ℓ ≤ k) : CEntryPolynomial k Q := by
  obtain ⟨I, fint, m, hm, he⟩ := h
  exact ⟨I, fint, m, fun i => (hm i).trans hle, he⟩

theorem congr (h : CEntryPolynomial ℓ Q)
    (he : ∀ A, Aᴴ = A → A * A = A → Q A = R A) : CEntryPolynomial ℓ R := by
  obtain ⟨I, fint, m, hm, hf⟩ := h
  exact ⟨I, fint, m, hm, fun A ha hi => (he A ha hi).symm.trans (hf A ha hi)⟩

theorem const (c : ℂ) : CEntryPolynomial ℓ (fun _ : ProjectorMatrix D => c) := by
  refine ⟨Unit, inferInstance, fun _ => ⟨0, Fin.elim0, Fin.elim0, c⟩, fun _ => Nat.zero_le _, ?_⟩
  intro A _ _
  simp [EntryTerm.eval]

theorem entry (i j : PairIndex D) : CEntryPolynomial 1 (fun A : ProjectorMatrix D => A i j) := by
  refine ⟨Unit, inferInstance, fun _ => ⟨1, fun _ => i, fun _ => j, 1⟩, fun _ => le_rfl, ?_⟩
  intro A _ _
  simp [EntryTerm.eval]

theorem add (h : CEntryPolynomial ℓ Q) (g : CEntryPolynomial ℓ R) :
    CEntryPolynomial ℓ (fun A => Q A + R A) := by
  obtain ⟨I, fi, m, hm, hq⟩ := h
  obtain ⟨J, fj, n, hn, hr⟩ := g
  refine ⟨I ⊕ J, inferInstance, Sum.elim m n, ?_, ?_⟩
  · rintro (i | j)
    · exact hm i
    · exact hn j
  · intro A ha hi
    simp only [hq A ha hi, hr A ha hi, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem mul (h : CEntryPolynomial ℓ Q) (g : CEntryPolynomial k R) :
    CEntryPolynomial (ℓ+k) (fun A => Q A * R A) := by
  obtain ⟨I, fi, m, hm, hq⟩ := h
  obtain ⟨J, fj, n, hn, hr⟩ := g
  refine ⟨I × J, inferInstance, fun ij => (m ij.1).mul (n ij.2),
    fun ij => Nat.add_le_add (hm ij.1) (hn ij.2), ?_⟩
  intro A ha hi
  simp only [hq A ha hi, hr A ha hi, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    EntryTerm.mul_eval]
  exact Finset.sum_comm

theorem scale (h : CEntryPolynomial ℓ Q) (c : ℂ) :
    CEntryPolynomial ℓ (fun A => c * Q A) := by
  simpa only [zero_add] using (const (ℓ := 0) c).mul h

theorem sub (h : CEntryPolynomial ℓ Q) (g : CEntryPolynomial ℓ R) :
    CEntryPolynomial ℓ (fun A => Q A - R A) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (g.scale (-1))

theorem conjPoly (h : CEntryPolynomial ℓ Q) :
    CEntryPolynomial ℓ (fun A => conj (Q A)) := by
  obtain ⟨I, fi, m, hm, hq⟩ := h
  refine ⟨I, fi, fun i => (m i).adj, hm, ?_⟩
  intro A ha hi
  simp only [hq A ha hi, map_sum, EntryTerm.adj_eval _ ha]

theorem re (h : CEntryPolynomial ℓ Q) : EntryPolynomial ℓ (fun A => (Q A).re) := by
  refine ((h.add h.conjPoly).scale 2⁻¹).congr ?_
  intro A _ _
  rw [Complex.re_eq_add_conj, div_eq_mul_inv, mul_comm]

theorem im (h : CEntryPolynomial ℓ Q) : EntryPolynomial ℓ (fun A => (Q A).im) := by
  refine ((h.sub h.conjPoly).scale (2 * Complex.I)⁻¹).congr ?_
  intro A _ _
  rw [Complex.im_eq_sub_conj, div_eq_mul_inv, mul_comm]

end CEntryPolynomial

namespace EntryPolynomial

variable {Q R : ProjectorMatrix D → ℝ}

theorem mono (h : EntryPolynomial ℓ Q) (hle : ℓ ≤ k) : EntryPolynomial k Q :=
  CEntryPolynomial.mono h hle

theorem congr (h : EntryPolynomial ℓ Q)
    (he : ∀ A, Aᴴ = A → A * A = A → Q A = R A) : EntryPolynomial ℓ R :=
  CEntryPolynomial.congr h fun A ha hi => congrArg Complex.ofReal (he A ha hi)

theorem const (c : ℝ) : EntryPolynomial ℓ (fun _ : ProjectorMatrix D => c) :=
  CEntryPolynomial.const c

theorem re (i j : PairIndex D) : EntryPolynomial 1 (fun A : ProjectorMatrix D => (A i j).re) :=
  (CEntryPolynomial.entry i j).re

theorem im (i j : PairIndex D) : EntryPolynomial 1 (fun A : ProjectorMatrix D => (A i j).im) :=
  (CEntryPolynomial.entry i j).im

theorem add (h : EntryPolynomial ℓ Q) (g : EntryPolynomial ℓ R) :
    EntryPolynomial ℓ (fun A => Q A + R A) := by
  simpa only [EntryPolynomial, Complex.ofReal_add] using CEntryPolynomial.add h g

theorem sub (h : EntryPolynomial ℓ Q) (g : EntryPolynomial ℓ R) :
    EntryPolynomial ℓ (fun A => Q A - R A) := by
  simpa only [EntryPolynomial, Complex.ofReal_sub] using CEntryPolynomial.sub h g

theorem mul (h : EntryPolynomial ℓ Q) (g : EntryPolynomial k R) :
    EntryPolynomial (ℓ+k) (fun A => Q A * R A) := by
  simpa only [EntryPolynomial, Complex.ofReal_mul] using CEntryPolynomial.mul h g

theorem scale (h : EntryPolynomial ℓ Q) (c : ℝ) :
    EntryPolynomial ℓ (fun A => c * Q A) := by
  simpa only [zero_add] using (const (ℓ := 0) c).mul h

theorem pow (h : EntryPolynomial ℓ Q) (n : ℕ) :
    EntryPolynomial (n * ℓ) (fun A => Q A ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (D := D) (ℓ := 0 * ℓ) 1)
  | succ n ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul h

theorem sum {I : Type} (s : Finset I) (f : I → ProjectorMatrix D → ℝ)
    (h : ∀ i ∈ s, EntryPolynomial ℓ (f i)) :
    EntryPolynomial ℓ (fun A => ∑ i ∈ s, f i A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (D := D) (ℓ := ℓ) 0)
  | @insert i s hi ih =>
    rw [show (fun A => ∑ j ∈ insert i s, f j A) =
      (fun A => f i A + ∑ j ∈ s, f j A) from funext fun _ => Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {I : Type} (s : Finset I) (d : I → ℕ) (f : I → ProjectorMatrix D → ℝ)
    (h : ∀ i ∈ s, EntryPolynomial (d i) (f i)) :
    EntryPolynomial (∑ i ∈ s, d i) (fun A => ∏ i ∈ s, f i A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (D := D) (ℓ := 0) 1)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Substituting affine real coordinates preserves the total degree bound. -/
theorem eval {σ : Type} (p : MvPolynomial σ ℝ) (X : σ → ProjectorMatrix D → ℝ)
    (hX : ∀ i, EntryPolynomial 1 (X i)) :
    EntryPolynomial p.totalDegree (fun A => MvPolynomial.eval (fun i => X i A) p) := by
  simp only [MvPolynomial.eval_eq]
  refine sum p.support (fun d A => p.coeff d * ∏ i ∈ d.support, X i A ^ d i) ?_
  intro d hd
  apply mono _ (MvPolynomial.le_totalDegree hd)
  apply scale
  refine prod d.support d (fun i A => X i A ^ d i) ?_
  intro i _
  simpa only [mul_one] using (hX i).pow (d i)

theorem traceSpan (h : EntryPolynomial ℓ Q) (hD : ℓ ≤ D) :
    ∃ F, TraceSpan D ℓ F ∧ ∀ P, Pᴴ = P → P * P = P → F P = avg Q P := by
  obtain ⟨I, fint, m, hm, he⟩ := h
  let s := fun i => (m i).n
  let M := fun i => (m i).test
  refine ⟨avg (tensorTest s M), tensorTest_span s M hm hD, ?_⟩
  intro P ha hi
  unfold avg
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  have hq := he _ (localConj_adj g.1 g.2 ha) (localConj_square g.1 g.2 hi)
  simpa only [tensorTest, s, M, EntryTerm.test_eval, Complex.ofReal_re] using
    (congrArg Complex.re hq).symm

/-- A degree bound and a single simultaneous identity for the product label
and all embedded antisymmetric projectors, including nonstandard embeddings. -/
theorem polynomial (h : EntryPolynomial ℓ Q) (hD : ℓ ≤ D) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 4*ℓ ∧
      (∀ a b : Fin D, q.eval (-1) = avg Q (rankOne ℂ a b)) ∧
      ∀ (d : ℕ) (e : Fin d × Fin d ↪ Fin D), q.eval (d : ℝ) = avg Q (embedded ℂ e) := by
  obtain ⟨F, hs, he⟩ := h.traceSpan hD
  obtain ⟨q, hq, hy, hn⟩ := hs.polynomial
  exact ⟨q, hq, fun a b => (hy a b).trans (he _ (rankOne_adj a b) (rankOne_square a b)),
    fun d e => (hn d e).trans
      (he _ (embedded_adj e Oracle.Overlap.anti_adj) (embedded_square e Oracle.Overlap.anti_square))⟩

end EntryPolynomial
end
end Oracle.Neg
