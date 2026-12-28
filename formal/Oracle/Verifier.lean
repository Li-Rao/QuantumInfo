import Oracle.Tables
import Oracle.Overlap
import Oracle.Target

/-! The three synthesis calls are used in order 3, 2, 1. We assume a
one-call error bound in arbitrary surrounding contexts. The joint error,
the two thresholds and the low-weight bound follow below. -/
namespace Oracle.Neg
open Matrix Finset Oracle.Haar
noncomputable section

/-- Each component is normalized separately. -/
abbrev Witness (D : ℕ) := {v : Fin D → ℂ // (∑ i, Complex.normSq (v i)) = 1}
abbrev ProofPair (D : ℕ) := Witness D × Witness D
abbrev Call (D : ℕ) (B : Type) := Finset B ⊕ G D
abbrev Test (D : ℕ) (B : Type) := Call D B → Call D B → Call D B → ProofPair D → ℝ

variable {D : ℕ} {B : Type} [Fintype B] [DecidableEq B] [MeasurableSpace (Finset B)]

/-- The second output component of the minus branch. The spare starts in
zero, and an arbitrary unitary can move its amplitude to the one sector. -/
def spareOne (A : G D) : ProjectorMatrix D :=
  Matrix.of fun i j =>
    (entry A ((i,false),true) ((j,false),false) +
     entry A ((i,false),true) ((j,true),false) -
     entry A ((i,true),true) ((j,false),false) -
     entry A ((i,true),true) ((j,true),false)) / 2

/-- Only the control is measured. Orthogonal spare outcomes contribute
their probabilities separately, even for an arbitrary hybrid input. -/
def idealMinus (A : G D) (p : ProofPair D) : ℝ :=
  let v := minusBranch A *ᵥ splitKet p.1.val p.2.val
  let w := spareOne A *ᵥ splitKet p.1.val p.2.val
  (star v ⬝ᵥ v).re + (star w ⬝ᵥ w).re

theorem spareOne_target {P : ProjectorMatrix D} (ha : Pᴴ = P) (hi : P * P = P) :
    spareOne (target P) = 0 := by
  ext i j
  simp [spareOne, target_entry ha hi, Matrix.one_apply]

def auxRate (e : Encoding (G D) B) (x : Finset B) : ℝ :=
  ((part e.d x .aux).card : ℝ) / D

def runTables (e : Encoding (G D) B) (t : Test D B) (x : Finset B) (p : ProofPair D) : ℝ :=
  t (.inl (part e.d x .first)) (.inl (part e.d x .second)) (.inl (part e.d x .third)) p

def acceptPair (e : Encoding (G D) B) (t : Test D B) (x : Finset B) (p : ProofPair D) : ℝ :=
  auxRate e x * (3 / 4) * runTables e t x p

/-- The probability of seeing the minus outcome. Inputs to the three
slots are either actual table slices or ideal unitaries. -/
structure Trial (e : Encoding (G D) B) (t : Test D B) : Prop where
  range : ∀ a b c p, 0 ≤ t a b c p ∧ t a b c p ≤ 1
  ideal : ∀ x y z p, t (.inr x) (.inr y) (.inr z) p = idealMinus (x*y*z) p
  first : ∀ x b c p,
    |t (.inl (part e.d (e.first x) .first)) b c p - t (.inr x) b c p| ≤ 1/64
  second : ∀ a y c p,
    |t a (.inl (part e.d (e.second y) .second)) c p - t a (.inr y) c p| ≤ 1/64
  third : ∀ a b z p,
    |t a b (.inl (part e.d (e.third z) .third)) p - t a b (.inr z) p| ≤ 1/64

/-- A supplied verifier value is achieved by a pure product witness and
dominates all such witnesses. The auxiliary register has D positions,
all set on encoded blocks. -/
structure Verifier (e : Encoding (G D) B) (v : Finset B → ℝ) : Prop where
  positive : 0 < D
  size : (part e.d univ .aux).card = D
  full : part e.d e.aux .aux = part e.d univ .aux
  experiment : ∃ t : Test D B, Trial e t ∧
    ∀ x, IsGreatest (Set.range (acceptPair e t x)) (v x)

variable {e : Encoding (G D) B} {v : Finset B → ℝ} {t : Test D B}

/-- Packing leaves each table slice exactly as supplied. -/
private theorem unpack (e : Encoding (G D) B) (u x y : G D) (k : Slot) :
    part e.d (e.block u x y) k =
      part e.d (k.select (e.first x) (e.second y) (e.third (y⁻¹*x⁻¹*u)) e.aux) k := by
  ext i
  by_cases h : e.d i = k
  · simp only [part, Encoding.block, Oracle.pack, mem_filter, mem_univ, true_and, h]
  · simp only [part, mem_filter, h, and_false]

theorem Trial.hybrid (ht : Trial e t) (u x y : G D) (p : ProofPair D) :
    |runTables e t (e.block u x y) p - idealMinus u p| ≤ 3 / 64 := by
  let z := y⁻¹*x⁻¹*u
  have he : x*y*z = u := by
    rw [show z = y⁻¹*x⁻¹*u from rfl, ← mul_assoc, ← mul_assoc, mul_assoc x y y⁻¹,
      mul_inv_cancel, mul_one, mul_inv_cancel, one_mul]
  let b : Call D B := .inl (part e.d (e.second y) .second)
  let c : Call D B := .inl (part e.d (e.third z) .third)
  have h₁ := abs_le.mp (ht.first x b c p)
  have h₂ := abs_le.mp (ht.second (.inr x) y c p)
  have h₃ := abs_le.mp (ht.third (.inr x) (.inr y) z p)
  rw [ht.ideal, he] at h₃
  rw [runTables, unpack, unpack, unpack]
  change |t (.inl (part e.d (e.first x) .first)) b c p - idealMinus u p| ≤ 3/64
  change -(1/64 : ℝ) ≤ t (.inr x) b c p - t (.inr x) (.inr y) c p ∧
    t (.inr x) b c p - t (.inr x) (.inr y) c p ≤ 1/64 at h₂
  change -(1/64 : ℝ) ≤ t (.inr x) (.inr y) c p - idealMinus u p ∧
    t (.inr x) (.inr y) c p - idealMinus u p ≤ 1/64 at h₃
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1], by linarith only [h₁.2,h₂.2,h₃.2]⟩

theorem ideal_projector {P : ProjectorMatrix D} (ha : Pᴴ = P) (hi : P*P = P)
    (p : ProofPair D) :
    idealMinus (target P) p = (star (splitKet p.1.val p.2.val) ⬝ᵥ
      (P *ᵥ splitKet p.1.val p.2.val)).re := by
  simp only [idealMinus, spareOne_target ha hi, Matrix.zero_mulVec,
    Matrix.dotProduct_zero, Complex.zero_re, add_zero, minus_overlap ha hi]

theorem Verifier.rate_block (hv : Verifier e v) (u x y : G D) :
    auxRate e (e.block u x y) = 1 := by
  rw [auxRate, e.aux_eq, hv.full, hv.size, div_self (by exact_mod_cast hv.positive.ne')]

/-- The value is at least 183/256 on the encoded product projector. -/
theorem Verifier.yes_sharp (hv : Verifier e v) (a b : Fin D) (V W : U D) (x y : G D) :
    183/256 ≤ v (e.block (target (localConj V W (rankOne ℂ a b))) x y) := by
  obtain ⟨t,ht,hm⟩ := hv.experiment
  obtain ⟨s,w,hs,hw,he⟩ := local_yes V W a b
  obtain ⟨ha,hi⟩ := local_yes_projector V W a b
  let p : ProofPair D := (⟨s,hs⟩,⟨w,hw⟩)
  let u := target (localConj V W (rankOne ℂ a b))
  have hi' : idealMinus u p = 1 := by
    dsimp only [u]
    rw [ideal_projector ha hi]
    exact (congrArg Complex.re he).trans Complex.one_re
  have h := (abs_le.mp (ht.hybrid u x y p)).1
  rw [hi'] at h
  apply le_trans _ ((hm (e.block u x y)).2 (Set.mem_range_self p))
  rw [acceptPair, hv.rate_block]
  linarith only [h]

theorem Verifier.yes (hv : Verifier e v) (a b : Fin D) (V W : U D) (x y : G D) :
    2/3 ≤ v (e.block (target (localConj V W (rankOne ℂ a b))) x y) :=
  le_trans (by norm_num : (2/3 : ℝ) ≤ 183/256) (hv.yes_sharp a b V W x y)

/-- Worst-case score for a negative label, after the three replacements. -/
theorem Verifier.no_sharp (hv : Verifier e v) {d : ℕ} (i : Fin d × Fin d ↪ Fin D)
    (V W : U D) (x y : G D) :
    v (e.block (target (localConj V W (embedded ℂ i))) x y) ≤ 73/256 := by
  obtain ⟨t,ht,hm⟩ := hv.experiment
  obtain ⟨ha,hi,hb⟩ := Oracle.Overlap.local_no i V W
  let u := target (localConj V W (embedded ℂ i))
  obtain ⟨p,hp⟩ := (hm (e.block u x y)).1
  have h := (abs_le.mp (ht.hybrid u x y p)).2
  have hbound : idealMinus u p ≤ 1/3 := by
    dsimp only [u]
    rw [ideal_projector ha hi]
    simpa only [p.1.property,p.2.property,one_mul] using hb p.1.val p.2.val
  change v (e.block u x y) ≤ _
  rw [← hp, acceptPair, hv.rate_block]
  linarith only [h,hbound]

theorem Verifier.no (hv : Verifier e v) {d : ℕ} (i : Fin d × Fin d ↪ Fin D)
    (V W : U D) (x y : G D) :
    v (e.block (target (localConj V W (embedded ℂ i))) x y) ≤ 1/3 :=
  le_trans (hv.no_sharp i V W x y) (by norm_num)

omit [DecidableEq B] in
/-- A sparse input passes the auxiliary check with probability at most 1/4. -/
theorem Verifier.ball (hv : Verifier e v) (x : Finset B) (hx : 4*x.card ≤ D) : v x ≤ 1/3 := by
  obtain ⟨t,ht,hm⟩ := hv.experiment
  obtain ⟨p,hp⟩ := (hm x).1
  have hl : 4 * (part e.d x .aux).card ≤ D :=
    (Nat.mul_le_mul_left 4 (card_filter_le _ _)).trans hx
  have hu : auxRate e x ≤ 1/4 := by
    rw [auxRate, div_le_div_iff₀ (by exact_mod_cast hv.positive) (by norm_num : (0 : ℝ) < 4),
      one_mul, mul_comm]
    exact_mod_cast hl
  have h0 : 0 ≤ auxRate e x := by unfold auxRate; positivity
  have ht' : runTables e t x p ≤ 1 := (ht.range _ _ _ _).2
  rw [← hp, acceptPair]
  apply le_trans (mul_le_mul_of_nonneg_left ht' (mul_nonneg h0 (by norm_num)))
  linarith only [hu]

end
end Oracle.Neg
