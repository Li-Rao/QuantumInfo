import Oracle.FiniteFamily
import Oracle.IndexMeasurement

/-! The OR verifier measures the two local index registers independently.
A prover may entangle its index with its own data. Only a product across
the two Merlins is required. -/
namespace Oracle.Neg
noncomputable section
open Finset Matrix Filter

variable {D : ℕ} {W T : Type} [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
  (o : W) (C : TableUnitary D T W)

abbrev Measurement (D : ℕ) (T : Type) := Finset (Bits D T) → ProjectorMatrix D →ₗ[ℝ] ℝ

def Agrees (L : Measurement D T) : Prop :=
  ∀ x (p : ProofPair D), L x (vecMulVec (splitKet p.1.val p.2.val)
    (star (splitKet p.1.val p.2.val))) = score o C x p

theorem has_measurement : ∃ L : Measurement D T, Agrees o C L := by
  have H (x : Finset (Bits D T)) := born_linear (actualLayer o (C (getTable 0 x)))
    (actualLayer o (C (getTable 1 x))) (actualLayer o (C (getTable 2 x))) (passRate x * (3/4))
  choose L hL using H
  exact ⟨L,hL⟩

variable {o C} {L : Measurement D T}

theorem Agrees.mixed (hL : Agrees o C L) (hd : 0 < D) (x : Finset (Bits D T))
    (ρ σ : DensityState D) :
    0 ≤ L x (tensorState ρ σ) ∧ L x (tensorState ρ σ) ≤ value o C x := by
  constructor
  · obtain ⟨a,r,hr,_,_,ha⟩ := density_spectral ρ
    obtain ⟨b,s,hs,_,_,hb⟩ := density_spectral σ
    rw [tensorState_decomposition ρ σ a b r s ha hb]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, tensorState_pure]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    apply mul_nonneg (mul_nonneg (hr i) (hs j))
    exact (score_range o C hd x (a i,b j)).1.trans_eq (hL x (a i,b j)).symm
  · exact (density_maximum _ _ (hL x) (score_max o C hd x)).2
      (Set.mem_range_self (ρ,σ))

/-- The probability includes only matching local outcomes. -/
def orScore (L : Measurement D T) (x : Fin D → Finset (Bits D T))
    (ρ σ : IndexedState D) : ℝ :=
  ∑ i, outcome ρ i * outcome σ i *
    L (x i) (tensorState (residual ρ i) (residual σ i))

omit [Fintype T] [DecidableEq T] in
/-- Direct Born formula. The two diagonal blocks are unnormalized.
This equality accounts for zero-probability outcomes as well. -/
theorem orScore_blocks (L : Measurement D T) (x : Fin D → Finset (Bits D T))
    (ρ σ : IndexedState D) :
    orScore L x ρ σ = ∑ i, L (x i) (Matrix.of fun a b =>
      indexBlock ρ i a.1 b.1 * indexBlock σ i a.2 b.2) := by
  apply sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← _root_.map_smul]
  apply congrArg (L (x i))
  ext a b
  rw [← outcome_smul_residual ρ i, ← outcome_smul_residual σ i]
  simp only [tensorState,Matrix.of_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem Agrees.or_bound (hL : Agrees o C L) (hd : 0 < D)
    (x : Fin D → Finset (Bits D T)) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i, value o C (x i) ≤ r) (ρ σ : IndexedState D) :
    0 ≤ orScore L x ρ σ ∧ orScore L x ρ σ ≤ r := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (outcome_nonneg ρ i) (outcome_nonneg σ i)) (hL.mixed hd _ _ _).1
  calc
    _ ≤ ∑ i, outcome ρ i * r := by
      refine sum_le_sum fun i _ => ?_
      have hs : outcome σ i ≤ 1 :=
        (single_le_sum (f := outcome σ) (fun j _ => outcome_nonneg σ j)
          (mem_univ i)).trans_eq (outcome_sum σ)
      exact (mul_le_mul_of_nonneg_left ((hL.mixed hd _ _ _).2.trans (hu i))
        (mul_nonneg (outcome_nonneg ρ i) (outcome_nonneg σ i))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (outcome_nonneg ρ i) hs) hr)
    _ = r := by rw [← sum_mul, outcome_sum, one_mul]

theorem Agrees.honest (hL : Agrees o C L) (hd : 0 < D)
    (x : Fin D → Finset (Bits D T)) (i : Fin D) :
    ∃ ρ σ, orScore L x ρ σ = value o C (x i) := by
  obtain ⟨p,hp⟩ := (score_max o C hd (x i)).1
  obtain ⟨ρ,hr,ha⟩ := honest_index i p.1
  obtain ⟨σ,hs,hb⟩ := honest_index i p.2
  refine ⟨ρ,σ,?_⟩
  rw [orScore, sum_eq_single i]
  · rw [hr,hs,if_pos rfl,one_mul,one_mul,ha,hb,tensorState_pure]
    exact (hL _ p).trans hp
  · intro j _ hj
    rw [hr, if_neg hj, zero_mul, zero_mul]
  · simp

/-- The probability experiment on two local registers of dimension D²
and the sign/majority obstruction for the very same promise. -/
def ProtocolBounds (o : W) (C : TableUnitary D T W) (q : ℕ) : Prop :=
  BlockBounds q (value o C) ∧
  ∃ L, Agrees o C L ∧ ∀ x : Fin D → Finset (Bits D T),
    (∀ ρ σ, 0 ≤ orScore L x ρ σ ∧ orScore L x ρ σ ≤ 3/4) ∧
    (OrYes (Yes (value o C)) (No (value o C)) x → ∃ ρ σ, 2/3 ≤ orScore L x ρ σ) ∧
    (OrNo (No (value o C)) x → ∀ ρ σ, orScore L x ρ σ ≤ 1/3)

theorem protocol_of_bounds (hd : 0 < D) {q : ℕ} (h : BlockBounds q (value o C)) :
    ProtocolBounds o C q := by
  obtain ⟨L,hL⟩ := has_measurement o C
  refine ⟨h,L,hL,fun x => ⟨hL.or_bound hd x (by norm_num) ?_,?_,?_⟩⟩
  · intro i
    obtain ⟨p,hp⟩ := (score_max o C hd (x i)).1
    exact hp.symm.trans_le (score_range o C hd _ _).2
  · intro hy
    obtain ⟨i,hi⟩ := hy.2
    obtain ⟨ρ,σ,he⟩ := hL.honest hd x i
    exact ⟨ρ,σ,he.symm ▸ hi⟩
  · intro hn ρ σ
    exact (hL.or_bound hd x (r := 1/3) (by norm_num) hn ρ σ).2

theorem tableProtocol (hd : 2^32 ≤ D) (hc : Covers o C) :
    ProtocolBounds o C (depthAt (Bits D T) D) :=
  protocol_of_bounds (by omega) (tableBounds o C hd hc)

/-- The workspace type and its dimension can vary with the input length. -/
theorem uniformProtocol (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s q : ℕ, s ≤ c*(n+1)^k → q ≤ c*(n+1)^k →
      ∀ (U : Type) [Fintype U] [DecidableEq U] (o : U)
        (C : TableUnitary (2^n) (Fin (2^s)) U), Covers o C → ProtocolBounds o C q := by
  filter_upwards [eventually_ge_atTop 32, width_depth_eventually c k]
    with n hn hw s q hs hq U _ _ o C hc
  exact protocol_of_bounds (by positivity)
    ((tableBounds o C (Nat.pow_le_pow_right (by decide) hn) hc).weaken (hw s q hs hq))

theorem gridProtocol (n : ℕ) (hn : 52 ≤ n) :
    ProtocolBounds () (gridDecoder (2^n)) (2^(n/4-13)) :=
  protocol_of_bounds (by positivity) (grid_exponential n hn)

end
end Oracle.Neg
