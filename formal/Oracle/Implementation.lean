import Oracle.Dimension
import Oracle.Score
import Oracle.Width

/-! Query bounds for the score of any table-controlled unitary family
which covers the special unitary group at the stated accuracy. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar Finset Matrix Filter

variable {D : ℕ} {W T : Type} [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
  (o : W) (C : TableUnitary D T W)

/-- The single-block YES law is independent of the test. The two
OR laws in Conclusions also match all tests simultaneously. -/
def BlockBounds (q : ℕ) (v : Finset (Bits D T) → ℝ) : Prop :=
  ∃ η, ProbOn (Yes v) η ∧
    (∃ ν, ProbOn (No v) ν) ∧
    (∀ x : Fin D → Finset (Bits D T), OrYes (Yes v) (No v) x → ¬ OrNo (No v) x) ∧
    Conclusions (Fin D) q (Yes v) (No v) η

theorem BlockBounds.weaken {q t : ℕ} {v : Finset (Bits D T) → ℝ}
    (b : BlockBounds t v) (hle : q ≤ t) : BlockBounds q v := by
  obtain ⟨η,hy,hn,hdis,h₁,⟨u,w,hu,hw,hmatch⟩,hp,ht⟩ := b
  exact ⟨η,hy,hn,hdis,fun p h => h₁ p (h.trans hle),
    ⟨u,w,hu,hw,fun p h => hmatch p (h.trans hle)⟩,
    fun p h => hp p (h.trans hle),fun X _ coins trees h =>
      ht X coins trees (fun c => (h c).trans hle)⟩

/-- Neither a measurable encoder nor a verifier specification is supplied. -/
theorem tableBounds (hd : 2^32 ≤ D) (hs : Covers o C) :
    BlockBounds (depthAt (Bits D T) D) (value o C) := by
  letI : MeasurableSpace (Finset (Bits D T)) := ⊤
  letI : MeasurableSingletonClass (Finset (Bits D T)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hd' : 0 < D := by omega
  obtain ⟨code,hc,hv⟩ := realizes o C hd' hs
  let a : Fin D := ⟨0,hd'⟩
  obtain ⟨hy,hn,dis,hb⟩ := queryBounds _ hd hv a a
  have h4 : 4 ≤ maxLabel D := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show 4^2 ≤ D by omega)
  exact ⟨_,hy,⟨_,hn 4 le_rfl h4⟩,dis,hb⟩

theorem eventualBounds (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s q : ℕ, s ≤ c*(n+1)^k → q ≤ c*(n+1)^k →
      ∀ (U : Type) [Fintype U] [DecidableEq U] (o : U) (C : TableUnitary (2^n) (Fin (2^s)) U),
      Covers o C → BlockBounds q (value o C) := by
  filter_upwards [eventually_ge_atTop 32, width_depth_eventually c k]
    with n hn hw s q hs hq U _ _ o C hc
  exact (tableBounds o C (Nat.pow_le_pow_right (by decide) hn) hc).weaken (hw s q hs hq)

/-- The exponent d in the block-length bound can exploit log₂(N) = 2n+2. -/
theorem depth_by_width (n d q : ℕ) {B : Type} [Fintype B] [Nonempty B]
    (hw : 1 + 2 * Fintype.card B ≤ 2^((2*n+2)*d))
    (hq : (2048*d*q)^4 ≤ 2^n) : q ≤ depthAt B (2^n) := by
  have h : groupSize (2^n) = (2 : ℝ)^(2*n+2) := by
    unfold groupSize
    push_cast
    rw [pow_add,mul_comm 2 n,pow_mul]
    ring
  apply parameter_depth B _ _ hq
  · rw [h]
    exact one_lt_pow₀ (by norm_num) (by omega)
  · rw [h, ← pow_mul]
    exact_mod_cast hw

theorem bounds_by_width (n s d q : ℕ) (hn : 32 ≤ n)
    (hw : s+n+4 ≤ (2*n+2)*d) (hq : (2048*d*q)^4 ≤ 2^n)
    (o : W) (C : TableUnitary (2^n) (Fin (2^s)) W) (hc : Covers o C) :
    BlockBounds q (value o C) :=
  (tableBounds o C (Nat.pow_le_pow_right (by decide) hn) hc).weaken
    (depth_by_width n d q ((width_card n s).trans (Nat.pow_le_pow_right (by decide) hw)) hq)

end
end Oracle.Neg
