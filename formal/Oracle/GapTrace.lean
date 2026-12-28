import Oracle.MomentSpan
import Oracle.GapCharacter
import Oracle.WeightSplit

/-! A trace obstruction to small dimension. Each coefficient of a
translation is a finite linear combination of point evaluations. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory Finset

variable {D ℓ : ℕ} {W : Submodule ℝ (G D → ℝ)} (hw : Stable W)

private def ev (W : Submodule ℝ (G D → ℝ)) (x : G D) : Module.Dual ℝ W :=
  (LinearMap.proj x).comp W.subtype

private theorem evalSpan [FiniteDimensional ℝ W] :
    Submodule.span ℝ (Set.range (ev W)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (ev W))
  have h : S.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    apply Subtype.ext
    funext x
    exact (Submodule.mem_dualCoannihilator f).mp hf (ev W x)
      (Submodule.subset_span (Set.mem_range_self x))
  have h' : S.dualCoannihilator.dualAnnihilator = S :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [h,Submodule.dualAnnihilator_bot] at h'
  exact h'.symm

/-- Left translates of a class function are right translates. -/
private theorem trace_pairing (hl : 1 ≤ ℓ) (away : Away (haar D) (coords D ℓ) W)
    {q : G D → ℝ} (hq : q ∈ coords D ℓ) (hc : ∀ u g, q (u*g*u⁻¹) = q g)
    (f : W) (L : Module.Dual ℝ W) :
    Continuous (fun g => L (translate hw g f) * q g) ∧
    (∫ g, L (translate hw g f) * q g ∂haar D) = 0 := by
  letI := hw.fd
  have H := (coords_low D hl).toStable
  have hL : L ∈ Submodule.span ℝ (Set.range (ev W)) := by rw [evalSpan]; trivial
  refine Submodule.span_induction (p := fun L _ =>
    Continuous (fun g => L (translate hw g f) * q g) ∧
    (∫ g, L (translate hw g f) * q g ∂haar D) = 0) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨x,rfl⟩
    change Continuous (fun g => f.val (x*g) * q g) ∧ (∫ g, f.val (x*g)*q g ∂haar D) = 0
    refine ⟨((hw.cont _ f.property).comp (continuous_const.mul continuous_id)).mul (H.cont _ hq), ?_⟩
    have ha := away _ f.property _ (H.right _ hq x⁻¹)
    rw [← integral_mul_left_eq_self (μ := haar D) (fun y => f.val y * q (y*x⁻¹)) x] at ha
    simpa only [hc x] using ha
  · simp [continuous_const]
  · intro a b _ _ ha hb
    simp only [LinearMap.add_apply,add_mul]
    exact ⟨ha.1.add hb.1, by rw [integral_add (ci _ ha.1) (ci _ hb.1),ha.2,hb.2,add_zero]⟩
  · intro c a _ ha
    simp only [LinearMap.smul_apply,smul_eq_mul,mul_assoc]
    exact ⟨continuous_const.mul ha.1, by rw [scaleAv, ha.2, mul_zero]⟩

def realCharacter (A : G D) := (LinearMap.trace ℂ (Tests W) (contragredient hw A⁻¹)).re

private theorem char_expansion {I : Type} [Fintype I] [DecidableEq I] (b : Basis I ℝ W) :
    ∃ L : I → Module.Dual ℝ W, ∀ g, realCharacter hw g =
      ∑ i, L i (translate hw g (b i)) := by
  let e : (I → ℂ) ≃ₗ[ℂ] Tests W := b.constr ℂ
  let c := (Pi.basisFun ℂ I).map e
  have he (L : Tests W) : e.symm L = fun i => L (b i) := by
    apply e.symm_apply_eq.mpr
    exact (b.constr_self ℂ L).symm
  refine ⟨fun i => Complex.reLm.comp (c i),fun g => ?_⟩
  rw [realCharacter, LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, show c.repr = _ from Basis.map_repr _ e,
    LinearEquiv.trans_apply, Pi.basisFun_repr,he]
  change ((c i) (translate hw g⁻¹⁻¹ (b i))).re = _
  letI : DivisionMonoid (G D) := Group.toDivisionMonoid
  rw [inv_inv]
  rfl

set_option maxHeartbeats 600000 in
theorem character_obstruction (hl : 1 ≤ ℓ) (away : Away (haar D) (coords D ℓ) W)
    (hn : W ≠ ⊥) (hq : realCharacter hw ∈ coords D ℓ) : False := by
  letI := hw.fd
  letI := testsFinite (W := W)
  let q := realCharacter hw
  have hc : ∀ u g, q (u*g*u⁻¹) = q g := fun u g =>
    congrArg Complex.re (inverse_character_conj (contragredient hw) u g)
  let b := Module.finBasis ℝ W
  obtain ⟨L,he⟩ := char_expansion hw b
  have hh (i) := trace_pairing hw hl away hq hc (b i) (L i)
  have hz : (∫ g, q g * q g ∂haar D) = 0 := by
    have hsum (g) : q g * q g = ∑ i, L i (translate hw g (b i)) * q g := by
      rw [← sum_mul,← he]
    simp_rw [hsum]
    rw [integral_finset_sum _ (fun i _ => ci _ (hh i).1)]
    exact sum_eq_zero fun i _ => (hh i).2
  have hp : 0 < Module.finrank ℂ (Tests W) := by
    rw [testsDim]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
  have hnz : q 1 ≠ 0 := by
    change (LinearMap.trace ℂ (Tests W) (contragredient hw (1:G D)⁻¹)).re ≠ 0
    letI : DivisionMonoid (G D) := Group.toDivisionMonoid
    rw [inv_one,map_one,LinearMap.trace_one,Complex.natCast_re]
    exact (Nat.cast_pos.mpr hp).ne'
  have cont := (coords_low D hl).toStable.cont _ hq
  have pos := integral_pos_of_integrable_nonneg_nonzero (x := (1:G D)) (cont.mul cont)
    (ci (haar D) (cont.mul cont)) (fun _ => mul_self_nonneg _) (mul_ne_zero hnz hnz)
  exact pos.ne' hz

end
end Oracle.Neg
