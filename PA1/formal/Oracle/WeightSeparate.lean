import Oracle.GapWeight

/-! Character separation on the determinant-one torus and
linear independence of distinct simultaneous eigenspaces. -/
namespace Oracle.Neg
open Finset
noncomputable section

/-- All integral exponents are distinguished on the unit circle. -/
theorem exponent_eq {a b : ℤ} (h : ∀ t : ℂ, ‖t‖ = 1 → t^a = t^b) : a = b := by
  by_contra hn
  let m := a - b
  let t := Complex.exp (↑(Real.pi / m) * Complex.I)
  have ht : ‖t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnz : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn)
  have hroot : t ^ m = -1 := by
    unfold t
    rw [← Complex.exp_int_mul, Complex.ofReal_div, Complex.ofReal_intCast,
      ← mul_assoc, mul_div_cancel₀ _ hnz, Complex.exp_pi_mul_I]
  have hzero : t ≠ 0 := Complex.exp_ne_zero _
  have hone : t^m = 1 := by
    rw [show m = a - b from rfl, zpow_sub₀ hzero, h t ht, div_self (zpow_ne_zero _ hzero)]
  rw [hone] at hroot
  norm_num at hroot

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A root-circle phase, also well-defined for coincident indices. -/
def rootPhase (i j : ι) (t : ℂ) : ι → ℂ :=
  fun k => (if k = i then t else 1) * (if k = j then t⁻¹ else 1)

theorem rootPhase_phase (i j : ι) {t : ℂ} (ht : ‖t‖ = 1) : Phase (rootPhase i j t) := by
  have hn : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  constructor
  · intro k
    simp [rootPhase, norm_mul, apply_ite norm, norm_inv, ht]
  · simp only [rootPhase, prod_mul_distrib, Fintype.prod_ite_eq']
    exact mul_inv_cancel₀ hn

theorem chi_rootPhase (w : ι → ℤ) (i j : ι) {t : ℂ} (ht : t ≠ 0) :
    chi w (rootPhase i j t) = t ^ (w i - w j) := by
  simp only [chi, rootPhase, mul_zpow, ite_pow, one_zpow, prod_mul_distrib, Fintype.prod_ite_eq',
    inv_zpow, zpow_sub₀ ht, div_eq_mul_inv]

/-- Restriction to determinant-one phases identifies precisely the
weights differing by a common additive constant. -/
theorem chi_inj {w v : ι → ℤ} (h : ∀ z, Phase z → chi w z = chi v z) :
    Oracle.GapCount.ShiftEq w v := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hn =>
    obtain ⟨j⟩ := hn
    refine ⟨w j - v j,fun i => ?_⟩
    have hd : w i - w j = v i - v j := by
      apply exponent_eq
      intro t ht
      have ht' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
      rw [← chi_rootPhase w i j ht', ← chi_rootPhase v i j ht']
      exact h _ (rootPhase_phase i j ht)
    omega

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A finite family of simultaneous eigenvectors admits a linear map
which fixes the specified common eigenspace and kills each vector
with different eigenvalues. No commutation assumption is needed. -/
theorem eigen_filter {κ S : Type} (s : Finset κ)
    (T : S → Module.End ℂ V) (f : S → ℂ) (g : κ → S → ℂ) (x : κ → V)
    (hx : ∀ a z, T z (x a) = g a z • x a) :
    ∃ P : Module.End ℂ V, (∀ u, (∀ z, T z u = f z • u) → P u = u) ∧
      ∀ a ∈ s, g a ≠ f → P (x a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ _ => rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨P,hP,hzero⟩ := ih
    by_cases h : g a = f
    · refine ⟨P,hP,?_⟩
      intro b hb hne
      exact hzero b ((mem_insert.mp hb).resolve_left (by rintro rfl; contradiction)) hne
    obtain ⟨z,hz⟩ : ∃ z, g a z ≠ f z := by
      by_contra hn
      exact h (funext fun z => by_contra fun hh => hn ⟨z,hh⟩)
    let L : Module.End ℂ V :=
      (f z - g a z)⁻¹ • (T z - (g a z) • (LinearMap.id : Module.End ℂ V))
    refine ⟨P.comp L, ?_, ?_⟩
    · intro u hu
      have he : L u = u := by
        simp only [L, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
          hu, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hz.symm)]
      rw [LinearMap.comp_apply, he, hP u hu]
    · intro b hb hne
      have he : L (x b) = ((f z - g a z)⁻¹ * (g b z - g a z)) • x b := by
        simp only [L, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hx,
          ← sub_smul, smul_smul]
      rw [LinearMap.comp_apply, he, map_smul]
      rcases mem_insert.mp hb with rfl | hb'
      · simp
      · rw [hzero b hb' hne, smul_zero]

variable {D : ℕ} (ρ : G D →* Module.End ℂ V)

/-- Any choice of nonzero vectors from distinct weight classes
is linearly independent. -/
theorem weights_independent {κ : Type} (w : κ → Index D → ℤ) (x : κ → V)
    (hne : ∀ a, x a ≠ 0) (hw : ∀ a, Weight ρ (w a) (x a))
    (hdist : ∀ a b, GapCount.ShiftEq (w a) (w b) → a = b) : LinearIndependent ℂ x := by
  classical
  rw [linearIndependent_iff']
  intro s g he a ha
  let S := {z : Index D → ℂ // Phase z}
  let T (z : S) := ρ (torus z.property)
  let c (b : κ) (z : S) := chi (w b) z.val
  obtain ⟨P,hP,hkill⟩ := eigen_filter s T (c a) c x (fun b z => hw b z.val z.property)
  have h := congrArg P he
  rw [map_sum, map_zero, sum_eq_single_of_mem a ha, map_smul, hP _ (fun z => hw a _ z.property)] at h
  · exact (smul_eq_zero.mp h).resolve_right (hne a)
  · intro b hb hba
    have hne' : c b ≠ c a :=
      fun h => hba (hdist b a (chi_inj fun z hz => congrFun h ⟨z,hz⟩))
    rw [map_smul, hkill b hb hne', smul_zero]

end
end Oracle.Neg

#print axioms Oracle.Neg.chi_inj
#print axioms Oracle.Neg.weights_independent
