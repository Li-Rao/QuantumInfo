import Oracle.GapSymmetric
import Oracle.GapWeight
import Oracle.WeightSeparate
import Oracle.GapCount

/-! Compact weight representatives and the inverse character.

A spanning family of simultaneous weight vectors contains a basis. For each
basis element we may shift the weight by a constant without changing its
character on the determinant-one torus. The trace retains multiplicities,
whereas the dimension estimate counts only distinct weight classes. -/
namespace Oracle.Neg
noncomputable section
open Finset
open scoped Matrix

variable {D ℓ : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

section Permutations

/-- A special unitary carrying out the permutation carries the
corresponding weight vectors with it. -/
theorem permute_occurs (ρ : G D →* Module.End ℂ V) (w) (h : w ∈ occurs ρ)
    (σ : Equiv.Perm (Index D)) : (fun i => w (σ i)) ∈ occurs ρ := by
  obtain ⟨x,hx,hw⟩ := h
  obtain ⟨U,hu⟩ := special_permute_diagonal σ
  refine ⟨ρ U x, ?_, ?_⟩
  · intro hn
    apply hx
    calc
      x = (ρ U⁻¹ * ρ U) x := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
      _ = ρ U⁻¹ (ρ U x) := rfl
      _ = 0 := by rw [hn, map_zero]
  · intro z hz
    have hz' : Phase (z ∘ σ.symm) :=
      ⟨fun i => hz.1 _, (Equiv.prod_comp σ.symm z).trans hz.2⟩
    have hp : U * torus hz' * U⁻¹ = torus hz := by
      apply diag_unique
      change U.val.val * Matrix.diagonal (z ∘ σ.symm) * U.val.valᴴ = Matrix.diagonal z
      rw [hu]
      exact congrArg Matrix.diagonal (funext fun i => by simp)
    have hchi : chi w (z ∘ σ.symm) = chi (fun i => w (σ i)) z := by
      unfold chi
      rw [← Equiv.prod_comp σ (fun i => (z ∘ σ.symm) i ^ w i)]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have ht : torus hz * U = U * torus hz' := by
      rw [← hp, mul_assoc, inv_mul_cancel, mul_one]
    change (ρ (torus hz) * ρ U) x = _
    rw [← map_mul, ht, map_mul]
    change ρ U (ρ (torus hz') x) = _
    rw [hw _ hz', map_smul, hchi]

end Permutations

variable [FiniteDimensional ℂ V] (ρ : G D →* Module.End ℂ V)

theorem weight_classes_le_finrank (k : ℕ) (f : Fin k → Index D → ℤ)
    (hf : ∀ a, f a ∈ occurs ρ)
    (hdist : ∀ a b, GapCount.ShiftEq (f a) (f b) → a = b) :
    k ≤ Module.finrank ℂ V := by
  have he (a : Fin k) : ∃ v, v ≠ 0 ∧ Weight ρ (f a) v := hf a
  choose x hne hw using he
  simpa only [Fintype.card_fin] using
    (weights_independent ρ f x hne hw hdist).fintype_card_le_finrank

omit [FiniteDimensional ℂ V] in
theorem inverse_character_conj (U A : G D) :
    LinearMap.trace ℂ V (ρ (U * A * U⁻¹)⁻¹) = LinearMap.trace ℂ V (ρ A⁻¹) := by
  letI : DivisionMonoid (G D) := Group.toDivisionMonoid
  have he : (U * A * U⁻¹)⁻¹ = U * A⁻¹ * U⁻¹ :=
    (map_inv (MulAut.conj U) A).symm
  rw [he, map_mul ρ, map_mul ρ, LinearMap.trace_mul_cycle, ← map_mul ρ, inv_mul_cancel,
    map_one, one_mul]

omit [FiniteDimensional ℂ V] in
theorem Weight.inverse_diagonal {w : Index D → ℤ} {x : V} (h : Weight ρ w x)
    {A : G D} {z : Index D → ℂ} (ha : A.val.val = Matrix.diagonal z) (hz : Phase z) :
    ρ A⁻¹ x = chi (fun i => -w i) z • x := by
  have hz' : Phase (fun i => (z i)⁻¹) := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [norm_inv, hz.1, inv_one]
    · rw [prod_inv_distrib, hz.2, inv_one]
  have hi : A⁻¹ = torus hz' := by
    apply diag_unique
    change A.val.valᴴ = Matrix.diagonal fun i => (z i)⁻¹
    rw [ha, Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun i => (Complex.inv_eq_conj (hz.1 i)).symm)
  rw [hi, h _ hz']
  simp only [chi, inv_zpow, zpow_neg]

omit [FiniteDimensional ℂ V] in
private theorem inverse_character_diagonal {I : Type} [Fintype I] (b : Basis I ℂ V)
    (w : I → Index D → ℤ) (hw : ∀ i, Weight ρ (w i) (b i))
    {A : G D} {z : Index D → ℂ} (ha : A.val.val = Matrix.diagonal z) (hz : Phase z) :
    LinearMap.trace ℂ V (ρ A⁻¹) = ∑ j, ∏ i, z i ^ (-w j i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  apply sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Weight.inverse_diagonal ρ (hw j) ha hz,
    map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rfl

/-- Splitting and permutation growth force bounded weights in small
dimension. Applying this bound in a weight basis gives low coordinate
degree for the inverse character, including all weight multiplicities. -/
theorem small_character_binomial (hs : Submodule.span ℂ {v | ∃ w, Weight ρ w v} = ⊤)
    (hsize : 3 * (ℓ+1) ≤ Fintype.card (Index D)) (hN : 16 ≤ Fintype.card (Index D))
    (hd : Module.finrank ℂ V < (Fintype.card (Index D)).choose (ℓ+1))
    (hsplit : ∀ w ∈ occurs ρ, ∀ i j, 2 ≤ (w i).natAbs → w j = 0 →
      ∃ v ∈ occurs ρ, v i ≠ 0 ∧ v j ≠ 0 ∧ v i + v j = w i ∧ ∀ k, k ≠ i → k ≠ j → v k = w k) :
    (fun A => (LinearMap.trace ℂ V (ρ A⁻¹)).re) ∈ coords D ℓ := by
  classical
  obtain ⟨s,hsub,hspan,hi⟩ :=
    exists_linearIndependent ℂ {v : V | ∃ w, Weight ρ w v}
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → V)) := by
    rw [Subtype.range_coe, hspan, hs]
  let b := Basis.mk hi htop
  letI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hw (j : s) : ∃ w, Weight ρ w (b j) ∧ (∑ i, (w i).natAbs) ≤ ℓ := by
    obtain ⟨u,hu⟩ : ∃ u, Weight ρ u (b j) := by
      rw [show b j = j.val from Basis.mk_apply hi htop j]
      exact hsub j.property
    have hoc : u ∈ occurs ρ := ⟨b j, b.ne_zero j, hu⟩
    obtain ⟨w,_,he,hb⟩ := GapCount.small_weight_binomial (ℓ := ℓ+1)
      (by omega) hsize hN hd
      (weight_classes_le_finrank ρ) (permute_occurs ρ) (shift_occurs ρ) hsplit hoc
    refine ⟨w, ?_, Nat.lt_succ_iff.mp hb⟩
    intro z hz
    rw [hu z hz, chi_shift he hz]
  choose w hw' hb using hw
  refine class_coords (fun A => LinearMap.trace ℂ V (ρ A⁻¹))
    (inverse_character_conj ρ) (fun j i => -w j i) ?_ ?_
  · intro j
    simpa only [Int.natAbs_neg] using hb j
  · intro A z ha hz hp
    exact inverse_character_diagonal ρ b w hw' ha ⟨hz,hp⟩

end
end Oracle.Neg
