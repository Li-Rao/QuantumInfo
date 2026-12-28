import Oracle.Finite

/-! Interface between the two independent averages. The first is over a
    factorization of a specified group element. The second averages the
    target over local changes of basis. Its continuity estimate is only
    needed on the functions that actually enter the proof. -/
namespace Oracle
noncomputable section
open Finset
variable {B G : Type} [Fintype B] [DecidableEq B] {t k m : ℕ} {ε : ℝ}
  {η : Finset B → ℝ} {ν : ℕ → Finset B → ℝ}

/-- The admissible labels include a separate point for the product projector. -/
def Allowed (m : ℕ) (z : ℝ) : Prop :=
  z = -1 ∨ ∃ d : ℕ, 4 ≤ d ∧ d ≤ m ∧ z = (d : ℝ)

/-- The reference values of the second average at a label. -/
structure LocalAverage (m k : ℕ) (P : Submodule ℝ (G → ℝ))
    (A : G → (Finset B → ℝ) →ₗ[ℝ] ℝ)
    (η : Finset B → ℝ) (ν : ℕ → Finset B → ℝ) where
  avg : ℝ → (G → ℝ) → ℝ
  yes : ∀ s, avg (-1) (fun u => A u (mono s)) = expVal η (mono s)
  no : ∀ d : ℕ, 4 ≤ d → d ≤ m →
    ∀ s, avg d (fun u => A u (mono s)) = expVal (ν d) (mono s)
  contract : ∀ z, Allowed m z → ∀ s, ∀ q ∈ P, ∀ r : ℝ, 0 ≤ r →
    (∀ u, |A u (mono s) - q u| ≤ r) →
      |avg z (fun u => A u (mono s)) - avg z q| ≤ r
  projectors : ∀ q ∈ P, ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
    ∀ z, Allowed m z → avg z q = p.eval z

theorem labels_of_uniform {A : G → (Finset B → ℝ) →ₗ[ℝ] ℝ}
    {P : Submodule ℝ (G → ℝ)} (L : LocalAverage m k P A η ν)
    (he : 0 ≤ ε)
    (h : ∀ s : Finset B, s.card ≤ t →
      ∃ q ∈ P, ∀ u, |A u (mono s) - q u| ≤ ε) :
    Labels t k ε η ν m := by
  intro s hs
  obtain ⟨q, hq, hu⟩ := h s hs
  obtain ⟨p, hp, hall⟩ := L.projectors q hq
  have E (z) (hz : Allowed m z) := L.contract z hz s q hq ε he hu
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← L.yes s, ← hall _ (Or.inl rfl)]
    exact E _ (Or.inl rfl)
  · intro d hd hm
    have hz : Allowed m d := Or.inr ⟨d, hd, hm, rfl⟩
    rw [← L.no d hd hm s, ← hall _ hz]
    exact E _ hz

/-- Only the analytic estimate for three factored functions and the
    local conjugacy average enter here. No factor sees the full target. -/
theorem labels_of_three [Group G] (d : B → Slot)
    (E₁ E₂ E₃ : G → Finset B) (a : Finset B)
    (avg : (G → G → ℝ) → ℝ) (h0 : avg (fun _ _ => 0) = 0)
    (A : G → (Finset B → ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ u f, A u f = avg (fun x y =>
      f (pack d (E₁ x) (E₂ y) (E₃ (y⁻¹ * x⁻¹ * u)) a)))
    (P : Submodule ℝ (G → ℝ)) (L : LocalAverage m k P A η ν)
    (he : 0 ≤ ε)
    (hmix : ∀ s₁ s₂ s₃ : Finset B, ∃ q ∈ P, ∀ u,
      |avg (fun x y => mono s₁ (E₁ x) * mono s₂ (E₂ y) *
        mono s₃ (E₃ (y⁻¹ * x⁻¹ * u))) - q u| ≤ ε) :
    Labels t k ε η ν m := by
  apply labels_of_uniform L he
  intro s _
  by_cases ha : part d s .aux ⊆ a
  · have haux : mono (part d s .aux) a = 1 := if_pos ha
    obtain ⟨q, hq, err⟩ := hmix (part d s .first) (part d s .second) (part d s .third)
    refine ⟨q, hq, fun u => ?_⟩
    rw [hA]
    simp only [mono_pack, haux, one_mul]
    exact err u
  · have haux : mono (part d s .aux) a = 0 := if_neg ha
    refine ⟨0, P.zero_mem, fun u => ?_⟩
    rw [hA]
    simpa only [mono_pack, haux, zero_mul, h0, Pi.zero_apply, sub_zero, abs_zero] using he

end
end Oracle
