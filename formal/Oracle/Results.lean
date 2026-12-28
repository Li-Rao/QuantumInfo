import Oracle.Polynomial
import Oracle.Parameters
import Oracle.Bridge

/-! Public statements for the finite layer, in terms of standard total
    degree over the reals. All analytic inputs are explicit arguments. -/
namespace Oracle
noncomputable section

variable {B G : Type} [Fintype B] [DecidableEq B] {t k m : ℕ} {ε : ℝ}
  {Y N : Finset B → Prop} {η : Finset B → ℝ} {ν : ℕ → Finset B → ℝ}

/-- Proposition 4 with the three-function approximation as analytic input. -/
theorem proposition4 [Group G] (d : B → Slot)
    (E₁ E₂ E₃ : G → Finset B) (a : Finset B)
    (avg : (G → G → ℝ) → ℝ) (h0 : avg (fun _ _ => 0) = 0)
    (A : G → (Finset B → ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ u f, A u f = avg (fun x y =>
      f (pack d (E₁ x) (E₂ y) (E₃ (y⁻¹ * x⁻¹ * u)) a)))
    (P : Submodule ℝ (G → ℝ)) (he : 0 ≤ ε)
    (hmix : ∀ s₁ s₂ s₃ : Finset B, ∃ q ∈ P, ∀ u,
      |avg (fun x y => mono s₁ (E₁ x) * mono s₂ (E₂ y) *
        mono s₃ (E₃ (y⁻¹ * x⁻¹ * u))) - q u| ≤ ε)
    (p : MvPolynomial B ℝ) (hp : p.totalDegree ≤ t) {M : ℝ}
    (hM : ∀ x : Finset B, x.card ≤ t → |cubeEval p x| ≤ M) :
    ∃ Q ∈ P, ∀ u, |A u (cubeEval p) - Q u| ≤
      M * (1 + 2 * (Fintype.card B : ℝ)) ^ t * ε := by
  obtain ⟨c, hc, heq⟩ := poly_of_totalDegree p hp
  rw [heq] at hM ⊢
  exact transfer_three d E₁ E₂ E₃ a avg h0 A hA P c hc hM he hmix

/-- Theorem 7. The bound holds for every NO envelope, in particular its
    least possible value on the finite NO set. -/
theorem theorem7 (hy : ProbOn Y η)
    (hn : ∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d))
    (ball : ∀ x : Finset B, x.card ≤ t → N x)
    (hl : Labels t k ε η ν m) (he : 0 ≤ ε) (budget : Budget B t ε)
    (hm : 4 + 240*k^2 ≤ m)
    (p : MvPolynomial B ℝ) (hp : p.totalDegree ≤ t)
    {M : ℝ} (hno : ∀ x, N x → |cubeEval p x| ≤ M) :
    |expVal η (cubeEval p)| ≤ 13/10 * M := by
  obtain ⟨c, hc, heq⟩ := poly_of_totalDegree p hp
  rw [heq] at hno ⊢
  exact oneBlock hy hn ball hl he budget hm c hc hno

/-- Distributions are chosen before the polynomial or the voting procedure. -/
def Conclusions (I : Type) [Fintype I] [DecidableEq I] (t : ℕ)
    (Y N : Finset B → Prop) (η : Finset B → ℝ) : Prop :=
  (∀ p : MvPolynomial B ℝ, p.totalDegree ≤ t →
    ∀ M : ℝ, (∀ x, N x → |cubeEval p x| ≤ M) → |expVal η (cubeEval p)| ≤ 13/10 * M) ∧
  (∃ u v : (I → Finset B) → ℝ, ProbOn (OrYes Y N) u ∧ ProbOn (OrNo N) v ∧
    ∀ p : MvPolynomial (I × B) ℝ, p.totalDegree ≤ t →
      expVal u (blockEval p) = expVal v (blockEval p)) ∧
  (∀ p : MvPolynomial (I × B) ℝ, p.totalDegree ≤ t →
    ¬ SignTest (OrYes Y N) (OrNo N) (blockEval p)) ∧
  (∀ (C : Type) [Fintype C] (coins : C → ℝ) (trees : C → Tree I B),
    (∀ c, (trees c).depth ≤ t) →
      ¬ Majority (OrYes Y N) (OrNo N) (acceptance coins trees))

theorem theorem8 (I : Type) [Fintype I] [DecidableEq I]
    (hy : ProbOn Y η) (hn : ∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d))
    (ball : ∀ x : Finset B, x.card ≤ t → N x)
    (hl : Labels t k ε η ν m) (he : 0 ≤ ε) (budget : Budget B t ε)
    (hm : 4 + 240*k^2 ≤ m) (ht : t < Fintype.card I) : Conclusions I t Y N η := by
  obtain ⟨_, ⟨u, v, hu, hv, h⟩, hsign, hvote⟩ :=
    finiteSeparation hy hn ball hl he budget hm ht
  exact ⟨fun p hp _ hno => theorem7 hy hn ball hl he budget hm p hp hno,
    ⟨u, v, hu, hv, fun p hp => h _ (low_of_totalDegree p hp)⟩,
    fun p hp => hsign _ (low_of_totalDegree p hp), hvote⟩

/-- Instantiate the floors and the error from the manuscript. This is a
    finite-size statement, with no asymptotic or machine assumptions. -/
theorem paperBounds [Nonempty B] {K : ℕ} (hK : 2^32 ≤ K) (hB : K ≤ Fintype.card B)
    (hy : ProbOn Y η)
    (ball : ∀ x : Finset B, 4*x.card ≤ K → N x) :
    let m := ⌊Real.sqrt (K : ℝ)⌋₊
    let ℓ := labelOrder m
    let size := 4 * (K : ℝ)^2
    let t := queryDegree B ℓ size
    (∀ d, 4 ≤ d → d ≤ m → ProbOn N (ν d)) →
    Labels t (4*ℓ) (size ^ (-(ℓ : ℝ) / 16)) η ν m →
    Conclusions (Fin K) t Y N η := by
  intro m ℓ size t hn hl
  obtain ⟨he, hb, hm, ht, hlt⟩ := parameter_bounds B hK hB
  apply theorem8 (Fin K) hy hn _ hl he hb hm
  · simpa only [Fintype.card_fin] using hlt
  · change 16*t ≤ K at ht
    intro x hx
    apply ball
    omega
end
end Oracle
