import Oracle.Tables
import Oracle.Entry
import Oracle.Target

/-! Push forward the two independent factor samples and the joint local
Haar sample. The comparison with a polynomial is pointwise before this
last average, and uses one polynomial simultaneously on every targetOrbit. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory
open scoped Matrix

variable {B : Type} [Fintype B] [DecidableEq B]
  [MeasurableSpace (Finset B)] [MeasurableSingletonClass (Finset B)]
  {D : ℕ} (e : Encoding (G D) B) (μ : Measure (G D)) [IsProbabilityMeasure μ]

def targetOrbit (M : ProjectorMatrix D) (g : LocalGroup D) :=
  target (localConj g.1 g.2 M)

variable {M : ProjectorMatrix D}

theorem orbit_meas (ha : Mᴴ = M) (hi : M*M = M) : Measurable (targetOrbit M) :=
  (target_orbit ha hi).measurable

def law (ha : Mᴴ = M) (hi : M*M = M) : Finset B → ℝ :=
  weights (push μ e.block e.meas (targetOrbit M) (orbit_meas ha hi) (localHaar D))

theorem law_prob (ha : Mᴴ = M) (hi : M*M = M)
    {Y : Finset B → Prop} (h : ∀ l x y, Y (e.block (targetOrbit M l) x y)) :
    ProbOn Y (law e μ ha hi) :=
  push_prob (μ := μ) (b := e.block) (hb := e.meas) (ν := localHaar D)
    (targetOrbit M) (orbit_meas ha hi) h

set_option maxHeartbeats 800000 in
theorem law_close (ha : Mᴴ = M) (hi : M*M = M)
    (f : Finset B → ℝ) (q : G D → ℝ) (hq : Continuous q)
    {ε : ℝ} (h : ∀ u, |e.A μ u f - q u| ≤ ε) :
    |expVal (law e μ ha hi) f - avg (fun A => q (target A)) M| ≤ ε := by
  have H := (sampleBM μ e.block f e.meas).comp (orbit_meas ha hi)
  have hc : Continuous (targetOrbit M) := target_orbit ha hi
  unfold law
  rw [weights_eq]
  change |(∫ l, e.A μ (targetOrbit M l) f ∂localHaar D) -
    (∫ l, q (targetOrbit M l) ∂localHaar D)| ≤ ε
  have h1 : Integrable (fun l => e.A μ (targetOrbit M l) f) (localHaar D) := H.int _
  have h2 : Integrable (fun l => q (targetOrbit M l)) (localHaar D) :=
    ci (localHaar D) (hq.comp hc)
  rw [← integral_sub h1 h2]
  exact avLe _ fun l => h (targetOrbit M l)

def yesLaw (a b : Fin D) := law e μ (rankOne_adj a b) (rankOne_square a b)

/-- Only d with d² ≤ D are used by the interpolation. -/
def noLaw (d : ℕ) : Finset B → ℝ :=
  if h : d*d ≤ D then
    law e μ (Overlap.embedded_no (firstPairs h)).1 (Overlap.embedded_no (firstPairs h)).2.1
  else 0

set_option maxHeartbeats 1000000 in
theorem orbit_labels (a b : Fin D) {m t ℓ : ℕ} (hm : m*m ≤ D) (hl : ℓ ≤ D)
    {ε : ℝ}
    (h : ∀ s : Finset B, ∃ q : G D → ℝ, Continuous q ∧
      EntryPolynomial ℓ (fun A => q (target A)) ∧ ∀ u, |e.A μ u (mono s) - q u| ≤ ε) :
    Labels t (4*ℓ) ε (yesLaw e μ a b) (noLaw e μ) m := by
  intro s _
  obtain ⟨q,hc,hq,err⟩ := h s
  obtain ⟨p,hp,hy,hn⟩ := hq.polynomial hl
  refine ⟨p,hp,?_,?_⟩
  · rw [hy a b]
    exact law_close e μ (rankOne_adj a b) (rankOne_square a b) _ q hc err
  · intro d _ hd
    have H := (Nat.mul_le_mul hd hd).trans hm
    rw [noLaw, dif_pos H, hn d (firstPairs H)]
    exact law_close e μ _ _ _ q hc err

end
end Oracle.Neg
