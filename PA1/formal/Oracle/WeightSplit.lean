import Oracle.WeightSeparate
import Oracle.PlaneTrick

/-! Splitting a large torus coordinate by a two-plane identity. -/
namespace Oracle.Neg
open Finset
noncomputable section

section Characters
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma outside_pair (hN : 16 ≤ Fintype.card ι) (i j : ι) :
    ∃ k : ι, k ≠ i ∧ k ≠ j := by
  by_contra hn
  have he : ({i,j} : Finset ι) = univ := by
    ext k
    simp only [mem_insert, mem_singleton, mem_univ, iff_true]
    by_contra h
    exact hn ⟨k,not_or.mp h⟩
  have h : ({i,j} : Finset ι).card ≤ 2 := card_le_two
  rw [he, card_univ] at h
  omega

omit [DecidableEq ι] in
private lemma chi_mul (w : ι → ℤ) (x y : ι → ℂ) :
    chi w (fun k => x k * y k) = chi w x * chi w y := by
  simp only [chi, mul_zpow, prod_mul_distrib]

/-- On the subtorus of phases agreeing at i and j, equality of
characters fixes the other coordinates and the sum of the two selected
coordinates, up to subtracting one common constant. -/
private lemma restricted_eq (hN : 16 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j)
    {w v : ι → ℤ} (h : ∀ z, Phase z → z i = z j → chi v z = chi w z) :
    ∃ c : ℤ, (v i + c) + (v j + c) = w i + w j ∧
      ∀ l, l ≠ i → l ≠ j → v l + c = w l := by
  obtain ⟨k,hki,hkj⟩ := outside_pair hN i j
  refine ⟨w k - v k, ?_, ?_⟩
  · have he : (v i - v k) + (v j - v k) = (w i - w k) + (w j - w k) := by
      apply exponent_eq
      intro t ht
      have ht' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
      let x := rootPhase i k t
      let y := rootPhase j k t
      have hx : Phase x := rootPhase_phase i k ht
      have hy : Phase y := rootPhase_phase j k ht
      have hxy : Phase (fun l => x l * y l) := by
        exact ⟨fun l => by rw [norm_mul, hx.1, hy.1, one_mul],
          by rw [prod_mul_distrib, hx.2, hy.2, one_mul]⟩
      have he : x i * y i = x j * y j := by
        simp [x,y,rootPhase,hki.symm,hkj.symm,hij,hij.symm]
      rw [zpow_add₀ ht', zpow_add₀ ht', ← chi_rootPhase v i k ht', ← chi_rootPhase v j k ht',
        ← chi_rootPhase w i k ht', ← chi_rootPhase w j k ht', ← chi_mul, ← chi_mul]
      exact h _ hxy he
    omega
  · intro l hli hlj
    have he : v l - v k = w l - w k := by
      apply exponent_eq
      intro t ht
      have ht' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
      rw [← chi_rootPhase v l k ht', ← chi_rootPhase w l k ht']
      exact h _ (rootPhase_phase l k ht)
        (by simp [rootPhase,hki.symm,hkj.symm,hli.symm,hlj.symm])
    omega

end Characters

variable {D : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : G D →* Module.End ℂ V)

private lemma chi_two (v : Index D → ℤ) {i j : Index D} (hij : i ≠ j)
    {t : ℂ} (ht : Phase (twoPhase i j t)) :
    chi v (twoPhase i j t) = t ^ (v i - v j) := by
  have he : twoPhase i j t = rootPhase i j t := by
    funext l
    by_cases h : l = i
    · simp [twoPhase, rootPhase, h, hij]
    · simp [twoPhase, rootPhase, h]
  rw [he]
  exact chi_rootPhase v i j (by simpa [twoPhase] using ht.nz i)

private lemma act_mul (A B : G D) (x : V) : ρ (A*B) x = ρ A (ρ B x) := by
  rw [map_mul]
  rfl

/-- If every occurring weight with the designated restricted character
takes the value -1 at d, the whole restricted eigenspace has action -1.
Each vector requires only a finite number of original weight vectors. -/
private lemma restricted_neg
    (hs : Submodule.span ℂ {v | ∃ w, Weight ρ w v} = ⊤)
    (w : Index D → ℤ) (i j : Index D) {d : Index D → ℂ} (hd : Phase d)
    (hneg : ∀ v ∈ occurs ρ, (∀ z, Phase z → z i = z j → chi v z = chi w z) → chi v d = -1)
    (x : V) (hx : ∀ z (hz : Phase z), z i = z j → ρ (torus hz) x = chi w z • x) :
    ρ (torus hd) x = -x := by
  classical
  have hx' : x ∈ Submodule.span ℂ {v | ∃ w, Weight ρ w v} := hs.symm ▸ Submodule.mem_top
  obtain ⟨s,hsub,hspan⟩ := Submodule.mem_span_finite_of_mem_span hx'
  have hex (a : ↥s) : ∃ v, Weight ρ v a.val := hsub a.property
  choose v hv using hex
  let S := {z : Index D → ℂ // Phase z ∧ z i = z j}
  let T (z : S) := ρ (torus z.property.1)
  let c (u : Index D → ℤ) (z : S) := chi u z.val
  obtain ⟨P,hP,hkill⟩ := eigen_filter univ T (c w) (fun a => c (v a))
    (fun a => a.val) (fun a z => hv a _ z.property.1)
  have he : Set.EqOn (⇑((ρ (torus hd)).comp P)) (⇑(-P)) (s : Set V) := by
    intro y hy
    let a : ↥s := ⟨y,hy⟩
    change ρ (torus hd) (P a.val) = -(P a.val)
    by_cases h : c (v a) = c w
    · have he : P a.val = a.val := hP _ (fun z => by
        change T z a.val = c w z • a.val
        rw [← h]
        exact hv a _ z.property.1)
      rw [he]
      by_cases hn : a.val = 0
      · rw [hn, map_zero, neg_zero]
      have he' := hneg (v a) ⟨_,hn,hv a⟩
        (fun z hz hj => congrFun h ⟨z,hz,hj⟩)
      rw [hv a d hd, he', neg_one_smul]
    · have hzero : P a.val = 0 := hkill a (mem_univ _) h
      rw [hzero, map_zero, neg_zero]
  have hfix : P x = x := hP x (fun z => hx _ z.property.1 z.property.2)
  have h : ρ (torus hd) (P x) = -(P x) := LinearMap.eqOn_span he hspan
  rwa [hfix] at h

/-- The two conjugates act by the same sign as the original diagonal
on the restricted eigenspace. The plane identity then forces a nonzero
vector to equal its negative. -/
private lemma plane_contradiction
    (hs : Submodule.span ℂ {v | ∃ w, Weight ρ w v} = ⊤)
    (w : Index D → ℤ) (hw : w ∈ occurs ρ) (i j : Index D)
    {d : Index D → ℂ} (hd : Phase d)
    (hneg : ∀ v ∈ occurs ρ, (∀ z, Phase z → z i = z j → chi v z = chi w z) → chi v d = -1)
    {A B : G D} (hA : commPlane i j A) (hB : commPlane i j B)
    (hAB : torus hd * A * torus hd * A⁻¹ = B * torus hd * B⁻¹) : False := by
  obtain ⟨x,hx,hweight⟩ := hw
  have hx' : ρ (torus hd) x = -x :=
    restricted_neg ρ hs w i j hd hneg x (fun z hz _ => hweight z hz)
  have hc (U : G D) (hU : commPlane i j U) : ρ (U * torus hd * U⁻¹) x = -x := by
    have hu : ρ (torus hd) (ρ U⁻¹ x) = -(ρ U⁻¹ x) := by
      apply restricted_neg ρ hs w i j hd hneg
      intro z hz hzij
      have hcomm : Commute U (torus hz) := hU _ hz hzij
      rw [← act_mul, ← hcomm.inv_left.eq, act_mul, hweight _ hz, map_smul]
    rw [act_mul, act_mul, hu, map_neg, ← act_mul, mul_inv_cancel, map_one]
    rfl
  rw [mul_assoc (torus hd) A, mul_assoc (torus hd)] at hAB
  have he := congrArg (fun U => ρ U x) hAB
  change ρ (torus hd * (A * torus hd * A⁻¹)) x = ρ (B * torus hd * B⁻¹) x at he
  rw [act_mul, hc A hA, map_neg, hx', neg_neg, hc B hB] at he
  exact hx ((neg_eq_self ℂ V).mp he.symm)

private theorem split_from_plane
    (hs : Submodule.span ℂ {v | ∃ w, Weight ρ w v} = ⊤)
    (hN : 16 ≤ Fintype.card (Index D)) (w) (h : w ∈ occurs ρ)
    (i j : Index D) (hij : i ≠ j) (hj : w j = 0)
    {t : ℂ} (ht : Phase (twoPhase i j t)) {A B : G D}
    (htm : t ^ w i = -1) (hA : commPlane i j A) (hB : commPlane i j B)
    (hAB : torus ht * A * torus ht * A⁻¹ = B * torus ht * B⁻¹) :
    ∃ v ∈ occurs ρ, v i ≠ 0 ∧ v j ≠ 0 ∧ v i + v j = w i ∧
      ∀ k, k ≠ i → k ≠ j → v k = w k := by
  by_contra hn
  refine plane_contradiction ρ hs w h i j ht ?_ hA hB hAB
  intro v hv he
  obtain ⟨c,hsum,hrest⟩ := restricted_eq hN hij he
  rw [hj, add_zero] at hsum
  rw [chi_two _ hij ht]
  by_cases hi' : v i + c = 0
  · rw [show v i - v j = -(w i) by omega, zpow_neg, htm, inv_neg, inv_one]
  by_cases hj' : v j + c = 0
  · rw [show v i - v j = w i by omega, htm]
  exact (hn ⟨_,shift_occurs ρ v hv c,hi',hj',hsum,hrest⟩).elim

/-- A weight with an entry of magnitude at least two and a zero
entry admits a split into two nonzero entries. All other coordinates
can be held fixed by a suitable choice of representative. -/
theorem weights_split
    (hs : Submodule.span ℂ {v | ∃ w, Weight ρ w v} = ⊤)
    (hN : 16 ≤ Fintype.card (Index D)) (w) (h : w ∈ occurs ρ)
    (i j : Index D) (hm : 2 ≤ (w i).natAbs) (hj : w j = 0) :
    ∃ v ∈ occurs ρ, v i ≠ 0 ∧ v j ≠ 0 ∧ v i + v j = w i ∧
      ∀ k, k ≠ i → k ≠ j → v k = w k := by
  have hij : i ≠ j := by rintro rfl; omega
  obtain ⟨t,ht,A,B,htm,hA,hB,hAB⟩ := plane_trick i j hij (w i) hm
  exact split_from_plane ρ hs hN w h i j hij hj ht htm hA hB hAB

end
end Oracle.Neg

#print axioms Oracle.Neg.weights_split
