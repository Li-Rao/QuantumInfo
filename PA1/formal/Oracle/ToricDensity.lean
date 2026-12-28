import Oracle.GapDual

/-! The continuous diagonal eigenfunctions form a dense algebra. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory Finset

variable {D : ℕ}

def harmonics (D : ℕ) := Submodule.span ℂ {q : C(G D, ℂ) | ∃ w, Toric w q}

theorem toric_mul {w v : Index D → ℤ} {q p : C(G D, ℂ)}
    (h : Toric w q) (k : Toric v p) : Toric (w+v) (q*p) := by
  intro z hz x
  simp only [ContinuousMap.mul_apply,h z hz,k z hz,chi,Pi.add_apply,
    zpow_add₀ (hz.nz _),prod_mul_distrib]
  ring

theorem toric_star {w : Index D → ℤ} {q : C(G D, ℂ)} (h : Toric w q) :
    Toric (-w) (star q) := by
  intro z hz x
  have inv (i) : star (z i) = (z i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz.1]
  simp only [ContinuousMap.star_apply,h z hz,star_mul',chi,star_prod,star_zpow₀,
    inv,Pi.neg_apply,zpow_neg,inv_zpow]

theorem harmonics_mul {q p : C(G D, ℂ)} (hq : q ∈ harmonics D) (hp : p ∈ harmonics D) :
    q * p ∈ harmonics D := by
  refine Submodule.span_induction (p := fun f _ => f*p ∈ harmonics D)
    ?_ (by dsimp only; rw [zero_mul]; exact (harmonics D).zero_mem)
    (fun _ _ _ _ a b => by dsimp only; rw [add_mul]; exact (harmonics D).add_mem a b)
    (fun r _ _ a => by dsimp only; rw [smul_mul_assoc]; exact (harmonics D).smul_mem r a) hq
  rintro f ⟨w,hw⟩
  refine Submodule.span_induction (p := fun g _ => f*g ∈ harmonics D)
    ?_ (by dsimp only; rw [mul_zero]; exact (harmonics D).zero_mem)
    (fun _ _ _ _ a b => by dsimp only; rw [mul_add]; exact (harmonics D).add_mem a b)
    (fun r _ _ a => by dsimp only; rw [mul_smul_comm]; exact (harmonics D).smul_mem r a) hp
  rintro g ⟨v,hv⟩
  exact Submodule.subset_span ⟨_,toric_mul hw hv⟩

def harmonicAlgebra (D : ℕ) : StarSubalgebra ℂ C(G D, ℂ) where
  carrier := harmonics D
  zero_mem' := (harmonics D).zero_mem
  one_mem' := Submodule.subset_span ⟨0,fun z _ _ => by simp [chi]⟩
  add_mem' := (harmonics D).add_mem
  mul_mem' := harmonics_mul
  algebraMap_mem' c := Submodule.subset_span ⟨0,fun z _ _ => by simp [chi]⟩
  star_mem' := by
    intro q hq
    refine Submodule.span_induction (p := fun f _ => star f ∈ harmonics D)
      ?_ (by dsimp only; rw [star_zero]; exact (harmonics D).zero_mem)
      (fun _ _ _ _ a b => by dsimp only; rw [star_add]; exact (harmonics D).add_mem a b)
      (fun r _ _ a => by dsimp only; rw [star_smul]; exact (harmonics D).smul_mem _ a) hq
    rintro f ⟨w,hw⟩
    exact Submodule.subset_span ⟨_,toric_star hw⟩

def column (i j : Index D) : C(G D, ℂ) := ⟨fun x => entry x i j,entry_cont i j⟩

theorem toric_column (i j : Index D) : Toric (fun k => if k=j then 1 else 0) (column i j) := by
  intro z hz x
  have hchi : chi (fun k => if k=j then 1 else 0) z = z j := by
    unfold chi
    rw [prod_eq_single j]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  rw [hchi]
  change (x.val.val * Matrix.diagonal z) i j = z j * x.val.val i j
  rw [Matrix.mul_diagonal,mul_comm]

theorem harmonics_dense (D : ℕ) : Dense (harmonics D : Set C(G D,ℂ)) := by
  have hs : (harmonicAlgebra D).SeparatesPoints := by
    intro x y h
    by_contra hn
    apply h
    apply diag_unique
    exact Matrix.ext fun i j => Classical.byContradiction fun he =>
      hn ⟨_, ⟨column i j, show column i j ∈ harmonics D from
        Submodule.subset_span ⟨_,toric_column i j⟩, rfl⟩, he⟩
  intro q
  change q ∈ (harmonicAlgebra D).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
  trivial

end
end Oracle.Neg
