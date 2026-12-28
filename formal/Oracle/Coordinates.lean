import Oracle.Orbits
import Oracle.Mixing
import Oracle.Target
import Oracle.Entry

/-! Real polynomials in the entries of the special unitary group. -/
namespace Oracle.Haar
open Finset
noncomputable section

variable {H ι : Type} [Group H] [TopologicalSpace H] [Fintype ι]
    (e : H → ι → ι → ℂ)

/-- The extra constant allows degrees below the nominal tensor power. -/
def coordinate : Option (ι × ι × Bool) → H → ℝ
  | none => 1
  | some (i,j,false) => fun x => (e x i j).re
  | some (i,j,true) => fun x => (e x i j).im

def linearCoords := Submodule.span ℝ (Set.range (coordinate e))

def coordPower (ℓ : ℕ) : Submodule ℝ (H → ℝ) := linearCoords e ^ ℓ

omit [Group H] [TopologicalSpace H] [Fintype ι] in
theorem coordinate_mem (t : Option (ι × ι × Bool)) :
    coordinate e t ∈ linearCoords e := Submodule.subset_span ⟨t,rfl⟩

omit [TopologicalSpace H] in
private theorem coordinate_right
    (hm : ∀ x y i j, e (x*y) i j = ∑ k, e x i k * e y k j)
    (t : Option (ι × ι × Bool)) (y : H) :
    (fun x => coordinate e t (x*y)) ∈ linearCoords e := by
  rcases t with _ | ⟨i,j,_ | _⟩
  · exact coordinate_mem e none
  · have he : (fun x => coordinate e (some (i,j,false)) (x*y)) =
        ∑ k, ((e y k j).re • coordinate e (some (i,k,false)) -
          (e y k j).im • coordinate e (some (i,k,true))) := by
      funext x
      simp only [coordinate, hm, Complex.re_sum, Complex.mul_re, Finset.sum_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    exact (linearCoords e).sum_mem fun k _ => (linearCoords e).sub_mem
      ((linearCoords e).smul_mem _ (coordinate_mem e _))
      ((linearCoords e).smul_mem _ (coordinate_mem e _))
  · have he : (fun x => coordinate e (some (i,j,true)) (x*y)) =
        ∑ k, ((e y k j).im • coordinate e (some (i,k,false)) +
          (e y k j).re • coordinate e (some (i,k,true))) := by
      funext x
      simp only [coordinate, hm, Complex.im_sum, Complex.mul_im, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    exact (linearCoords e).sum_mem fun k _ => (linearCoords e).add_mem
      ((linearCoords e).smul_mem _ (coordinate_mem e _))
      ((linearCoords e).smul_mem _ (coordinate_mem e _))

theorem linearCoords_stable (hc : ∀ i j, Continuous fun x => e x i j)
    (hm : ∀ x y i j, e (x*y) i j = ∑ k, e x i k * e y k j) :
    Stable (linearCoords e) := by
  refine ⟨FiniteDimensional.span_of_finite ℝ (Set.finite_range _), ?_, ?_⟩
  · intro f hf
    apply Submodule.span_induction (p := fun g _ => Continuous g) _ continuous_const
      (fun _ _ _ _ h k => h.add k) (fun c _ _ h => (continuous_const (y := c)).smul h) hf
    rintro _ ⟨t,rfl⟩
    rcases t with _ | ⟨i,j,_ | _⟩
    · exact continuous_const
    · exact Complex.continuous_re.comp (hc i j)
    · exact Complex.continuous_im.comp (hc i j)
  · intro f hf y
    refine Submodule.span_induction (p := fun g _ => (fun x => g (x*y)) ∈ linearCoords e)
      ?_ (linearCoords e).zero_mem (fun _ _ _ _ h k => (linearCoords e).add_mem h k)
      (fun c _ _ h => (linearCoords e).smul_mem c h) hf
    rintro _ ⟨t,rfl⟩
    exact coordinate_right e hm t y

theorem coord_power_low (hc : ∀ i j, Continuous fun x => e x i j)
    (hm : ∀ x y i j, e (x*y) i j = ∑ k, e x i k * e y k j)
    (he : ∀ x y, (∀ i j, e x i j = e y i j) → x = y)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : LowSpace (linearCoords e ^ ℓ) := by
  have hb := linearCoords_stable e hc hm
  have ho : (1 : H → ℝ) ∈ linearCoords e := coordinate_mem e none
  have h1 (n : ℕ) : (1 : H → ℝ) ∈ linearCoords e ^ n := by
    simpa only [one_pow] using (linearCoords e).pow_mem_pow ho n
  have hs : Stable (linearCoords e ^ ℓ) := by
    induction ℓ, hℓ using Nat.le_induction with
    | base => rwa [pow_one]
    | succ n _ ih =>
      rw [pow_succ]
      exact ih.mul hb
  have hsub : linearCoords e ≤ linearCoords e ^ ℓ := by
    intro f hf
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    rw [pow_add, pow_one]
    simpa only [mul_one] using Submodule.mul_mem_mul hf (h1 n)
  refine ⟨hs, h1 ℓ, ?_⟩
  intro x y hxy
  by_contra hn
  apply hxy
  refine he x y (fun i j => Complex.ext ?_ ?_)
  · exact Classical.byContradiction fun h => hn ⟨_, hsub (coordinate_mem e (some (i,j,false))), h⟩
  · exact Classical.byContradiction fun h => hn ⟨_, hsub (coordinate_mem e (some (i,j,true))), h⟩

end
end Oracle.Haar

namespace Oracle.Neg
open Oracle.Haar
noncomputable section

def coords (D ℓ : ℕ) : Submodule ℝ (G D → ℝ) :=
  coordPower (entry (D := D)) ℓ

theorem coords_low (D : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : LowSpace (coords D ℓ) := by
  refine coord_power_low _ entry_cont entry_mul ?_ hℓ
  exact fun _ _ h => Subtype.ext (Subtype.ext (Matrix.ext h))

variable {D ℓ : ℕ}

theorem target_affine (i j : Index D) :
    CEntryPolynomial 1 (fun A => entry (target A) i j) := by
  let c : ℂ := if i.2 = j.2 ∧ i.1.2 = true ∧ j.1.2 = true then 2 else 0
  refine ((CEntryPolynomial.const ((1 : TargetMatrix D) i j)).sub
    ((CEntryPolynomial.entry i.1.1 j.1.1).scale c)).congr ?_
  intro A ha hi
  exact (target_entry ha hi i j).symm

theorem linearCoords_target {q : G D → ℝ} (hq : q ∈ linearCoords entry) :
    EntryPolynomial 1 (fun A => q (target A)) := by
  refine Submodule.span_induction (p := fun g _ => EntryPolynomial 1 (fun A => g (target A)))
    ?_ (EntryPolynomial.const 0) (fun _ _ _ _ h k => EntryPolynomial.add h k)
    (fun c _ _ h => EntryPolynomial.scale h c) hq
  rintro _ ⟨t,rfl⟩
  rcases t with _ | ⟨i,j,_ | _⟩
  · exact EntryPolynomial.const 1
  · exact (target_affine i j).re
  · exact (target_affine i j).im

/-- Substitution on the actual orthogonal projectors incurs no increase
in degree, including at degree zero. -/
theorem coords_target {q : G D → ℝ} (hq : q ∈ coords D ℓ) :
    EntryPolynomial ℓ (fun A => q (target A)) := by
  unfold coords coordPower at hq
  induction ℓ generalizing q with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hq
    obtain ⟨c,rfl⟩ := hq
    exact EntryPolynomial.const c
  | succ n ih =>
    rw [pow_succ] at hq
    exact Submodule.mul_induction_on
      (C := fun f => EntryPolynomial (n+1) (fun A => f (target A))) hq
      (fun _ hm _ hn => EntryPolynomial.mul (ih hm) (linearCoords_target hn))
      (fun _ _ h k => EntryPolynomial.add h k)

end
end Oracle.Neg
