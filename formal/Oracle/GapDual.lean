import Oracle.GapWeight
import Oracle.Normalized
import Oracle.Coordinates

/-! The complex-linear dual model of a real space of translates.
Its complex dimension is the original real dimension. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar MeasureTheory Finset

abbrev Tests {D : ℕ} (W : Submodule ℝ (G D → ℝ)) := W →ₗ[ℝ] ℂ

variable {D : ℕ} {W : Submodule ℝ (G D → ℝ)} (hw : Stable W)

def translate (g : G D) : W →ₗ[ℝ] W where
  toFun f := ⟨fun x => f.val (x*g), hw.right _ f.property g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option synthInstance.maxHeartbeats 100000 in
def contragredient : G D →* Module.End ℂ (Tests W) where
  toFun g := {
    toFun := fun L => L.comp (translate hw g⁻¹)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro L
    apply LinearMap.ext
    intro f
    change L (translate hw (1:G D)⁻¹ f) = L f
    congr 1
    ext x
    change f.val (x*1⁻¹) = f.val x
    rw [inv_one, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro L
    apply LinearMap.ext
    intro f
    change L (translate hw (g*h)⁻¹ f) = L (translate hw h⁻¹ (translate hw g⁻¹ f))
    congr 1
    ext x
    change f.val (x*(g*h)⁻¹) = f.val ((x*h⁻¹)*g⁻¹)
    simp only [mul_inv_rev, mul_assoc]

theorem testsDim [FiniteDimensional ℝ W] :
    Module.finrank ℂ (Tests W) = Module.finrank ℝ W := by
  let b := Module.finBasis ℝ W
  let e : (Fin (Module.finrank ℝ W) → ℂ) ≃ₗ[ℂ] Tests W := b.constr ℂ
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem testsFinite [FiniteDimensional ℝ W] : FiniteDimensional ℂ (Tests W) := by
  let b := Module.finBasis ℝ W
  let e : (Fin (Module.finrank ℝ W) → ℂ) ≃ₗ[ℂ] Tests W := b.constr ℂ
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

def moment : C(G D, ℂ) →ₗ[ℂ] Tests W where
  toFun q := {
    toFun := fun f => ∫ x, q x * (f.val x : ℂ) ∂haar D
    map_add' := fun a b => by
      simp only [Submodule.coe_add, Pi.add_apply,Complex.ofReal_add,mul_add]
      exact integral_add (ci _ (q.continuous.mul (Complex.continuous_ofReal.comp (hw.cont _ a.property))))
        (ci _ (q.continuous.mul (Complex.continuous_ofReal.comp (hw.cont _ b.property))))
    map_smul' := fun r a => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,Complex.ofReal_mul,
        RingHom.id_apply, Complex.real_smul, mul_left_comm (q _) (r:ℂ)]
      exact integral_mul_left _ _ }
  map_add' a b := by
    apply LinearMap.ext
    intro f
    simp only [ContinuousMap.add_apply,add_mul,LinearMap.add_apply]
    exact integral_add (ci _ (a.continuous.mul (Complex.continuous_ofReal.comp (hw.cont _ f.property))))
      (ci _ (b.continuous.mul (Complex.continuous_ofReal.comp (hw.cont _ f.property))))
  map_smul' r a := by
    apply LinearMap.ext
    intro f
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply, LinearMap.smul_apply]
    exact integral_mul_left _ _

def Toric (w : Index D → ℤ) (q : C(G D, ℂ)) : Prop :=
  ∀ (z : Index D → ℂ) (hz : Phase z) (x : G D), q (x*torus hz) = chi w z * q x

theorem moment_weight {w : Index D → ℤ} {q : C(G D, ℂ)} (h : Toric w q) :
    Weight (contragredient hw) w (moment hw q) := by
  intro z hz
  apply LinearMap.ext
  intro f
  change (∫ x, q x * (f.val (x * (torus hz)⁻¹) : ℂ) ∂haar D) =
    chi w z * ∫ x, q x * (f.val x : ℂ) ∂haar D
  rw [← integral_mul_right_eq_self (μ := haar D)
    (fun x => q x * (f.val (x * (torus hz)⁻¹) : ℂ)) (torus hz)]
  simp only [mul_inv_cancel_right,h z hz,mul_assoc,mul_inv_cancel,mul_one]
  exact integral_mul_left (μ := haar D) (chi w z) (fun x => q x * (f.val x : ℂ))

end
end Oracle.Neg
