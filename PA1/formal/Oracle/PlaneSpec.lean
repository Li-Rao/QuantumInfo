import Oracle.GapWeight

/-! The two-coordinate torus and the centralizer of the complementary
diagonal phases. -/

namespace Oracle.Neg
noncomputable section

variable {D : ℕ}

def commPlane (i j : Index D) (A : G D) : Prop :=
  ∀ (z : Index D → ℂ) (hz : Phase z), z i = z j → A * torus hz = torus hz * A

def twoPhase (i j : Index D) (t : ℂ) : Index D → ℂ :=
  fun k => if k = i then t else if k = j then t⁻¹ else 1

end
end Oracle.Neg
