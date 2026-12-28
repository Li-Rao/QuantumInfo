import Oracle.Core

/-! Integer weights restrict to the same character on the determinant-one
diagonal torus exactly when they differ by a constant. -/
namespace Oracle.GapCount

/-- Identify weights differing by a common shift. -/
def ShiftEq {ι : Type} (w v : ι → ℤ) : Prop := ∃ c : ℤ, ∀ i, w i = v i + c

end Oracle.GapCount
