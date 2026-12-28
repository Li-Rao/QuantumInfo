import Oracle.Verifier

/-! Squared Euclidean norms in the ordinary function coordinates used by
the verifier. Products of indices record successive fresh work registers. -/
namespace Oracle.Neg
noncomputable section
open Finset Matrix

def sqMass {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

end
end Oracle.Neg
