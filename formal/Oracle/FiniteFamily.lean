import Oracle.Implementation
import Oracle.Grid
import Oracle.EntryError
import Oracle.GridWidth

/-! A finite instance requiring no synthesis hypothesis. A representative
is chosen from each occupied grid cell. This decoder comes with no circuit
size, uniformity or quantum query guarantee. -/
namespace Oracle.Neg
noncomputable section
open Oracle.Haar Finset Matrix Filter

variable {D : ℕ}

open Classical in
def representative (t : Finset (Grid D)) : G D :=
  if h : ∃ A : G D, gridCode A = t then h.choose else 1

theorem representative_code (A : G D) :
    gridCode (representative (gridCode A)) = gridCode A := by
  have h : ∃ B : G D, gridCode B = gridCode A := ⟨A,rfl⟩
  rw [representative, dif_pos h]
  exact h.choose_spec

def gridDecoder (D : ℕ) : TableUnitary D (Grid D) Unit :=
  fun t => withUnit (representative t)

theorem grid_covers (hd : 0 < D) : Covers () (gridDecoder D) := by
  intro A
  exact ⟨gridCode A, entry_synthesis hd _ _ (grid_close hd _ A (representative_code A))⟩

theorem grid_bounds (hd : 2^32 ≤ D) :
    BlockBounds (depthAt (Bits D (Grid D)) D) (value () (gridDecoder D)) :=
  tableBounds () (gridDecoder D) hd (grid_covers (by omega))

/-- The extra 13 bits account for 2048 times an exponent d of 4. -/
theorem grid_exponential (n : ℕ) (hn : 52 ≤ n) :
    BlockBounds (2^(n/4-13)) (value () (gridDecoder (2^n))) := by
  refine (grid_bounds (D := 2^n) (Nat.pow_le_pow_right (by decide) (by omega))).weaken ?_
  apply depth_by_width n 4
  · exact (grid_width n (grid_card (2^n))).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [show 2048 * 4 = 2^13 by decide, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem grid_eventual (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, BlockBounds (c*(n+1)^k) (value () (gridDecoder (2^n))) := by
  filter_upwards [eventually_ge_atTop 32, grid_depth_eventually c k] with n hn hw
  exact (grid_bounds (D := 2^n) (Nat.pow_le_pow_right (by decide) hn)).weaken
    (hw _ le_rfl _ (grid_card (2^n)))

end
end Oracle.Neg
