import Oracle.BitLayout

/-! A finite Boolean encoding by equally spaced thresholds on each real
and imaginary coordinate of the unitary matrix. -/
namespace Oracle.Neg
noncomputable section

abbrev Grid (D : ℕ) := Index D × Index D × Bool × Fin (1024*(4*D^2)+1)

theorem grid_card (D : ℕ) :
    Fintype.card (Grid D) = (4*D^2)^2 * 2 * (1024*(4*D^2)+1) := by
  simp only [Grid, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_index]
  ring

variable {D : ℕ}

/-- The false bit selects the real part. Both endpoints of the grid
are included, so the coordinate 1 has a threshold of its own. -/
def gridCode (A : G D) : Finset (Grid D) :=
  Finset.univ.filter fun p =>
    (p.2.2.2.val : ℝ) ≤
      ((if p.2.2.1 then (entry A p.1 p.2.1).im else (entry A p.1 p.2.1).re) + 1) *
        (512 * ((4*D^2 : ℕ) : ℝ))

theorem mem_gridCode (A : G D) (i j : Index D) (b : Bool) (k : Fin (1024*(4*D^2)+1)) :
    (i,j,b,k) ∈ gridCode A ↔ (k.val : ℝ) ≤
      ((if b then (entry A i j).im else (entry A i j).re) + 1) *
        (512 * ((4*D^2 : ℕ) : ℝ)) := by
  simp only [gridCode, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem threshold_le {N : ℕ} {a b : ℝ} (ha : |a| ≤ 1)
    (h : ∀ k : Fin (1024*N+1), (k.val : ℝ) ≤ (a+1)*(512*N) →
      (k.val : ℝ) ≤ (b+1)*(512*N)) :
    (a-b)*(512*N) ≤ 1 := by
  have hlo : 0 ≤ (a+1)*(512*N) :=
    mul_nonneg (by linarith only [(abs_le.mp ha).1]) (by positivity)
  have hhi : (a+1)*(512*N) ≤ ((1024*N : ℕ) : ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (Nat.cast_nonneg (α := ℝ) N)]
  have hk := h ⟨_,Nat.lt_succ_of_le (Nat.floor_le_of_le hhi)⟩ (Nat.floor_le hlo)
  linarith only [hk, Nat.lt_floor_add_one ((a+1)*(512*N))]

private theorem threshold_close {N : ℕ} {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : ∀ k : Fin (1024*N+1), (k.val : ℝ) ≤ (a+1)*(512*N) ↔
      (k.val : ℝ) ≤ (b+1)*(512*N)) :
    |a-b| * (512*N) ≤ 1 := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ 512*(N : ℝ)), ← abs_mul, abs_le]
  exact ⟨by linarith only [threshold_le hb (fun k => (h k).mpr)],
    threshold_le ha (fun k => (h k).mp)⟩

theorem grid_close (hd : 0 < D) (A B : G D) (h : gridCode A = gridCode B) (i j : Index D) :
    ‖entry A i j - entry B i j‖ ≤ 1 / (128 * (Fintype.card (Index D) : ℝ)) := by
  have ha : Complex.abs (entry A i j) ≤ 1 := entry_norm_bound_of_unitary A.val.property i j
  have hb : Complex.abs (entry B i j) ≤ 1 := entry_norm_bound_of_unitary B.val.property i j
  have hm (p : Grid D) : p ∈ gridCode A ↔ p ∈ gridCode B := by rw [h]
  have he (b : Bool) (k : Fin (1024*(4*D^2)+1)) :=
    (mem_gridCode A i j b k).symm.trans ((hm _).trans (mem_gridCode B i j b k))
  have hr := threshold_close ((Complex.abs_re_le_abs _).trans ha)
    ((Complex.abs_re_le_abs _).trans hb) (he false)
  have hi := threshold_close ((Complex.abs_im_le_abs _).trans ha)
    ((Complex.abs_im_le_abs _).trans hb) (he true)
  rw [Complex.norm_eq_abs, card_index]
  apply (Complex.abs_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, le_div_iff₀ (by positivity)]
  linarith only [hr,hi]

end
end Oracle.Neg
