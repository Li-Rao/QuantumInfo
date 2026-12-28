import Oracle.Core

/-! Exact randomized query lower bounds for the block OR. The coins may
    have arbitrary finite real weights and the next bit may depend on all
    previous answers. The vote convention includes ties on no inputs. -/
namespace Oracle
open Finset
noncomputable section

variable {B I X : Type} [Fintype I] [DecidableEq I] [DecidableEq B] {t : ℕ}

omit [DecidableEq I] in
theorem Low.weaken {p : (I → Finset B) → ℝ} (h : Low t p) {u : ℕ}
    (htu : t ≤ u) : Low u p := by
  induction h with
  | basis s hs => exact Low.basis s (le_trans hs htu)
  | add _ _ h g => exact h.add g
  | scale c _ h => exact Low.scale c h

omit [DecidableEq I] in
theorem Low.const (v : ℝ) : Low t (fun _ : I → Finset B => v) := by
  simpa [multi, mono] using Low.scale v
    (Low.basis (t := t) (fun _ : I => (∅ : Finset B)) (by simp))

theorem Low.bit {p : (I → Finset B) → ℝ} (h : Low t p) (j : I) (b : B) :
    Low (t + 1) (fun x => if b ∈ x j then p x else 0) := by
  induction h with
  | basis s hs =>
    let r := Function.update s j (insert b (s j))
    have hr : ∑ i, (r i).card ≤ t + 1 := by
      rw [← sum_erase_add _ _ (mem_univ j)] at hs ⊢
      have ha : ∑ i ∈ univ.erase j, (r i).card = ∑ i ∈ univ.erase j, (s i).card := by
        apply sum_congr rfl
        intro i hi
        simp [r, (mem_erase.mp hi).1]
      rw [ha]
      have hcard : (r j).card ≤ (s j).card + 1 := by
        simpa [r] using card_insert_le b (s j)
      omega
    have he : (fun x => if b ∈ x j then multi s x else 0) = multi r := by
      funext x
      unfold multi
      rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ (fun i => mono (r i) (x i)) (mem_univ j)]
      have ha : ∏ i ∈ univ.erase j, mono (r i) (x i) = ∏ i ∈ univ.erase j, mono (s i) (x i) := by
        apply prod_congr rfl
        intro i hi
        simp [r, (mem_erase.mp hi).1]
      rw [ha]
      by_cases h : b ∈ x j <;> simp [mono, r, insert_subset_iff, h]
    rw [he]
    exact Low.basis r hr
  | @add f g _ _ hf hg =>
    convert hf.add hg using 1
    funext x
    by_cases h : b ∈ x j <;> simp [h]
  | @scale a f _ hf =>
    convert Low.scale a hf using 1
    funext x
    by_cases h : b ∈ x j <;> simp [h]

inductive Tree (I B : Type) where
  | leaf (accept : Bool)
  | read (block : I) (address : B) (lo hi : Tree I B)

namespace Tree

def depth : Tree I B → ℕ
  | leaf _ => 0
  | read _ _ l r => max l.depth r.depth + 1

def vote : Tree I B → (I → Finset B) → ℝ
  | leaf a, _ => if a then 1 else 0
  | read i b l r, x => if b ∈ x i then r.vote x else l.vote x

theorem degree (d : Tree I B) : Low d.depth d.vote := by
  induction d with
  | leaf a => exact Low.const _
  | read i b l r hl hr =>
    let n := max l.depth r.depth
    have l' : Low n l.vote := hl.weaken (le_max_left _ _)
    have r' : Low n r.vote := hr.weaken (le_max_right _ _)
    have h := (l'.weaken (Nat.le_succ n)).add
      ((r'.add (Low.scale (-1) l')).bit i b)
    have hf : (read i b l r).vote = fun x =>
        l.vote x + if b ∈ x i then r.vote x + (-1 : ℝ) * l.vote x else 0 := by
      funext x
      by_cases h : b ∈ x i <;> simp [vote, h]
    rw [hf]
    exact h
end Tree

def SignTest (Y N : X → Prop) (p : X → ℝ) : Prop :=
  (∀ x, Y x → 0 < p x) ∧ (∀ x, N x → p x ≤ 0)

def Majority (Y N : X → Prop) (p : X → ℝ) : Prop :=
  (∀ x, Y x → 1 / 2 < p x) ∧ (∀ x, N x → p x ≤ 1 / 2)

theorem noSign [Fintype X] {Y N : X → Prop} {u v p : X → ℝ}
    (hu : ProbOn Y u) (hv : ProbOn N v)
    (h : expVal u p = expVal v p) : ¬ SignTest Y N p := by
  rintro ⟨hy, hn⟩
  have pos : 0 < expVal u p := by
    have ex : ∃ x, 0 < u x := by
      by_contra! h'
      have h₀ : ∑ x, u x ≤ 0 := sum_nonpos fun x _ => h' x
      linarith [hu.mass]
    obtain ⟨x, hx⟩ := ex
    have hxY : Y x := by
      by_contra h'
      exact hx.ne' (hu.support x h')
    apply sum_pos'
    · intro z _
      by_cases hz : Y z
      · exact mul_nonneg (hu.nonneg z) (hy z hz).le
      · simp [hu.support z hz]
    · exact ⟨x, mem_univ _, mul_pos hx (hy x hxY)⟩
  have nonpos : expVal v p ≤ 0 := by
    apply sum_nonpos
    intro x _
    by_cases hx : N x
    · exact mul_nonpos_of_nonneg_of_nonpos (hv.nonneg x) (hn x hx)
    · simp [hv.support x hx]
  exact (not_lt_of_ge nonpos) (h ▸ pos)

omit [DecidableEq I] in
theorem lowSum {C : Type} (s : Finset C) (f : C → (I → Finset B) → ℝ)
    (hf : ∀ c, Low t (f c)) : Low t (fun x => ∑ c ∈ s, f c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.const (B := B) (I := I) (t := t) 0)
  | @insert c s h ih =>
    simp only [sum_insert h]
    exact (hf c).add ih

def acceptance {C : Type} [Fintype C] (coins : C → ℝ) (trees : C → Tree I B)
    (x : I → Finset B) : ℝ := ∑ c, coins c * (trees c).vote x

theorem excludeMajority [Fintype B] {C : Type} [Fintype C]
    {Y N : (I → Finset B) → Prop} {u v : (I → Finset B) → ℝ}
    (hu : ProbOn Y u) (hv : ProbOn N v)
    (hmatch : ∀ p, Low t p → expVal u p = expVal v p)
    (coins : C → ℝ) (trees : C → Tree I B) (ht : ∀ c, (trees c).depth ≤ t) :
    ¬ Majority Y N (acceptance coins trees) := by
  have ha : Low t (acceptance coins trees) :=
    lowSum univ (fun c x => coins c * (trees c).vote x)
      (fun c => Low.scale (coins c) ((trees c).degree.weaken (ht c)))
  have hs := ha.add (Low.const (-(1/2)))
  rintro ⟨hy, hn⟩
  apply noSign hu hv (hmatch _ hs)
  constructor
  · intro x hx
    dsimp
    linarith [hy x hx]
  · intro x hx
    dsimp
    linarith [hn x hx]

end
end Oracle
