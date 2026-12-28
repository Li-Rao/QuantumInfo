import Oracle.Generators
import Mathlib.Logic.Equiv.Fintype

/-! A coordinate proof of Schur–Weyl in the stable range r ≤ D.
An operator commuting with tensor powers is determined by one row on
injective words. Single-coordinate phases give the support condition.
A two-coordinate rotation reduces a repeated letter to an extra distinct
letter. Finally the two sides are treated by slicing the matrix. -/
namespace Oracle.Neg
open Equiv Finset Function
noncomputable section

namespace SW

/-- Only three families of unitary matrices enter the proof. -/
structure Generators (D : ℕ) : Prop where
  phase : ∀ (b : Fin D) (n : ℕ), 0 < n →
    ∃ (c : ℂ) (V : U D), c ^ n ≠ 1 ∧ ∀ i j,
      V i j = if i=j then (if i=b then c else 1) else 0
  rename : ∀ g : Perm (Fin D), ∃ V : U D, ∀ i j, V i j = if g i = j then 1 else 0
  mix : ∀ a b : Fin D, a ≠ b → ∃ V : U D,
    (∀ j, V (if j=b then a else j) j ≠ 0) ∧
    (∀ i j, i ≠ b → V i j ≠ 0 → i = (if j=b then a else j))

variable {r D : ℕ}
def Invariant (T : WordMatrix r D) : Prop := ∀ V : U D, T * power r V = power r V * T

/-- Each permutation of the slots commutes with the identical action on
every slot. -/
theorem reg_invariant (σ : Perm (Fin r)) : Invariant (regPerm ℂ D σ) := by
  intro V
  ext x y
  have he (z : Word r D) : z ∘ σ = y ↔ z = y ∘ σ.symm := by
    constructor
    · intro h
      rw [← h]
      funext i
      simp
    · intro h
      rw [h]
      funext i
      simp
  simp only [Matrix.mul_apply, regPerm, Matrix.of_apply, ite_mul, mul_ite, mul_one, one_mul,
    zero_mul, mul_zero, he, Fintype.sum_ite_eq, Fintype.sum_ite_eq']
  rw [power, Matrix.of_apply, Matrix.of_apply]
  exact Fintype.prod_equiv σ _ _ fun i => by simp

theorem powers_phase (b : Fin D) (c : ℂ) (V : U D)
    (h : ∀ i j, V i j = if i=j then (if i=b then c else 1) else 0) :
    power r V = Matrix.diagonal (fun x : Word r D =>
      c ^ (univ.filter fun i => x i = b).card) := by
  ext x y
  simp only [power, Matrix.of_apply, h, prod_ite_zero, mem_univ, forall_const,
    ← funext_iff, ← prod_filter, prod_const, Matrix.diagonal_apply]

def count (x : Word r D) (b : Fin D) := (univ.filter fun k => x k = b).card

theorem equal_phases {T : WordMatrix r D} (h : Invariant T)
    {x y : Word r D} (hxy : T x y ≠ 0) (b : Fin D) (c : ℂ) (V : U D)
    (hv : ∀ i j, V i j = if i=j then (if i=b then c else 1) else 0) :
    c ^ count y b = c ^ count x b := by
  have e := congrArg (fun A : WordMatrix r D => A x y) (h V)
  dsimp only at e
  rw [powers_phase b c V hv, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (T x y)] at e
  exact mul_left_cancel₀ hxy e

theorem support_of_phases (G : Generators D) {x y : Word r D}
    (hp : ∀ (b : Fin D) (c : ℂ) (V : U D),
      (∀ i j, V i j = if i=j then (if i=b then c else 1) else 0) →
      c ^ count y b = c ^ count x b) (i : Fin r) : ∃ j, x j = y i := by
  by_contra hn
  let b := y i
  have hy : 0 < count y b := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hz : count x b = 0 := by
    by_contra hh
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    exact hn ⟨j,(mem_filter.mp hj).2⟩
  obtain ⟨c, V, hc, hv⟩ := G.phase b _ hy
  exact hc (by rw [hp b c V hv, hz, pow_zero])

theorem support (G : Generators D) {T : WordMatrix r D} (h : Invariant T)
    {x y : Word r D} (hxy : T x y ≠ 0) (i : Fin r) : ∃ j, x j = y i :=
  support_of_phases G (equal_phases h hxy) i

theorem rename_entry (G : Generators D) {T : WordMatrix r D} (h : Invariant T)
    (x y : Word r D) (g : Perm (Fin D)) : T x y = T (g ∘ x) (g ∘ y) := by
  obtain ⟨V,hv⟩ := G.rename g
  have pe (z w : Word r D) : power r V z w = if (g ∘ z) = w then 1 else 0 := by
    simp only [power, Matrix.of_apply, hv, prod_boole, mem_univ, forall_const]
    congr 1
    exact propext funext_iff.symm
  have he (z : Word r D) : g ∘ z = g ∘ y ↔ z = y :=
    g.injective.comp_left.eq_iff
  have e := congrArg (fun A : WordMatrix r D => A x (g ∘ y)) (h V)
  simpa only [Matrix.mul_apply, pe, he, ite_mul, mul_ite, zero_mul, mul_zero, one_mul,
    mul_one, Fintype.sum_ite_eq, Fintype.sum_ite_eq'] using e

theorem extend_word {u x : Word r D} (hu : Injective u) (hx : Injective x) :
    ∃ g : Perm (Fin D), g ∘ u = x := by
  classical
  let e := (Equiv.ofInjective u hu).symm.trans (Equiv.ofInjective x hx)
  refine ⟨e.extendSubtype, ?_⟩
  funext i
  rw [Function.comp_apply, Equiv.extendSubtype_apply_of_mem e _ ⟨i,rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

/-- Every injective column of T vanishes if a fixed injective row vanishes
on all its position permutations. -/
theorem zeros_injective (G : Generators D) {T : WordMatrix r D} (h : Invariant T)
    {u : Word r D} (hu : Injective u) (hz : ∀ p : Perm (Fin r), T u (u ∘ p) = 0)
    (x y : Word r D) (hy : Injective y) : T x y = 0 := by
  by_contra hxy
  choose f hf using support G h hxy
  have hi : Injective f := by
    intro i j he
    exact hy ((hf i).symm.trans ((congrArg x he).trans (hf j)))
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩)
  have he : x ∘ p = y := funext hf
  have hx : Injective x := by
    have ex : x = y ∘ p.symm := by rw [← he]; funext i; simp
    rw [ex]
    exact hy.comp p.symm.injective
  obtain ⟨g,hg⟩ := extend_word hu hx
  have eq := rename_entry G h u (u ∘ p) g
  rw [← Function.comp_assoc, hg, he, hz] at eq
  exact hxy eq.symm

def letters (x : Word r D) : Finset (Fin D) := univ.image x

theorem mem_letters (x : Word r D) (b : Fin D) : b ∈ letters x ↔ ∃ i, x i = b := by
  simp [letters]

/-- Split one occurrence of a repeated letter off to an unused letter.
This increases the number of distinct letters strictly. -/
theorem split_letter (hr : r ≤ D) {y : Word r D} (hy : ¬ Injective y) :
    ∃ (a b : Fin D) (z : Word r D), a ≠ b ∧ b ∉ letters y ∧
      (letters y).card < (letters z).card ∧ (∀ k, y k = if z k=b then a else z k) := by
  unfold Injective at hy
  push_neg at hy
  obtain ⟨i,j,hij,hne⟩ := hy
  have lt : (letters y).card < r := by
    have hle : (letters y).card ≤ (univ : Finset (Fin r)).card := card_image_le
    have hn : (letters y).card ≠ (univ : Finset (Fin r)).card := by
      intro he
      exact hne (card_image_iff.mp he (mem_univ i) (mem_univ j) hij)
    simpa using lt_of_le_of_ne hle hn
  obtain ⟨b, hb⟩ : ∃ b, b ∉ letters y := by
    by_contra hn
    have hu : letters y = univ := eq_univ_of_forall fun b => by
      by_contra h
      exact hn ⟨b,h⟩
    rw [hu,card_univ,Fintype.card_fin] at lt
    omega
  have hnb (k) : y k ≠ b := fun he => hb ((mem_letters _ _).mpr ⟨k,he⟩)
  let z : Word r D := fun k => if k=i then b else y k
  refine ⟨y i,b,z,hnb i,hb,?_,?_⟩
  · apply card_lt_card
    constructor
    · intro c hc
      obtain ⟨k,rfl⟩ := (mem_letters _ _).mp hc
      apply (mem_letters _ _).mpr
      by_cases hk : k=i
      · exact ⟨j,by simp [z,hne.symm,hk,hij]⟩
      · exact ⟨k,if_neg hk⟩
    · intro hs
      exact hb (hs ((mem_letters _ _).mpr ⟨i,if_pos rfl⟩))
  · intro k
    by_cases hk : k=i
    · simp [z,hk]
    · simp [z,hk,hnb k]

/-- In a column of the rotated tensor power, among the output words
avoiding b only the collapsed word y has nonzero amplitude. -/
theorem zeros_all (G : Generators D) (hr : r ≤ D) {T : WordMatrix r D} (h : Invariant T)
    {u : Word r D} (hu : Injective u) (hz : ∀ p : Perm (Fin r), T u (u ∘ p) = 0) :
    T = 0 := by
  suffices hh : ∀ n : ℕ, ∀ x y : Word r D, D - (letters y).card = n → T x y = 0 by
    ext x y
    exact hh _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y he
    by_cases hy : Injective y
    · exact zeros_injective G h hu hz x y hy
    by_contra hxy
    obtain ⟨a,b,z,hab,hb,hlt,hz'⟩ := split_letter hr hy
    have hcard : (letters z).card ≤ D := by simpa using card_le_univ (letters z)
    have hzero (w : Word r D) : T w z = 0 :=
      ih (D - (letters z).card) (by omega) w z rfl
    have hxb (i) : x i ≠ b := by
      obtain ⟨j,hj⟩ := support_of_phases (x := y) (y := x) G
        (fun c q V hv => (equal_phases h hxy c q V hv).symm) i
      exact fun he => hb ((mem_letters _ _).mpr ⟨j,hj.trans he⟩)
    obtain ⟨V,hv,hv'⟩ := G.mix a b hab
    have hap : power r V y z ≠ 0 := by
      rw [power, Matrix.of_apply]
      apply prod_ne_zero_iff.mpr
      intro i _
      rw [hz' i]
      exact hv _
    have eq := congrArg (fun A : WordMatrix r D => A x z) (h V)
    simp only [Matrix.mul_apply, hzero, mul_zero, sum_const_zero] at eq
    rw [sum_eq_single y] at eq
    · exact mul_ne_zero hxy hap eq
    · intro w _ hw
      by_cases htw : T x w = 0
      · rw [htw, zero_mul]
      by_cases hp : power r V w z = 0
      · rw [hp, mul_zero]
      exfalso
      apply hw
      funext i
      obtain ⟨j,hj⟩ := support G h htw i
      have hw' : w i ≠ b := fun he => hxb j (hj.trans he)
      rw [power, Matrix.of_apply] at hp
      exact (hv' _ _ hw' (prod_ne_zero_iff.mp hp i (mem_univ _))).trans (hz' i).symm
    · simp

theorem single (G : Generators D) (hr : r ≤ D) {T : WordMatrix r D} (h : Invariant T)
    {u : Word r D} (hu : Injective u) :
    T = ∑ p : Perm (Fin r), T u (u ∘ p) • regPerm ℂ D p := by
  apply sub_eq_zero.mp
  apply zeros_all G hr _ hu
  · intro p
    rw [Matrix.sub_apply, Matrix.sum_apply, sum_eq_single p]
    · simp [Matrix.smul_apply, regPerm]
    · intro q _ hq
      have he : u ∘ q ≠ u ∘ p := fun h => hq (Equiv.ext fun i => hu (congrFun h i))
      simp [Matrix.smul_apply, regPerm, he]
    · simp
  · intro V
    rw [Matrix.sub_mul, Matrix.mul_sub, h V, Matrix.sum_mul, Matrix.mul_sum]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [Matrix.smul_mul, Matrix.mul_smul, reg_invariant p V]

theorem single_entry (G : Generators D) (hr : r ≤ D) {T : WordMatrix r D} (h : Invariant T)
    {u : Word r D} (hu : Injective u) (x y : Word r D) :
    T x y = ∑ p : Perm (Fin r), T u (u ∘ p) * regPerm ℂ D p x y := by
  conv_lhs => rw [single G hr h hu]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem left {T : PairedMatrix r D} (h : CommutesLocal T) (a b : Word r D) :
    Invariant (Matrix.of fun x y => T (x,a) (y,b)) := by
  intro V
  ext x y
  have he := congrArg (fun A : PairedMatrix r D => A (x,a) (y,b)) (h V 1)
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, paired, Matrix.of_apply,
    power_one, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Fintype.sum_ite_eq, Fintype.sum_ite_eq'] using he

theorem right {T : PairedMatrix r D} (h : CommutesLocal T) (a b : Word r D) :
    Invariant (Matrix.of fun x y => T (a,x) (b,y)) := by
  intro V
  ext x y
  have he := congrArg (fun A : PairedMatrix r D => A (a,x) (b,y)) (h 1 V)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, paired, Matrix.of_apply,
    power_one, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_zero, zero_mul] at he
  rw [sum_comm, sum_comm (f := fun i j =>
    if a = i then power r V x j * T (i,j) (b,y) else 0)] at he
  simpa only [Fintype.sum_ite_eq, Fintype.sum_ite_eq', Matrix.mul_apply, Matrix.of_apply] using he

/-- Two-sided form, with explicit coefficients given by the reference
row indexed by the first r distinct labels on each side. -/
theorem both (G : Generators D) (hr : r ≤ D) (T : PairedMatrix r D) (h : CommutesLocal T) :
    ∃ c : Perm (Fin r) × Perm (Fin r) → ℂ, T = ∑ p, c p • localPerm p.1 p.2 ℂ D := by
  let u : Word r D := Fin.castLE hr
  have hu : Injective u := (Fin.castLEEmb hr).injective
  refine ⟨fun p => T (u,u) (u ∘ p.1,u ∘ p.2), ?_⟩
  ext ⟨x,a⟩ ⟨y,b⟩
  have he := single_entry G hr (left h a b) hu x y
  simp only [Matrix.of_apply] at he
  rw [he, Matrix.sum_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  have hf := single_entry G hr (right h u (u ∘ p)) hu a b
  simp only [Matrix.of_apply] at hf
  rw [hf, sum_mul]
  apply sum_congr rfl
  intro q _
  rw [Matrix.smul_apply, smul_eq_mul, localPerm_apply]
  ring

end SW

/-- Stable-range local Schur–Weyl duality on two complex proof spaces. -/
theorem schur {r D : ℕ} (hr : r ≤ D) (T : PairedMatrix r D) (h : CommutesLocal T) :
    ∃ c : Perm (Fin r) × Perm (Fin r) → ℂ, T = ∑ p, c p • localPerm p.1 p.2 ℂ D :=
  SW.both ⟨phaseUnitary, renameUnitary, rotation⟩ hr T h

end
end Oracle.Neg

