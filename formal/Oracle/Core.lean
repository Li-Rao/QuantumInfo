import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Oracle
open Finset
variable {X B I : Type}

noncomputable def expVal [Fintype X] (w f : X → ℝ) : ℝ := ∑ x, w x * f x

structure ProbOn [Fintype X] (P : X → Prop) (w : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1
  support : ∀ x, ¬ P x → w x = 0

def mono [DecidableEq B] (s x : Finset B) : ℝ := if s ⊆ x then 1 else 0

noncomputable def multi [Fintype I] [DecidableEq B] (s x : I → Finset B) : ℝ :=
  ∏ i, mono (s i) (x i)

def OrYes (Y N : X → Prop) (x : I → X) : Prop :=
  (∀ i, Y (x i) ∨ N (x i)) ∧ ∃ i, Y (x i)

def OrNo (N : X → Prop) (x : I → X) : Prop := ∀ i, N (x i)

inductive Low [Fintype I] [DecidableEq B] (t : ℕ) : ((I → Finset B) → ℝ) → Prop
  | basis (s : I → Finset B) (h : ∑ i, (s i).card ≤ t) : Low t (multi s)
  | add {f g} : Low t f → Low t g → Low t (fun x => f x + g x)
  | scale (a : ℝ) {f} : Low t f → Low t (fun x => a * f x)

structure Cert [Fintype B] [DecidableEq B] (t : ℕ) (N : Finset B → Prop)
    (η w : Finset B → ℝ) : Prop where
  support : ∀ x, ¬ N x → w x = 0
  mass : ∑ x, w x = 1
  variation : ∑ x, |w x| ≤ 13 / 10
  agree : ∀ s : Finset B, s.card ≤ t → expVal η (mono s) = expVal w (mono s)

end Oracle
