import Oracle.Verifier

/-! Three disjoint Boolean tables with a separate register of D auxiliary bits. -/
namespace Oracle.Neg
open Finset Oracle.Haar
noncomputable section

abbrev Bits (D : ℕ) (T : Type) := (Fin 3 × T) ⊕ Fin D

theorem bits_card (D : ℕ) (T : Type) [Fintype T] :
    Fintype.card (Bits D T) = 3 * Fintype.card T + D := by
  simp only [Bits, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

section Tables
variable {D : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def getTable (i : Fin 3) (x : Finset (Bits D T)) : Finset T :=
  univ.filter fun t => Sum.inl (i,t) ∈ x

@[simp] theorem mem_getTable (i : Fin 3) (x : Finset (Bits D T)) (t : T) :
    t ∈ getTable i x ↔ Sum.inl (i,t) ∈ x := by
  simp [getTable]

private def putTable (D : ℕ) (i : Fin 3) (s : Finset T) : Finset (Bits D T) :=
  s.image fun t => Sum.inl (i,t)

private theorem get_put (i : Fin 3) (s : Finset T) :
    getTable i (putTable D i s) = s := by
  ext t
  simp [putTable]

def bitSlot : Bits D T → Slot
  | .inl (i,_) => if i = 0 then .first else if i = 1 then .second else .third
  | .inr _ => .aux

omit [Fintype T] in
theorem bitSlot_aux (x : Finset (Bits D T)) :
    (part bitSlot x .aux).card = (univ.filter fun i : Fin D => Sum.inr i ∈ x).card := by
  have he : part bitSlot x .aux =
      (univ.filter fun i : Fin D => Sum.inr i ∈ x).map Function.Embedding.inr := by
    ext b
    rcases b with ⟨i,t⟩ | j
    · simp [part, bitSlot]
      split_ifs <;> simp
    · simp [part, bitSlot]
  rw [he, card_map]

end Tables

variable (D : ℕ) {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace (Finset (Bits D T))]
  (code : G D → Finset T) (hc : ∀ s, MeasurableSet (code ⁻¹' {s}))

include hc in
private theorem put_meas (i : Fin 3) : Measurable (putTable D i ∘ code) := by
  intro s _
  change MeasurableSet (code ⁻¹' (putTable D i ⁻¹' s))
  rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => hc y

/-- Store each code in the designated copy of T and set all auxiliary bits. -/
def layout : Encoding (G D) (Bits D T) where
  d := bitSlot
  first := putTable D 0 ∘ code
  second := putTable D 1 ∘ code
  third := putTable D 2 ∘ code
  aux := part bitSlot univ .aux
  m1 := put_meas D code hc 0
  m2 := put_meas D code hc 1
  m3 := put_meas D code hc 2

theorem layout_size : (part (layout D code hc).d univ .aux).card = D := by
  have h : part (layout D code hc).d univ .aux =
      (univ : Finset (Fin D)).map Function.Embedding.inr := by
    ext b
    rcases b with ⟨i,t⟩ | j
    · simp [part, layout, bitSlot]
      split_ifs <;> simp
    · simp [part, layout, bitSlot]
  rw [h, card_map, card_univ, Fintype.card_fin]

theorem layout_full : part (layout D code hc).d (layout D code hc).aux .aux =
    part (layout D code hc).d univ .aux := by
  ext b
  simp [part, layout]

theorem getTable_part_first (u : Finset (Bits D T)) :
    getTable 0 (part (layout D code hc).d u .first) = getTable 0 u := by
  ext t
  simp [part, layout, bitSlot]

theorem getTable_part_second (u : Finset (Bits D T)) :
    getTable 1 (part (layout D code hc).d u .second) = getTable 1 u := by
  ext t
  simp [part, layout, bitSlot]

theorem getTable_part_third (u : Finset (Bits D T)) :
    getTable 2 (part (layout D code hc).d u .third) = getTable 2 u := by
  ext t
  simp [part, layout, bitSlot]

theorem get_first (x : G D) :
    getTable 0 (part (layout D code hc).d ((layout D code hc).first x) .first) = code x := by
  rw [getTable_part_first]
  exact get_put 0 (code x)

theorem get_second (x : G D) :
    getTable 1 (part (layout D code hc).d ((layout D code hc).second x) .second) = code x := by
  rw [getTable_part_second]
  exact get_put 1 (code x)

theorem get_third (x : G D) :
    getTable 2 (part (layout D code hc).d ((layout D code hc).third x) .third) = code x := by
  rw [getTable_part_third]
  exact get_put 2 (code x)

end
end Oracle.Neg
