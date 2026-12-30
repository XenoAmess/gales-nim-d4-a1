module
public import GalesNimDamCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

/-! Exact logical value slots. No claim about allocator overhead. -/

theorem fits_length {Y X : List Nat} (ok : fits Y X) : Y.length ≤ X.length := by
  induction Y generalizing X with
  | nil => exact Nat.zero_le _
  | cons y Y ih =>
    cases X with
    | nil => exact False.elim ok
    | cons x X =>
      have v : y ≤ x ∧ fits Y X := ok
      exact Nat.succ_le_succ (ih v.2)

def diagrams (X : List Nat) := shapes X X.length

theorem empty_mem_diagrams (X : List Nat) : [] ∈ diagrams X := by
  rw [diagrams,mem_shapes]
  simp [Valid,fits]

theorem shapes_filter (X : List Nat) (h : Nat) :
    shapes X h = (diagrams X).filter (fun Y => Y.length ≤ h) := by
  ext Y
  simp only [diagrams,mem_filter,mem_shapes]
  constructor
  · rintro ⟨ok,s,l⟩
    exact ⟨⟨ok,s,fits_length ok.2⟩,l⟩
  · rintro ⟨⟨ok,s,_⟩,l⟩
    exact ⟨ok,s,l⟩

theorem shapes_full {X : List Nat} {h : Nat} (hi : X.length ≤ h) :
    shapes X h = diagrams X := by
  rw [shapes_filter,filter_eq_self]
  intro Y mem
  exact ((mem_shapes.mp mem).2.2).trans hi

theorem width_le (X : List Nat) (r Q h : Nat) :
    width X r Q h ≤ (diagrams X).card * Q := by
  rw [width,shapes_filter]
  exact Nat.mul_le_mul (card_le_card (filter_subset _ _)) (Nat.sub_le _ _)

theorem pair_le (X : List Nat) (r Q h : Nat) :
    (pairPages X r Q h).card ≤ 2 * ((diagrams X).card * Q) := by
  rw [pair_card]
  have one := width_le X r Q h
  have two := width_le X r Q (h-1)
  split <;> omega

theorem width_full {X : List Nat} {r h : Nat} (Q : Nat)
    (lo : X.length ≤ h) (hi : h ≤ r) :
    width X r Q h = (diagrams X).card * Q := by
  rw [width,shapes_full lo,Nat.sub_eq_zero_of_le hi]
  rfl

/-- When the rectangle contains two consecutive layers, the upper
bound on adjacent storage is attained. -/
theorem peak_full {X : List Nat} {r H : Nat} (Q : Nat)
    (enough : X.length+1 ≤ min H r) :
    (range (H+1)).sup (fun h => (pairPages X r Q h).card) =
    2 * ((diagrams X).card * Q) := by
  apply le_antisymm
  · exact Finset.sup_le (fun h _ => pair_le _ _ _ _)
  · let h := X.length+1
    have l : h ≤ H := by unfold h; omega
    have e : (pairPages X r Q h).card = 2 * ((diagrams X).card * Q) := by
      unfold h
      rw [pair_card,ite_eq_right (by omega),width_full Q (by omega) (by omega),
        width_full Q (by omega) (by omega),two_mul]
    rw [← e]
    exact le_sup (f := fun i => (pairPages X r Q i).card)
      (mem_range.mpr (Nat.lt_succ_of_le l))

theorem total_shapes (X : List Nat) (H : Nat) :
    (∑ h ∈ range (H+1), (shapes X h).card) =
      ∑ Y ∈ diagrams X, (H+1 - Y.length) := by
  simp_rw [shapes_filter,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [← card_filter]
  have e : (range (H+1)).filter (fun i => Y.length ≤ i) = Icc Y.length H := by
    ext i
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [e,Nat.card_Icc]

/-- If the full range is rectangular in the surplus coordinate, each
subdiagram occurs with Q choices in every layer that admits it. -/
theorem rectangular_count {H r : Nat} (le : H ≤ r) (X : List Nat) (Q : Nat) :
    (table X r H Q).card = (∑ Y ∈ diagrams X, (H+1-Y.length)) * Q := by
  rw [table_card,← total_shapes,sum_mul]
  apply sum_congr rfl
  intro h mem
  have hi := mem_range.mp mem
  rw [Nat.sub_eq_zero_of_le (show h ≤ r by omega)]
  rfl

/-- Exact numerator of the full-to-rolling storage ratio at H=r,
without truncated subtraction or division. -/
theorem full_cost {X : List Nat} {H : Nat} (Q : Nat) (room : X.length ≤ H) :
    (table X H H Q).card + (∑ Y ∈ diagrams X, Y.length) * Q =
    ((diagrams X).card * (H+1)) * Q := by
  rw [rectangular_count le_rfl,← Nat.add_mul,← sum_add_distrib]
  have e : (∑ Y ∈ diagrams X, (H+1-Y.length+Y.length)) =
      ∑ _Y ∈ diagrams X, (H+1) := by
    apply sum_congr rfl
    intro Y mem
    have le := (mem_shapes.mp mem).2.2
    omega
  rw [e,sum_const,nsmul_eq_mul]
  simp

theorem slots_ratio {X : List Nat} {H Q : Nat}
    (room : X.length+1 ≤ H) (live : 0 < Q) :
    ((table X H H Q).card : ℚ) /
        ((range (H+1)).sup (fun h => (pairPages X H Q h).card) : Nat) =
      (1 / 2 : ℚ) * ((H : ℚ) + 1 -
        ((∑ Y ∈ diagrams X, Y.length : Nat) : ℚ) / (diagrams X).card) := by
  rw [peak_full Q (show X.length+1 ≤ min H H by omega)]
  have base := full_cost (X := X) (H := H) Q (by omega)
  have hx : 0 < (diagrams X).card := Finset.card_pos.mpr ⟨[],empty_mem_diagrams X⟩
  have nh : ((diagrams X).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have nq : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr live.ne'
  have e := congrArg (Nat.cast : Nat → ℚ) base
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at e
  rw [eq_sub_of_add_eq e]
  push_cast
  field_simp

#print axioms shapes_filter
#print axioms width_le
#print axioms pair_le
#print axioms peak_full
#print axioms rectangular_count
#print axioms full_cost
#print axioms slots_ratio

end GalesNim.Threshold.Dam
