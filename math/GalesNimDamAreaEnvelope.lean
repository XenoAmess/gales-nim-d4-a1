module
public import GalesNimDamRootArea
import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace GalesNim.Threshold.Dam

variable {A C d : Nat}

/-- Fixed horizon, exact area. -/
def FixedAreaLaw (A d C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → X.sum = A → r < X.length+m+u →
    X.length+m+u-r+d+C ≤ min (X.length+m) r →
    Obs d r X m u (r+2) X (m+2) u

/-- Restriction to boards with at most r hard heaps. -/
def InsideAreaLaw (A C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → X.sum ≤ A → r < X.length+m+u →
    X.length+m ≤ r → X.length+m+u-r+C ≤ X.length+m →
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u)

theorem fixed_area_lower (hd : 0<d) (law : FixedAreaLaw A d C) : A≤C+1 := by
  by_contra small
  have mass : (List.replicate A 1).sum = A := by
    rw [List.sum_const_nat, Nat.mul_one]
  exact area_counter A d hd (law (by simp [Valid,List.mem_replicate]) mass
    (by rw [List.length_replicate];omega) (by rw [List.length_replicate];omega))

theorem inside_to_root (wide : A≤C+1) (law : InsideAreaLaw A C) :
    ∀ a≤A, RootAreaLaw a C := by
  intro a ha X m u r ok mass live room
  have ka := List.length_le_sum_of_one_le X ok
  refine lift_fringe (A:=a) (k:=X.length) (Q:=X.length+m+u-r)
    (K:=X.length+m+u-r+C) (by omega) ?_ ok le_rfl (by omega) live le_rfl room
  intro Y n v s good len weight run q high low
  exact law good (by omega) run low (by omega)

theorem roots_to_area (wide : A≤C+1) (law : ∀ a≤A, RootAreaLaw a C) :
    AreaLaw A (C:Int) := by
  intro X m u r d ok mass _ live room
  have ka := List.length_le_sum_of_one_le X ok
  refine depth_lift (A:=A) (k:=X.length) (Q:=X.length+m+u-r)
    (K:=X.length+m+u-r+C) (by omega) ?_ ok le_rfl (by omega) le_rfl (by omega)
  intro Y n v good len weight run q high
  exact law Y.sum (by omega) good rfl run (by omega)

private theorem unpad_area (X : List Nat) (r m u d : Nat) (inside : X.length+m≤r) :
    grundy (r+d) (board X m (u+d)) = grundy r (board X m u) := by
  have f : board X m (u+d) = List.replicate d 1 ++ board X m u := by
    simp only [board,←List.append_assoc,←List.replicate_add, Nat.add_comm d u]
  rw [f,grundy_pad_units _ _ _ (by rw [board_hard];omega)]

/-- Spend the excess area in one additional hard heap. Use a string of
twos for the other moves. The terminal comparison has d extra ones, exactly
cancelled by raising the threshold by d, on both sides. -/
theorem fixed_to_inside (hd : 0<d) (law : FixedAreaLaw A d C) :
    InsideAreaLaw A C := by
  intro X m u r ok mass live inside room
  have target : grundy (r+d) (board X m (u+d)) =
      grundy (r+2+d) (board X (m+2) (u+d)) →
      grundy r (board X m u) = grundy (r+2) (board X (m+2) u) := by
    rw [unpad_area X r m u d inside,unpad_area X (r+2) (m+2) u d (by omega)]
    exact id
  apply target
  by_cases full : X.sum=A
  · have o := law (m:=m+d) (r:=r+d) (u:=u) ok full (by omega) (by omega)
    have e := (o.twos (by omega) (by omega)).2
    rw [show r+d+2=r+2+d by omega,show m+d-d=m by omega,
      show m+d+2-d=m+2 by omega] at e
    exact e
  let t := A-X.sum
  have pos : 0<t := by unfold t;omega
  have more : Valid (t::X) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact pos
    exact ok _ h
  have o := law (m:=m+d-1) (r:=r+d) (u:=u) more
    (by rw [List.sum_cons];unfold t;omega) (by rw [List.length_cons];omega)
    (by rw [List.length_cons];omega)
  have step : Legal (r+d) (t::X) (m+d-1) u (t+2) 1 := by
    simp [Legal]
    omega
  have o' : Obs (d-1) (r+d) X (m+d-1) (u+1) (r+d+2) X (m+d-1+2) (u+1) := by
    conv at o => arg 1; rw [show d=d-1+1 by omega]
    have f := (o.2 (t+2) 1).2 step
    simpa [playX,playM,playU,nextX,show ¬t+2≤2 by omega,show t≠0 by omega] using f
  have e := (o'.twos (by omega) (by omega)).2
  rw [show r+d+2=r+2+d by omega,show m+d-1-(d-1)=m by omega,
    show m+d-1+2-(d-1)=m+2 by omega,show u+1+(d-1)=u+d by omega] at e
  exact e

theorem fixed_area_iff_roots (hd : 0<d) :
    FixedAreaLaw A d C ↔ A≤C+1 ∧ ∀ a≤A, RootAreaLaw a C := by
  constructor
  · intro law
    have wide := fixed_area_lower hd law
    exact ⟨wide,inside_to_root wide (fixed_to_inside hd law)⟩
  · rintro ⟨wide,root⟩ X m u r ok mass live room
    exact roots_to_area wide root ok mass hd live (by omega)

theorem area_iff_roots :
    AreaLaw A (C:Int) ↔ A≤C+1 ∧ ∀ a≤A, RootAreaLaw a C := by
  constructor
  · intro law
    apply (fixed_area_iff_roots (d:=1) (by decide)).mp
    intro X m u r ok mass live room
    exact law ok mass (by decide) live (by omega)
  · exact fun h => roots_to_area h.1 h.2

#print axioms fixed_area_iff_roots
#print axioms area_iff_roots
end GalesNim.Threshold.Dam
