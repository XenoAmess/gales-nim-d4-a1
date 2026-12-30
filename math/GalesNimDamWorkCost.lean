module
public import GalesNimDamWork
public import GalesNimDamWorkReads
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

@[expose] public section
namespace GalesNim.Threshold.Dam.Work
open Finset

/-!
Word-RAM charge model. Costs are in constant-size blocks of word operations.
A dictionary operation, including copying and sorting a key of length at
most k, is charged (k+1) * search N blocks. A successor read with marking
costs two blocks, and each probe of the mex scratch array costs one. Charge
two additional blocks per cell to store the value and compare for a jump.
These conventions are assumptions about data structures, not a machine-code
verification of any C++ implementation.
-/

variable {X Y : List Nat} {k A Q N C : Nat}

def search (N : Nat) := (2*N).log2 + 1

/-- One base dictionary record and a record for each changed shape,
charging separately for a replacement and a deletion. -/
def records (Y : List Nat) : Nat :=
  1 + (∑ i ∈ Y.toFinset, i) + Y.toFinset.card

def layoutWords (X : List Nat) : Nat :=
  ∑ Y ∈ shapes X X.length, (Y.length + records Y)

def setup (X : List Nat) : Nat :=
  let N := (shapes X X.length).card
  ∑ Y ∈ shapes X X.length, records Y * ((X.length+1) * search N)

private theorem fits_area (h : fits Y X) : Y.sum ≤ X.sum := by
  induction Y generalizing X with
  | nil => simp
  | cons y ys ih =>
    cases X with
    | nil => contradiction
    | cons x xs =>
      rw [fits] at h
      simp only [List.sum_cons]
      exact Nat.add_le_add h.1 (ih h.2)

private theorem distinct_small (valid : Valid Y) (area : Y.sum ≤ A) :
    Y.length ≤ A ∧ (∑ y ∈ Y.toFinset, y) ≤ A ∧ Y.toFinset.card ≤ A := by
  have len : Y.length ≤ Y.sum := by
    clear area
    induction Y with
    | nil => simp
    | cons y ys ih =>
      have h := valid y (by simp)
      have rest := ih (fun i mem => valid i (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons,List.sum_cons]
      omega
  have := excess_distinct valid
  have := Y.toFinset_card_le
  omega

theorem record_bound (h : Y ∈ shapes X X.length) :
    Y.length + records Y ≤ 3 * (X.sum+1) ∧ records Y ≤ 2 * (X.sum+1) := by
  obtain ⟨⟨valid,fit⟩,_⟩ := mem_shapes.mp h
  have := distinct_small valid (fits_area fit)
  unfold records
  omega

theorem layout_bound (X : List Nat) :
    layoutWords X ≤ (shapes X X.length).card * (3*(X.sum+1)) := by
  simpa [layoutWords] using sum_le_card_nsmul (shapes X X.length) (fun Y => Y.length+records Y)
    (3*(X.sum+1)) (fun _ h => (record_bound h).1)

theorem setup_bound (X : List Nat) :
    let N := (shapes X X.length).card
    setup X ≤ 2*N*(X.sum+1)*(X.length+1)*search N := by
  let N := (shapes X X.length).card
  let f (Y : List Nat) := records Y * ((X.length+1)*search N)
  have bd := sum_le_card_nsmul (shapes X X.length) f
    (2*(X.sum+1)*((X.length+1)*search N))
    (fun _ h => Nat.mul_le_mul_right _ (record_bound h).2)
  change setup X ≤ 2*N*(X.sum+1)*(X.length+1)*search N
  refine bd.trans ?_
  rw [Nat.nsmul_eq_mul]
  change N * _ ≤ _
  exact le_of_eq (by ring)

/-- The trace indexes every evaluated live cell, counting any reevaluation.
An arbitrary ordering is allowed and no savings from duplicate keys are assumed. -/
structure Cell where
  Y : List Nat
  m : Nat
  u : Nat
  r : Nat

def Eligible (X : List Nat) (z : Cell) : Prop :=
  Valid z.Y ∧ fits z.Y X ∧ z.r < z.Y.length+z.m+z.u

noncomputable def charge (z : Cell) : Nat :=
  2*(reads z.r (board z.Y z.m z.u)).card +
  (grundy z.r (board z.Y z.m z.u)+1) + 2

theorem charge_bound {z : Cell} (ok : Eligible X z) :
    charge z ≤ 12*(X.sum+1) := by
  obtain ⟨valid,fit,live⟩ := ok
  have area := fits_area fit
  have small := distinct_small valid area
  have rd := read_bound valid area live
  have bound := menu_card z.r z.m z.u valid
  have g := grundy_at_live (r:=z.r) (xs:=board z.Y z.m z.u)
    (by rw [board_positive]; omega)
  have mexico := mex_le_card (optionValues z.r (board z.Y z.m z.u))
  unfold charge
  omega

def timeLimit (N A k Q : Nat) := 48*N*(A+1)*((k+1)*search N + Q*(A+1+Q))

noncomputable def totalTime (X : List Nat) (trace : Nat → Cell) (V : Nat) :=
  setup X + ∑ i ∈ range V, charge (trace i)

/-- Sum the per-record, per-operation and per-cell charges including all
preprocessing. V can be the entry count from either capSolve_spec or
jumpSolve_spec. -/
theorem time_bound {V : Nat} (trace : Nat → Cell)
    (ok : ∀ i < V, Eligible X (trace i))
    (visits : V ≤ (C+Q+4)*Q*(shapes X X.length).card)
    (cut : C ≤ 3*X.sum+2*Q) :
    totalTime X trace V ≤ timeLimit (shapes X X.length).card X.sum X.length Q := by
  let N := (shapes X X.length).card
  have steps : (∑ i ∈ range V, charge (trace i)) ≤ V*(12*(X.sum+1)) := by
    simpa using sum_le_card_nsmul (range V) (fun i => charge (trace i))
      (12*(X.sum+1)) (fun i h => charge_bound (ok i (mem_range.mp h)))
  have cells : V ≤ 4*(X.sum+1+Q)*Q*N :=
    visits.trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_right Q (by omega)))
  have eval := steps.trans (Nat.mul_le_mul_right _ cells)
  have pre := setup_bound X
  have h : 2*N*(X.sum+1)*(X.length+1)*search N ≤ 48*N*(X.sum+1)*(X.length+1)*search N :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  unfold totalTime
  refine (Nat.add_le_add (pre.trans h) eval).trans ?_
  unfold timeLimit
  change _ ≤ 48*N*(X.sum+1)*((X.length+1)*search N + Q*(X.sum+1+Q))
  exact le_of_eq (by ring)

/-- Two value slots per active label, the layout, and a mex scratch array.
The scratch array indexes values from zero through 3A+3. -/
def totalWords (X : List Nat) (peak : Nat) := layoutWords X + peak + (3*X.sum+4)

theorem shapes_pos (X : List Nat) : 0 < (shapes X X.length).card := by
  apply card_pos.mpr
  exact ⟨[],mem_shapes.mpr ⟨⟨by simp [Valid],by simp [fits]⟩,by simp,by simp⟩⟩

theorem space_bound (X : List Nat) {peak : Nat}
    (le : peak ≤ 2*Q*(shapes X X.length).card) :
    totalWords X peak ≤ 7*(shapes X X.length).card*(X.sum+1+Q) := by
  let N := (shapes X X.length).card
  have small : 3*X.sum+4 ≤ 4*N*(X.sum+1) := by
    have n : 0<N := shapes_pos X
    have := Nat.mul_le_mul_right (X.sum+1) (show 4 ≤ 4*N by omega)
    omega
  unfold totalWords
  refine (Nat.add_le_add (Nat.add_le_add (layout_bound X) le) small).trans ?_
  change N * _ + 2*Q*N + 4*N*(X.sum+1) ≤ 7*N*(X.sum+1+Q)
  calc
    _ ≤ _ + 5*Q*N := Nat.le_add_right _ _
    _ = _ := by ring

theorem B_small (kA : k ≤ A) (Q D : Nat) : B A k Q D ≤ 3*A+2*Q := by
  unfold B
  omega

theorem star_small (kA : k ≤ A) (Q j : Nat) : Star A k Q j ≤ 3*A+2*Q := by
  unfold Star
  omega


/-- A sufficient working precision for reduced-size table addresses and
operation counts. Its growth is logarithmic in 2N(A+1+Q). -/
def workingBits (N A Q : Nat) :=
  8 + ((N*(A+1+Q)).log2+1)*3

theorem working_bits_suffice (pn : 0<N) (ka : k ≤ A) (Q : Nat) :
    let limit := 2 ^ workingBits N A Q
    timeLimit N A k Q < limit ∧ 7*N*(A+1+Q) < limit ∧ 3*A+2*Q+Q+4 < limit := by
  let S := N*(A+1+Q)
  have low : A+1+Q ≤ S := Nat.le_mul_of_pos_left _ pn
  have nle : N ≤ S := Nat.le_mul_of_pos_right _ (by omega)
  have ps : 0<S := by omega
  have levels : search N ≤ 3*S := by
    unfold search
    have := Nat.log2_le_self (2*N)
    omega
  have height : (k+1)*search N + Q*(A+1+Q) ≤ 4*S^2 := by
    have a := Nat.mul_le_mul (show k+1 ≤ S by omega) levels
    have b := Nat.mul_le_mul (show Q ≤ S by omega) low
    refine (Nat.add_le_add a b).trans ?_
    exact le_of_eq (by ring)
  have pre : 48*N*(A+1) ≤ 48*S := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left N (by omega))
  have t : timeLimit N A k Q ≤ 192*S^3 := by
    refine (Nat.mul_le_mul pre height).trans ?_
    exact le_of_eq (by ring)
  have box : 192*S^3 < 2 ^ workingBits N A Q := by
    unfold workingBits
    rw [Nat.pow_add,Nat.pow_mul]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
        (Nat.lt_log2_self (n:=S)) (by decide : 3≠0)) (by decide : 0<192))
      (Nat.mul_le_mul_right _ (by decide : 192 ≤ 2^8))
  have s3 : S ≤ S^3 := by simpa using Nat.pow_le_pow_right ps (by decide : 1≤3)
  have mem : 7*N*(A+1+Q) = 7*S := by rw [Nat.mul_assoc]
  dsimp only
  omega

/-- Digit operations to normalize the grouped input are charged L^2 blocks.
A RAM operation thereafter is charged the square of the working precision.
This model applies to the arithmetic compression before enumeration. -/
noncomputable def bitCharges (X : List Nat) (trace : Nat → Cell) (V Q L : Nat) :=
  L^2 + totalTime X trace V * (workingBits (shapes X X.length).card X.sum Q)^2

theorem bit_bound {V : Nat} (trace : Nat → Cell) (L : Nat)
    (ok : ∀ i < V, Eligible X (trace i))
    (visits : V ≤ (C+Q+4)*Q*(shapes X X.length).card)
    (cut : C ≤ 3*X.sum+2*Q) :
    let N := (shapes X X.length).card
    bitCharges X trace V Q L ≤ L^2 + timeLimit N X.sum X.length Q * (workingBits N X.sum Q)^2 :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (time_bound trace ok visits cut)) _

#print axioms record_bound
#print axioms layout_bound
#print axioms setup_bound
#print axioms charge_bound
#print axioms time_bound
#print axioms space_bound
#print axioms B_small
#print axioms star_small
#print axioms working_bits_suffice
#print axioms bit_bound
end GalesNim.Threshold.Dam.Work
