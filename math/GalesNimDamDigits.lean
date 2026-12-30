module
public import GalesNimDamTrace
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace GalesNim.Threshold.Dam.Work

/-! Read one pair of bits at a time, maintaining the square root of the
prefix and its remainder. The implementation uses only shifts, addition,
comparison and subtraction. Multiplication of two variable operands
occurs in the proof of the invariant, not the update. -/

theorem digits_correct (n x : ℕ) (fit : x < 4^n) :
    let p := rootDigits n x
    p.1^2+p.2=x ∧ p.2≤2*p.1 ∧ p.1<2^n := by
  induction n generalizing x with
  | zero => simp only [pow_zero] at fit; simp [rootDigits,show x=0 by omega]
  | succ n ih =>
    rw [pow_succ] at fit
    obtain ⟨eq,rem,small⟩ := ih (x/4) (by omega)
    rw [rootDigits,pow_succ]
    dsimp only [digit]
    split <;> simp only
    · refine ⟨?_,by omega,by omega⟩
      rw [show (2*(rootDigits n (x/4)).1+1)^2 =
        4*(rootDigits n (x/4)).1^2 + 4*(rootDigits n (x/4)).1 + 1 by ring]
      omega
    · refine ⟨?_,by omega,by omega⟩
      rw [mul_pow]; omega

theorem digit_width (n x : ℕ) (fit : x < 4^n) (b : ℕ) (hb : b < 4) :
    let p := rootDigits n x
    4*p.2+b < 2^(n+3) ∧ 4*p.1+1 < 2^(n+3) := by
  obtain ⟨_,rem,small⟩ := digits_correct n x fit
  rw [pow_add];dsimp only;omega

def stairIndex (L A : ℕ) := ((rootDigits (L+2) (8*A+1)).1-1)/2

theorem stairIndex_correct {A L : ℕ} (fit : A < 2^L) : Tri A (stairIndex L A) := by
  have pow : 2^L ≤ 4^L := Nat.pow_le_pow_left (by decide) _
  have v : 8*A+1 < 4^(L+2) := by rw [pow_add];omega
  obtain ⟨eq,rem,_⟩ := digits_correct _ _ v
  unfold stairIndex Tri
  generalize rootDigits (L+2) (8*A+1) = p at *
  have pos : 1≤p.1 := by
    by_contra! bad
    have z : p.1=0 := by omega
    rw [z] at eq; norm_num at eq;omega
  have lo : 2*((p.1-1)/2)+1 ≤ p.1 := by omega
  have hi : p.1+1 ≤ 2*((p.1-1)/2)+3 := by omega
  constructor
  · nlinarith [Nat.mul_le_mul lo lo]
  · nlinarith [Nat.mul_le_mul hi hi]

def repeatIndex (L A k : ℕ) := min k (stairIndex L (A-k)+1)

theorem repeatIndex_correct {A L : ℕ} (k : ℕ) (fit : A < 2^L) :
    TriK A k (repeatIndex L A k) := by
  obtain ⟨lo,hi⟩ := stairIndex_correct (show A-k < 2^L by omega)
  let d := stairIndex L (A-k)
  have eq : repeatIndex L A k = min k (d+1) := rfl
  rw [eq]
  refine ⟨min_le_left _ _,?_,?_⟩
  · have u : min k (d+1) - 1 ≤ d := by omega
    exact (Nat.mul_le_mul (min_le_right _ _) u).trans (by rw [Nat.mul_comm]; exact lo)
  · rcases le_total k (d+1) with small|big
    · exact .inl (min_eq_left small)
    · rw [min_eq_right big]
      exact .inr hi

/-- At most c linear passes of at most n+3 bits per digit. This
convention charges a shift or subtraction at its operand width. -/
def digitCharge (c n : ℕ) := ∑ i ∈ Finset.range n, c*(i+3)

theorem quadratic_setup (c L : ℕ) (pos : 1≤L) : digitCharge c (L+2) ≤ 15*c*L^2 := by
  have u := Finset.sum_le_card_nsmul (Finset.range (L+2)) (fun i => c*(i+3)) (c*(5*L))
    (fun i hi => Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hi; omega))
  rw [Finset.card_range,Nat.nsmul_eq_mul] at u
  refine u.trans ((Nat.mul_le_mul_right _ (by omega : L+2≤3*L)).trans ?_)
  exact le_of_eq (by ring)

/-- A grouped list of parts fits the same bit budget after summation. -/
theorem sum_bit_fit (X : List ℕ) : X.sum < 2^(X.map Nat.size).sum := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.sum_cons,List.map_cons,pow_add]
    have h := Nat.lt_size_self a
    have le := Nat.mul_le_mul (show a+1 ≤ 2^a.size from h)
      (show X.sum+1 ≤ 2^(X.map Nat.size).sum from ih)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,one_mul] at le
    omega

def cutoffFromBits (X : List ℕ) (L Q : ℕ) (tighten : Bool) :=
  if tighten then Star X.sum X.length Q (repeatIndex L X.sum X.length)
  else B X.sum X.length Q (stairIndex L X.sum)

/-- Both arithmetic policies, with computed parameters, including the
bit estimate on compressed handles. L counts the whole input. -/
theorem computed_cap {X : List ℕ} {L Q r m u : ℕ} (tighten : Bool)
    (bits : (X.map Nat.size).sum ≤ L)
    (vx : Valid X) (sx : X.Pairwise (· ≥ ·)) (pos : 0<Q) (size : X.length+m+u=r+Q) :
    let C := cutoffFromBits X L Q tighten
    let z := capBoard X r m Q C
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧
    z.entries ≤ (C+Q+2)*Q*N ∧ z.peak ≤ 2*Q*N ∧ Charged X Q (capLog X r m Q C) z := by
  have fit := (sum_bit_fit X).trans_le (Nat.pow_le_pow_right (by decide : 0<2) bits)
  have td := stairIndex_correct fit
  have tj := repeatIndex_correct X.length fit
  have ka := List.length_le_sum_of_one_le X vx
  have ge : Star X.sum X.length Q (repeatIndex L X.sum X.length) ≤
      cutoffFromBits X L Q tighten := by
    unfold cutoffFromBits
    split
    · exact le_rfl
    · exact star_le td tj ka
  have small : cutoffFromBits X L Q tighten ≤ 3*X.sum+2*Q := by
    unfold cutoffFromBits
    split
    · exact star_small ka _ _
    · exact B_small ka _ _
  have z := cap_correct vx sx td tj ge pos size
  exact ⟨z.1,z.2.2.1,z.2.2.2,(cap_charges vx sx td tj ge small pos size).2⟩

#print axioms sum_bit_fit
#print axioms computed_cap
#print axioms digits_correct
#print axioms digit_width
#print axioms stairIndex_correct
#print axioms repeatIndex_correct
#print axioms quadratic_setup
end GalesNim.Threshold.Dam.Work
