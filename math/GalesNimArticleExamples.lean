module
public import GalesNimDamCountRatio
public import GalesNimDamRootArea
public import GalesNimDamStairs
public import GalesNimThresholdSectionBoundary
public import GalesNimSharpRank

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

/-- Exact parity formula at surplus one, including c above the tabulated range. -/
theorem xor_triple (m n c : ℕ) :
    RootArea.actual 1 m n c = 1 + (m%2 ^^^ (2*(n%2)) ^^^ (3*(c%2))) := by
  have copies (i k : ℕ) : heapXor (List.replicate k i) = i*(k%2) := by
    induction k with
    | zero => simp [heapXor]
    | succ k ih =>
      rw [List.replicate_succ,heapXor,ih]
      by_cases a : k%2=0
      · rw [a,show (k+1)%2=1 by omega]; simp
      · rw [show k%2=1 by omega,show (k+1)%2=0 by omega]; simp
  have cat (X Y : List ℕ) : heapXor (X++Y) = heapXor X ^^^ heapXor Y := by
    induction X with
    | nil => simp [heapXor]
    | cons x X ih => rw [List.cons_append,heapXor,heapXor,ih,Nat.xor_assoc]
  unfold RootArea.actual
  rw [grundy_last_deletion _ _ (by rw [board_positive,RootArea.size]; omega)]
  simp [shiftHeaps,board,RootArea.shape,List.map_replicate,heapXor,cat,copies,Nat.xor_assoc]

private theorem firstSum_eq (f : ℕ → ℕ) (n : ℕ) :
    firstSum f n = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [firstSum]
  | succ n ih =>
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [eq,sum_insert (by simp),firstSum,ih,Nat.add_comm]

/-- Recursive weighted count of subdiagrams with bounded parts. -/
def enumerateWeight : List ℕ → ℕ → (ℕ → ℕ) → ℕ
  | [], _, w => w 0
  | x::X, b, w => w 0 + firstSum (fun i => enumerateWeight X i (fun l => w (l+1))) (min x b)

def family (X : List ℕ) (b : ℕ) := (diagrams X).filter fun Y => ∀ y ∈ Y, y ≤ b

private theorem family_cons (i x b : ℕ) (Y X : List ℕ) :
    i::Y ∈ family (x::X) b ↔ i ∈ Icc 1 (min x b) ∧ Y ∈ family X i := by
  simp only [family,mem_filter,diagrams,mem_shapes,List.length_cons,Nat.succ_le_succ_iff,
    Valid, List.forall_mem_cons, fits, List.pairwise_cons, ge_iff_le,mem_Icc,le_min_iff]
  constructor
  · rintro ⟨⟨⟨⟨pi,vy⟩,ix,f⟩,⟨iy,sy⟩,len⟩,ib,_⟩
    exact ⟨⟨pi,ix,ib⟩,⟨⟨vy,f⟩,sy,len⟩,iy⟩
  · rintro ⟨⟨pi,ix,ib⟩,⟨⟨vy,f⟩,sy,len⟩,iy⟩
    exact ⟨⟨⟨⟨pi,vy⟩,ix,f⟩,⟨iy,sy⟩,len⟩,ib,fun y hy => (iy y hy).trans ib⟩

theorem enumerate_correct (X : List ℕ) (b : ℕ) (w : ℕ → ℕ) :
    enumerateWeight X b w = ∑ Y ∈ family X b, w Y.length := by
  induction X generalizing b w with
  | nil =>
    have e : family [] b = {[]} := by
      ext Y
      simp only [family,mem_filter,diagrams,mem_shapes,List.length_nil,mem_singleton]
      constructor
      · intro a
        exact List.length_eq_zero_iff.mp (by omega)
      · rintro rfl
        simp [Valid,fits]
    simp [enumerateWeight,e]
  | cons x X ih =>
    have mem : [] ∈ family (x::X) b := by simp [family,empty_mem_diagrams]
    rw [enumerateWeight,firstSum_eq,←add_sum_erase _ _ mem]
    refine congrArg (w 0 + ·) ?_
    simp_rw [ih]
    rw [sum_sigma' (Icc 1 (min x b)) (family X) (fun _ Y => w (Y.length+1))]
    apply sum_bij (fun p _ => p.1::p.2)
    · intro p hp
      rw [mem_erase,family_cons]
      exact ⟨List.cons_ne_nil _ _,mem_sigma.mp hp⟩
    · intro p _ q _ h
      cases p; cases q; simp at h; simp [h]
    · intro Y hy
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      cases Y with
      | nil => contradiction
      | cons i Y =>
        exact ⟨⟨i,Y⟩,mem_sigma.mpr ((family_cons _ _ _ _ _).mp h),rfl⟩
    · intros; rfl

private theorem bounded_count (x : ℕ) (X : List ℕ) (w : ℕ → ℕ) :
    enumerateWeight (x::X) x w = ∑ Y ∈ diagrams (x::X), w Y.length := by
  rw [enumerate_correct]
  have eq : family (x::X) x = diagrams (x::X) := by
    apply filter_true_of_mem
    intro Y hy
    have h := mem_shapes.mp hy
    cases Y with
    | nil => simp
    | cons y Y =>
      have fit : y ≤ x ∧ fits Y X := h.1.2
      have all := List.pairwise_cons.mp h.2.1
      simp only [List.forall_mem_cons]
      exact ⟨fit.1,fun z hz => (all.1 z hz).trans fit.1⟩
  rw [eq]

private theorem cert (x H Q count weight : ℕ) (X : List ℕ)
    (room : (x::X).length ≤ H)
    (hc : enumerateWeight (x::X) x (fun _ => 1) = count)
    (hw : enumerateWeight (x::X) x (fun i => i) = weight) :
    (diagrams (x::X)).card = count ∧
    (table (x::X) H H Q).card + weight * Q = count * (H+1) * Q := by
  rw [bounded_count] at hc hw
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  refine ⟨hc,?_⟩
  rw [←hc,←hw]
  exact full_cost Q room


/- A small certificate for each reachable suffix and upper bound.
Each prefix sum is extended by one already proved summand. -/
private theorem extendSum {f : ℕ → ℕ} {i s v : ℕ}
    (p : firstSum f i = s) (a : f (i+1) = v) :
    firstSum f (i+1) = s+v := by rw [firstSum,p,a]

private theorem beginSum (X : List ℕ) (w : ℕ → ℕ) :
    firstSum (fun j => enumerateWeight X j w) 0 = 0 := rfl

private theorem closeRow (x : ℕ) (X : List ℕ) (b : ℕ) (w : ℕ → ℕ)
    {i s : ℕ} (t : firstSum (fun j => enumerateWeight X j (fun l => w (l+1))) i = s)
    (h : min x b = i) : enumerateWeight (x::X) b w = w 0+s := by
  rw [enumerateWeight,h,t]

private theorem countRow7 : enumerateWeight [] 1 (fun _ => 1) = 1 := rfl

private theorem countRow6 : enumerateWeight [1] 1 (fun _ => 1) = 2 :=
  closeRow 1 [] 1 (fun _ => 1)
    (extendSum (beginSum [] (fun _ => 1)) countRow7) rfl

private theorem countRow5 : enumerateWeight [2,1] 1 (fun _ => 1) = 3 :=
  closeRow 2 [1] 1 (fun _ => 1)
    (extendSum (beginSum [1] (fun _ => 1)) countRow6) rfl

private theorem countRow4 : enumerateWeight [3,2,1] 1 (fun _ => 1) = 4 :=
  closeRow 3 [2,1] 1 (fun _ => 1)
    (extendSum (beginSum [2,1] (fun _ => 1)) countRow5) rfl

private theorem countRow3 : enumerateWeight [4,3,2,1] 1 (fun _ => 1) = 5 :=
  closeRow 4 [3,2,1] 1 (fun _ => 1)
    (extendSum (beginSum [3,2,1] (fun _ => 1)) countRow4) rfl

private theorem countRow2 : enumerateWeight [5,4,3,2,1] 1 (fun _ => 1) = 6 :=
  closeRow 5 [4,3,2,1] 1 (fun _ => 1)
    (extendSum (beginSum [4,3,2,1] (fun _ => 1)) countRow3) rfl

private theorem countRow12 : enumerateWeight [1] 2 (fun _ => 1) = 2 :=
  closeRow 1 [] 2 (fun _ => 1)
    (extendSum (beginSum [] (fun _ => 1)) countRow7) rfl

private theorem countRow11 : enumerateWeight [2,1] 2 (fun _ => 1) = 5 :=
  closeRow 2 [1] 2 (fun _ => 1)
    (extendSum (extendSum (beginSum [1] (fun _ => 1)) countRow6) countRow12) rfl

private theorem countRow10 : enumerateWeight [3,2,1] 2 (fun _ => 1) = 9 :=
  closeRow 3 [2,1] 2 (fun _ => 1)
    (extendSum (extendSum (beginSum [2,1] (fun _ => 1)) countRow5) countRow11) rfl

private theorem countRow9 : enumerateWeight [4,3,2,1] 2 (fun _ => 1) = 14 :=
  closeRow 4 [3,2,1] 2 (fun _ => 1)
    (extendSum (extendSum (beginSum [3,2,1] (fun _ => 1)) countRow4) countRow10) rfl

private theorem countRow8 : enumerateWeight [5,4,3,2,1] 2 (fun _ => 1) = 20 :=
  closeRow 5 [4,3,2,1] 2 (fun _ => 1)
    (extendSum (extendSum (beginSum [4,3,2,1] (fun _ => 1)) countRow3) countRow9) rfl

private theorem countRow16 : enumerateWeight [2,1] 3 (fun _ => 1) = 5 :=
  closeRow 2 [1] 3 (fun _ => 1)
    (extendSum (extendSum (beginSum [1] (fun _ => 1)) countRow6) countRow12) rfl

private theorem countRow15 : enumerateWeight [3,2,1] 3 (fun _ => 1) = 14 :=
  closeRow 3 [2,1] 3 (fun _ => 1)
    (extendSum (extendSum (extendSum (beginSum [2,1] (fun _ => 1)) countRow5) countRow11) countRow16) rfl

private theorem countRow14 : enumerateWeight [4,3,2,1] 3 (fun _ => 1) = 28 :=
  closeRow 4 [3,2,1] 3 (fun _ => 1)
    (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun _ => 1)) countRow4) countRow10) countRow15) rfl

private theorem countRow13 : enumerateWeight [5,4,3,2,1] 3 (fun _ => 1) = 48 :=
  closeRow 5 [4,3,2,1] 3 (fun _ => 1)
    (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun _ => 1)) countRow3) countRow9) countRow14) rfl

private theorem countRow19 : enumerateWeight [3,2,1] 4 (fun _ => 1) = 14 :=
  closeRow 3 [2,1] 4 (fun _ => 1)
    (extendSum (extendSum (extendSum (beginSum [2,1] (fun _ => 1)) countRow5) countRow11) countRow16) rfl

private theorem countRow18 : enumerateWeight [4,3,2,1] 4 (fun _ => 1) = 42 :=
  closeRow 4 [3,2,1] 4 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun _ => 1)) countRow4) countRow10) countRow15) countRow19) rfl

private theorem countRow17 : enumerateWeight [5,4,3,2,1] 4 (fun _ => 1) = 90 :=
  closeRow 5 [4,3,2,1] 4 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun _ => 1)) countRow3) countRow9) countRow14) countRow18) rfl

private theorem countRow21 : enumerateWeight [4,3,2,1] 5 (fun _ => 1) = 42 :=
  closeRow 4 [3,2,1] 5 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun _ => 1)) countRow4) countRow10) countRow15) countRow19) rfl

private theorem countRow20 : enumerateWeight [5,4,3,2,1] 5 (fun _ => 1) = 132 :=
  closeRow 5 [4,3,2,1] 5 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun _ => 1)) countRow3) countRow9) countRow14) countRow18) countRow21) rfl

private theorem countRow22 : enumerateWeight [5,4,3,2,1] 6 (fun _ => 1) = 132 :=
  closeRow 5 [4,3,2,1] 6 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun _ => 1)) countRow3) countRow9) countRow14) countRow18) countRow21) rfl

private theorem countRow1 : enumerateWeight [6,5,4,3,2,1] 6 (fun _ => 1) = 429 :=
  closeRow 6 [5,4,3,2,1] 6 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) countRow8) countRow13) countRow17) countRow20) countRow22) rfl

private theorem countRow29 : enumerateWeight [] 1 (fun i => i+6) = 6 := rfl

private theorem countRow28 : enumerateWeight [1] 1 (fun i => i+5) = 11 :=
  closeRow 1 [] 1 (fun i => i+5)
    (extendSum (beginSum [] (fun i => i+6)) countRow29) rfl

private theorem countRow27 : enumerateWeight [2,1] 1 (fun i => i+4) = 15 :=
  closeRow 2 [1] 1 (fun i => i+4)
    (extendSum (beginSum [1] (fun i => i+5)) countRow28) rfl

private theorem countRow26 : enumerateWeight [3,2,1] 1 (fun i => i+3) = 18 :=
  closeRow 3 [2,1] 1 (fun i => i+3)
    (extendSum (beginSum [2,1] (fun i => i+4)) countRow27) rfl

private theorem countRow25 : enumerateWeight [4,3,2,1] 1 (fun i => i+2) = 20 :=
  closeRow 4 [3,2,1] 1 (fun i => i+2)
    (extendSum (beginSum [3,2,1] (fun i => i+3)) countRow26) rfl

private theorem countRow24 : enumerateWeight [5,4,3,2,1] 1 (fun i => i+1) = 21 :=
  closeRow 5 [4,3,2,1] 1 (fun i => i+1)
    (extendSum (beginSum [4,3,2,1] (fun i => i+2)) countRow25) rfl

private theorem countRow34 : enumerateWeight [1] 2 (fun i => i+5) = 11 :=
  closeRow 1 [] 2 (fun i => i+5)
    (extendSum (beginSum [] (fun i => i+6)) countRow29) rfl

private theorem countRow33 : enumerateWeight [2,1] 2 (fun i => i+4) = 26 :=
  closeRow 2 [1] 2 (fun i => i+4)
    (extendSum (extendSum (beginSum [1] (fun i => i+5)) countRow28) countRow34) rfl

private theorem countRow32 : enumerateWeight [3,2,1] 2 (fun i => i+3) = 44 :=
  closeRow 3 [2,1] 2 (fun i => i+3)
    (extendSum (extendSum (beginSum [2,1] (fun i => i+4)) countRow27) countRow33) rfl

private theorem countRow31 : enumerateWeight [4,3,2,1] 2 (fun i => i+2) = 64 :=
  closeRow 4 [3,2,1] 2 (fun i => i+2)
    (extendSum (extendSum (beginSum [3,2,1] (fun i => i+3)) countRow26) countRow32) rfl

private theorem countRow30 : enumerateWeight [5,4,3,2,1] 2 (fun i => i+1) = 85 :=
  closeRow 5 [4,3,2,1] 2 (fun i => i+1)
    (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+2)) countRow25) countRow31) rfl

private theorem countRow38 : enumerateWeight [2,1] 3 (fun i => i+4) = 26 :=
  closeRow 2 [1] 3 (fun i => i+4)
    (extendSum (extendSum (beginSum [1] (fun i => i+5)) countRow28) countRow34) rfl

private theorem countRow37 : enumerateWeight [3,2,1] 3 (fun i => i+3) = 70 :=
  closeRow 3 [2,1] 3 (fun i => i+3)
    (extendSum (extendSum (extendSum (beginSum [2,1] (fun i => i+4)) countRow27) countRow33) countRow38) rfl

private theorem countRow36 : enumerateWeight [4,3,2,1] 3 (fun i => i+2) = 134 :=
  closeRow 4 [3,2,1] 3 (fun i => i+2)
    (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun i => i+3)) countRow26) countRow32) countRow37) rfl

private theorem countRow35 : enumerateWeight [5,4,3,2,1] 3 (fun i => i+1) = 219 :=
  closeRow 5 [4,3,2,1] 3 (fun i => i+1)
    (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+2)) countRow25) countRow31) countRow36) rfl

private theorem countRow41 : enumerateWeight [3,2,1] 4 (fun i => i+3) = 70 :=
  closeRow 3 [2,1] 4 (fun i => i+3)
    (extendSum (extendSum (extendSum (beginSum [2,1] (fun i => i+4)) countRow27) countRow33) countRow38) rfl

private theorem countRow40 : enumerateWeight [4,3,2,1] 4 (fun i => i+2) = 204 :=
  closeRow 4 [3,2,1] 4 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun i => i+3)) countRow26) countRow32) countRow37) countRow41) rfl

private theorem countRow39 : enumerateWeight [5,4,3,2,1] 4 (fun i => i+1) = 423 :=
  closeRow 5 [4,3,2,1] 4 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+2)) countRow25) countRow31) countRow36) countRow40) rfl

private theorem countRow43 : enumerateWeight [4,3,2,1] 5 (fun i => i+2) = 204 :=
  closeRow 4 [3,2,1] 5 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun i => i+3)) countRow26) countRow32) countRow37) countRow41) rfl

private theorem countRow42 : enumerateWeight [5,4,3,2,1] 5 (fun i => i+1) = 627 :=
  closeRow 5 [4,3,2,1] 5 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+2)) countRow25) countRow31) countRow36) countRow40) countRow43) rfl

private theorem countRow44 : enumerateWeight [5,4,3,2,1] 6 (fun i => i+1) = 627 :=
  closeRow 5 [4,3,2,1] 6 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+2)) countRow25) countRow31) countRow36) countRow40) countRow43) rfl

private theorem countRow23 : enumerateWeight [6,5,4,3,2,1] 6 (fun i => i) = 2002 :=
  closeRow 6 [5,4,3,2,1] 6 (fun i => i)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+1)) countRow24) countRow30) countRow35) countRow39) countRow42) countRow44) rfl

private theorem countRow46 : enumerateWeight [6,5,4,3,2,1] 1 (fun _ => 1) = 7 :=
  closeRow 6 [5,4,3,2,1] 1 (fun _ => 1)
    (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) rfl

private theorem countRow47 : enumerateWeight [6,5,4,3,2,1] 2 (fun _ => 1) = 27 :=
  closeRow 6 [5,4,3,2,1] 2 (fun _ => 1)
    (extendSum (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) countRow8) rfl

private theorem countRow48 : enumerateWeight [6,5,4,3,2,1] 3 (fun _ => 1) = 75 :=
  closeRow 6 [5,4,3,2,1] 3 (fun _ => 1)
    (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) countRow8) countRow13) rfl

private theorem countRow49 : enumerateWeight [6,5,4,3,2,1] 4 (fun _ => 1) = 165 :=
  closeRow 6 [5,4,3,2,1] 4 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) countRow8) countRow13) countRow17) rfl

private theorem countRow50 : enumerateWeight [6,5,4,3,2,1] 5 (fun _ => 1) = 297 :=
  closeRow 6 [5,4,3,2,1] 5 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) countRow8) countRow13) countRow17) countRow20) rfl

private theorem countRow51 : enumerateWeight [6,5,4,3,2,1] 7 (fun _ => 1) = 429 :=
  closeRow 6 [5,4,3,2,1] 7 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun _ => 1)) countRow2) countRow8) countRow13) countRow17) countRow20) countRow22) rfl

private theorem countRow45 : enumerateWeight [7,6,5,4,3,2,1] 7 (fun _ => 1) = 1430 :=
  closeRow 7 [6,5,4,3,2,1] 7 (fun _ => 1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [6,5,4,3,2,1] (fun _ => 1)) countRow46) countRow47) countRow48) countRow49) countRow50) countRow1) countRow51) rfl

private theorem countRow59 : enumerateWeight [] 1 (fun i => i+7) = 7 := rfl

private theorem countRow58 : enumerateWeight [1] 1 (fun i => i+6) = 13 :=
  closeRow 1 [] 1 (fun i => i+6)
    (extendSum (beginSum [] (fun i => i+7)) countRow59) rfl

private theorem countRow57 : enumerateWeight [2,1] 1 (fun i => i+5) = 18 :=
  closeRow 2 [1] 1 (fun i => i+5)
    (extendSum (beginSum [1] (fun i => i+6)) countRow58) rfl

private theorem countRow56 : enumerateWeight [3,2,1] 1 (fun i => i+4) = 22 :=
  closeRow 3 [2,1] 1 (fun i => i+4)
    (extendSum (beginSum [2,1] (fun i => i+5)) countRow57) rfl

private theorem countRow55 : enumerateWeight [4,3,2,1] 1 (fun i => i+3) = 25 :=
  closeRow 4 [3,2,1] 1 (fun i => i+3)
    (extendSum (beginSum [3,2,1] (fun i => i+4)) countRow56) rfl

private theorem countRow54 : enumerateWeight [5,4,3,2,1] 1 (fun i => i+2) = 27 :=
  closeRow 5 [4,3,2,1] 1 (fun i => i+2)
    (extendSum (beginSum [4,3,2,1] (fun i => i+3)) countRow55) rfl

private theorem countRow53 : enumerateWeight [6,5,4,3,2,1] 1 (fun i => i+1) = 28 :=
  closeRow 6 [5,4,3,2,1] 1 (fun i => i+1)
    (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) rfl

private theorem countRow65 : enumerateWeight [1] 2 (fun i => i+6) = 13 :=
  closeRow 1 [] 2 (fun i => i+6)
    (extendSum (beginSum [] (fun i => i+7)) countRow59) rfl

private theorem countRow64 : enumerateWeight [2,1] 2 (fun i => i+5) = 31 :=
  closeRow 2 [1] 2 (fun i => i+5)
    (extendSum (extendSum (beginSum [1] (fun i => i+6)) countRow58) countRow65) rfl

private theorem countRow63 : enumerateWeight [3,2,1] 2 (fun i => i+4) = 53 :=
  closeRow 3 [2,1] 2 (fun i => i+4)
    (extendSum (extendSum (beginSum [2,1] (fun i => i+5)) countRow57) countRow64) rfl

private theorem countRow62 : enumerateWeight [4,3,2,1] 2 (fun i => i+3) = 78 :=
  closeRow 4 [3,2,1] 2 (fun i => i+3)
    (extendSum (extendSum (beginSum [3,2,1] (fun i => i+4)) countRow56) countRow63) rfl

private theorem countRow61 : enumerateWeight [5,4,3,2,1] 2 (fun i => i+2) = 105 :=
  closeRow 5 [4,3,2,1] 2 (fun i => i+2)
    (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+3)) countRow55) countRow62) rfl

private theorem countRow60 : enumerateWeight [6,5,4,3,2,1] 2 (fun i => i+1) = 133 :=
  closeRow 6 [5,4,3,2,1] 2 (fun i => i+1)
    (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) countRow61) rfl

private theorem countRow70 : enumerateWeight [2,1] 3 (fun i => i+5) = 31 :=
  closeRow 2 [1] 3 (fun i => i+5)
    (extendSum (extendSum (beginSum [1] (fun i => i+6)) countRow58) countRow65) rfl

private theorem countRow69 : enumerateWeight [3,2,1] 3 (fun i => i+4) = 84 :=
  closeRow 3 [2,1] 3 (fun i => i+4)
    (extendSum (extendSum (extendSum (beginSum [2,1] (fun i => i+5)) countRow57) countRow64) countRow70) rfl

private theorem countRow68 : enumerateWeight [4,3,2,1] 3 (fun i => i+3) = 162 :=
  closeRow 4 [3,2,1] 3 (fun i => i+3)
    (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun i => i+4)) countRow56) countRow63) countRow69) rfl

private theorem countRow67 : enumerateWeight [5,4,3,2,1] 3 (fun i => i+2) = 267 :=
  closeRow 5 [4,3,2,1] 3 (fun i => i+2)
    (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+3)) countRow55) countRow62) countRow68) rfl

private theorem countRow66 : enumerateWeight [6,5,4,3,2,1] 3 (fun i => i+1) = 400 :=
  closeRow 6 [5,4,3,2,1] 3 (fun i => i+1)
    (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) countRow61) countRow67) rfl

private theorem countRow74 : enumerateWeight [3,2,1] 4 (fun i => i+4) = 84 :=
  closeRow 3 [2,1] 4 (fun i => i+4)
    (extendSum (extendSum (extendSum (beginSum [2,1] (fun i => i+5)) countRow57) countRow64) countRow70) rfl

private theorem countRow73 : enumerateWeight [4,3,2,1] 4 (fun i => i+3) = 246 :=
  closeRow 4 [3,2,1] 4 (fun i => i+3)
    (extendSum (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun i => i+4)) countRow56) countRow63) countRow69) countRow74) rfl

private theorem countRow72 : enumerateWeight [5,4,3,2,1] 4 (fun i => i+2) = 513 :=
  closeRow 5 [4,3,2,1] 4 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+3)) countRow55) countRow62) countRow68) countRow73) rfl

private theorem countRow71 : enumerateWeight [6,5,4,3,2,1] 4 (fun i => i+1) = 913 :=
  closeRow 6 [5,4,3,2,1] 4 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) countRow61) countRow67) countRow72) rfl

private theorem countRow77 : enumerateWeight [4,3,2,1] 5 (fun i => i+3) = 246 :=
  closeRow 4 [3,2,1] 5 (fun i => i+3)
    (extendSum (extendSum (extendSum (extendSum (beginSum [3,2,1] (fun i => i+4)) countRow56) countRow63) countRow69) countRow74) rfl

private theorem countRow76 : enumerateWeight [5,4,3,2,1] 5 (fun i => i+2) = 759 :=
  closeRow 5 [4,3,2,1] 5 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+3)) countRow55) countRow62) countRow68) countRow73) countRow77) rfl

private theorem countRow75 : enumerateWeight [6,5,4,3,2,1] 5 (fun i => i+1) = 1672 :=
  closeRow 6 [5,4,3,2,1] 5 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) countRow61) countRow67) countRow72) countRow76) rfl

private theorem countRow79 : enumerateWeight [5,4,3,2,1] 6 (fun i => i+2) = 759 :=
  closeRow 5 [4,3,2,1] 6 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [4,3,2,1] (fun i => i+3)) countRow55) countRow62) countRow68) countRow73) countRow77) rfl

private theorem countRow78 : enumerateWeight [6,5,4,3,2,1] 6 (fun i => i+1) = 2431 :=
  closeRow 6 [5,4,3,2,1] 6 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) countRow61) countRow67) countRow72) countRow76) countRow79) rfl

private theorem countRow80 : enumerateWeight [6,5,4,3,2,1] 7 (fun i => i+1) = 2431 :=
  closeRow 6 [5,4,3,2,1] 7 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [5,4,3,2,1] (fun i => i+2)) countRow54) countRow61) countRow67) countRow72) countRow76) countRow79) rfl

private theorem countRow52 : enumerateWeight [7,6,5,4,3,2,1] 7 (fun i => i) = 8008 :=
  closeRow 7 [6,5,4,3,2,1] 7 (fun i => i)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [6,5,4,3,2,1] (fun i => i+1)) countRow53) countRow60) countRow66) countRow71) countRow75) countRow78) countRow80) rfl

private theorem countRow89 : enumerateWeight [] 1 (fun i => i+8) = 8 := rfl

private theorem countRow88 : enumerateWeight [7] 1 (fun i => i+7) = 15 :=
  closeRow 7 [] 1 (fun i => i+7)
    (extendSum (beginSum [] (fun i => i+8)) countRow89) rfl

private theorem countRow87 : enumerateWeight [7,7] 1 (fun i => i+6) = 21 :=
  closeRow 7 [7] 1 (fun i => i+6)
    (extendSum (beginSum [7] (fun i => i+7)) countRow88) rfl

private theorem countRow86 : enumerateWeight [7,7,7] 1 (fun i => i+5) = 26 :=
  closeRow 7 [7,7] 1 (fun i => i+5)
    (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) rfl

private theorem countRow85 : enumerateWeight [7,7,7,7] 1 (fun i => i+4) = 30 :=
  closeRow 7 [7,7,7] 1 (fun i => i+4)
    (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) rfl

private theorem countRow84 : enumerateWeight [7,7,7,7,7] 1 (fun i => i+3) = 33 :=
  closeRow 7 [7,7,7,7] 1 (fun i => i+3)
    (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) rfl

private theorem countRow83 : enumerateWeight [7,7,7,7,7,7] 1 (fun i => i+2) = 35 :=
  closeRow 7 [7,7,7,7,7] 1 (fun i => i+2)
    (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) rfl

private theorem countRow82 : enumerateWeight [7,7,7,7,7,7,7] 1 (fun i => i+1) = 36 :=
  closeRow 7 [7,7,7,7,7,7] 1 (fun i => i+1)
    (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) rfl

private theorem countRow97 : enumerateWeight [] 2 (fun i => i+8) = 8 := rfl

private theorem countRow96 : enumerateWeight [7] 2 (fun i => i+7) = 23 :=
  closeRow 7 [] 2 (fun i => i+7)
    (extendSum (extendSum (beginSum [] (fun i => i+8)) countRow89) countRow97) rfl

private theorem countRow95 : enumerateWeight [7,7] 2 (fun i => i+6) = 44 :=
  closeRow 7 [7] 2 (fun i => i+6)
    (extendSum (extendSum (beginSum [7] (fun i => i+7)) countRow88) countRow96) rfl

private theorem countRow94 : enumerateWeight [7,7,7] 2 (fun i => i+5) = 70 :=
  closeRow 7 [7,7] 2 (fun i => i+5)
    (extendSum (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) countRow95) rfl

private theorem countRow93 : enumerateWeight [7,7,7,7] 2 (fun i => i+4) = 100 :=
  closeRow 7 [7,7,7] 2 (fun i => i+4)
    (extendSum (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) countRow94) rfl

private theorem countRow92 : enumerateWeight [7,7,7,7,7] 2 (fun i => i+3) = 133 :=
  closeRow 7 [7,7,7,7] 2 (fun i => i+3)
    (extendSum (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) countRow93) rfl

private theorem countRow91 : enumerateWeight [7,7,7,7,7,7] 2 (fun i => i+2) = 168 :=
  closeRow 7 [7,7,7,7,7] 2 (fun i => i+2)
    (extendSum (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) countRow92) rfl

private theorem countRow90 : enumerateWeight [7,7,7,7,7,7,7] 2 (fun i => i+1) = 204 :=
  closeRow 7 [7,7,7,7,7,7] 2 (fun i => i+1)
    (extendSum (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) countRow91) rfl

private theorem countRow105 : enumerateWeight [] 3 (fun i => i+8) = 8 := rfl

private theorem countRow104 : enumerateWeight [7] 3 (fun i => i+7) = 31 :=
  closeRow 7 [] 3 (fun i => i+7)
    (extendSum (extendSum (extendSum (beginSum [] (fun i => i+8)) countRow89) countRow97) countRow105) rfl

private theorem countRow103 : enumerateWeight [7,7] 3 (fun i => i+6) = 75 :=
  closeRow 7 [7] 3 (fun i => i+6)
    (extendSum (extendSum (extendSum (beginSum [7] (fun i => i+7)) countRow88) countRow96) countRow104) rfl

private theorem countRow102 : enumerateWeight [7,7,7] 3 (fun i => i+5) = 145 :=
  closeRow 7 [7,7] 3 (fun i => i+5)
    (extendSum (extendSum (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) countRow95) countRow103) rfl

private theorem countRow101 : enumerateWeight [7,7,7,7] 3 (fun i => i+4) = 245 :=
  closeRow 7 [7,7,7] 3 (fun i => i+4)
    (extendSum (extendSum (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) countRow94) countRow102) rfl

private theorem countRow100 : enumerateWeight [7,7,7,7,7] 3 (fun i => i+3) = 378 :=
  closeRow 7 [7,7,7,7] 3 (fun i => i+3)
    (extendSum (extendSum (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) countRow93) countRow101) rfl

private theorem countRow99 : enumerateWeight [7,7,7,7,7,7] 3 (fun i => i+2) = 546 :=
  closeRow 7 [7,7,7,7,7] 3 (fun i => i+2)
    (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) countRow92) countRow100) rfl

private theorem countRow98 : enumerateWeight [7,7,7,7,7,7,7] 3 (fun i => i+1) = 750 :=
  closeRow 7 [7,7,7,7,7,7] 3 (fun i => i+1)
    (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) countRow91) countRow99) rfl

private theorem countRow113 : enumerateWeight [] 4 (fun i => i+8) = 8 := rfl

private theorem countRow112 : enumerateWeight [7] 4 (fun i => i+7) = 39 :=
  closeRow 7 [] 4 (fun i => i+7)
    (extendSum (extendSum (extendSum (extendSum (beginSum [] (fun i => i+8)) countRow89) countRow97) countRow105) countRow113) rfl

private theorem countRow111 : enumerateWeight [7,7] 4 (fun i => i+6) = 114 :=
  closeRow 7 [7] 4 (fun i => i+6)
    (extendSum (extendSum (extendSum (extendSum (beginSum [7] (fun i => i+7)) countRow88) countRow96) countRow104) countRow112) rfl

private theorem countRow110 : enumerateWeight [7,7,7] 4 (fun i => i+5) = 259 :=
  closeRow 7 [7,7] 4 (fun i => i+5)
    (extendSum (extendSum (extendSum (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) countRow95) countRow103) countRow111) rfl

private theorem countRow109 : enumerateWeight [7,7,7,7] 4 (fun i => i+4) = 504 :=
  closeRow 7 [7,7,7] 4 (fun i => i+4)
    (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) countRow94) countRow102) countRow110) rfl

private theorem countRow108 : enumerateWeight [7,7,7,7,7] 4 (fun i => i+3) = 882 :=
  closeRow 7 [7,7,7,7] 4 (fun i => i+3)
    (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) countRow93) countRow101) countRow109) rfl

private theorem countRow107 : enumerateWeight [7,7,7,7,7,7] 4 (fun i => i+2) = 1428 :=
  closeRow 7 [7,7,7,7,7] 4 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) countRow92) countRow100) countRow108) rfl

private theorem countRow106 : enumerateWeight [7,7,7,7,7,7,7] 4 (fun i => i+1) = 2178 :=
  closeRow 7 [7,7,7,7,7,7] 4 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) countRow91) countRow99) countRow107) rfl

private theorem countRow121 : enumerateWeight [] 5 (fun i => i+8) = 8 := rfl

private theorem countRow120 : enumerateWeight [7] 5 (fun i => i+7) = 47 :=
  closeRow 7 [] 5 (fun i => i+7)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [] (fun i => i+8)) countRow89) countRow97) countRow105) countRow113) countRow121) rfl

private theorem countRow119 : enumerateWeight [7,7] 5 (fun i => i+6) = 161 :=
  closeRow 7 [7] 5 (fun i => i+6)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7] (fun i => i+7)) countRow88) countRow96) countRow104) countRow112) countRow120) rfl

private theorem countRow118 : enumerateWeight [7,7,7] 5 (fun i => i+5) = 420 :=
  closeRow 7 [7,7] 5 (fun i => i+5)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) countRow95) countRow103) countRow111) countRow119) rfl

private theorem countRow117 : enumerateWeight [7,7,7,7] 5 (fun i => i+4) = 924 :=
  closeRow 7 [7,7,7] 5 (fun i => i+4)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) countRow94) countRow102) countRow110) countRow118) rfl

private theorem countRow116 : enumerateWeight [7,7,7,7,7] 5 (fun i => i+3) = 1806 :=
  closeRow 7 [7,7,7,7] 5 (fun i => i+3)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) countRow93) countRow101) countRow109) countRow117) rfl

private theorem countRow115 : enumerateWeight [7,7,7,7,7,7] 5 (fun i => i+2) = 3234 :=
  closeRow 7 [7,7,7,7,7] 5 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) countRow92) countRow100) countRow108) countRow116) rfl

private theorem countRow114 : enumerateWeight [7,7,7,7,7,7,7] 5 (fun i => i+1) = 5412 :=
  closeRow 7 [7,7,7,7,7,7] 5 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) countRow91) countRow99) countRow107) countRow115) rfl

private theorem countRow129 : enumerateWeight [] 6 (fun i => i+8) = 8 := rfl

private theorem countRow128 : enumerateWeight [7] 6 (fun i => i+7) = 55 :=
  closeRow 7 [] 6 (fun i => i+7)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [] (fun i => i+8)) countRow89) countRow97) countRow105) countRow113) countRow121) countRow129) rfl

private theorem countRow127 : enumerateWeight [7,7] 6 (fun i => i+6) = 216 :=
  closeRow 7 [7] 6 (fun i => i+6)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7] (fun i => i+7)) countRow88) countRow96) countRow104) countRow112) countRow120) countRow128) rfl

private theorem countRow126 : enumerateWeight [7,7,7] 6 (fun i => i+5) = 636 :=
  closeRow 7 [7,7] 6 (fun i => i+5)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) countRow95) countRow103) countRow111) countRow119) countRow127) rfl

private theorem countRow125 : enumerateWeight [7,7,7,7] 6 (fun i => i+4) = 1560 :=
  closeRow 7 [7,7,7] 6 (fun i => i+4)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) countRow94) countRow102) countRow110) countRow118) countRow126) rfl

private theorem countRow124 : enumerateWeight [7,7,7,7,7] 6 (fun i => i+3) = 3366 :=
  closeRow 7 [7,7,7,7] 6 (fun i => i+3)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) countRow93) countRow101) countRow109) countRow117) countRow125) rfl

private theorem countRow123 : enumerateWeight [7,7,7,7,7,7] 6 (fun i => i+2) = 6600 :=
  closeRow 7 [7,7,7,7,7] 6 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) countRow92) countRow100) countRow108) countRow116) countRow124) rfl

private theorem countRow122 : enumerateWeight [7,7,7,7,7,7,7] 6 (fun i => i+1) = 12012 :=
  closeRow 7 [7,7,7,7,7,7] 6 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) countRow91) countRow99) countRow107) countRow115) countRow123) rfl

private theorem countRow137 : enumerateWeight [] 7 (fun i => i+8) = 8 := rfl

private theorem countRow136 : enumerateWeight [7] 7 (fun i => i+7) = 63 :=
  closeRow 7 [] 7 (fun i => i+7)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [] (fun i => i+8)) countRow89) countRow97) countRow105) countRow113) countRow121) countRow129) countRow137) rfl

private theorem countRow135 : enumerateWeight [7,7] 7 (fun i => i+6) = 279 :=
  closeRow 7 [7] 7 (fun i => i+6)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7] (fun i => i+7)) countRow88) countRow96) countRow104) countRow112) countRow120) countRow128) countRow136) rfl

private theorem countRow134 : enumerateWeight [7,7,7] 7 (fun i => i+5) = 915 :=
  closeRow 7 [7,7] 7 (fun i => i+5)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7] (fun i => i+6)) countRow87) countRow95) countRow103) countRow111) countRow119) countRow127) countRow135) rfl

private theorem countRow133 : enumerateWeight [7,7,7,7] 7 (fun i => i+4) = 2475 :=
  closeRow 7 [7,7,7] 7 (fun i => i+4)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7] (fun i => i+5)) countRow86) countRow94) countRow102) countRow110) countRow118) countRow126) countRow134) rfl

private theorem countRow132 : enumerateWeight [7,7,7,7,7] 7 (fun i => i+3) = 5841 :=
  closeRow 7 [7,7,7,7] 7 (fun i => i+3)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7] (fun i => i+4)) countRow85) countRow93) countRow101) countRow109) countRow117) countRow125) countRow133) rfl

private theorem countRow131 : enumerateWeight [7,7,7,7,7,7] 7 (fun i => i+2) = 12441 :=
  closeRow 7 [7,7,7,7,7] 7 (fun i => i+2)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7] (fun i => i+3)) countRow84) countRow92) countRow100) countRow108) countRow116) countRow124) countRow132) rfl

private theorem countRow130 : enumerateWeight [7,7,7,7,7,7,7] 7 (fun i => i+1) = 24453 :=
  closeRow 7 [7,7,7,7,7,7] 7 (fun i => i+1)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7,7] (fun i => i+2)) countRow83) countRow91) countRow99) countRow107) countRow115) countRow123) countRow131) rfl

private theorem countRow81 : enumerateWeight [7,7,7,7,7,7,7,7] 7 (fun i => i) = 45045 :=
  closeRow 7 [7,7,7,7,7,7,7] 7 (fun i => i)
    (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (extendSum (beginSum [7,7,7,7,7,7,7] (fun i => i+1)) countRow82) countRow90) countRow98) countRow106) countRow114) countRow122) countRow130) rfl

private theorem recoverTotal {n a b x : ℕ} (h : n+a = b) (e : x+a = b) : n = x :=
  Nat.add_right_cancel (h.trans e.symm)

private theorem specializeCounts (X Y : List ℕ)
    (f : ∀ H : ℕ, 6 ≤ H → (diagrams X).card = 429 ∧
      (table X H H 16).card + 2002*16 = 429*(H+1)*16)
    (g : (diagrams Y).card = 1430 ∧ (table Y 8 8 20).card + 8008*20 = 1430*(8+1)*20) :
    (diagrams X).card = 429 ∧
    (∀ H, 6 ≤ H → (table X H H 16).card + 32032 = 429*(H+1)*16) ∧
    (table X 80 80 16).card = 523952 ∧ (table Y 8 8 20).card = 97240 ∧
    Star 21 6 16 6 = 79 ∧ Work.shift 79 2048 = 1968 ∧ 2*429*16=13728 := by
  refine ⟨(f 80 (by decide)).1,fun H h => ?_,?_,?_,rfl,by decide,rfl⟩
  · exact (f H h).2
  · exact recoverTotal (f 80 (by decide)).2 rfl
  · exact recoverTotal g.2 rfl

theorem benchmark_counts :
    let X : List ℕ := [6,5,4,3,2,1]
    let Y : List ℕ := [7,6,5,4,3,2,1]
    (diagrams X).card = 429 ∧
    (∀ H, 6 ≤ H → (table X H H 16).card + 32032 = 429*(H+1)*16) ∧
    (table X 80 80 16).card = 523952 ∧ (table Y 8 8 20).card = 97240 ∧
    Star 21 6 16 6 = 79 ∧ Work.shift 79 2048 = 1968 ∧ 2*429*16=13728 := by
  exact specializeCounts [6,5,4,3,2,1] [7,6,5,4,3,2,1]
    (fun H le => cert 6 H 16 429 2002 [5,4,3,2,1] le countRow1 countRow23)
    (cert 7 8 20 1430 8008 [6,5,4,3,2,1] (by decide) countRow45 countRow52)

/-- Each sorted positive row has exactly its length many live thresholds. -/
theorem live_sample_count :
    ((diagrams [7,7,7,7,7,7,7,7]).sigma fun xs => Finset.range xs.length).card = 45045 := by
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  have e := bounded_count 7 [7,7,7,7,7,7,7] (fun i => i)
  exact e.symm.trans countRow81
end GalesNim.Threshold.Dam
