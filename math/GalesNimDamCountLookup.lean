module
public import GalesNimDamCount
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

abbrev Index := Nat × List Nat × Nat
abbrev Priority := Nat ×ₗ Nat ×ₗ List Nat ×ₗ Nat
def packId (p : Index) : Priority :=
  toLex (p.1,toLex (p.2.1.length,toLex (p.2.1,p.2.2)))
def unpackId (p : Priority) : Index :=
  ((ofLex p).1, ofLex (ofLex (ofLex p).2).2)
def evalOrder (X : List Nat) (r H Q : Nat) :=
  ((table X r H Q).image packId).sort

/-! A logical finite table evaluator. It follows exactly the layer,
length, lexicographic and surplus traversal used in the paper. Each
individual entry is evaluated by mex over single-heap reductions.
The cache is a list of evaluated key/value pairs. No instruction-level complexity
claim for this representation or for the C++ implementation is needed. -/

theorem unpack_pack (p : Index) : unpackId (packId p) = p := rfl

theorem evalOrder_length (X : List Nat) (r H Q : Nat) :
    (evalOrder X r H Q).length = (table X r H Q).card := by
  unfold evalOrder
  rw [length_sort]
  exact card_image_iff.mpr (fun a _ b _ eq => congrArg unpackId eq)

theorem earlier {r : Nat} {xs ys : List Nat} (move : liveEdge r xs ys) :
    packId (key r ys) < packId (key r xs) := by
  simp only [packId,key,Prod.Lex.toLex_lt_toLex]
  rcases layer_predecessor move with e | ⟨eq,h⟩
  · exact .inl (by omega)
  refine .inr ⟨eq.symm,?_⟩
  rcases h with lt|⟨len,rest⟩
  · exact .inl lt
  refine .inr ⟨len,?_⟩
  rcases rest with lex|rest
  · exact .inl ((List.lt_iff_lex_lt _ _).mpr lex)
  · exact .inr rest

private theorem grundy_positive (r : Nat) (xs : List Nat) :
    ∀ pre : List Nat, grundy r (pre ++ positivePart xs) = grundy r (pre ++ xs) := by
  induction xs with
  | nil => intro _;rfl
  | cons x xs ih =>
    intro pre
    unfold positivePart at *
    simp only [List.filter_cons,decide_eq_true_eq]
    by_cases q : 0 < x
    · rw [ite_eq_left q]
      simpa only [List.append_assoc,List.singleton_append] using ih (pre ++ [x])
    · have z : x = 0 := by omega
      rw [ite_eq_right q,z,ih,grundy_perm r (pre ++ 0::xs) _ List.perm_middle,grundy_zero_cons]

theorem columns_grundy {xs ys : List Nat} (r : Nat)
    (eq : columns xs = columns ys) : grundy r xs = grundy r ys := by
  have strip (zs : List Nat) : grundy r (positivePart zs) = grundy r zs :=
    grundy_positive r zs []
  rw [← strip xs,← strip ys]
  exact grundy_perm _ _ _ (columns_eq_iff.mp eq)

theorem value_at_key {X ys : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) (reach : liveReach r (board X m u) ys) :
    grundy r (cell r (key r ys)) = grundy r ys := by
  obtain ⟨live,mem⟩ := (liveReach_index sx).mp reach
  obtain ⟨lc,h⟩ := cell_key mem
  exact columns_grundy _ ((key_columns lc live).mp h)

abbrev Entries := List (Index × Nat)

def stored : Entries → Index → Nat
  | [], _ => 0
  | (i,v)::tail, j => if j = i then v else stored tail j

/-- A terminal lookup returns zero, and all other lookups use earlier keys. -/
def readCell (r : Nat) (cache : Entries) (ys : List Nat) :=
  if r < positiveCount ys then stored cache (key r ys) else 0

def fillCell (r : Nat) (cache : Entries) (i : Priority) :=
  let p := unpackId i
  let vals := ((reductions (cell r p)).map (readCell r cache)).toFinset
  (p,mex vals) :: cache

def fullCache (X : List Nat) (r m u : Nat) :=
  (evalOrder X r (X.length+m) (X.length+m+u-r)).foldl (fillCell r) []

def fullValue (X : List Nat) (r m u : Nat) :=
  readCell r (fullCache X r m u) (board X m u)

theorem fullCache_size (X : List Nat) (r m u : Nat) :
    (fullCache X r m u).length =
      ∑ h ∈ range (X.length+m+1), (shapes X h).card * (X.length+m+u-r - (h-r-1)) := by
  have aux (todo : List Priority) (cache : Entries) :
      (todo.foldl (fillCell r) cache).length = todo.length + cache.length := by
    induction todo generalizing cache with
    | nil => simp
    | cons i todo ih =>
      rw [List.foldl_cons,ih]
      simp only [fillCell,List.length_cons]
      omega
  rw [fullCache,aux,evalOrder_length,table_card,List.length_nil,Nat.add_zero]

private theorem fillCell_correct {X : List Nat} {r m u : Nat} {cache : Entries}
    {p : Index} (sx : X.Pairwise (· ≥ ·))
    (mem : p ∈ table X r (X.length+m) (X.length+m+u-r))
    (earlierOK : ∀ z ∈ table X r (X.length+m) (X.length+m+u-r), packId z < packId p →
      stored cache z = grundy r (cell r z)) :
    stored (fillCell r cache (packId p)) p = grundy r (cell r p) := by
  have reach := index_reachable sx mem
  obtain ⟨live,k⟩ := cell_key mem
  simp only [fillCell,unpack_pack,stored,ite_true]
  conv => rhs; rw [grundy_at_live live]
  unfold optionValues
  apply congrArg mex
  apply congrArg List.toFinset
  apply List.map_congr_left
  intro ys move
  by_cases h : r < positiveCount ys
  · have prev := earlier (show liveEdge r (cell r p) ys from ⟨live,move,h⟩)
    rw [k] at prev
    have ry : liveReach r (board X m u) ys :=
      liveReach_iff.mpr ⟨h,fun i => (columns_step move i).1.trans ((liveReach_iff.mp reach).2 i)⟩
    rw [readCell,ite_eq_left h,earlierOK _ ((liveReach_index sx).mp ry).2 prev,value_at_key sx ry]
  · rw [readCell,ite_eq_right h,grundy_at_terminal (Nat.le_of_not_gt h)]

private theorem fill_order {X : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) (todo : List Priority) (cache : Entries)
    (all : ∀ i ∈ todo, i ∈ (table X r (X.length+m) (X.length+m+u-r)).image packId)
    (ord : todo.Pairwise (· < ·))
    (done : ∀ p ∈ table X r (X.length+m) (X.length+m+u-r),
      packId p ∉ todo → stored cache p = grundy r (cell r p)) :
    ∀ p ∈ table X r (X.length+m) (X.length+m+u-r),
      stored (todo.foldl (fillCell r) cache) p = grundy r (cell r p) := by
  induction todo generalizing cache with
  | nil => exact fun p mem => done p mem (by simp)
  | cons i tail ih =>
    obtain ⟨p,mem,rfl⟩ := mem_image.mp (all i (by simp))
    obtain ⟨top,pw⟩ := List.pairwise_cons.mp ord
    have e := fillCell_correct (cache := cache) sx mem (fun z mz before => by
      apply done z mz
      intro hit
      rcases List.mem_cons.mp hit with eq|ys
      · exact before.ne eq
      · exact before.not_ge (top _ ys).le)
    rw [List.foldl_cons]
    refine ih _ (fun j hj => all _ (List.mem_cons_of_mem _ hj)) pw ?_
    intro z mz no
    by_cases zp : z = p
    · exact zp ▸ e
    · simp only [fillCell,unpack_pack,stored,ite_eq_right zp]
      apply done z mz
      intro hit
      rcases List.mem_cons.mp hit with eq|m'
      · exact zp (congrArg unpackId eq)
      · exact no m'

theorem fullCache_correct {X : List Nat} {r m u : Nat} (sx : X.Pairwise (· ≥ ·)) :
    ∀ p ∈ table X r (X.length+m) (X.length+m+u-r),
      stored (fullCache X r m u) p = grundy r (cell r p) := by
  apply fill_order sx
  · exact fun i hi => (mem_sort _).mp hi
  · exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  · intro p mem absent
    exact (absent ((mem_sort _).mpr (mem_image.mpr ⟨p,mem,rfl⟩))).elim

theorem fullValue_correct {X : List Nat} (sx : X.Pairwise (· ≥ ·)) (r m u : Nat) :
    fullValue X r m u = grundy r (board X m u) := by
  rw [fullValue,readCell]
  split
  next live =>
    have root : liveReach r (board X m u) (board X m u) := liveReach_iff.mpr ⟨live,fun _ => le_rfl⟩
    rw [fullCache_correct sx _ ((liveReach_index sx).mp root).2,value_at_key sx root]
  next stop => exact (grundy_at_terminal (Nat.le_of_not_gt stop)).symm

#print axioms evalOrder_length
#print axioms earlier
#print axioms value_at_key
#print axioms fullCache_size
#print axioms fullCache_correct
#print axioms fullValue_correct

end GalesNim.Threshold.Dam

namespace GalesNim.Threshold.Dam.Work
open Finset
def schedule (X : List Nat) (r Q h : Nat) :=
  ((layer X r Q h).image (fun y => packId (h,y))).sort

end GalesNim.Threshold.Dam.Work
