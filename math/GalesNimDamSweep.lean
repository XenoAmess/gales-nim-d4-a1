module
public import GalesNimDamWorkBoard
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace GalesNim.Threshold.Dam.Work
open Finset

/-! A layer stores only (diagram, surplus) keys. In particular its height is
not part of equality. Neither the initial layer nor the transition evaluates
the semantic function G. -/

abbrev Coord := List Nat × Nat
abbrev Buffer := Finset (Coord × Nat)

def lookupKey (buf : Buffer) (y : Coord) : Nat :=
  buf.sup fun w => if w.1 = y then w.2 else 0

def readBuffer (r h : Nat) (prev cur : Buffer) (ys : List Nat) : Nat :=
  if r < positiveCount ys then
    lookupKey (if hardCount ys = h then cur else prev) (key r ys).2
  else 0

def put (r h : Nat) (prev cur : Buffer) (i : Priority) : Buffer :=
  let p := unpackId i
  let vals := ((reductions (cell r p)).map (readBuffer r h prev cur)).toFinset
  insert (p.2, mex vals) cur

def sweep (X : List Nat) (r Q h : Nat) (prev : Buffer) : Buffer :=
  (schedule X r Q h).foldl (put r h prev) ∅

def nextPage (X : List Nat) (r Q i : Nat) := sweep X r Q (i+1)

def answerAt (r h : Nat) (y : Coord) := (y, G r h y.1 y.2)
def specPage (X : List Nat) (r Q h : Nat) : Buffer :=
  (layer X r Q h).image (answerAt r h)

variable {X : List Nat} {r Q h m u : Nat} {y : Coord}

theorem schedule_length (X : List Nat) (r Q h : Nat) :
    (schedule X r Q h).length = width X r Q h := by
  rw [schedule,length_sort,card_image_iff.mpr,layer_card,width]
  exact fun _ _ _ _ e => congrArg (fun i => (unpackId i).2) e

theorem spec_card (X : List Nat) (r Q h : Nat) :
    (specPage X r Q h).card = width X r Q h := by
  rw [specPage,card_image_iff.mpr,layer_card,width]
  exact fun _ _ _ _ e => congrArg Prod.fst e

private theorem good_lookup {buf : Buffer}
    (sound : buf ⊆ specPage X r Q h) (hit : answerAt r h y ∈ buf) :
    lookupKey buf y = G r h y.1 y.2 := by
  unfold lookupKey
  apply le_antisymm
  · apply Finset.sup_le
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp (sound hw)
    change (if x = y then G r h x.1 x.2 else 0) ≤ _
    split
    · subst x; exact le_rfl
    · exact Nat.zero_le _
  · simpa [answerAt] using
      (le_sup (f := fun w : Coord × Nat => if w.1 = y then w.2 else 0) hit)

theorem lookup_spec (mem : y ∈ layer X r Q h) :
    lookupKey (specPage X r Q h) y = G r h y.1 y.2 :=
  good_lookup (by exact Finset.Subset.refl _) (mem_image_of_mem _ mem)

private theorem in_table {H : Nat} :
    (h,y) ∈ table X r H Q ↔ h ≤ H ∧ y ∈ layer X r Q h := by
  rcases y with ⟨Y,q⟩
  rw [mem_table,layer,mem_product,mem_Icc]

private theorem read_correct {prev cur : Buffer} {ys : List Nat}
    (sx : X.Pairwise (· ≥ ·)) (size : X.length+m+u = r+Q)
    (le : h ≤ X.length+m) (mem : y ∈ layer X r Q h)
    (prior : 0 < h → prev = specPage X r Q (h-1))
    (sound : cur ⊆ specPage X r Q h)
    (done : ∀ x ∈ layer X r Q h, packId (h,x) < packId (h,y) → answerAt r h x ∈ cur)
    (move : ys ∈ reductions (cell r (h,y))) :
    readBuffer r h prev cur ys = grundy r ys := by
  have eq : X.length+m+u-r = Q := by omega
  have hp := (in_table (Q:=X.length+m+u-r)).mpr ⟨le,eq.symm ▸ mem⟩
  have reach := index_reachable sx hp
  obtain ⟨live,k⟩ := cell_key hp
  unfold readBuffer
  by_cases hy : r < positiveCount ys
  · rw [ite_eq_left hy]
    have edge : liveEdge r (cell r (h,y)) ys := ⟨live,move,hy⟩
    have ry : liveReach r (board X m u) ys :=
      liveReach_iff.mpr ⟨hy,fun i => (columns_step move i).1.trans ((liveReach_iff.mp reach).2 i)⟩
    have my := ((liveReach_index sx).mp ry).2
    rw [eq] at my
    have child : (key r ys).2 ∈ layer X r Q (hardCount ys) := (in_table.mp my).2
    rw [← value_at_key sx ry]
    change _ = G r (hardCount ys) (key r ys).2.1 (key r ys).2.2
    have before := earlier edge
    rw [k] at before
    have kh : hardCount (cell r (h,y)) = h := congrArg Prod.fst k
    change packId (hardCount ys,(key r ys).2) < _ at before
    by_cases e : hardCount ys = h
    · rw [e] at child before
      rw [ite_eq_left e,e]
      exact good_lookup sound (done _ child before)
    · have t := layer_predecessor edge
      have e' : hardCount ys = h-1 := by omega
      rw [ite_eq_right e,prior (by omega),e']
      rw [e'] at child
      exact lookup_spec child
  · rw [ite_eq_right hy,grundy_at_terminal (Nat.le_of_not_gt hy)]

private theorem sweep_aux {prev : Buffer}
    (sx : X.Pairwise (· ≥ ·)) (size : X.length+m+u = r+Q)
    (le : h ≤ X.length+m) (prior : 0 < h → prev = specPage X r Q (h-1))
    (todo : List Priority) (cur : Buffer)
    (all : ∀ i ∈ todo, i ∈ (layer X r Q h).image (fun x => packId (h,x)))
    (ord : todo.Pairwise (· < ·))
    (sound : cur ⊆ specPage X r Q h)
    (done : ∀ x ∈ layer X r Q h, packId (h,x) ∉ todo → answerAt r h x ∈ cur) :
    todo.foldl (put r h prev) cur = specPage X r Q h := by
  induction todo generalizing cur with
  | nil =>
    refine Subset.antisymm sound ?_
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact done x hx (by simp)
  | cons i tail ih =>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (all i (by simp))
    obtain ⟨top,pw⟩ := List.pairwise_cons.mp ord
    have ready : ∀ z ∈ layer X r Q h, packId (h,z) < packId (h,x) → answerAt r h z ∈ cur := by
      intro z mz before
      apply done z mz
      intro hit
      rcases List.mem_cons.mp hit with e|behind
      · exact before.ne e
      · exact before.not_ge (top _ behind).le
    have update : put r h prev cur (packId (h,x)) = insert (answerAt r h x) cur := by
      have live := (cell_key (in_table.mpr ⟨le,hx⟩)).1
      simp only [put,unpack_pack,answerAt]
      change insert (_,_) cur = insert (x,grundy r (cell r (h,x))) cur
      rw [grundy_at_live live]
      unfold optionValues
      have eq : (reductions (cell r (h,x))).map (readBuffer r h prev cur) =
          (reductions (cell r (h,x))).map (grundy r) :=
        List.map_congr_left (fun _ => read_correct sx size le hx prior sound ready)
      rw [eq]
    rw [List.foldl_cons,update]
    refine ih _ (fun j hj => all _ (List.mem_cons_of_mem _ hj)) pw
      (insert_subset (mem_image_of_mem _ hx) sound) ?_
    intro z mz no
    by_cases zx : z = x
    · subst z; exact mem_insert_self _ _
    apply mem_insert_of_mem
    apply done z mz
    intro hit
    rcases List.mem_cons.mp hit with e|e
    · exact zx (congrArg (fun a => (unpackId a).2) e)
    · exact no e

theorem sweep_correct {prev : Buffer}
    (sx : X.Pairwise (· ≥ ·)) (size : X.length+m+u = r+Q)
    (le : h ≤ X.length+m) (prior : 0 < h → prev = specPage X r Q (h-1)) :
    sweep X r Q h prev = specPage X r Q h := by
  apply sweep_aux sx size le prior
  · exact fun _ hi => (mem_sort _).mp hi
  · exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  · exact empty_subset _
  · exact fun x hx no => (no ((mem_sort _).mpr (mem_image_of_mem _ hx))).elim

theorem nextPage_computes (sx : X.Pairwise (· ≥ ·)) (size : X.length+m+u = r+Q) :
    Computes (nextPage X r Q) (specPage X r Q) (X.length+m) := by
  intro i hi
  exact sweep_correct sx size hi (fun _ => rfl)

#print axioms schedule_length
#print axioms spec_card
#print axioms sweep_correct
#print axioms nextPage_computes
end GalesNim.Threshold.Dam.Work
