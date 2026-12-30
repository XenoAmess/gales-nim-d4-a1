module
public import GalesNimDamBase
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

/-! The columns of a position are its conjugate partition.
At heights 0 and 1 the counts are the number of live heaps and hard heaps.
All higher columns give the conjugate partition of the excesses. -/

def columns : List Nat → Nat → Nat
  | [], _ => 0
  | a::xs, t => columns xs t + if t < a then 1 else 0

theorem columns_pos (xs : List Nat) : columns xs 0 = positiveCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [columns,positiveCount,ih]
    split <;> split <;> omega

theorem columns_hard (xs : List Nat) : columns xs 1 = hardCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [columns,hardCount,ih]

theorem columns_count (xs : List Nat) (t : Nat) :
    columns xs t = columns xs (t+1) + xs.count (t+1) := by
  induction xs with
  | nil => simp [columns]
  | cons a xs ih =>
    simp only [columns,List.count_cons,beq_iff_eq]
    split_ifs <;> omega

theorem columns_zero {xs : List Nat} {t : Nat} :
    columns xs t = 0 ↔ ∀ x ∈ xs, x ≤ t := by
  induction xs with
  | nil => simp [columns]
  | cons x xs ih =>
    simp only [columns,List.forall_mem_cons,Nat.add_eq_zero_iff,ih]
    split <;> simp_all

private theorem columns_sum {xs : List Nat} {t : Nat} (ht : xs.sum ≤ t) :
    columns xs t = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.sum_cons] at ht
    rw [columns,ih (by omega),ite_eq_right (by omega)]

theorem columns_perm {xs ys : List Nat} (perm : xs.Perm ys) :
    columns xs = columns ys := by
  funext i
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [columns,columns,ih]
  | swap => simp only [columns]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def positivePart (xs : List Nat) := xs.filter fun x => decide (0 < x)

theorem columns_positivePart (xs : List Nat) :
    columns (positivePart xs) = columns xs := by
  funext t
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold positivePart at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split
    · rw [columns,columns,ih]
    · rw [columns, ih, ite_eq_right (by omega), Nat.add_zero]

theorem columns_eq_iff {xs ys : List Nat} :
    columns xs = columns ys ↔ (positivePart xs).Perm (positivePart ys) := by
  constructor
  · intro eq
    apply List.perm_iff_count.mpr
    intro t
    cases t with
    | zero =>
      have none (zs : List Nat) : (positivePart zs).count 0 = 0 := by
        simp [positivePart,List.count_eq_zero]
      rw [none,none]
    | succ n =>
      have h := columns_count (positivePart xs) n
      have k := columns_count (positivePart ys) n
      rw [columns_positivePart, eq] at h
      rw [columns_positivePart] at k
      omega
  · intro p
    simpa only [columns_positivePart] using columns_perm p

/-- Every edge is a real single-heap reduction with both ends live. -/
def liveEdge (r : Nat) (xs ys : List Nat) : Prop :=
  r < positiveCount xs ∧ ys ∈ reductions xs ∧ r < positiveCount ys

/-- Empty play at a live node is allowed. The endpoint is taken up to
permutation and deletion of zero heaps. -/
def liveReach (r : Nat) (xs ys : List Nat) : Prop :=
  r < positiveCount xs ∧ ∃ zs, Relation.ReflTransGen (liveEdge r) xs zs ∧
    (positivePart zs).Perm (positivePart ys)

theorem columns_step {xs ys : List Nat} (move : ys ∈ reductions xs) (t : Nat) :
    columns ys t ≤ columns xs t ∧ columns xs t ≤ columns ys t + 1 := by
  induction xs generalizing ys with
  | nil => simp [reductions] at move
  | cons a xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at move
    rcases move with ⟨b,lt,rfl⟩ | ⟨zs,m,rfl⟩
    · rw [columns,columns]
      split_ifs <;> omega
    · have bounds := ih m
      rw [columns,columns]
      omega

private theorem lower_heap {xs : List Nat} {t : Nat} (mem : t+1 ∈ xs) :
    ∃ zs ∈ reductions xs, ∀ i, columns xs i = columns zs i + if i = t then 1 else 0 := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with e|h
    · subst x
      refine ⟨t::xs, ?_, ?_⟩
      · simp [reductions]
      · intro i
        rw [columns,columns]
        split_ifs <;> omega
    · obtain ⟨zs,m,v⟩ := ih h
      refine ⟨x::zs,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,rfl⟩)),?_⟩
      intro i
      rw [columns,columns,v]
      omega

private theorem columns_lower_step {xs ys : List Nat}
    (dom : ∀ t, columns ys t ≤ columns xs t) (ne : columns xs ≠ columns ys) :
    ∃ zs ∈ reductions xs, ∀ t, columns ys t ≤ columns zs t := by
  have strict : ∃ t, columns ys t < columns xs t := by
    by_contra! all
    exact ne (funext fun t => Nat.le_antisymm (all t) (dom t))
  obtain ⟨t,lt⟩ := strict
  let p (i : Nat) := columns ys i < columns xs i
  have bound {i} (hi : p i) : i ≤ xs.sum := by
    by_contra! big
    unfold p at hi
    rw [columns_sum big.le] at hi
    omega
  let n := Nat.findGreatest p xs.sum
  have top : p n := Nat.findGreatest_spec (bound lt) lt
  have nxt : ¬ p (n+1) := fun h => Nat.findGreatest_is_greatest
    (P := p) (Nat.lt_succ_self n) (bound h) h
  unfold p at top nxt
  have mem : n+1 ∈ xs := by
    by_contra no
    have a := columns_count xs n
    rw [List.count_eq_zero.mpr no] at a
    have b := columns_count ys n
    omega
  obtain ⟨zs,m,eq⟩ := lower_heap mem
  refine ⟨zs,m,fun i => ?_⟩
  have e := eq i
  by_cases h : i = n
  · subst i; simp only [ite_true] at e; omega
  · rw [ite_eq_right h] at e
    exact (dom i).trans (by omega)

private theorem reach_of_dom {r : Nat} {xs ys : List Nat}
    (live : r < positiveCount ys)
    (dom : ∀ t, columns ys t ≤ columns xs t) : liveReach r xs ys := by
  have up : ∀ z : List Nat, columns ys 0 ≤ columns z 0 → r < positiveCount z := by
    intro z h
    rw [columns_pos,columns_pos] at h
    omega
  have start := up xs (dom 0)
  by_cases eq : columns xs = columns ys
  · exact ⟨start,xs,.refl,columns_eq_iff.mp eq⟩
  obtain ⟨zs,m,le⟩ := columns_lower_step dom eq
  obtain ⟨next,us,path,endpt⟩ := reach_of_dom live le
  exact ⟨start,us,.head ⟨start,m,next⟩ path,endpt⟩
termination_by xs.sum
decreasing_by exact reductions_sum_lt m

theorem liveReach_iff {r : Nat} {xs ys : List Nat} :
    liveReach r xs ys ↔ r < positiveCount ys ∧ ∀ t, columns ys t ≤ columns xs t := by
  refine ⟨?_,fun ⟨l,d⟩ => reach_of_dom l d⟩
  rintro ⟨start,zs,path,p⟩
  rw [← columns_pos, ← columns_eq_iff.mpr p]
  clear p
  induction path with
  | refl => exact ⟨by rwa [columns_pos],fun _ => le_rfl⟩
  | tail _ step ih =>
    exact ⟨by rw [columns_pos]; exact step.2.2,fun i =>
      (columns_step step.2.1 i).1.trans (ih.2 i)⟩

theorem columns_length {Y : List Nat} (pos : Valid Y) :
    columns Y 0 = Y.length := by
  induction Y with
  | nil => rfl
  | cons y ys ih =>
    have hy := pos y (by simp)
    have valid : Valid ys := fun z hz => pos z (List.mem_cons_of_mem _ hz)
    rw [columns,ite_eq_left hy,ih valid,List.length_cons]

/-- Componentwise comparison after padding with zero parts, on positive lists. -/
def fits : List Nat → List Nat → Prop
  | [], _ => True
  | _::_, [] => False
  | y::ys, x::xs => y ≤ x ∧ fits ys xs

theorem fits_columns {Y X : List Nat} (small : Valid Y)
    (ys : Y.Pairwise (· ≥ ·)) (xs : X.Pairwise (· ≥ ·)) :
    fits Y X ↔ ∀ t, columns Y t ≤ columns X t := by
  induction Y generalizing X with
  | nil => simp [fits,columns]
  | cons y Y ih =>
    have vy : 0 < y := small y (by simp)
    have rest : Valid Y := fun z hz => small z (List.mem_cons_of_mem _ hz)
    obtain ⟨hy,sy⟩ := List.pairwise_cons.mp ys
    cases X with
    | nil =>
      refine ⟨fun bad => False.elim bad, fun dom => ?_⟩
      have z := dom 0
      simp [columns,vy] at z
    | cons x X =>
      obtain ⟨hx,sx⟩ := List.pairwise_cons.mp xs
      rw [fits,ih rest sy sx]
      constructor
      · rintro ⟨yx,dom⟩ t
        have h := dom t
        rw [columns,columns]
        split_ifs <;> omega
      · intro dom
        have yx : y ≤ x := by
          have bound := dom x
          rw [columns,columns,columns_zero.mpr hx] at bound
          split_ifs at bound <;> omega
        refine ⟨yx,fun t => ?_⟩
        by_cases sm : t < y
        · have h := dom t
          rw [columns,columns,ite_eq_left sm,ite_eq_left (lt_of_lt_of_le sm yx)] at h
          omega
        · rw [columns_zero.mpr (fun z hz => le_trans (hy z hz) (Nat.le_of_not_gt sm))]
          exact Nat.zero_le _

private theorem columns_rep (x m t : Nat) (xs : List Nat) :
    columns (List.replicate m x ++ xs) t =
      columns xs t + if t<x then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,columns,ih]
    split <;> omega

private theorem columns_big (X : List Nat) (t : Nat) :
    columns (X.map (·+2)) t = if t<2 then X.length else columns X (t-2) := by
  induction X with
  | nil => simp [columns]
  | cons a xs ih =>
    rw [List.map_cons,List.length_cons,columns,ih]
    split_ifs <;> first | omega | (rw [columns];split_ifs <;> omega)

theorem board_columns (X : List Nat) (m u : Nat) :
    columns (board X m u) 0 = X.length+m+u ∧
    columns (board X m u) 1 = X.length+m ∧
    ∀ t, columns (board X m u) (t+2) = columns X t := by
  unfold board
  constructor
  · simp [columns_rep,columns_big]
  constructor
  · simp [columns_rep,columns_big]
  · intro t
    simp [columns_rep,columns_big,show ¬t+2<2 by omega]

def excesses (xs : List Nat) := (xs.filter (fun x => decide (2<x))).map (·-2)

/-- Canonical partition of all heap excesses. -/
def diagram (xs : List Nat) :=
  (excesses xs).mergeSort (fun a b => decide (a ≥ b))

theorem diagram_sorted (xs : List Nat) : (diagram xs).Pairwise (· ≥ ·) :=
  List.sortedGE_iff_pairwise.mp List.sortedGE_mergeSort

theorem diagram_valid (xs : List Nat) : Valid (diagram xs) := by
  intro a h
  have ha : a ∈ excesses xs := (List.mergeSort_perm _ _).mem_iff.mp h
  simp only [excesses,List.mem_map,List.mem_filter,decide_eq_true_eq] at ha
  obtain ⟨b,⟨_,hb⟩,rfl⟩ := ha
  omega

theorem diagram_columns (xs : List Nat) (t : Nat) :
    columns (diagram xs) t = columns xs (t+2) := by
  unfold diagram
  rw [columns_perm (List.mergeSort_perm _ _)]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold excesses at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split
    · rw [List.map_cons,columns,columns,ih]
      split_ifs <;> omega
    · rw [ih,columns,ite_eq_right (by omega),Nat.add_zero];rfl

theorem columns_anti {s t : Nat} (le : s ≤ t) (xs : List Nat) :
    columns xs t ≤ columns xs s := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [columns,columns]
    split_ifs <;> omega

theorem diagram_unique {Y X : List Nat} (vy : Valid Y) (vx : Valid X)
    (sy : Y.Pairwise (· ≥ ·)) (sx : X.Pairwise (· ≥ ·))
    (eq : columns Y = columns X) : Y = X := by
  have p := columns_eq_iff.mp eq
  have pos (z : List Nat) (v : Valid z) : positivePart z = z :=
    List.filter_eq_self.mpr fun a ha => decide_eq_true (v a ha)
  rw [pos Y vy,pos X vx] at p
  exact List.Perm.eq_of_pairwise (fun a b _ _ la lb => Nat.le_antisymm lb la) sy sx p

theorem mem_candidates {Y X : List Nat} :
    Y ∈ candidates X ↔ Valid Y ∧ fits Y X := by
  induction X generalizing Y with
  | nil =>
    cases Y <;> simp [candidates,Valid,fits]
  | cons x X ih =>
    cases Y with
    | nil => simp [candidates,fits,Valid]
    | cons y Y =>
      simp only [candidates,Finset.mem_insert,Finset.mem_image,Prod.exists,Finset.mem_product,
        Finset.mem_Icc,List.cons.injEq,ih,fits,List.cons_ne_nil,false_or]
      simp [Valid]
      tauto

def shapes (X : List Nat) (h : Nat) :=
  (candidates X).filter (fun Y => Y.Pairwise (· ≥ ·) ∧ Y.length ≤ h)

theorem mem_shapes {Y X : List Nat} {h : Nat} :
    Y ∈ shapes X h ↔ (Valid Y ∧ fits Y X) ∧ Y.Pairwise (· ≥ ·) ∧ Y.length ≤ h := by
  rw [shapes,Finset.mem_filter,mem_candidates]

/-- The finite indices in one layer. -/
def layer (X : List Nat) (r Q h : Nat) :=
  shapes X h ×ˢ Icc (max 1 (h-r)) Q

theorem layer_card (X : List Nat) (r Q h : Nat) :
    (layer X r Q h).card = (shapes X h).card * (Q - (h-r-1)) := by
  rw [layer,Finset.card_product,Nat.card_Icc]
  congr 1
  omega

/-- The exact layered table, with each layer tagged by its hard-heap count. -/
def table (X : List Nat) (r H Q : Nat) : Finset (Nat × List Nat × Nat) :=
  (range (H+1)).biUnion fun h => ({h} : Finset Nat) ×ˢ layer X r Q h

theorem mem_table {X Y : List Nat} {r H Q h q : Nat} :
    (h,Y,q) ∈ table X r H Q ↔ h ≤ H ∧ Y ∈ shapes X h ∧ max 1 (h-r) ≤ q ∧ q ≤ Q := by
  simp [table,layer,Finset.mem_Icc]

theorem table_card (X : List Nat) (r H Q : Nat) :
    (table X r H Q).card =
      ∑ h ∈ range (H+1), (shapes X h).card * (Q - (h-r-1)) := by
  unfold table
  rw [Finset.card_biUnion]
  · simp [layer_card]
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨h,Y,q⟩ ha hb
    simp only [mem_product,mem_singleton] at ha hb
    exact ne (ha.1.symm.trans hb.1)

def key (r : Nat) (ys : List Nat) := (hardCount ys,diagram ys,positiveCount ys-r)

def cell (r : Nat) (p : Nat × List Nat × Nat) :=
  board p.2.1 (p.1-p.2.1.length) (r+p.2.2-p.1)

theorem key_columns {r : Nat} {xs ys : List Nat} (lx : r < positiveCount xs)
    (ly : r < positiveCount ys) :
    key r xs = key r ys ↔ columns xs = columns ys := by
  unfold key
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hh,ds,ps⟩
    funext t
    match t with
    | 0 => rw [columns_pos,columns_pos]; omega
    | 1 => rw [columns_hard,columns_hard,hh]
    | i+2 => rw [← diagram_columns,← diagram_columns,ds]
  · intro eq
    refine ⟨by rw [← columns_hard,← columns_hard,eq],?_,by rw [← columns_pos,← columns_pos,eq]⟩
    apply diagram_unique (diagram_valid _) (diagram_valid _) (diagram_sorted _) (diagram_sorted _)
    funext t
    rw [diagram_columns,diagram_columns,eq]

theorem cell_key {X : List Nat} {r H Q : Nat} {p : Nat × List Nat × Nat}
    (hp : p ∈ table X r H Q) :
    r < positiveCount (cell r p) ∧ key r (cell r p) = p := by
  rcases p with ⟨h,Y,q⟩
  obtain ⟨_,mem,lo,_⟩ := mem_table.mp hp
  obtain ⟨⟨v,_⟩,s,le⟩ := mem_shapes.mp mem
  change r < positiveCount (board Y (h-Y.length) (r+q-h)) ∧
    key r (board Y (h-Y.length) (r+q-h)) = (h,Y,q)
  obtain ⟨a,b,c⟩ := board_columns Y (h-Y.length) (r+q-h)
  rw [columns_pos] at a
  rw [columns_hard] at b
  have d : diagram (board Y (h-Y.length) (r+q-h)) = Y := by
    apply diagram_unique (diagram_valid _) v (diagram_sorted _) s
    funext t
    rw [diagram_columns,c]
  simp only [key,d,Prod.mk.injEq]
  simp only [a,b,true_and]
  omega

theorem liveReach_index {X ys : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) :
    liveReach r (board X m u) ys ↔ r < positiveCount ys ∧
      key r ys ∈ table X r (X.length+m) (X.length+m+u-r) := by
  rw [liveReach_iff,key,mem_table,mem_shapes,
    fits_columns (diagram_valid ys) (diagram_sorted ys) sx]
  obtain ⟨a,b,c⟩ := board_columns X m u
  have n : hardCount ys ≤ positiveCount ys := by
    rw [← columns_hard,← columns_pos]
    exact columns_anti (by decide) _
  have l : (diagram ys).length ≤ hardCount ys := by
    rw [← columns_length (diagram_valid _),diagram_columns,← columns_hard]
    exact columns_anti (by decide) _
  constructor
  · rintro ⟨live,dom⟩
    have t0 := dom 0
    have t1 := dom 1
    rw [a,columns_pos] at t0
    rw [b,columns_hard] at t1
    refine ⟨live,t1,⟨⟨diagram_valid _,?_⟩, diagram_sorted _,l⟩,by omega,by omega⟩
    intro t
    rw [diagram_columns,← c t]
    exact dom _
  · rintro ⟨live,hi,⟨⟨_,part⟩,_,_⟩,_,small⟩
    refine ⟨live,fun t => ?_⟩
    match t with
    | 0 => rw [a,columns_pos]; omega
    | 1 => rw [b,columns_hard]; exact hi
    | i+2 => rw [c,← diagram_columns]; exact part i

theorem index_reachable {X : List Nat} {r m u : Nat}
    {p : Nat × List Nat × Nat} (sx : X.Pairwise (· ≥ ·))
    (mem : p ∈ table X r (X.length+m) (X.length+m+u-r)) :
    liveReach r (board X m u) (cell r p) :=
  (liveReach_index sx).mpr ⟨(cell_key mem).1,by rwa [(cell_key mem).2]⟩

/-- Distinct classes are counted once by column profiles. -/
def profiles (r : Nat) (xs : List Nat) : Set (Nat → Nat) :=
  {w | ∃ ys, liveReach r xs ys ∧ columns ys = w}

theorem table_bijective {X : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) :
    Set.BijOn (fun p => columns (cell r p))
      ↑(table X r (X.length+m) (X.length+m+u-r)) (profiles r (board X m u)) := by
  constructor
  · exact fun p mem => ⟨cell r p,index_reachable sx mem,rfl⟩
  constructor
  · intro p mp q mq eq
    obtain ⟨lp,hp⟩ := cell_key mp
    obtain ⟨lq,hq⟩ := cell_key mq
    exact hp.symm.trans (((key_columns lp lq).mpr eq).trans hq)
  · rintro _ ⟨ys,reach,rfl⟩
    obtain ⟨live,mem⟩ := (liveReach_index sx).mp reach
    obtain ⟨l,k⟩ := cell_key mem
    exact ⟨_,mem,(key_columns l live).mp k⟩

theorem live_count {X : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) :
    (profiles r (board X m u)).ncard =
    ∑ h ∈ range (X.length+m+1), (shapes X h).card * (X.length+m+u-r - (h-r-1)) := by
  rw [← (table_bijective sx).ncard_eq,Set.ncard_coe_finset,table_card]

def page (X : List Nat) (r Q h : Nat) :=
  ({h} : Finset Nat) ×ˢ layer X r Q h

theorem page_card (X : List Nat) (r Q h : Nat) :
    (page X r Q h).card = (shapes X h).card * (Q - (h-r-1)) := by
  simp [page,layer_card]

theorem live_layer_count {X : List Nat} {r m u h : Nat}
    (sx : X.Pairwise (· ≥ ·)) (bound : h ≤ X.length+m) :
    {w ∈ profiles r (board X m u) | w 1 = h}.ncard =
      (shapes X h).card * (X.length+m+u-r - (h-r-1)) := by
  let H := X.length+m
  let Q := H+u-r
  let S := page X r Q h
  have sub : (S : Set (Nat × List Nat × Nat)) ⊆ ↑(table X r H Q) := by
    intro p hp
    exact mem_biUnion.mpr ⟨h,mem_range.mpr (Nat.lt_succ_of_le bound),hp⟩
  have bij : Set.BijOn (fun p => columns (cell r p)) ↑S
      {w ∈ profiles r (board X m u) | w 1 = h} := by
    refine ⟨?_,((table_bijective sx).injOn.mono sub),?_⟩
    · intro p hp
      have k := (cell_key (sub hp)).2
      refine ⟨⟨cell r p,index_reachable sx (sub hp),rfl⟩,?_⟩
      change columns (cell r p) 1 = h
      rw [columns_hard]
      exact (congrArg Prod.fst k).trans (mem_singleton.mp (mem_product.mp hp).1)
    · rintro _ ⟨⟨ys,reach,rfl⟩,eq⟩
      obtain ⟨live,mem⟩ := (liveReach_index sx).mp reach
      obtain ⟨l,k⟩ := cell_key mem
      refine ⟨_,?_,(key_columns l live).mp k⟩
      rw [columns_hard] at eq
      obtain ⟨_,shape,lo,hi⟩ := mem_table.mp mem
      apply mem_product.mpr
      exact ⟨mem_singleton.mpr eq,
        mem_product.mpr ⟨eq ▸ shape,mem_Icc.mpr ⟨eq ▸ lo,hi⟩⟩⟩
  rw [← bij.ncard_eq,Set.ncard_coe_finset]
  exact page_card _ _ _ _

/-- Both complete layers retained at step h. The initial step has no predecessor. -/
def pairPages (X : List Nat) (r Q h : Nat) :=
  (if h = 0 then ∅ else page X r Q (h-1)) ∪ page X r Q h

def width (X : List Nat) (r Q h : Nat) :=
  (shapes X h).card * (Q - (h-r-1))

theorem pair_card (X : List Nat) (r Q h : Nat) :
    (pairPages X r Q h).card =
      (if h = 0 then 0 else width X r Q (h-1)) + width X r Q h := by
  unfold pairPages width
  by_cases z : h = 0
  · simp [z,page_card]
  have sep : Disjoint (page X r Q (h-1)) (page X r Q h) := by
    apply disjoint_left.mpr
    intro a left right
    have low := mem_singleton.mp (mem_product.mp left).1
    have high := mem_singleton.mp (mem_product.mp right).1
    omega
  rw [ite_eq_right z,ite_eq_right z,card_union_of_disjoint sep,page_card,page_card]

/-- A slot budget suffices at all steps precisely above this peak. -/
theorem peak_iff (X : List Nat) (r H Q budget : Nat) :
    (∀ h ≤ H, (pairPages X r Q h).card ≤ budget) ↔
      (range (H+1)).sup (fun h =>
        (if h = 0 then 0 else width X r Q (h-1)) + width X r Q h) ≤ budget := by
  simp [pair_card]

private theorem fits_lex {X Y : List Nat} (ok : fits Y X) (ne : Y ≠ X) :
    List.Lex (· < ·) Y X := by
  induction Y generalizing X with
  | nil =>
    cases X with
    | nil => exact (ne rfl).elim
    | cons => exact .nil
  | cons y Y ih =>
    cases X with
    | nil => exact False.elim ok
    | cons x X =>
      obtain ⟨le,h⟩ := (show y ≤ x ∧ fits Y X from ok)
      rcases le.eq_or_lt with e | lt
      · subst x
        exact .cons (ih h (fun eq => ne (by rw [eq])))
      · exact .rel lt

private theorem columns_move_ne {xs ys : List Nat} (m : ys ∈ reductions xs) :
    ∃ t, columns ys t < columns xs t := by
  induction xs generalizing ys with
  | nil => simp [reductions] at m
  | cons a xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at m
    rcases m with ⟨b,lt,rfl⟩ | ⟨zs,m,rfl⟩
    · exact ⟨b,by simp [columns,lt]⟩
    · obtain ⟨t,small⟩ := ih m
      exact ⟨t,by rw [columns,columns]; omega⟩

/-- One live move either uses the immediately preceding layer or occurs
earlier in the same layer in length, lexicographic, surplus order. -/
theorem layer_predecessor {r : Nat} {xs ys : List Nat} (edge : liveEdge r xs ys) :
    hardCount xs = hardCount ys + 1 ∨
    (hardCount xs = hardCount ys ∧
      ((diagram ys).length < (diagram xs).length ∨
        ((diagram ys).length = (diagram xs).length ∧
          (List.Lex (· < ·) (diagram ys) (diagram xs) ∨
            (diagram ys = diagram xs ∧ positiveCount ys-r < positiveCount xs-r))))) := by
  obtain ⟨lx,m,ly⟩ := edge
  have one := columns_step m 1
  rw [columns_hard,columns_hard] at one
  by_cases same : hardCount xs = hardCount ys
  · refine .inr ⟨same,?_⟩
    have fit := (fits_columns (diagram_valid ys) (diagram_sorted ys) (diagram_sorted xs)).mpr
      (fun t => by rw [diagram_columns,diagram_columns]; exact (columns_step m _).1)
    have len : (diagram ys).length ≤ (diagram xs).length := by
      rw [← columns_length (diagram_valid _),← columns_length (diagram_valid _),
        diagram_columns,diagram_columns]
      exact (columns_step m _).1
    rcases len.eq_or_lt with e | lt
    · refine .inr ⟨e,?_⟩
      by_cases equal : diagram ys = diagram xs
      · refine .inr ⟨equal,?_⟩
        obtain ⟨t,lt⟩ := columns_move_ne m
        match t with
        | 0 => rw [columns_pos,columns_pos] at lt; omega
        | 1 => rw [columns_hard,columns_hard] at lt; omega
        | i+2 => rw [← diagram_columns,← diagram_columns,equal] at lt; omega
      · exact .inl (fits_lex fit equal)
    · exact .inl lt
  · exact .inl (by omega)

#print axioms columns_eq_iff
#print axioms liveReach_iff
#print axioms fits_columns
#print axioms layer_card
#print axioms table_card
#print axioms table_bijective
#print axioms live_layer_count
#print axioms live_count
#print axioms pair_card
#print axioms peak_iff
#print axioms layer_predecessor
end GalesNim.Threshold.Dam
