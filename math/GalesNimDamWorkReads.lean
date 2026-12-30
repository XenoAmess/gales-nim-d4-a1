module
public import GalesNimDamCount
public import GalesNimDamCap

@[expose] public section
namespace GalesNim.Threshold.Dam.Work

open Finset
open scoped Classical

/-- A read names a child position (up to permutation and empty heaps),
or the single terminal cell. Equal SG *values* need not represent equal reads. -/
def readKey (r : Nat) (xs : List Nat) : Option (Nat → Nat) :=
  if r < positiveCount xs then some (columns xs) else none

noncomputable def reads (r : Nat) (xs : List Nat) : Finset (Option (Nat → Nat)) :=
  (reductions xs).toFinset.image (readKey r)

/-- A legal move lowers precisely the columns in the half-open interval
from the destination height up to the source height. -/
def changed (xs : List Nat) (a b : Nat) (t : Nat) : Nat :=
  columns xs t - if b ≤ t ∧ t < a then 1 else 0

private theorem changed_eq {xs ys W : List Nat} {a b : Nat}
    (p : xs.Perm (a::W)) (q : ys.Perm (b::W)) (lt : b < a) :
    columns ys = changed xs a b := by
  funext t
  rw [changed,columns_perm p,columns_perm q,columns,columns]
  split_ifs <;> omega

private theorem changed_strict {xs : List Nat} {a b t : Nat} (mem : a ∈ xs) :
    changed xs a b t < columns xs t ↔ b ≤ t ∧ t < a := by
  rw [changed, columns_perm (List.perm_cons_erase mem),columns]
  split_ifs <;> omega

private theorem changed_inj {xs : List Nat} {a b c d : Nat}
    (ha : a ∈ xs) (hb : b < a) (hc : c ∈ xs) (hd : d < c)
    (eq : changed xs a b = changed xs c d) : a=c ∧ b=d := by
  have iff (t : Nat) : (b ≤ t ∧ t < a) ↔ (d ≤ t ∧ t < c) := by
    rw [← changed_strict ha, ← changed_strict hc,eq]
  have bot := iff b
  have bot' := iff d
  have top := iff a
  have top' := iff c
  omega

private theorem key_eq {r q a b : Nat} {xs ys W : List Nat}
    (size : positiveCount xs = r+q) (pos : 0 < q)
    (p : xs.Perm (a::W)) (q' : ys.Perm (b::W)) (lt : b < a) :
    readKey r ys =
      if q=1 ∧ b=0 then none else some (changed xs a b) := by
  have e := changed_eq p q' lt
  have count := congrFun e 0
  rw [changed, columns_pos, columns_pos, size] at count
  rw [readKey,e]
  split_ifs at count ⊢ <;> first | rfl | omega

/-- All nonterminal height pairs. If q=1, exclude the target zero. -/
def pairs (q : Nat) (xs : List Nat) : Finset (Σ _ : Nat, Nat) :=
  xs.toFinset.sigma (fun a => Ico (if q=1 then 1 else 0) a)

private theorem mem_pairs (q a b : Nat) (xs : List Nat) :
    (⟨a,b⟩ : Σ _ : Nat, Nat) ∈ pairs q xs ↔
      a ∈ xs ∧ b < a ∧ ¬(q=1 ∧ b=0) := by
  simp only [pairs,mem_sigma,List.mem_toFinset,mem_Ico]
  apply and_congr_right
  intro _
  split <;> omega

def label (xs : List Nat) (p : Σ _ : Nat, Nat) := some (changed xs p.1 p.2)

private theorem live_pair {r q a b : Nat} {xs : List Nat}
    (size : positiveCount xs = r+q) (pos : 0 < q)
    (ha : a ∈ xs) (lt : b < a) :
    (if q=1 ∧ b=0 then none else some (changed xs a b)) ∈ reads r xs := by
  have p := List.perm_cons_erase ha
  obtain ⟨ys,step,v⟩ := reductions_perm p.symm (b::xs.erase a) (by simp [reductions,lt])
  exact mem_image.mpr ⟨ys,List.mem_toFinset.mpr step,key_eq size pos p v.symm lt⟩

private theorem reads_eq {r q : Nat} {xs : List Nat}
    (size : positiveCount xs = r+q) (pos : 0 < q) :
    reads r xs =
      (if q=1 then insert none ((pairs q xs).image (label xs))
       else (pairs q xs).image (label xs)) := by
  have nn : ∃ a ∈ xs, 0 < a := by
    by_contra! bad
    have z := columns_zero.mpr bad
    rw [columns_pos] at z
    omega
  have add : (pairs q xs).image (label xs) ⊆ reads r xs := by
    intro z hz
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,lt,live⟩ := (mem_pairs _ _ _ _).mp mem
    simpa [live,label] using live_pair size pos ha lt
  apply Subset.antisymm
  · intro z hz
    obtain ⟨ys,move,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b,W,p,lt,q'⟩ := move_heights (List.mem_toFinset.mp move)
    have ha : a ∈ xs := p.mem_iff.mpr (by simp)
    rw [key_eq size pos p q' lt]
    by_cases live : q=1 ∧ b=0
    · simp [live.1,live.2]
    · rw [ite_eq_right live]
      have h : some (changed xs a b) ∈ (pairs q xs).image (label xs) :=
        mem_image.mpr ⟨⟨a,b⟩,(mem_pairs _ _ _ _).mpr ⟨ha,lt,live⟩,rfl⟩
      split
      · exact mem_insert_of_mem h
      · exact h
  · split
    next endAt =>
      obtain ⟨a,ha,lt⟩ := nn
      have none_mem := live_pair size pos ha lt
      simp only [endAt,and_self,↓reduceIte] at none_mem
      exact insert_subset none_mem add
    next => exact add

theorem reads_card {r q : Nat} {xs : List Nat}
    (size : positiveCount xs = r+q) (pos : 0 < q) :
    (reads r xs).card = (∑ a ∈ xs.toFinset, (a - (if q=1 then 1 else 0))) +
      if q=1 then 1 else 0 := by
  have count : ((pairs q xs).image (label xs)).card = (pairs q xs).card := by
    apply card_image_of_injOn
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
    obtain ⟨ma,ba,_⟩ := (mem_pairs _ _ _ _).mp ha
    obtain ⟨mc,dc,_⟩ := (mem_pairs _ _ _ _).mp hc
    obtain ⟨rfl,rfl⟩ := changed_inj ma ba mc dc (Option.some.inj e)
    rfl
  have notmem : none ∉ (pairs q xs).image (label xs) := by simp [label]
  rw [reads_eq size pos]
  split
  · rw [card_insert_of_notMem notmem,count,pairs,card_sigma]
    simp_all only [Nat.card_Ico,↓reduceIte]
  · rw [count,pairs,card_sigma]
    simp_all only [Nat.card_Ico,↓reduceIte,Nat.add_zero]


private theorem rep_sum {xs : List Nat} {a : Nat} (absent : a ∉ xs)
    (n : Nat) (f : Nat → Nat) :
    (∑ z ∈ (List.replicate n a ++ xs).toFinset, f z) =
      (if 0 < n then f a else 0) + ∑ z ∈ xs.toFinset, f z := by
  by_cases hz : 0<n
  · have e : (List.replicate n a ++ xs).toFinset = insert a xs.toFinset := by
      ext b
      simp [List.mem_replicate,hz.ne']
    rw [e,sum_insert (by simpa using absent),ite_eq_left hz]
  · simp [show n=0 by omega]

private theorem heights_sum {Y : List Nat} (ok : Valid Y) (m u q : Nat) :
    (∑ z ∈ (board Y m u).toFinset, (z - if q=1 then 1 else 0)) =
    (if 0<u then 1 - (if q=1 then 1 else 0) else 0) +
    ((if 0<m then 2 - (if q=1 then 1 else 0) else 0) +
    ((∑ y ∈ Y.toFinset, y) + Y.toFinset.card * (if q=1 then 1 else 2))) := by
  have one : 1 ∉ List.replicate m 2 ++ Y.map (· + 2) := by
    simp [List.mem_replicate]
  have two : 2 ∉ Y.map (· + 2) := by
    intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    have := ok x hx
    omega
  have e : (Y.map (· + 2)).toFinset = Y.toFinset.image (· + 2) := by
    ext b
    simp
  have inj : Set.InjOn (fun i : Nat => i+2) ↑Y.toFinset := by
    intro a _ b _ ab
    exact Nat.add_right_cancel ab
  rw [board,rep_sum one,rep_sum two,e,sum_image inj]
  congr 2
  rw [← sum_const_nat (s:=Y.toFinset) (m:=if q=1 then 1 else 2)
    (f:=fun _ => if q=1 then 1 else 2) (fun _ _ => rfl), ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> omega

/-- Formula for distinct successor reads at any live node. Both indicators
refer to the presence of a source heap, not the number of occurrences. -/
theorem board_reads {Y : List Nat} {r m u q : Nat} (ok : Valid Y)
    (size : Y.length+m+u = r+q) (pos : 0<q) :
    (reads r (board Y m u)).card = (∑ y ∈ Y.toFinset, y) +
      if q=1 then 1 + Y.toFinset.card + (if 0<m then 1 else 0)
      else 2*Y.toFinset.card + 2*(if 0<m then 1 else 0) + (if 0<u then 1 else 0) := by
  rw [reads_card (q:=q) (by rw [board_positive];omega) pos, heights_sum ok]
  split_ifs <;> omega

theorem read_bound {Y : List Nat} {r m u A : Nat} (ok : Valid Y)
    (area : Y.sum ≤ A) (live : r < Y.length+m+u) :
    (reads r (board Y m u)).card ≤ 3*A+3 := by
  have low : Y.length ≤ Y.sum := by
    clear area live
    induction Y with
    | nil => simp
    | cons x xs ih =>
      have head := ok x (by simp)
      have tail : Valid xs := fun i pos => ok i (List.mem_cons_of_mem _ pos)
      simp only [List.length_cons,List.sum_cons] at *
      have := ih tail
      omega
  have distinct := excess_distinct ok
  have num := Y.toFinset_card_le
  rw [board_reads (q:=Y.length+m+u-r) ok (by omega) (by omega)]
  split_ifs <;> omega

#print axioms reads_card
#print axioms board_reads
#print axioms read_bound
end GalesNim.Threshold.Dam.Work
