module
public import GalesNimDamWork
public import GalesNimDamRoot
public import GalesNimDamCountRatio
public import GalesNimDamCountLookup

@[expose] public section
namespace GalesNim.Threshold.Dam.Work

variable {X Y : List Nat} {r m u Q D j C : Nat}

/-- The actual dependency closure of the rectangular band permits all
orderings of a subdiagram, since a move need not leave the list sorted. -/
def inside (X : List Nat) (Q : Nat) (x : Label X.length) : Prop :=
  x.q ≤ Q ∧ ∀ t, columns x.X t ≤ columns X t

theorem inside_closed (x : Label X.length) (hx : inside X Q x)
    (y : Label X.length) (m : x.now y ∨ x.lag y) :
    inside X Q y := by
  have down {z : Label X.length} (ok : inside X Q z) (p : 1<z.q) :
      inside X Q (z.down p) :=
    ⟨(Nat.sub_le _ _).trans ok.1,ok.2⟩
  have remove (i : Nat) (e : i ∈ x.X) : inside X Q (x.remove e) := by
    refine ⟨hx.1,fun t => Nat.le_trans ?_ (hx.2 t)⟩
    change columns (x.X.erase i) t ≤ columns x.X t
    conv => rhs; rw [columns_perm (List.perm_cons_erase e),columns]
    omega
  rcases m with (⟨p,rfl⟩|⟨i,e,rfl⟩|⟨i,e,b,p,lt,rfl⟩) |
      (⟨p,rfl⟩|⟨i,e,rfl⟩|⟨i,e,p,rfl⟩)
  · exact down hx p
  · exact remove i e
  · refine ⟨hx.1,fun t => Nat.le_trans ?_ (hx.2 t)⟩
    change columns (b::x.X.erase i) t ≤ columns x.X t
    conv => rhs; rw [columns_perm (List.perm_cons_erase e),columns]
    rw [columns]
    split_ifs <;> omega
  · exact down hx p
  · exact remove i e
  · exact down (remove i e) p

private theorem valid_length (h : Valid X) : X.length ≤ X.sum := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    simp only [List.length_cons,List.sum_cons]; omega

private theorem excess_fit (vx : Valid X) (vy : Valid Y) (f : fits Y X) :
    Y.sum-Y.length ≤ X.sum-X.length := by
  induction Y generalizing X with
  | nil => simp
  | cons y ys ih =>
    cases X with
    | nil => contradiction
    | cons x xs =>
      rw [fits] at f
      have tx : Valid xs := fun _ h => vx _ (List.mem_cons_of_mem _ h)
      have ty : Valid ys := fun _ h => vy _ (List.mem_cons_of_mem _ h)
      have := ih tx ty f.2
      have := valid_length tx
      have := valid_length ty
      have := vy y (by simp)
      simp only [List.length_cons,List.sum_cons]
      omega

private theorem sorted_inside (sx : X.Pairwise (· ≥ ·))
    (x : Label X.length) (h : inside X Q x) :
    ∃ Y ∈ diagrams X, Y.Perm x.X := by
  let Y := x.X.mergeSort (fun a b => decide (a ≥ b))
  have p : Y.Perm x.X := List.mergeSort_perm _ _
  have vy : Valid Y := fun _ e => x.valid _ (p.mem_iff.mp e)
  have sy : Y.Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp List.sortedGE_mergeSort
  have f := (fits_columns vy sy sx).mpr (by rw [columns_perm p]; exact h.2)
  exact ⟨Y,mem_shapes.mpr ⟨⟨vy,f⟩,sy,fits_length f⟩,p⟩

private theorem G_perm (p : Y.Perm X) (r h q : Nat) :
    G r h Y q = G r h X q := by
  unfold G board
  rw [p.length_eq]
  exact grundy_perm _ _ _ (((p.map (· + 2)).append_left _).append_left _)

/-- It suffices to compare sorted keys: the physical layer has no need
to contain an entry for each permutation. -/
theorem rectangle_eq_iff (sx : X.Pairwise (· ≥ ·)) (r a b Q : Nat) :
    (∀ Y ∈ diagrams X, ∀ q, 0<q → q≤Q → G r a Y q = G r b Y q) ↔
    ∀ x : Label X.length, inside X Q x → Label.read r a x = Label.read r b x := by
  constructor
  · intro h x ok
    obtain ⟨Y,mem,p⟩ := sorted_inside sx x ok
    have eq := h Y mem x.q x.live ok.1
    rw [G_perm p,G_perm p] at eq
    exact eq
  · intro h Y mem q live small
    obtain ⟨⟨vy,f⟩,sy,len⟩ := mem_shapes.mp mem
    exact h ⟨Y,q,vy,len,live⟩ ⟨small,(fits_columns vy sy sx).mp f⟩

theorem inside_period (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C) (hi : C+2 ≤ r) :
    ∀ x : Label X.length, inside X Q x → Label.read r C x = Label.read r (C+2) x := by
  apply (rectangle_eq_iff sx _ _ _ _).mp
  intro Y mem q pos small
  obtain ⟨⟨vy,f⟩,_,len⟩ := mem_shapes.mp mem
  exact rectangle_period vy len (excess_fit vx vy f) (valid_length vx) td tj pos small late hi

/-- Correctness and logical resource bounds for any implementation of the
ordinary one-layer update with a faithful encoding of the full rectangles.
No periodicity assumption is required from the implementation. Choose
C = B* or use star_le to take C = B. -/
theorem board_jump {α : Type} [DecidableEq α] {v : Nat → α} {step : Nat → α → α}
    (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (size : X.length+m+u = r+Q)
    (compute : Computes step v (X.length+m))
    (compare : ∀ a b, X.length ≤ a → a ≤ min (X.length+m) r →
      X.length ≤ b → b ≤ min (X.length+m) r →
      (v a = v b ↔ ∀ Y ∈ diagrams X, ∀ q, 0<q → q≤Q → G r a Y q = G r b Y q)) :
    let H := X.length+m
    let T := min H r
    let N := (diagrams X).card
    let z := jumpSolve step (width X r Q) X.length T H (v 0)
    z.result = v H ∧ z.visits ≤ C+Q+4 ∧
    z.entries ≤ (C+Q+4)*Q*N ∧ z.peak ≤ 2*Q*N := by
  have kc := (k_le_star (valid_length vx)).trans late
  apply jumpSolve_encoded (Label.paired X.length r) (inside X Q)
  · exact inside_closed
  · intro a b lo hi lo' hi'
    exact (compare a b lo hi lo' hi').trans (rectangle_eq_iff sx r a b Q)
  · exact compute
  · intro i _
    rw [Nat.mul_comm Q]
    exact width_le _ _ _ _
  · exact kc
  · omega
  · omega
  · omega
  · intro ok
    exact inside_period vx sx td tj late (by omega)


theorem remove_pairs (vx : Valid X) (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (pos : 0<Q) (size : X.length+m+u = r+Q)
    (p : Nat) (fitsCut : 2*p ≤ min (m+X.length) r - C) :
    grundy (r-2*p) (board X (m-2*p) u) = grundy r (board X m u) := by
  have ka := valid_length vx
  have kc := (k_le_star ka).trans late
  induction p generalizing m r with
  | zero => simp
  | succ p ih =>
    have h := ih (m:=m-2) (r:=r-2) (by omega) (by omega)
    have e := root_period (m:=m-2) (r:=r-2) (u:=u) (Q:=Q) vx le_rfl le_rfl
      ka td tj (by omega) (by omega) (by omega)
    rw [show m-2+2=m by omega,show r-2+2=r by omega] at e
    rw [show r-2*(p+1)=r-2-2*p by omega,show m-2*(p+1)=m-2-2*p by omega]
    exact h.trans e

/-- Applying the finite table evaluator after maximal arithmetic compression
returns the original Grundy value. The entry bound refers to the evaluated
table, and the last bound to adjacent pages (not the full cache). -/
theorem board_cap (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C) (pos : 0<Q)
    (size : X.length+m+u = r+Q) :
    let s := shift C (min (m+X.length) r)
    let N := (diagrams X).card
    fullValue X (r-s) (m-s) u = grundy r (board X m u) ∧
    (evalOrder X (r-s) (X.length+(m-s)) (X.length+(m-s)+u-(r-s))).length ≤
      (C+Q+2)*Q*N ∧
    ∀ h, (pairPages X (r-s) Q h).card ≤ 2*Q*N := by
  let s := shift C (min (m+X.length) r)
  have kc := (k_le_star (valid_length vx)).trans late
  have bounds := compress_bounds kc (m:=m) (r:=r) (u:=u) (Q:=Q) (by omega)
  dsimp only at bounds ⊢
  refine ⟨?_,?_,?_⟩
  · rw [fullValue_correct sx]
    exact remove_pairs vx td tj late pos size _ (shift_spec C _).1
  · have count : X.length+(m-s)+1 ≤ C+Q+2 := by unfold s; omega
    have e : X.length+(m-s)+u-(r-s)=Q := by unfold s; omega
    change (evalOrder X (r-s) (X.length+(m-s)) (X.length+(m-s)+u-(r-s))).length ≤ _
    rw [e,evalOrder_length,table_card]
    have cost := Finset.sum_le_card_nsmul (Finset.range (X.length+(m-s)+1))
      (width X (r-s) Q) _ (fun h _ => width_le X (r-s) Q h)
    rw [Nat.nsmul_eq_mul,Finset.card_range] at cost
    refine cost.trans ?_
    rw [Nat.mul_comm (diagrams X).card Q,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q count)
  · intro h
    rw [Nat.mul_assoc,Nat.mul_comm Q]
    exact pair_le _ _ _ _

#print axioms inside_closed
#print axioms rectangle_eq_iff
#print axioms inside_period
#print axioms board_jump
#print axioms remove_pairs
#print axioms board_cap
end GalesNim.Threshold.Dam.Work
