module
public import GalesNimDamSweep

@[expose] public section
namespace GalesNim.Threshold.Dam.Work
open Finset

variable {X : List Nat} {r Q m u D j C : Nat}

private theorem full_layer {h : Nat} (lo : X.length ≤ h) (hi : h ≤ r) :
    layer X r Q h = diagrams X ×ˢ Icc 1 Q := by
  rw [layer,shapes_full lo,Nat.sub_eq_zero_of_le hi,Nat.max_eq_left (by decide)]

theorem compare_pages {a b : Nat} (ka : X.length ≤ a) (ar : a ≤ r)
    (kb : X.length ≤ b) (br : b ≤ r) :
    specPage X r Q a = specPage X r Q b ↔
      ∀ Y ∈ diagrams X, ∀ q, 0<q → q≤Q → G r a Y q = G r b Y q := by
  constructor
  · intro eq Y mem q pos small
    have hy : (Y,q) ∈ diagrams X ×ˢ Icc 1 Q := mem_product.mpr ⟨mem,mem_Icc.mpr ⟨pos,small⟩⟩
    have left := lookup_spec (show (Y,q) ∈ layer X r Q a by rw [full_layer ka ar]; exact hy)
    have right := lookup_spec (show (Y,q) ∈ layer X r Q b by rw [full_layer kb br]; exact hy)
    rw [eq] at left
    exact left.symm.trans right
  · intro same
    rw [specPage,specPage,full_layer ka ar,full_layer kb br]
    apply Finset.image_congr
    rintro ⟨Y,q⟩ mem
    obtain ⟨m,qm⟩ := mem_product.mp mem
    simp only [answerAt,same Y m q (mem_Icc.mp qm).1 (mem_Icc.mp qm).2]

/-- All inputs to Jump are computable from the board. In particular no
onset estimate, recurrence oracle or supplied equality predicate occurs. -/
def jumpBoard (X : List Nat) (r m Q : Nat) : Report Buffer :=
  jumpSolve (nextPage X r Q) (width X r Q) X.length (min (X.length+m) r)
    (X.length+m) (sweep X r Q 0 ∅)

def rollBoard (X : List Nat) (r m Q : Nat) : Report Buffer :=
  tick (width X r Q) 0 (roll (nextPage X r Q) (width X r Q)
    (X.length+m) 0 (sweep X r Q 0 ∅))

def capBoard (X : List Nat) (r m Q C : Nat) : Report Buffer :=
  let s := shift C (min (m+X.length) r)
  let e := r-s-(m-s+X.length)
  rollBoard X (r-s-e) (m-s) Q

theorem root_lookup (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    lookupKey (specPage X r Q (X.length+m)) (X,Q) = grundy r (board X m u) := by
  have f : fits X X := (fits_columns vx sx sx).mpr (fun _ => le_rfl)
  have mem : (X,Q) ∈ layer X r Q (X.length+m) :=
    mem_product.mpr ⟨mem_shapes.mpr ⟨⟨vx,f⟩,sx,Nat.le_add_right _ _⟩,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  rw [lookup_spec mem]
  change grundy r (board X (X.length+m-X.length) (r+Q-(X.length+m))) = _
  rw [show X.length+m-X.length=m by omega,show r+Q-(X.length+m)=u by omega]

theorem jump_correct (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := jumpBoard X r m Q
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ z.visits ≤ C+Q+4 ∧
      z.entries ≤ (C+Q+4)*Q*N ∧ z.peak ≤ 2*Q*N := by
  have init : sweep X r Q 0 ∅ = specPage X r Q 0 :=
    sweep_correct sx size (Nat.zero_le _) (by simp)
  have g := board_jump vx sx td tj late size (nextPage_computes sx size)
    (fun _ _ ka ar kb br => compare_pages ka (le_min_iff.mp ar).2 kb (le_min_iff.mp br).2)
  dsimp only [jumpBoard]
  rw [init]
  exact ⟨(congrArg (fun t => lookupKey t (X,Q)) g.1).trans (root_lookup vx sx pos size),g.2⟩

private theorem roll_count (step : Nat → Buffer → Buffer) (w : Nat → Nat) (n i : Nat)
    (a : Buffer) :
    (roll step w n i a).visits = n ∧
    (roll step w n i a).entries = ∑ j ∈ range n, w (i+1+j) := by
  induction n generalizing i a with
  | zero => simp [roll]
  | succ n ih =>
    rw [roll,tick]
    simp only [(ih (i+1) (step i a)).1,(ih (i+1) (step i a)).2,true_and]
    rw [sum_range_succ']
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]

theorem roll_correct (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := rollBoard X r m Q
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ z.visits = X.length+m+1 ∧
      z.entries = (table X r (X.length+m) Q).card ∧ z.peak ≤ 2*Q*(diagrams X).card := by
  have init : sweep X r Q 0 ∅ = specPage X r Q 0 :=
    sweep_correct sx size (Nat.zero_le _) (by simp)
  have w : ∀ h ≤ X.length+m, width X r Q h ≤ (diagrams X).card * Q :=
    fun _ _ => width_le _ _ _ _
  have g := roll_spec (nextPage_computes sx size) w (X.length+m) 0 (Nat.zero_add _)
  have count := roll_count (nextPage X r Q) (width X r Q) (X.length+m) 0 (specPage X r Q 0)
  dsimp only [rollBoard]
  rw [init]
  refine ⟨(congrArg (fun t => lookupKey t (X,Q)) g.value).trans (root_lookup vx sx pos size),
    congrArg (· + 1) count.1,?_,?_⟩
  · rw [tick,table_card]
    simp only [count.2]
    rw [sum_range_succ']
    simp [width,Nat.add_comm 1]
  · have hi := g.storage
    have lo := width_le X r Q 0
    rw [tick,Nat.mul_assoc,Nat.mul_comm Q]
    simp only [slots,ite_true,Nat.add_zero]
    omega

theorem trim_correct {e : Nat} (fit : e ≤ u) (amount : e = r-(m+X.length)) :
    grundy (r-e) (board X m (u-e)) = grundy r (board X m u) := by
  by_cases z : e = 0
  · simp [z]
  have f : board X m u = List.replicate e 1 ++ board X m (u-e) := by
    simp only [board,←List.append_assoc,←List.replicate_add, Nat.add_sub_of_le fit]
  have eq := grundy_pad_units (r-e) e (board X m (u-e)) (by rw [board_hard];omega)
  rw [f,show r-e+e=r by omega] at *
  exact eq.symm

theorem cap_correct (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := capBoard X r m Q C
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ z.visits ≤ C+Q+2 ∧
      z.entries ≤ (C+Q+2)*Q*N ∧ z.peak ≤ 2*Q*N := by
  let s := shift C (min (m+X.length) r)
  let e := r-s-(m-s+X.length)
  have kc := (k_le_star (List.length_le_sum_of_one_le X vx)).trans late
  obtain ⟨he,_,_,count,sz⟩ := trim_bounds kc (m:=m) (r:=r) (u:=u) (Q:=Q) (by omega)
  have g := roll_correct vx sx pos (m:=m-s) (u:=u-e) (r:=r-s-e) (by unfold e s;omega)
  have root := remove_pairs vx td tj late pos size _ (shift_spec C _).1
  refine ⟨g.1.trans ((trim_correct he rfl).trans root),g.2.1.le.trans (by unfold s;omega),
    g.2.2.1.le.trans ?_,g.2.2.2⟩
  rw [table_card]
  have cost := Finset.sum_le_card_nsmul (range (X.length+(m-s)+1))
    (width X (r-s-e) Q) _ (fun h _ => width_le X (r-s-e) Q h)
  rw [Nat.nsmul_eq_mul,card_range,Nat.mul_comm (diagrams X).card Q,←Nat.mul_assoc] at cost
  exact cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (by unfold s;omega)))

#print axioms compare_pages
#print axioms jump_correct
#print axioms roll_correct
#print axioms trim_correct
#print axioms cap_correct
end GalesNim.Threshold.Dam.Work
