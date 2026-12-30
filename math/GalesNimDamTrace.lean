module
public import GalesNimDamJump
public import GalesNimDamWorkCost

@[expose] public section
namespace GalesNim.Threshold.Dam.Work
open Finset

/-! Trace the same scheduled cell keys and the same branch test as scan.
The trace is a mathematical observation of a run, not live solver storage.
Costs are those of the grouped successor and indexed-access model. -/

def fromKey (r : ℕ) (p : Index) : Cell :=
  ⟨p.2.1,p.1-p.2.1.length,r+p.2.2-p.1,r⟩

def visit (X : List ℕ) (r Q h : ℕ) : List Cell :=
  (schedule X r Q h).map fun i => fromKey r (unpackId i)

def rollLog (X : List ℕ) (r Q : ℕ) : ℕ → ℕ → List Cell
  | 0, _ => []
  | n+1, i => visit X r Q (i+1) ++ rollLog X r Q n (i+1)

def scanLog (X : List ℕ) (r Q T : ℕ) : ℕ → ℕ → Buffer → Buffer → List Cell
  | 0, _, _, _ => []
  | n+1, i, a, b =>
    let c := nextPage X r Q (i+1) b
    visit X r Q (i+2) ++
      if X.length ≤ i ∧ i+2 ≤ T ∧ a = c then
        let s := shift (i+2) T
        rollLog X r Q (n-s) (i+2+s)
      else scanLog X r Q T n (i+1) b c

def jumpLog (X : List ℕ) (r m Q : ℕ) :=
  let a := sweep X r Q 0 ∅
  visit X r Q 0 ++ (Nat.casesOn (motive := fun _ => List Cell) (X.length+m) []
    (fun n => visit X r Q 1 ++ scanLog X r Q (min (X.length+m) r) n 0 a (nextPage X r Q 0 a)))

def capLog (X : List ℕ) (r m Q C : ℕ) :=
  let s := shift C (min (m+X.length) r)
  let e := r-s-(m-s+X.length)
  visit X (r-s-e) Q 0 ++ rollLog X (r-s-e) Q (X.length+(m-s)) 0

def Accounts (X : List ℕ) (xs : List Cell) (z : Report Buffer) :=
  xs.length = z.entries ∧ ∀ c ∈ xs, Eligible X c

variable {X : List ℕ} {r m Q u C D j : ℕ}

private theorem visit_tick {h : ℕ} {xs : List Cell} {z : Report Buffer}
    (g : Accounts X xs z) :
    Accounts X (visit X r Q h ++ xs) (tick (width X r Q) h z) := by
  refine ⟨by simp only [List.length_append,visit,List.length_map,schedule_length,g.1,tick,add_comm],
    ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with e|e
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
    obtain ⟨⟨Y,q⟩,mem,rfl⟩ := mem_image.mp ((mem_sort _).mp hi)
    obtain ⟨shape,range⟩ := mem_product.mp mem
    obtain ⟨⟨v,f⟩,_,len⟩ := mem_shapes.mp shape
    have lo : max 1 (h-r) ≤ q := (mem_Icc.mp range).1
    change Y.length ≤ h at len
    exact ⟨v,f,show r < Y.length+(h-Y.length)+(r+q-h) by omega⟩
  · exact g.2 c e

private theorem roll_accounts (X : List ℕ) (r Q n i : ℕ) (a : Buffer) :
    Accounts X (rollLog X r Q n i) (roll (nextPage X r Q) (width X r Q) n i a) := by
  induction n generalizing i a with
  | zero => simp [Accounts,rollLog,roll]
  | succ n ih =>
    rw [rollLog,roll]
    exact visit_tick (ih _ _)

private theorem scan_accounts (X : List ℕ) (r Q T n i : ℕ) (a b : Buffer) :
    Accounts X (scanLog X r Q T n i a b)
      (scan (nextPage X r Q) (width X r Q) X.length T n i a b) := by
  induction n generalizing i a b with
  | zero => simp [Accounts,scanLog,scan]
  | succ n ih =>
    rw [scanLog,scan]
    apply visit_tick
    split
    · exact roll_accounts _ _ _ _ _ _
    · exact ih _ _ _

theorem jump_accounts (X : List ℕ) (r m Q : ℕ) :
    Accounts X (jumpLog X r m Q) (jumpBoard X r m Q) := by
  unfold jumpLog jumpBoard jumpSolve
  apply visit_tick
  cases X.length+m
  · exact ⟨rfl,by simp⟩
  · exact visit_tick (scan_accounts _ _ _ _ _ _ _ _)

theorem cap_accounts (X : List ℕ) (r m Q C : ℕ) :
    Accounts X (capLog X r m Q C) (capBoard X r m Q C) :=
  visit_tick (roll_accounts _ _ _ _ _ _)

def traceAt (xs : List Cell) (i : ℕ) := xs[i]?.getD ⟨[],0,0,0⟩

def Charged (X : List ℕ) (Q : ℕ) (xs : List Cell) (z : Report Buffer) : Prop :=
  let N := (diagrams X).card
  let time := timeLimit N X.sum X.length Q
  xs.length = z.entries ∧ totalTime X (traceAt xs) xs.length ≤ time ∧
    totalWords X z.peak ≤ 7*N*(X.sum+1+Q) ∧
    ∀ L, bitCharges X (traceAt xs) xs.length Q L ≤
      L^2 + time * (workingBits N X.sum Q)^2

private theorem charged_of_accounts {xs : List Cell} {z : Report Buffer}
    (acc : Accounts X xs z) (entries : z.entries ≤ (C+Q+4)*Q*(diagrams X).card)
    (peak : z.peak ≤ 2*Q*(diagrams X).card) (cut : C ≤ 3*X.sum+2*Q) :
    Charged X Q xs z := by
  have ok : ∀ i < xs.length, Eligible X (traceAt xs i) := by
    intro i hi
    simp only [traceAt,List.getElem?_eq_getElem hi,Option.getD_some]
    exact acc.2 _ (List.getElem_mem hi)
  have count := acc.1.le.trans entries
  exact ⟨acc.1,time_bound _ ok count cut,space_bound X peak,fun L => bit_bound _ L ok count cut⟩

/-- Only word charges are claimed for Jump. The small-address bit
bound is used for Cap after compression. -/
theorem jump_word_cost (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := jumpBoard X r m Q
    let log := jumpLog X r m Q
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ log.length = z.entries ∧
      totalTime X (traceAt log) log.length ≤ timeLimit N X.sum X.length Q ∧
      totalWords X z.peak ≤ 7*N*(X.sum+1+Q) := by
  obtain ⟨_,td⟩ := exists_tri X.sum
  obtain ⟨_,tj⟩ := exists_triK X.sum X.length
  have g := jump_correct vx sx td tj le_rfl pos size
  have h := charged_of_accounts (jump_accounts X r m Q) g.2.2.1 g.2.2.2
    (star_small (List.length_le_sum_of_one_le X vx) _ _)
  exact ⟨g.1,h.1,h.2.1,h.2.2.1⟩

theorem cap_charges (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C) (small : C ≤ 3*X.sum+2*Q)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    lookupKey (capBoard X r m Q C).result (X,Q) = grundy r (board X m u) ∧
      Charged X Q (capLog X r m Q C) (capBoard X r m Q C) := by
  have g := cap_correct vx sx td tj late pos size
  exact ⟨g.1,charged_of_accounts (cap_accounts X r m Q C)
    (g.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (by omega)))) g.2.2.2 small⟩

#print axioms jump_accounts
#print axioms cap_accounts
#print axioms jump_word_cost
#print axioms cap_charges
end GalesNim.Threshold.Dam.Work

namespace GalesNim.Threshold.Dam.Work
def digit (p : ℕ × ℕ) (b : ℕ) : ℕ × ℕ :=
  let t := 4*p.2+b
  let trial := 4*p.1+1
  if trial ≤ t then (2*p.1+1,t-trial) else (2*p.1,t)

def rootDigits : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x => digit (rootDigits n (x/4)) (x%4)

end GalesNim.Threshold.Dam.Work
