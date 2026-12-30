module

public import GalesNimDamBase

@[expose] public section
namespace GalesNim.Threshold.Dam.Work

/-- The largest admissible even compression, including zero when T < C. -/
def shift (C T : Nat) : Nat := 2 * ((T-C) / 2)

theorem shift_spec (C T : Nat) :
    shift C T ≤ T-C ∧ shift C T % 2 = 0 ∧
    T-shift C T ≤ C+1 ∧
    (∀ s, s ≤ T-C → s % 2 = 0 → s ≤ shift C T) := by
  unfold shift
  exact ⟨by omega, by omega, by omega, fun _ _ _ => by omega⟩

/-- Arithmetic reduction keeps the surplus and the number of fringe layers.
The height bound counts layer zero. -/
theorem compress_bounds {m u r k Q C : Nat}
    (hk : k ≤ C) (hq : m+k+u = r+Q) :
    let H := m+k
    let T := min H r
    let s := shift C T
    s ≤ m ∧ s ≤ r ∧
    m-s+k+u = r-s+Q ∧
    min (m-s+k) (r-s) = T-s ∧
    m-s+k-(T-s) = H-T ∧ H-T ≤ Q ∧
    m-s+k+1 ≤ C+Q+2 := by
  have := shift_spec C (min (m+k) r)
  dsimp only
  omega

/-- After reducing both the threshold and the unit count by the excess
over the hard count, *all* multiplicities are bounded by the small parameters. -/
theorem trim_bounds {m u r k Q C : Nat}
    (hk : k ≤ C) (hq : m+k+u = r+Q) :
    let s := shift C (min (m+k) r)
    let e := r-s-(m-s+k)
    e ≤ u ∧ u-e ≤ Q ∧ r-s-e ≤ C+Q+1 ∧
    m-s+k+1 ≤ C+Q+2 ∧ m-s+k+(u-e) = r-s-e+Q := by
  have h := compress_bounds hk hq
  dsimp only at h ⊢
  omega

/-- The two-period law on roots with the required guard implies
correctness for the maximal arithmetic compression. -/
theorem compress_root {X : List Nat} {m u r C : Nat}
    (hk : X.length ≤ C)
    (period : ∀ i j, C ≤ min (i+X.length) j →
      grundy j (board X i u) = grundy (j+2) (board X (i+2) u)) :
    let s := shift C (min (m+X.length) r)
    grundy (r-s) (board X (m-s) u) = grundy r (board X m u) := by
  have aux (p i j : Nat) (hp : 2*p ≤ min (i+X.length) j - C) :
      grundy (j-2*p) (board X (i-2*p) u) = grundy j (board X i u) := by
    induction p generalizing i j with
    | zero => simp
    | succ p ih =>
      have t := ih (i-2) (j-2) (by omega)
      have w := period (i-2) (j-2) (by omega)
      rw [show j-2+2=j by omega, show i-2+2=i by omega] at w
      rw [show j-2*(p+1)=j-2-2*p by omega, show i-2*(p+1)=i-2-2*p by omega]
      exact t.trans w
  exact aux _ m r (shift_spec C _).1

/-- Layer updates need only be deterministic on the actual full rectangles. -/
def Common {α : Type} (v : Nat → α) (k T : Nat) : Prop :=
  ∀ i j, k ≤ i → i < T → k ≤ j → j < T → v i = v j → v (i+1) = v (j+1)

theorem paired_common {ι : Type} {k T : Nat} {rank : ι → Nat}
    {v : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
    (a : GaleLayers.Paired k T rank v S) : Common v k T := by
  intro i j ki it kj jt eq
  have all (n : Nat) : ∀ x, rank x ≤ n → v (i+1) x = v (j+1) x := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x xn
      have low (y : ι) (now : a.now x y) : v (i+1) y = v (j+1) y :=
        ih (rank y) (lt_of_lt_of_le (a.low x y now) xn) y le_rfl
      have same : S (i+1) x = S (j+1) x := by
        funext w
        apply propext
        rw [a.side _ (by omega) (by omega), a.side (j+1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel,eq]
        apply or_congr_right
        apply or_congr_left
        apply exists_congr
        intro y
        apply and_congr_right
        intro h
        rw [low _ h]
      have left := a.rule (i+1) (by omega) (by omega) x
      have right := a.rule (j+1) (by omega) (by omega) x
      simp only [Nat.add_sub_cancel,same,eq] at left right
      exact GaleLayers.unique left right
  exact funext fun x => all _ x le_rfl

theorem paired_guard {ι : Type} {k T C : Nat} {rank : ι → Nat}
    {v : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
    (a : GaleLayers.Paired k T rank v S)
    (late : C+2 ≤ T)
    (bound : ∀ x, k+2*rank x ≤ C ∨ k+rank x+v C x ≤ C) :
    v C = v (C+2) := by
  funext x
  rcases bound x with b | b
  · exact GaleLayers.doubleRank a (rank x) x le_rfl C b late
  · exact GaleLayers.targetRank a (rank x + v C x) x (v C x) le_rfl C
      (by omega) late (min_le_left _ _)

theorem even_repeat {α : Type} {v : Nat → α} {k T : Nat}
    (rule : Common v k T) {i : Nat} (ki : k ≤ i) (seen : v i = v (i+2))
    (p : Nat) (le : i+2*p ≤ T) : v (i+2*p) = v i := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := ih (by omega)
    have s := rule (i+2*p) i (by omega) (by omega) ki (by omega) e
    have d := rule (i+2*p+1) (i+1) (by omega) (by omega) (by omega) (by omega) s
    rw [show i+2*(p+1) = i+2*p+1+1 by omega]
    exact d.trans seen.symm

/-- Both physical slots remain correct across an observed jump. -/
theorem jump_slots {α : Type} {v : Nat → α} {k T i : Nat}
    (rule : Common v k T) (ki : k ≤ i) (room : i+2 ≤ T)
    (seen : v i = v (i+2)) :
    let s := shift (i+2) T
    v (i+2+s) = v (i+2) ∧ v (i+1+s) = v (i+1) ∧
    (i+2+s)%2 = (i+2)%2 ∧ i+2+s ≤ T ∧ T-(i+2+s) ≤ 1 := by
  have hs := shift_spec (i+2) T
  generalize h : shift (i+2) T = s at *
  dsimp only
  obtain ⟨p, hp⟩ : ∃ p, s=2*p := ⟨s/2, by omega⟩
  have e : v (i+s) = v i := by
    rw [hp]
    exact even_repeat rule ki seen p (by omega)
  have s1 := rule (i+s) i (by omega) (by omega) ki (by omega) e
  have s2 := rule (i+s+1) (i+1) (by omega) (by omega) (by omega) (by omega) s1
  rw [show i+1+s=i+s+1 by omega,show i+2+s=i+s+1+1 by omega]
  exact ⟨s2,s1,by omega,by omega,by omega⟩

/-- Cost of a layer transition in the two-slot model. The first layer has no predecessor. -/
def slots (width : Nat → Nat) (i : Nat) : Nat :=
  width i + if i = 0 then 0 else width (i-1)

/-- This is a mathematical count of live values. The comparison can read the
old slot before it is overwritten. Allocator capacity and runtime overhead are
outside this model. -/
structure Report (α : Type) where
  result : α
  visits : Nat
  entries : Nat
  peak : Nat

variable {α : Type}

def tick (width : Nat → Nat) (h : Nat) (r : Report α) : Report α :=
  ⟨r.result, r.visits+1, r.entries + width h, max r.peak (slots width h)⟩

/-- Continue from an already computed layer. Only the previous layer enters
the update. Observed cost is added exactly once for the layer just produced. -/
def roll (step : Nat → α → α) (width : Nat → Nat) :
    Nat → Nat → α → Report α
  | 0, _, a => ⟨a,0,0,0⟩
  | n+1, i, a => tick width (i+1) (roll step width n (i+1) (step i a))

/-- Search for the first repeated layer at distance two, comparing complete
layers only in the range [k,T]. After a jump the unaccelerated sweep resumes
at the translated index. The formula for the skip uses no onset bound. -/
def scan [DecidableEq α] (step : Nat → α → α) (width : Nat → Nat) (k T : Nat) :
    Nat → Nat → α → α → Report α
  | 0, _, _, b => ⟨b,0,0,0⟩
  | n+1, i, a, b =>
    let c := step (i+1) b
    tick width (i+2)
      (if k ≤ i ∧ i+2 ≤ T ∧ a = c then
         let s := shift (i+2) T
         roll step width (n-s) (i+2+s) c
       else scan step width k T n (i+1) b c)

/-- Entry point, including the cases H = 0,1. -/
def jumpSolve [DecidableEq α] (step : Nat → α → α) (width : Nat → Nat)
    (k T H : Nat) (init : α) : Report α :=
  tick width 0 (match H with
    | 0 => ⟨init,0,0,0⟩
    | n+1 => tick width 1 (scan step width k T n 0 init (step 0 init)))

structure Good (r : Report α) (target : α) (limit capacity : Nat) : Prop where
  value : r.result = target
  count : r.visits ≤ limit
  work : r.entries ≤ r.visits * capacity
  storage : r.peak ≤ 2 * capacity

variable {v : Nat → α} {step : Nat → α → α} {width : Nat → Nat}
  {H C k T Q N M : Nat}

private theorem finish (a : α) (l m : Nat) :
    Good ⟨a,0,0,0⟩ a l m :=
  ⟨rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

private theorem Good.tick_le {r : Report α} {target : α} {l l' i : Nat}
    (g : Good r target l M) (more : l+1 ≤ l')
    (cap : ∀ j ≤ H, width j ≤ M) (le : i ≤ H) :
    Good (tick width i r) target l' M := by
  have a := cap i le
  have b := cap (i-1) (by omega)
  refine ⟨g.value, Nat.le_trans (Nat.succ_le_succ g.count) more, ?_, ?_⟩
  · simp only [tick,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add g.work a
  · simp only [tick,slots]
    have := g.storage
    split <;> omega

/-- The update at index i reads layer i and constructs layer i+1.
In the fringe this may depend on i. -/
def Computes (step : Nat → α → α) (v : Nat → α) (H : Nat) : Prop :=
  ∀ i, i < H → step i (v i) = v (i+1)

theorem roll_spec (rule : Computes step v H)
    (cap : ∀ j ≤ H, width j ≤ M)
    (n i : Nat) (endAt : i+n = H) :
    Good (roll step width n i (v i)) (v H) n M := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at endAt
    subst i
    exact finish _ _ _
  | succ n ih =>
    rw [roll,rule i (by omega)]
    exact (ih (i+1) (by omega)).tick_le le_rfl cap (by omega)

private theorem scan_spec [DecidableEq α] (rule : Computes step v H)
    (cap : ∀ j ≤ H, width j ≤ M) (common : Common v k T)
    (kc : k ≤ C) (th : T ≤ H)
    (repeatAt : C+2 ≤ T → v C = v (C+2))
    (n i : Nat) (endAt : i+1+n = H) (prior : C+2 ≤ T → i ≤ C) :
    Good (scan step width k T n i (v i) (v (i+1))) (v H) (C+4+(H-T)-(i+2)) M := by
  induction n generalizing i with
  | zero =>
    have e : i+1 = H := by omega
    rw [scan,e]
    exact finish _ _ _
  | succ n ih =>
    rw [scan]
    dsimp only
    rw [rule (i+1) (by omega)]
    have early : i ≤ C ∨ T < C+2 := by omega
    split
    next eq =>
      obtain ⟨lo,hi,seen⟩ := eq
      have j := jump_slots common lo hi seen
      dsimp only at j
      rw [← j.1]
      have rr := roll_spec rule cap (n-shift (i+2) T) (i+2+shift (i+2) T) (by omega)
      exact rr.tick_le (by omega) cap (by omega)
    next neq =>
      have prior' : C+2 ≤ T → i+1 ≤ C := by
        intro ok
        have := prior ok
        by_contra! large
        have e : i=C := by omega
        subst i
        exact neq ⟨kc,ok,repeatAt ok⟩
      have rr := ih (i+1) (by omega) prior'
      exact rr.tick_le (by omega) cap (by omega)

/-- The algorithm computes the actual final layer. The rows visited and peak
live-value counts include the initial layers and the fringe. -/
theorem jumpSolve_spec [DecidableEq α] (rule : Computes step v H)
    (cap : ∀ j ≤ H, width j ≤ Q*N) (common : Common v k T)
    (kc : k ≤ C) (th : T ≤ H) (fringe : H-T ≤ Q)
    (repeatAt : C+2 ≤ T → v C = v (C+2)) :
    let r := jumpSolve step width k T H (v 0)
    r.result = v H ∧ r.visits ≤ C+Q+4 ∧
    r.entries ≤ (C+Q+4)*Q*N ∧ r.peak ≤ 2*Q*N := by
  have g : Good (jumpSolve step width k T H (v 0)) (v H) (C+Q+4) (Q*N) := by
    cases H with
    | zero =>
      exact (finish (v 0) 0 (Q*N)).tick_le (by omega) cap le_rfl
    | succ n =>
      simp only [jumpSolve,rule 0 (by omega)]
      have rr := scan_spec rule cap common kc th repeatAt n 0 (by omega) (by omega)
      have f := rr.tick_le (l':=C+Q+3) (i:=1) (by omega) cap (by omega)
      exact f.tick_le le_rfl cap (by omega)
  refine ⟨g.value,g.count,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact g.work.trans (Nat.mul_le_mul_right _ g.count)
  · rw [Nat.mul_assoc]
    exact g.storage

section Restricted
variable {ι : Type} {rank : ι → Nat} {G : Nat → ι → Nat}
  {S : Nat → ι → Nat → Prop}

/-- Restrict to a dependency-closed rectangle without requiring an equality
test or a finite enumeration on the ambient label space. -/
def restrictPaired (a : GaleLayers.Paired k T rank G S)
    (P : ι → Prop)
    (closed : ∀ x, P x → ∀ y, a.now x y ∨ a.lag x y → P y) :
    GaleLayers.Paired k T (fun x : Subtype P => rank x.val)
      (fun h (x : Subtype P) => G h x.val) (fun h x => S h x.val) where
  pos x := a.pos x.val
  rule h lo hi x := a.rule h lo hi x.val
  fixed x := a.fixed x.val
  now x y := a.now x.val y.val
  lag x y := a.lag x.val y.val
  low x y := a.low x.val y.val
  paired x y := a.paired x.val y.val
  side h lo hi x w := by
    rw [a.side h lo hi]
    constructor
    · rintro (fixed | ⟨y,now,read⟩ | ⟨y,lag,read⟩)
      · exact .inl fixed
      · exact .inr (.inl ⟨⟨y,closed x.val x.property y (.inl now)⟩,now,read⟩)
      · exact .inr (.inr ⟨⟨y,closed x.val x.property y (.inr lag)⟩,lag,read⟩)
    · rintro (fixed | ⟨y,now,read⟩ | ⟨y,lag,read⟩)
      · exact .inl fixed
      · exact .inr (.inl ⟨y.val,now,read⟩)
      · exact .inr (.inr ⟨y.val,lag,read⟩)

/-- A uniform rank bound R and value bound U give the manuscript cutoff
k+R+min R U. Only the common labels have to satisfy these bounds. -/
theorem jumpSolve_paired {R U : Nat}
    (a : GaleLayers.Paired k T rank G S) (P : ι → Prop)
    [DecidableEq (Subtype P → Nat)]
    (closed : ∀ x, P x → ∀ y, a.now x y ∨ a.lag x y → P y)
    (bounded : ∀ x, P x → rank x ≤ R)
    (values : ∀ i, k ≤ i → i ≤ T → ∀ x, P x → G i x ≤ U)
    (advance : Nat → (Subtype P → Nat) → Subtype P → Nat)
    (compute : Computes advance (fun h (x : Subtype P) => G h x.val) H)
    (cap : ∀ j ≤ H, width j ≤ Q*N) (th : T ≤ H) (fringe : H-T ≤ Q) :
    let C' := k+R+min R U
    let r := jumpSolve advance width k T H (fun x => G 0 x.val)
    r.result = (fun x => G H x.val) ∧ r.visits ≤ C'+Q+4 ∧
    r.entries ≤ (C'+Q+4)*Q*N ∧ r.peak ≤ 2*Q*N := by
  let b := restrictPaired a P closed
  refine jumpSolve_spec compute cap (paired_common b) (by omega) th fringe ?_
  intro late
  apply paired_guard b late
  intro x
  have := bounded x.val x.property
  have high := values (k+R+min R U) (by omega) (by omega) x.val x.property
  omega

/-- Encodings may change at the two ends of the table. Only within the
full-rectangle interval do we ask that equality of encoded states be
equivalent to pointwise equality on the closed set of labels. A containing
Paired instance can extend beyond T and include infinitely many labels. -/
theorem jumpSolve_encoded [DecidableEq α] {r : Nat}
    (a : GaleLayers.Paired k r rank G S) (P : ι → Prop)
    (closed : ∀ x, P x → ∀ y, a.now x y ∨ a.lag x y → P y)
    (exactOn : ∀ i j, k ≤ i → i ≤ T → k ≤ j → j ≤ T →
      (v i = v j ↔ ∀ x, P x → G i x = G j x))
    (compute : Computes step v H) (cap : ∀ j ≤ H, width j ≤ Q*N)
    (kc : k ≤ C) (tr : T ≤ r) (th : T ≤ H) (fringe : H-T ≤ Q)
    (late : C+2 ≤ T → ∀ x, P x → G C x = G (C+2) x) :
    let z := jumpSolve step width k T H (v 0)
    z.result = v H ∧ z.visits ≤ C+Q+4 ∧
    z.entries ≤ (C+Q+4)*Q*N ∧ z.peak ≤ 2*Q*N := by
  refine jumpSolve_spec compute cap ?_ kc th fringe ?_
  · intro i j ki it kj jt eq
    have e := (exactOn i j ki it.le kj jt.le).mp eq
    have ee : (fun x : Subtype P => G i x.val) = (fun x : Subtype P => G j x.val) :=
      funext fun x => e x.val x.property
    have next := paired_common (restrictPaired a P closed) i j ki (by omega) kj (by omega) ee
    exact (exactOn _ _ (by omega) (by omega) (by omega) (by omega)).mpr
      (fun x hx => congrFun next ⟨x,hx⟩)
  · intro ok
    exact (exactOn C (C+2) kc (by omega) (by omega) ok).mpr (late ok)

end Restricted

/-- Width of a shape-indexed layer, allowing the initially truncated set of
shapes and a shrinking upper fringe. -/
def cells (n : Nat → Nat) (Q r i : Nat) := n i * (Q-(i-r-1))

theorem cells_cap {n : Nat → Nat} (counts : ∀ i, n i ≤ N) (r Q i : Nat) :
    cells n Q r i ≤ Q*N := by
  rw [Nat.mul_comm Q]
  exact Nat.mul_le_mul (counts i) (Nat.sub_le _ _)

/-- Running the same two-slot sweep on the already shortened input.
The cap algorithm needs at most C+Q+2 layers, slightly fewer than Jump. -/
theorem capSolve_spec {m u r : Nat} (hk : k ≤ C) (hq : m+k+u = r+Q)
    (rule : Computes step v (m-shift C (min (m+k) r)+k))
    (cap : ∀ j ≤ m-shift C (min (m+k) r)+k, width j ≤ Q*N) :
    let H' := m-shift C (min (m+k) r)+k
    let z := tick width 0 (roll step width H' 0 (v 0))
    z.result = v H' ∧ z.visits ≤ C+Q+2 ∧
    z.entries ≤ (C+Q+2)*Q*N ∧ z.peak ≤ 2*Q*N := by
  let h := m-shift C (min (m+k) r)+k
  have count : h+1 ≤ C+Q+2 := (compress_bounds hk hq).2.2.2.2.2.2
  have out := roll_spec rule cap h 0 (Nat.zero_add _)
  have g := out.tick_le (i:=0) count cap (Nat.zero_le _)
  refine ⟨g.value,g.count,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact g.work.trans (Nat.mul_le_mul_right _ g.count)
  · rw [Nat.mul_assoc]
    exact g.storage

#print axioms shift_spec
#print axioms compress_bounds
#print axioms trim_bounds
#print axioms compress_root
#print axioms paired_common
#print axioms paired_guard
#print axioms jump_slots
#print axioms roll_spec
#print axioms jumpSolve_spec
#print axioms jumpSolve_paired
#print axioms jumpSolve_encoded
#print axioms cells_cap
#print axioms capSolve_spec
end GalesNim.Threshold.Dam.Work

namespace GalesNim.Threshold.Dam
def stairs : ℕ → List ℕ
  | 0 => []
  | n+1 => (n+1) :: stairs n

def firstSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => firstSum f n + f (n+1)

end GalesNim.Threshold.Dam
