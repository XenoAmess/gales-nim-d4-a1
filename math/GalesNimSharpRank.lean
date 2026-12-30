module

public import GalesNimLayerPeriod

@[expose] public section
/-!
Sharp uniform onset for the paired triangular recurrence.
The only import is the frozen layer theorem from the v1.1 archive.
-/
namespace GaleLayers

variable {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}

theorem sharpRank (a : Paired k T rank G S) (n : Nat) :
    ∀ x, rank x ≤ n → ∀ h, k+2*n ≤ h+1 → h+2 ≤ T → G h x = G (h+2) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx h lo hi
    have pos := a.pos x
    have cut (i : Nat) (ci : h-1 ≤ i) (di : i ≤ h) (base : k < i)
        (diff : G i x ≠ G (i+2) x) :=
      retreat a (h:=i) (x:=x) base (by omega)
        (fun e => by omega) diff rfl (by
          intro y lt j j1 j2
          have u := a.pos y
          rw [ih (rank y) (by omega) y (Nat.le_refl _) j (by omega) (by omega)])
    apply Classical.byContradiction
    intro d
    obtain ⟨b,c,f⟩ := cut h (by omega) (by omega) (by omega) d
    by_cases e : h = k+1
    · have m := (a.rule h (by omega) (by omega) x).2 (G (h+1) x) (by omega)
      have absent := (a.rule (h+1) (by omega) (by omega) x).1
      rcases m with s | s
      · rcases (a.side h (by omega) (by omega) x _).mp s with p | ⟨y,u,_⟩ | ⟨y,u,_⟩
        · exact absent (Or.inl ((a.side (h+1) (by omega) (by omega) x _).mpr (Or.inl p)))
        · have := a.low x y u
          have := a.pos y
          omega
        · have := a.pos y
          rcases a.paired x y u with p | p
          · have := a.low x y p
            omega
          · omega
      · omega
    · have p := cut (h-1) (by omega) (by omega) (by omega)
        (by rw [show h-1+2=h+1 by omega]; omega)
      rw [show h-1+1=h by omega,show h-1+2=h+1 by omega] at p
      omega

namespace Sharp

/-- Label i has rank i+1. Its exceptional layer is 2i. -/
def wave (i h : Nat) : Nat :=
  if h = 2*i then i+2 else
  if h < 2*i then i + h%2 else i+1 - h%2

def menu (i h v : Nat) : Prop := v < i ∨ (0 < i ∧ wave (i-1) h = v)

private theorem wave_mex (i h : Nat) (hh : 0 < h) :
    Mex (add (menu i h) (wave i (h-1))) (wave i h) := by
  unfold Mex add menu wave
  constructor
  · repeat' first | omega | split
  · intro j hj
    repeat' first | omega | split at hj | split

/-- Each side menu is finite, with at most i constants and one live dependency. -/
theorem menu_bounded (i h : Nat) : bounded (menu i h) := by
  refine ⟨i + wave (i-1) h + 1, ?_⟩
  intro v hv hv'
  unfold menu at hv'
  omega

def exampleSystem (n T : Nat) :
    Paired 0 T (fun x : Fin n => x.val+1)
      (fun h x => wave x.val h) (fun h x => menu x.val h) where
  pos := by intros; omega
  rule := by intro h hh _ x; exact wave_mex _ h hh
  fixed x v := v < x.val
  now x y := y.val+1=x.val
  lag _ _ := False
  low := by intro x y e; omega
  paired := by intro _ _ e; contradiction
  side := by
    intro h _ _ x v
    change menu x.val h v ↔ v < x.val ∨
      (∃ y : Fin n, y.val+1=x.val ∧ wave y.val h = v) ∨
      (∃ y : Fin n, False ∧ wave y.val (h-1) = v)
    constructor
    · rintro (p | ⟨p,q⟩)
      · exact Or.inl p
      · exact Or.inr (Or.inl ⟨⟨x.val-1,by omega⟩, Nat.sub_add_cancel p, q⟩)
    · rintro (p | ⟨y,e,q⟩ | ⟨_,e,_⟩)
      · exact Or.inl p
      · exact Or.inr ⟨by omega, by rw [show x.val-1=y.val by omega]; exact q⟩
      · exact e.elim

/-- For every rank n>0, a finite paired system has its last possible failure
at h=2n-2. Its agreement thereafter follows from sharpRank. -/
theorem attained (n : Nat) (hn : 0 < n) :
    ∃ (x : Fin n) (G : Nat → Fin n → Nat) (S : Nat → Fin n → Nat → Prop),
      x.val+1=n ∧ (∀ h y, bounded (S h y)) ∧
      (∀ T, Nonempty (Paired 0 T (fun y => y.val+1) G S)) ∧
      G (2*n-2) x ≠ G (2*n) x ∧ ∀ h, 2*n ≤ h+1 → G h x = G (h+2) x := by
  refine ⟨⟨n-1,by omega⟩, fun h y => wave y.val h, fun h y => menu y.val h,
    Nat.sub_add_cancel hn, fun h y => menu_bounded _ _, fun T => ⟨exampleSystem n T⟩, ?_, ?_⟩
  · dsimp only [wave]
    repeat' first | omega | split
  · intro h hh
    exact sharpRank (exampleSystem n (h+2)) n ⟨n-1,by omega⟩
      (show n-1+1 ≤ n by omega) h (by omega) (by omega)

end Sharp

namespace Unpaired

/-- The current value at rank i+1 depends on its own previous value and,
for i>0, the previous value one rank below. -/
def trace (h i : Nat) : Nat :=
  ([[2,0,0],[0,1,1],[1,2,0],[0,0,1],[1,1,2],[0,0,0],[1,1,1]][h]?.getD [])[i]?.getD 0

def options (h i : Nat) : List Nat :=
  if i = 0 then [trace h i] else [trace h i, trace h (i-1)]

theorem steps (h : Fin 6) (i : Fin 3) :
    Mex (fun v => v ∈ options h.val i.val) (trace (h.val+1) i.val) := by
  have allSteps : ∀ a : Fin 6, ∀ b : Fin 3,
      trace (a.val+1) b.val ∉ options a.val b.val ∧
      ∀ j : Fin (trace (a.val+1) b.val), j.val ∈ options a.val b.val := by decide
  exact ⟨(allSteps h i).1, fun j hj => (allSteps h i).2 ⟨j,hj⟩⟩

theorem fails :
    3 + min (trace 4 2) (trace 6 2) ≤ 4 ∧ trace 4 2 ≠ trace 6 2 := by decide

end Unpaired

#print axioms Unpaired.steps
#print axioms Unpaired.fails
#print axioms sharpRank
#print axioms Sharp.menu_bounded
#print axioms Sharp.exampleSystem
#print axioms Sharp.attained
end GaleLayers
