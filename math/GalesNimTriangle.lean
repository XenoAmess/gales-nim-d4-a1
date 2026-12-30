module
public import GalesNimSharpRank

@[expose] public section
/-! Sharp onset if a drop of one rank need not have a same-layer partner. -/
namespace GaleLayers

structure Triangle {ι : Type} (k T : Nat) (rank : ι → Nat)
    (G : Nat → ι → Nat) (S : Nat → ι → Nat → Prop) where
  pos : ∀ x, 0 < rank x
  finite : ∀ h, k < h → h ≤ T → ∀ x, bounded (S h x)
  rule : ∀ h, k < h → h ≤ T → ∀ x, Mex (add (S h x) (G (h-1) x)) (G h x)
  fixed : ι → Nat → Prop
  now : ι → ι → Prop
  lag : ι → ι → Prop
  low : ∀ x y, now x y ∨ lag x y → rank y < rank x
  side : ∀ h, k < h → h ≤ T → ∀ x v, S h x v ↔
    fixed x v ∨ (∃ y, now x y ∧ G h y = v) ∨ (∃ y, lag x y ∧ G (h-1) y = v)

variable {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}

private theorem sameSide (a : Triangle k T rank G S) {i j : Nat} {x : ι}
    (li : k < i) (lj : k < j) (hi : i ≤ T) (hj : j ≤ T)
    (eq : ∀ y, rank y < rank x → G i y = G j y ∧ G (i-1) y = G (j-1) y) :
    S i x = S j x := by
  funext v
  apply propext
  rw [a.side i li hi, a.side j lj hj]
  have d (p q : Nat) (f : ι → Prop) (b : ∀ y, f y → G p y = G q y) :
      (∃ y, f y ∧ G p y = v) ↔ ∃ y, f y ∧ G q y = v := by
    apply exists_congr
    intro y
    exact and_congr_right fun hy => by rw [b y hy]
  rw [d i j (a.now x) (fun y h => (eq y (a.low x y (.inl h))).1),
      d (i-1) (j-1) (a.lag x) (fun y h => (eq y (a.low x y (.inr h))).2)]

private theorem rankOne (a : Triangle k T rank G S) {x : ι} {h : Nat}
    (r : rank x = 1) (l : k < h) (u : h+2 ≤ T) : G h x = G (h+2) x := by
  have e (j : Nat) (lj : k < j) (hj : j ≤ T) :=
    sameSide a (x:=x) l lj (by omega) hj (by intro y lt; have := a.pos y; omega)
  have f := a.rule h l (by omega) x
  have g := a.rule (h+1) (by omega) (by omega) x
  have q := a.rule (h+2) (by omega) u x
  rw [←e (h+1) (by omega) (by omega),Nat.add_sub_cancel] at g
  rw [←e (h+2) (by omega) u,show h+2-1=h+1 by omega] at q
  obtain ⟨m,n,mn,hm,hn⟩ := omissions (a.finite h l (by omega) x)
  rw [step hm hn q,step hm hn g,step hm hn f]
  simp only [response]
  repeat' first | omega | split

theorem triangleRank (a : Triangle k T rank G S) (n : Nat) :
    ∀ x, rank x ≤ n → ∀ h, k+3*n ≤ h+2 → h+2 ≤ T → G h x = G (h+2) x := by
  induction n with
  | zero =>
    intro x hx
    have := a.pos x
    omega
  | succ n ih =>
    intro x hx h lo hi
    have := a.pos x
    by_cases r : rank x = 1
    · exact rankOne a r (by omega) hi
    let i := h-3
    have li : k < i := by omega
    have move (j : Nat) (l : i ≤ j) (u : j ≤ i+4) :
        Mex (add (S (j+1) x) (G j x)) (G (j+1) x) := a.rule (j+1) (by omega) (by omega) x
    have shift (j : Nat) (l : i ≤ j) (u : j ≤ i+2) : S (j+1) x = S (j+3) x := by
      apply sameSide a (by omega) (by omega) (by omega) (by omega)
      intro y hy
      rw [Nat.add_sub_cancel,show j+3-1=j+2 by omega]
      exact ⟨ih y (by omega) (j+1) (by omega) (by omega),
        ih y (by omega) j (by omega) (by omega)⟩
    have s13 := shift i (by omega) (by omega)
    have s24 := shift (i+1) (by omega) (by omega)
    have s35 := shift (i+2) (by omega) (by omega)
    have s3 := move (i+2) (by omega) (by omega)
    have s4 := move (i+3) (by omega) (by omega)
    have s5 := move (i+4) (by omega) (by omega)
    change S (i+2) x = S (i+4) x at s24
    change S (i+3) x = S (i+5) x at s35
    rw [←s13] at s3
    rw [←s24] at s4
    rw [←s35,←s13] at s5
    have eq := alternating (a.finite (i+1) (by omega) (by omega) x)
      (a.finite (i+2) (by omega) (by omega) x)
      (move i (by omega) (by omega)) (move (i+1) (by omega) (by omega)) s3 s4 s5
    rwa [show h=i+3 by omega]

namespace Lag

def wave (i h : Nat) : Nat :=
  if h = 3*i then i+2 else
  if h < 3*i then i + (h+i)%2 else i+1 - (h+i)%2

def menu (i h v : Nat) : Prop := v < i ∨ (0 < i ∧ wave (i-1) (h-1) = v)

private theorem wave_mex (i h : Nat) (hh : 0 < h) :
    Mex (add (menu i h) (wave i (h-1))) (wave i h) := by
  unfold Mex add menu wave
  constructor
  · repeat' first | omega | split
  · intro j hj
    repeat' first | omega | split at hj | split

private theorem bound (i h : Nat) : bounded (menu i h) := by
  refine ⟨i + wave (i-1) (h-1) + 1, ?_⟩
  intro v hv hv'
  unfold menu at hv'
  omega

def exampleSystem (n T : Nat) :
    Triangle 0 T (fun x : Fin n => x.val+1)
      (fun h x => wave x.val h) (fun h x => menu x.val h) where
  pos := by intros; omega
  finite := by intros; exact bound _ _
  rule := by intro h hh _ x; exact wave_mex _ h hh
  fixed x v := v < x.val
  now _ _ := False
  lag x y := y.val+1=x.val
  low := by
    intro x y e
    rcases e with e | e
    · exact e.elim
    · change y.val+1=x.val at e
      omega
  side := by
    intro h _ _ x v
    change menu x.val h v ↔ v < x.val ∨
      (∃ y : Fin n, False ∧ wave y.val h = v) ∨
      (∃ y : Fin n, y.val+1=x.val ∧ wave y.val (h-1) = v)
    constructor
    · rintro (p | ⟨p,q⟩)
      · exact Or.inl p
      · exact Or.inr (Or.inr ⟨⟨x.val-1,by omega⟩, Nat.sub_add_cancel p, q⟩)
    · rintro (p | ⟨_,e,_⟩ | ⟨y,e,q⟩)
      · exact Or.inl p
      · exact e.elim
      · exact Or.inr ⟨by omega, by rw [show x.val-1=y.val by omega]; exact q⟩

theorem attained (n : Nat) (hn : 0 < n) :
    ∃ (x : Fin n) (G : Nat → Fin n → Nat) (S : Nat → Fin n → Nat → Prop),
      x.val+1=n ∧ (∀ h y, bounded (S h y)) ∧
      (∀ T, Nonempty (Triangle 0 T (fun y => y.val+1) G S)) ∧
      G (3*n-3) x = n+1 ∧ G (3*n-1) x = n ∧
      (∀ h, 3*n ≤ h+2 → G h x = G (h+2) x) ∧
      (3 ≤ n → 2*n-1 ≤ 3*n-3 ∧ n+min (G (3*n-3) x) (G (3*n-1) x) ≤ 3*n-3) := by
  refine ⟨⟨n-1,by omega⟩,fun h y => wave y.val h,fun h y => menu y.val h,
    Nat.sub_add_cancel hn,fun h y => bound _ _,fun T => ⟨exampleSystem n T⟩,?_,?_,?_,?_⟩
  · dsimp only [wave]
    repeat' first | omega | split
  · dsimp only [wave]
    repeat' first | omega | split
  · intro h hh
    exact triangleRank (exampleSystem n (h+2)) n ⟨n-1,by omega⟩
      (show n-1+1 ≤ n by omega) h (by omega) (by omega)
  · dsimp only [wave]
    repeat' first | omega | split

end Lag
#print axioms triangleRank
#print axioms Lag.exampleSystem
#print axioms Lag.attained
theorem Sharp.explicit_wave (n T : Nat) :
    Nonempty (Paired 0 T (fun y : Fin n => y.val+1)
      (fun h y => Sharp.wave y.val h) (fun h y => Sharp.menu y.val h)) ∧
    (∀ i h, bounded (Sharp.menu i h)) ∧
    (∀ i, Sharp.wave i (2*i) = i+2 ∧ Sharp.wave i (2*i+2) = i+1) := by
  refine ⟨⟨Sharp.exampleSystem n T⟩, Sharp.menu_bounded, ?_⟩
  intro i
  unfold Sharp.wave
  repeat' first | omega | split

theorem Lag.explicit_wave (n T : Nat) :
    Nonempty (Triangle 0 T (fun y : Fin n => y.val+1)
      (fun h y => Lag.wave y.val h) (fun h y => Lag.menu y.val h)) ∧
    (∀ i h, bounded (Lag.menu i h)) ∧
    (∀ i, Lag.wave i (3*i) = i+2 ∧ Lag.wave i (3*i+2) = i+1) := by
  refine ⟨⟨Lag.exampleSystem n T⟩, Lag.bound, ?_⟩
  intro i
  unfold Lag.wave
  repeat' first | omega | split

end GaleLayers
