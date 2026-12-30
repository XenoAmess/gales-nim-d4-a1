module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
-- Make the original modules' natural-number instances explicit.
-- A larger import set otherwise changes their elaboration in the specification.
local notation "articleSum" => (@List.sum Nat instAddNat
  (@AddZero.toZero Nat (@AddZeroClass.toAddZero Nat (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid))))
local notation "articleSup" => (@Finset.sup Nat _
  (@Lattice.toSemilatticeSup Nat (@DistribLattice.toLattice Nat instDistribLatticeNat)) Nat.instOrderBot)
namespace GalesNim.Threshold
open Finset
theorem mex_range_nonempty (options : Finset Nat) :
    ((range (options.card + 1)) \ options).Nonempty := by sorry
def mex (options : Finset Nat) : Nat :=
  ((range (options.card + 1)) \ options).min' (mex_range_nonempty options)
def positiveCount : List Nat → Nat
  | [] => 0
  | x :: xs => positiveCount xs + if x = 0 then 0 else 1
/-- All outcomes of reducing exactly one heap, before testing the stop rule. -/
def reductions : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    ((List.range x).map fun y => y :: xs) ++ ((reductions xs).map fun ys => x :: ys)
theorem reductions_sum_lt {xs ys : List Nat} (h : ys ∈ reductions xs) :
    (articleSum ys) < (articleSum xs) := by sorry
def grundy (r : Nat) (xs : List Nat) : Nat :=
  if positiveCount xs ≤ r then 0
  else mex (((reductions xs).attach.map fun ⟨ys, _⟩ => grundy r ys).toFinset)
termination_by (articleSum xs)
decreasing_by exact reductions_sum_lt ‹_›
namespace Dam
end Dam
def hardCount : List Nat → Nat
  | [] => 0
  | x :: xs => hardCount xs + if 1 < x then 1 else 0
end GalesNim.Threshold
namespace GaleLayers
def Mex (s : Nat → Prop) (m : Nat) : Prop := ¬s m ∧ ∀ j, j < m → s j
def bounded (s : Nat → Prop) := ∃ n, ∀ j, n ≤ j → ¬s j
def add (s : Nat → Prop) (v i : Nat) : Prop := s i ∨ i=v
variable {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
structure Paired (k T : Nat) (rank : ι → Nat) (G : Nat → ι → Nat)
    (S : Nat → ι → Nat → Prop) where
  pos : ∀ x, 0 < rank x
  rule : ∀ h, k < h → h ≤ T → ∀ x, Mex (add (S h x) (G (h-1) x)) (G h x)
  fixed : ι → Nat → Prop
  now : ι → ι → Prop
  lag : ι → ι → Prop
  low : ∀ x y, now x y → rank y < rank x
  paired : ∀ x y, lag x y → now x y ∨ rank y + 2 ≤ rank x
  side : ∀ h, k < h → h ≤ T → ∀ x v, S h x v ↔
    fixed x v ∨ (∃ y, now x y ∧ G h y = v) ∨ (∃ y, lag x y ∧ G (h-1) y = v)
theorem retreat (a : Paired k T rank G S) {h v : Nat} {x : ι}
    (lo : k < h) (hi : h+2 ≤ T)
    (base : h=k+1 → rank x=1)
    (diff : G h x ≠ G (h+2) x) (val : min (G h x) (G (h+2) x) = v)
    (lower : ∀ y, rank y < rank x → ∀ j, j ≤ h → h ≤ j+1 ∨
      (h ≤ j+2 ∧ rank y + 2 ≤ rank x) → (G j y = v ↔ G (j+2) y = v)) :
    G (h-1) x = v ∧ G (h+1) x < v ∧ v < G h x := by sorry
theorem targetRank (a : Paired k T rank G S) (n : Nat) :
    ∀ x v, rank x + v ≤ n → ∀ h, k+n ≤ h → h+2 ≤ T →
      min (G h x) (G (h+2) x) ≤ v → G h x = G (h+2) x := by sorry
end GaleLayers
namespace GaleLayers
variable {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
theorem sharpRank (a : Paired k T rank G S) (n : Nat) :
    ∀ x, rank x ≤ n → ∀ h, k+2*n ≤ h+1 → h+2 ≤ T → G h x = G (h+2) x := by sorry
namespace Sharp
def wave (i h : Nat) : Nat :=
  if h = 2*i then i+2 else
  if h < 2*i then i + h%2 else i+1 - h%2
def menu (i h v : Nat) : Prop := v < i ∨ (0 < i ∧ wave (i-1) h = v)
theorem attained (n : Nat) (hn : 0 < n) :
    ∃ (x : Fin n) (G : Nat → Fin n → Nat) (S : Nat → Fin n → Nat → Prop),
      x.val+1=n ∧ (∀ h y, bounded (S h y)) ∧
      (∀ T, Nonempty (Paired 0 T (fun y => y.val+1) G S)) ∧
      G (2*n-2) x ≠ G (2*n) x ∧ ∀ h, 2*n ≤ h+1 → G h x = G (h+2) x := by sorry
end Sharp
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

theorem triangleRank (a : Triangle k T rank G S) (n : Nat) :
    ∀ x, rank x ≤ n → ∀ h, k+3*n ≤ h+2 → h+2 ≤ T → G h x = G (h+2) x := by sorry
namespace Lag
def wave (i h : Nat) : Nat :=
  if h = 3*i then i+2 else
  if h < 3*i then i + (h+i)%2 else i+1 - (h+i)%2

def menu (i h v : Nat) : Prop := v < i ∨ (0 < i ∧ wave (i-1) (h-1) = v)

theorem attained (n : Nat) (hn : 0 < n) :
    ∃ (x : Fin n) (G : Nat → Fin n → Nat) (S : Nat → Fin n → Nat → Prop),
      x.val+1=n ∧ (∀ h y, bounded (S h y)) ∧
      (∀ T, Nonempty (Triangle 0 T (fun y => y.val+1) G S)) ∧
      G (3*n-3) x = n+1 ∧ G (3*n-1) x = n ∧
      (∀ h, 3*n ≤ h+2 → G h x = G (h+2) x) ∧
      (3 ≤ n → 2*n-1 ≤ 3*n-3 ∧ n+min (G (3*n-3) x) (G (3*n-1) x) ≤ 3*n-3) := by sorry
end Lag
theorem Sharp.explicit_wave (n T : Nat) :
    Nonempty (Paired 0 T (fun y : Fin n => y.val+1)
      (fun h y => Sharp.wave y.val h) (fun h y => Sharp.menu y.val h)) ∧
    (∀ i h, bounded (Sharp.menu i h)) ∧
    (∀ i, Sharp.wave i (2*i) = i+2 ∧ Sharp.wave i (2*i+2) = i+1) := by sorry
theorem Lag.explicit_wave (n T : Nat) :
    Nonempty (Triangle 0 T (fun y : Fin n => y.val+1)
      (fun h y => Lag.wave y.val h) (fun h y => Lag.menu y.val h)) ∧
    (∀ i h, bounded (Lag.menu i h)) ∧
    (∀ i, Lag.wave i (3*i) = i+2 ∧ Lag.wave i (3*i+2) = i+1) := by sorry
end GaleLayers
namespace GalesNim.Threshold
def optionValues (r : Nat) (xs : List Nat) : Finset Nat :=
  ((reductions xs).map (grundy r)).toFinset
theorem grundy_at_terminal {r : Nat} {xs : List Nat} (stop : positiveCount xs ≤ r) :
    grundy r xs = 0 := by sorry
theorem grundy_at_live {r : Nat} {xs : List Nat} (live : r < positiveCount xs) :
    grundy r xs = mex (optionValues r xs) := by sorry
end GalesNim.Threshold
namespace GalesNim.Threshold
open Finset
theorem grundy_pad_units (r t : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
    grundy (r+t) (List.replicate t 1 ++ xs) = grundy r xs := by sorry
end GalesNim.Threshold
namespace GalesNim.Threshold
open Finset
def heapXor : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ heapXor xs
theorem reductions_xor_ne {xs ys : List Nat} (step : ys ∈ reductions xs) :
    heapXor ys ≠ heapXor xs := by sorry
theorem reductions_xor_covers {xs : List Nat} {v : Nat} (below : v<heapXor xs) :
    ∃ ys ∈ reductions xs, heapXor ys=v := by sorry
def shiftHeaps (xs : List Nat) : List Nat := xs.map (·-1)
theorem grundy_last_deletion (r : Nat) (xs : List Nat) (size : positiveCount xs=r+1) :
    grundy r xs=1+heapXor (shiftHeaps xs) := by sorry
end GalesNim.Threshold
namespace GalesNim.Threshold.Dam
def Valid (X : List Nat) : Prop := ∀ x ∈ X, 0 < x
def board (X : List Nat) (m u : Nat) : List Nat :=
  List.replicate u 1 ++ (List.replicate m 2 ++ X.map (· + 2))
def G (r h : Nat) (X : List Nat) (q : Nat) : Nat :=
  grundy r (board X (h-X.length) (r+q-h))
def Tri (A D : Nat) : Prop := D*(D+1) ≤ 2*A ∧ 2*A < (D+1)*(D+2)
def TriK (A k j : Nat) : Prop :=
  j ≤ k ∧ j*(j-1) ≤ 2*(A-k) ∧ (j = k ∨ 2*(A-k) < j*(j+1))
def B (A k Q D : Nat) := k+A+Q+min (A+Q) (A+2*D+3)
def Star (A k Q j : Nat) := min (k+2*(A+Q)) (2*A+Q+3*j+3)
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
structure Label (k : Nat) where
  X : List Nat
  q : Nat
  valid : Valid X
  fits : X.length ≤ k
  live : 0 < q
namespace Label
variable {k : Nat}
def rank (x : Label k) := (articleSum x.X) + x.q
def read (r h : Nat) (x : Label k) := G r h x.X x.q
def down (x : Label k) (a : 1 < x.q) : Label k :=
  ⟨x.X, x.q-1, x.valid, x.fits, Nat.sub_pos_of_lt a⟩
def remove (x : Label k) {i : Nat} (m : i ∈ x.X) : Label k :=
  ⟨x.X.erase i, x.q, fun y hy => x.valid y (List.mem_of_mem_erase hy),
    by rw [List.length_erase_of_mem m]; exact (Nat.sub_le _ _).trans x.fits, x.live⟩
def shrink (x : Label k) {i : Nat} (m : i ∈ x.X) (b : Nat) (p : 0 < b) : Label k :=
  ⟨b :: x.X.erase i, x.q, by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact p
    · exact x.valid a (List.mem_of_mem_erase h),
    by rw [List.length_cons,List.length_erase_of_mem m]
       rw [Nat.sub_add_cancel (List.length_pos_of_mem m)]
       exact x.fits, x.live⟩
def now (x y : Label k) : Prop :=
  (∃ h, y = x.down h) ∨
  (∃ i, ∃ m : i ∈ x.X, y = x.remove m) ∨
  (∃ i, ∃ m : i ∈ x.X, ∃ b, ∃ p : 0 < b, b < i ∧ y = x.shrink m b p)
def lag (x y : Label k) : Prop :=
  (∃ h, y = x.down h) ∨
  (∃ i, ∃ m : i ∈ x.X, y = x.remove m) ∨
  (∃ i, ∃ m : i ∈ x.X, ∃ h, y = (x.remove m).down h)
def fixed (x : Label k) (v : Nat) := x.q = 1 ∧ v = 0
def side (r h : Nat) (x : Label k) (v : Nat) :=
  fixed x v ∨ (∃ y, now x y ∧ read r h y = v) ∨
    ∃ y, lag x y ∧ read r (h-1) y = v
theorem low (x y : Label k) (hy : now x y) : rank y < rank x := by sorry
theorem pair (x y : Label k) (hy : lag x y) : now x y ∨ rank y + 2 ≤ rank x := by sorry
theorem menu {r h : Nat} (x : Label k) (hk : k < h) (hr : h ≤ r) (v : Nat) :
    v ∈ optionValues r (board x.X (h-x.X.length) (r+x.q-h)) ↔
      GaleLayers.add (side r h x) (read r (h-1) x) v := by sorry
end Label
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
theorem dk_le {A k D j : Nat} (td : Tri A D) (tj : TriK A k j) (ka : k ≤ A) :
    j ≤ D := by sorry
theorem star_le {A k Q D j : Nat} (td : Tri A D) (tj : TriK A k j) (ka : k ≤ A) :
    Star A k Q j ≤ B A k Q D := by sorry
end GalesNim.Threshold.Dam
namespace GaleLayers
theorem value_onset {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
    (a : Paired k T rank G S) (x : ι) (v h : Nat)
    (lo : k+rank x+v ≤ h) (hi : h+2 ≤ T) : G h x = v ↔ G (h+2) x = v := by sorry
end GaleLayers
namespace GalesNim.Threshold.Dam
theorem triK_max {A k j : ℕ} (ok : TriK A k j) :
    IsGreatest {i : ℕ | i ≤ k ∧ i*(i-1) ≤ 2*(A-k)} j := by sorry
theorem tri_max {A D : ℕ} (ok : Tri A D) :
    IsGreatest {i : ℕ | i*(i+1) ≤ 2*A} D := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
def Legal (r : Nat) (X : List Nat) (m u a b : Nat) : Prop :=
  r < X.length+m+u ∧ b < a ∧
  (if a=1 then 0<u else if a=2 then 0<m else a-2 ∈ X)
def nextX (X : List Nat) (i b : Nat) : List Nat :=
  if b ≤ 2 then X.erase i else (b-2)::X.erase i
def playX (X : List Nat) (a b : Nat) : List Nat :=
  if a ≤ 2 then X else nextX X (a-2) b
def playM (m a b : Nat) : Nat :=
  if a=2 then m-1 else if b=2 then m+1 else m
def playU (u a b : Nat) : Nat :=
  if a=1 then u-1 else if b=1 then u+1 else u
def Obs : Nat → Nat → List Nat → Nat → Nat → Nat → List Nat → Nat → Nat → Prop
  | 0, r, X, m, u, s, Y, n, v =>
      grundy r (board X m u) = grundy s (board Y n v)
  | d+1, r, X, m, u, s, Y, n, v =>
      grundy r (board X m u) = grundy s (board Y n v) ∧
      ∀ a b, (Legal r X m u a b ↔ Legal s Y n v a b) ∧
        (Legal r X m u a b →
          Obs d r (playX X a b) (playM m a b) (playU u a b)
                s (playX Y a b) (playM n a b) (playU v a b))
variable {X Y Z : List Nat} {d r m u s n v t k l : Nat}
theorem valid_next {i b : Nat} (ok : Valid X) : Valid (nextX X i b) := by sorry
theorem step_bounds {a b : Nat} (leg : Legal r X m u a b) :
    (playX X a b).length + playM m a b ≤ X.length + m ∧
    X.length + m ≤ (playX X a b).length + playM m a b + 1 ∧
    (playX X a b).length + playM m a b + playU u a b ≤ X.length + m + u := by sorry
section Semantics
variable {a b : Nat}
end Semantics
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
section Observations
open scoped Classical
noncomputable def readPath (r : Nat) : List (Nat × Nat) → List Nat → Nat → Nat → Option Nat
  | [],X,m,u => some (grundy r (board X m u))
  | (a,b)::rest,X,m,u =>
      if Legal r X m u a b then
        readPath r rest (playX X a b) (playM m a b) (playU u a b)
      else none
theorem obs_iff_all_paths {X Y : List Nat} {d r m u s n v : Nat} :
    Obs d r X m u s Y n v ↔
      ∀ path : List (Nat × Nat), path.length ≤ d →
      readPath r path X m u = readPath s path Y n v := by sorry
end Observations
def AreaLaw (A : Nat) (C : Int) : Prop :=
  ∀ {X : List Nat} {m u r d : Nat}, Valid X → (articleSum X) = A →
    0 < d → r < X.length+m+u →
    (↑(X.length+m+u-r) : Int) + ↑d + C ≤ ↑(min (X.length+m) r) →
    Obs d r X m u (r+2) X (m+2) u
theorem area_counter (A d : Nat) (pos : 0 < d) :
    ¬ Obs d (A+d-1) (List.replicate A 1) (d-1) 1
      (A+d-1+2) (List.replicate A 1) (d-1+2) 1 := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset
theorem exists_tri (A : Nat) : ∃ D, Tri A D := by sorry
theorem exists_triK (A k : Nat) : ∃ j, TriK A k j := by sorry
theorem excess_distinct {X : List Nat} (ok : Valid X) :
    (∑ i ∈ X.toFinset, i) + X.length ≤ (articleSum X) + X.toFinset.card := by sorry
theorem distinct_bound {X : List Nat} {A k D j : Nat}
    (ok : Valid X) (len : X.length ≤ k) (deduct : (articleSum X) - X.length ≤ A-k)
    (budget : k ≤ A) (tri : Tri A D) (trk : TriK A k j) :
    (∑ i ∈ X.toFinset, i) + 2 * X.toFinset.card ≤ min (A+2*D) (A-k+3*j) := by sorry
theorem menu_card {X : List Nat} (r m u : Nat) (ok : Valid X) :
    (optionValues r (board X m u)).card ≤
    (∑ i ∈ X.toFinset, i) + 2*X.toFinset.card + 3 := by sorry
theorem cap {X : List Nat} {A k D j r m u : Nat}
    (ok : Valid X) (len : X.length ≤ k) (deduct : (articleSum X) - X.length ≤ A-k)
    (budget : k ≤ A) (tri : Tri A D) (trk : TriK A k j) :
    grundy r (board X m u) ≤ min (A+2*D+3) (A-k+3*j+3) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
variable {X : List Nat} {A k D j m u r Q d s : Nat}
theorem remove_depth_star (ok : Valid X) (tj : TriK (articleSum X) X.length j)
    (q : Q = X.length+m+u-r) (ev : s%2 = 0)
    (room : Star (articleSum X) X.length Q j + d + s ≤ min (X.length+m) r) :
    Obs d r X m u (r-s) X (m-s) u := by sorry
theorem area_cost (td : Tri A D) :
    ∃ C : Int, IsLeast {z | AreaLaw A z} C ∧
      (A : Int)-1 ≤ C ∧ C ≤ 2*(A:Int)+3*(D:Int)+3 := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
namespace RootArea
variable {m n c q : Nat}
def shape (n c : Nat) := List.replicate n 1 ++ List.replicate c 2
def actual (q m n c : Nat) := grundy (m+n+c) (board (shape n c) m q)
def moves (f : Nat → Nat → Nat → Nat → Nat) (q m n c : Nat) :=
  [f (q-1) m n c] ++
  (if 0<m then [f (q-1) (m-1) n c, f q (m-1) n c] else []) ++
  (if 0<n then [f (q-1) m (n-1) c, f q m (n-1) c, f q (m+1) (n-1) c] else []) ++
  (if 0<c then [f (q-1) m n (c-1), f q m n (c-1), f q (m+1) n (c-1),
                 f q m (n+1) (c-1)] else [])
def fold (t x : Nat) := if x<t then x else t+(x-t)%2
def table (q c : Nat) : List (List Nat) :=
  if q=1 then
    if c%2=0 then [[1,2,1],[3,4,3],[1,2,1],[3,4,3]]
    else [[4,3,4],[2,1,2],[4,3,4],[2,1,2]]
  else match c with
    | 0 => [[0,3,0],[2,1,2],[0,3,0],[2,1,2]]
    | 1 => [[5,6,5],[7,0,7],[5,6,5],[7,0,7]]
    | 2 => [[0,4,0],[6,5,6],[0,7,0],[4,5,6]]
    | _ => [[2,1,2],[7,0,7],[3,6,5],[1,0,7]]
def value (q m n c : Nat) :=
  if q=0 then 0 else (((table q c)[fold 2 n]?.getD [])[fold 1 m]?).getD 0
def check (q m n c : Nat) :=
  let z := value q m n c
  let l := moves value q m n c
  !l.contains z && (List.range z).all l.contains
theorem box : ∀ (q : Fin 2) (m : Fin 4) (n : Fin 5) (c : Fin 4),
    check (q.val+1) m.val n.val c.val = true := by sorry
theorem verify (hq : 0<q) (h : q≤2) (hc : c≤3) (m n : Nat) :
    check q m n c = true := by sorry
theorem solve (q m n c : Nat) (h : q≤2) (hc : c≤3) :
    actual q m n c = value q m n c := by sorry
theorem discrepancy (n : Nat) (hn : 2≤n) :
    grundy (n+3) (board (shape n 3) 0 2) ≠
      grundy (n+3+2) (board (shape n 3) 2 2) := by sorry
theorem odd_discrepancy (n : Nat) (hn : 3≤n) (odd : n%2=1) :
    grundy (n+2) (board (shape n 2) 0 2) ≠
      grundy (n+2+2) (board (shape n 2) 2 2) := by sorry
end RootArea
def RootAreaLaw (A C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → (articleSum X) = A → r < X.length+m+u →
    (X.length+m+u-r)+C ≤ min (X.length+m) r →
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u)
variable {A C D : Nat}
theorem root_area_cost (td : Tri A D) :
    ∃ C : Nat, IsLeast {z | RootAreaLaw A z} C ∧ C ≤ 2*A+3*D+3 ∧
      (8≤A → A≤C+4) ∧ (7≤A → A%2=1 → A≤C+3) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
variable {A C d : Nat}
def FixedAreaLaw (A d C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → (articleSum X) = A → r < X.length+m+u →
    X.length+m+u-r+d+C ≤ min (X.length+m) r →
    Obs d r X m u (r+2) X (m+2) u
def InsideAreaLaw (A C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → (articleSum X) ≤ A → r < X.length+m+u →
    X.length+m ≤ r → X.length+m+u-r+C ≤ X.length+m →
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u)
theorem fixed_area_iff_roots (hd : 0<d) :
    FixedAreaLaw A d C ↔ A≤C+1 ∧ ∀ a≤A, RootAreaLaw a C := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset
variable {A a C d : ℕ}
noncomputable def rootCost (a : ℕ) : ℕ :=
  Classical.choose (root_area_cost (exists_tri a).choose_spec)
noncomputable def rootPrefix (A : ℕ) := articleSup (range (A+1)) rootCost
noncomputable def depthCost (A : ℕ) := max (A-1) (rootPrefix A)
def FixedIntLaw (A d : ℕ) (c : ℤ) : Prop :=
  ∀ {X : List ℕ} {m u r : ℕ}, Valid X → (articleSum X) = A → r < X.length+m+u →
    (↑(X.length+m+u-r) : ℤ) + ↑d + c ≤ ↑(min (X.length+m) r) →
    Obs d r X m u (r+2) X (m+2) u
theorem depthCost_min (ha : 1 ≤ A) :
    IsLeast {z | AreaLaw A z} (depthCost A : ℤ) ∧
    ∀ d : ℕ, 0 < d → IsLeast {z | FixedIntLaw A d z} (depthCost A : ℤ) := by sorry
theorem root_depth_exact {z : ℤ} (ha : 1 ≤ A) (least : IsLeast {c | AreaLaw A c} z) :
    z = max ((A:ℤ)-1) (rootPrefix A : ℤ) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Filter Topology Finset
theorem area_conclusion :
    ∃ R C : ℕ → ℕ,
      (∀ a, IsLeast {z | RootAreaLaw a z} (R a)) ∧
      (∀ a, 1 ≤ a →
        IsLeast {z | AreaLaw a z} (C a : ℤ) ∧
        (∀ d, 0 < d → IsLeast {z | FixedIntLaw a d z} (C a : ℤ)) ∧
        C a = max (a-1) ((range (a+1)).sup R) ∧
        max ((a:ℤ)-1) ((R a:ℤ)-1) ≤ (C a : ℤ) ∧
        (C a : ℤ) ≤ max ((a:ℤ)-1) (↑((range (a+1)).sup R) : ℤ)) ∧
      (let f := fun n => (R n : ℝ) / n
       let g := fun n => (C n : ℝ) / n
       1 ≤ limsup f atTop ∧ limsup f atTop ≤ 2 ∧ limsup g atTop = limsup f atTop ∧
       (∀ L, Tendsto f atTop (𝓝 L) → Tendsto g atTop (𝓝 L)) ∧
       (Tendsto f atTop (𝓝 1) ↔ Tendsto g atTop (𝓝 1))) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
theorem sharp_labelled_onset (Q d M : ℕ) (hq : 3 ≤ Q) :
    (2 ≤ M ∧ ∀ h ≥ M, ∀ path : List (ℕ × ℕ), path.length ≤ d →
      readPath h path [6,3] (h-2) Q = readPath (h+2) path [6,3] h Q) ↔ Q+d ≤ M := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset
def columns : List Nat → Nat → Nat
  | [], _ => 0
  | a::xs, t => columns xs t + if t < a then 1 else 0
def positivePart (xs : List Nat) := xs.filter fun x => decide (0 < x)
def liveEdge (r : Nat) (xs ys : List Nat) : Prop :=
  r < positiveCount xs ∧ ys ∈ reductions xs ∧ r < positiveCount ys
def liveReach (r : Nat) (xs ys : List Nat) : Prop :=
  r < positiveCount xs ∧ ∃ zs, Relation.ReflTransGen (liveEdge r) xs zs ∧
    (positivePart zs).Perm (positivePart ys)
theorem liveReach_iff {r : Nat} {xs ys : List Nat} :
    liveReach r xs ys ↔ r < positiveCount ys ∧ ∀ t, columns ys t ≤ columns xs t := by sorry
def fits : List Nat → List Nat → Prop
  | [], _ => True
  | _::_, [] => False
  | y::ys, x::xs => y ≤ x ∧ fits ys xs
def excesses (xs : List Nat) := (xs.filter (fun x => decide (2<x))).map (·-2)
def diagram (xs : List Nat) :=
  (excesses xs).mergeSort (fun a b => decide (a ≥ b))
def candidates : List Nat → Finset (List Nat)
  | [] => {[]}
  | x::X => insert [] (((Icc 1 x) ×ˢ candidates X).image fun p => p.1 :: p.2)
def shapes (X : List Nat) (h : Nat) :=
  (candidates X).filter (fun Y => Y.Pairwise (· ≥ ·) ∧ Y.length ≤ h)
def layer (X : List Nat) (r Q h : Nat) :=
  shapes X h ×ˢ Icc (max 1 (h-r)) Q
def table (X : List Nat) (r H Q : Nat) : Finset (Nat × List Nat × Nat) :=
  (range (H+1)).biUnion fun h => ({h} : Finset Nat) ×ˢ layer X r Q h
def key (r : Nat) (ys : List Nat) := (hardCount ys,diagram ys,positiveCount ys-r)
def cell (r : Nat) (p : Nat × List Nat × Nat) :=
  board p.2.1 (p.1-p.2.1.length) (r+p.2.2-p.1)
def profiles (r : Nat) (xs : List Nat) : Set (Nat → Nat) :=
  {w | ∃ ys, liveReach r xs ys ∧ columns ys = w}
theorem table_bijective {X : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) :
    Set.BijOn (fun p => columns (cell r p))
      ↑(table X r (X.length+m) (X.length+m+u-r)) (profiles r (board X m u)) := by sorry
theorem live_count {X : List Nat} {r m u : Nat}
    (sx : X.Pairwise (· ≥ ·)) :
    (profiles r (board X m u)).ncard =
    ∑ h ∈ range (X.length+m+1), (shapes X h).card * (X.length+m+u-r - (h-r-1)) := by sorry
def page (X : List Nat) (r Q h : Nat) :=
  ({h} : Finset Nat) ×ˢ layer X r Q h
theorem live_layer_count {X : List Nat} {r m u h : Nat}
    (sx : X.Pairwise (· ≥ ·)) (bound : h ≤ X.length+m) :
    {w ∈ profiles r (board X m u) | w 1 = h}.ncard =
      (shapes X h).card * (X.length+m+u-r - (h-r-1)) := by sorry
def pairPages (X : List Nat) (r Q h : Nat) :=
  (if h = 0 then ∅ else page X r Q (h-1)) ∪ page X r Q h
def width (X : List Nat) (r Q h : Nat) :=
  (shapes X h).card * (Q - (h-r-1))
theorem pair_card (X : List Nat) (r Q h : Nat) :
    (pairPages X r Q h).card =
      (if h = 0 then 0 else width X r Q (h-1)) + width X r Q h := by sorry
theorem peak_iff (X : List Nat) (r H Q budget : Nat) :
    (∀ h ≤ H, (pairPages X r Q h).card ≤ budget) ↔
      articleSup (range (H+1)) (fun h =>
        (if h = 0 then 0 else width X r Q (h-1)) + width X r Q h) ≤ budget := by sorry
theorem layer_predecessor {r : Nat} {xs ys : List Nat} (edge : liveEdge r xs ys) :
    hardCount xs = hardCount ys + 1 ∨
    (hardCount xs = hardCount ys ∧
      ((diagram ys).length < (diagram xs).length ∨
        ((diagram ys).length = (diagram xs).length ∧
          (List.Lex (· < ·) (diagram ys) (diagram xs) ∨
            (diagram ys = diagram xs ∧ positiveCount ys-r < positiveCount xs-r))))) := by sorry
end GalesNim.Threshold.Dam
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
theorem earlier {r : Nat} {xs ys : List Nat} (move : liveEdge r xs ys) :
    packId (key r ys) < packId (key r xs) := by sorry
abbrev Entries := List (Index × Nat)
def stored : Entries → Index → Nat
  | [], _ => 0
  | (i,v)::tail, j => if j = i then v else stored tail j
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
theorem fullValue_correct {X : List Nat} (sx : X.Pairwise (· ≥ ·)) (r m u : Nat) :
    fullValue X r m u = grundy r (board X m u) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset
def diagrams (X : List Nat) := shapes X X.length
theorem width_full {X : List Nat} {r h : Nat} (Q : Nat)
    (lo : X.length ≤ h) (hi : h ≤ r) :
    width X r Q h = (diagrams X).card * Q := by sorry
theorem peak_full {X : List Nat} {r H : Nat} (Q : Nat)
    (enough : X.length+1 ≤ min H r) :
    articleSup (range (H+1)) (fun h => (pairPages X r Q h).card) =
    2 * ((diagrams X).card * Q) := by sorry
theorem full_cost {X : List Nat} {H : Nat} (Q : Nat) (room : X.length ≤ H) :
    (table X H H Q).card + (∑ Y ∈ diagrams X, Y.length) * Q =
    ((diagrams X).card * (H+1)) * Q := by sorry
theorem slots_ratio {X : List Nat} {H Q : Nat}
    (room : X.length+1 ≤ H) (live : 0 < Q) :
    ((table X H H Q).card : ℚ) /
        (articleSup (range (H+1)) (fun h => (pairPages X H Q h).card) : Nat) =
      (1 / 2 : ℚ) * ((H : ℚ) + 1 -
        ((∑ Y ∈ diagrams X, Y.length : Nat) : ℚ) / (diagrams X).card) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
theorem saturated_read (X : List ℕ) (q : ℕ) {h r : ℕ} (len : X.length ≤ h) (cap : h ≤ r) :
    G r h X q = grundy h (board X (h-X.length) q) := by sorry
def seedQ (q : ℕ) := if q < 3 then q else 3+(q-3)%2
theorem diagonal_seed {Y : List ℕ} {h r : ℕ} (mem : Y ∈ diagrams [6,3])
    (proper : Y ≠ [6,3]) (len : Y.length ≤ h) (cap : h ≤ r) (q : ℕ) :
    G r h Y q = G r (Y.length+(h-Y.length)%2) Y (seedQ q) := by sorry
theorem diagonal_full {h r : ℕ} (len : 2 ≤ h) (cap : h ≤ r) (q : ℕ) :
    G r h [6,3] q =
      if q=0 then 0 else if q=1 then 4-h%2 else
      if h%2=0 then (if q%2=0 then 13 else if h<q then 12 else 14)
      else if q%2=1 then 15 else if h<q then 14 else 12 := by sorry
theorem root_test_fails :
    (G 6 2 [6,3] 5, G 6 3 [6,3] 5, G 6 4 [6,3] 5, G 6 5 [6,3] 5, G 6 6 [6,3] 5) =
      (12,15,12,15,14) ∧ G 6 2 [6,3] 3 = 12 ∧ G 6 4 [6,3] 3 = 14 := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam.Work
def shift (C T : Nat) : Nat := 2 * ((T-C) / 2)
theorem shift_spec (C T : Nat) :
    shift C T ≤ T-C ∧ shift C T % 2 = 0 ∧
    T-shift C T ≤ C+1 ∧
    (∀ s, s ≤ T-C → s % 2 = 0 → s ≤ shift C T) := by sorry
theorem compress_bounds {m u r k Q C : Nat}
    (hk : k ≤ C) (hq : m+k+u = r+Q) :
    let H := m+k
    let T := min H r
    let s := shift C T
    s ≤ m ∧ s ≤ r ∧
    m-s+k+u = r-s+Q ∧
    min (m-s+k) (r-s) = T-s ∧
    m-s+k-(T-s) = H-T ∧ H-T ≤ Q ∧
    m-s+k+1 ≤ C+Q+2 := by sorry
theorem trim_bounds {m u r k Q C : Nat}
    (hk : k ≤ C) (hq : m+k+u = r+Q) :
    let s := shift C (min (m+k) r)
    let e := r-s-(m-s+k)
    e ≤ u ∧ u-e ≤ Q ∧ r-s-e ≤ C+Q+1 ∧
    m-s+k+1 ≤ C+Q+2 ∧ m-s+k+(u-e) = r-s-e+Q := by sorry
def Common {α : Type} (v : Nat → α) (k T : Nat) : Prop :=
  ∀ i j, k ≤ i → i < T → k ≤ j → j < T → v i = v j → v (i+1) = v (j+1)
theorem paired_common {ι : Type} {k T : Nat} {rank : ι → Nat}
    {v : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
    (a : GaleLayers.Paired k T rank v S) : Common v k T := by sorry
theorem even_repeat {α : Type} {v : Nat → α} {k T : Nat}
    (rule : Common v k T) {i : Nat} (ki : k ≤ i) (seen : v i = v (i+2))
    (p : Nat) (le : i+2*p ≤ T) : v (i+2*p) = v i := by sorry
def slots (width : Nat → Nat) (i : Nat) : Nat :=
  width i + if i = 0 then 0 else width (i-1)
structure Report (α : Type) where
  result : α
  visits : Nat
  entries : Nat
  peak : Nat
variable {α : Type}
def tick (width : Nat → Nat) (h : Nat) (r : Report α) : Report α :=
  ⟨r.result, r.visits+1, r.entries + width h, max r.peak (slots width h)⟩
def roll (step : Nat → α → α) (width : Nat → Nat) :
    Nat → Nat → α → Report α
  | 0, _, a => ⟨a,0,0,0⟩
  | n+1, i, a => tick width (i+1) (roll step width n (i+1) (step i a))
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
def jumpSolve [DecidableEq α] (step : Nat → α → α) (width : Nat → Nat)
    (k T H : Nat) (init : α) : Report α :=
  tick width 0 (match H with
    | 0 => ⟨init,0,0,0⟩
    | n+1 => tick width 1 (scan step width k T n 0 init (step 0 init)))
variable {v : Nat → α} {step : Nat → α → α} {width : Nat → Nat}
  {H C k T Q N M : Nat}
section Restricted
variable {ι : Type} {rank : ι → Nat} {G : Nat → ι → Nat}
  {S : Nat → ι → Nat → Prop}
end Restricted
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
open Finset
abbrev Coord := List Nat × Nat
abbrev Buffer := Finset (Coord × Nat)
def lookupKey (buf : Buffer) (y : Coord) : Nat :=
  articleSup buf fun w => if w.1 = y then w.2 else 0
def readBuffer (r h : Nat) (prev cur : Buffer) (ys : List Nat) : Nat :=
  if r < positiveCount ys then
    lookupKey (if hardCount ys = h then cur else prev) (key r ys).2
  else 0
def put (r h : Nat) (prev cur : Buffer) (i : Priority) : Buffer :=
  let p := unpackId i
  let vals := ((reductions (cell r p)).map (readBuffer r h prev cur)).toFinset
  insert (p.2, mex vals) cur
def schedule (X : List Nat) (r Q h : Nat) :=
  ((layer X r Q h).image (fun y => packId (h,y))).sort
def sweep (X : List Nat) (r Q h : Nat) (prev : Buffer) : Buffer :=
  (schedule X r Q h).foldl (put r h prev) ∅
def nextPage (X : List Nat) (r Q i : Nat) := sweep X r Q (i+1)
def answerAt (r h : Nat) (y : Coord) := (y, G r h y.1 y.2)
def specPage (X : List Nat) (r Q h : Nat) : Buffer :=
  (layer X r Q h).image (answerAt r h)
variable {X : List Nat} {r Q h m u : Nat} {y : Coord}
theorem schedule_length (X : List Nat) (r Q h : Nat) :
    (schedule X r Q h).length = width X r Q h := by sorry
theorem sweep_correct {prev : Buffer}
    (sx : X.Pairwise (· ≥ ·)) (size : X.length+m+u = r+Q)
    (le : h ≤ X.length+m) (prior : 0 < h → prev = specPage X r Q (h-1)) :
    sweep X r Q h prev = specPage X r Q h := by sorry
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
variable {X Y : List Nat} {r m u Q D j C : Nat}
theorem remove_pairs (vx : Valid X) (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (pos : 0<Q) (size : X.length+m+u = r+Q)
    (p : Nat) (fitsCut : 2*p ≤ min (m+X.length) r - C) :
    grundy (r-2*p) (board X (m-2*p) u) = grundy r (board X m u) := by sorry
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
open Finset
variable {X : List Nat} {r Q m u D j C : Nat}
theorem compare_pages {a b : Nat} (ka : X.length ≤ a) (ar : a ≤ r)
    (kb : X.length ≤ b) (br : b ≤ r) :
    specPage X r Q a = specPage X r Q b ↔
      ∀ Y ∈ diagrams X, ∀ q, 0<q → q≤Q → G r a Y q = G r b Y q := by sorry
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
theorem jump_correct (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := jumpBoard X r m Q
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ z.visits ≤ C+Q+4 ∧
      z.entries ≤ (C+Q+4)*Q*N ∧ z.peak ≤ 2*Q*N := by sorry
theorem roll_correct (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := rollBoard X r m Q
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ z.visits = X.length+m+1 ∧
      z.entries = (table X r (X.length+m) Q).card ∧ z.peak ≤ 2*Q*(diagrams X).card := by sorry
theorem trim_correct {e : Nat} (fit : e ≤ u) (amount : e = r-(m+X.length)) :
    grundy (r-e) (board X m (u-e)) = grundy r (board X m u) := by sorry
theorem cap_correct (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (late : Star X.sum X.length Q j ≤ C)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := capBoard X r m Q C
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ z.visits ≤ C+Q+2 ∧
      z.entries ≤ (C+Q+2)*Q*N ∧ z.peak ≤ 2*Q*N := by sorry
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
open Finset
open scoped Classical
def readKey (r : Nat) (xs : List Nat) : Option (Nat → Nat) :=
  if r < positiveCount xs then some (columns xs) else none
noncomputable def reads (r : Nat) (xs : List Nat) : Finset (Option (Nat → Nat)) :=
  (reductions xs).toFinset.image (readKey r)
theorem reads_card {r q : Nat} {xs : List Nat}
    (size : positiveCount xs = r+q) (pos : 0 < q) :
    (reads r xs).card = (∑ a ∈ xs.toFinset, (a - (if q=1 then 1 else 0))) +
      if q=1 then 1 else 0 := by sorry
theorem board_reads {Y : List Nat} {r m u q : Nat} (ok : Valid Y)
    (size : Y.length+m+u = r+q) (pos : 0<q) :
    (reads r (board Y m u)).card = (∑ y ∈ Y.toFinset, y) +
      if q=1 then 1 + Y.toFinset.card + (if 0<m then 1 else 0)
      else 2*Y.toFinset.card + 2*(if 0<m then 1 else 0) + (if 0<u then 1 else 0) := by sorry
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
open Finset
variable {X Y : List Nat} {k A Q N C : Nat}
def search (N : Nat) := (2*N).log2 + 1
def records (Y : List Nat) : Nat :=
  1 + (∑ i ∈ Y.toFinset, i) + Y.toFinset.card
def layoutWords (X : List Nat) : Nat :=
  ∑ Y ∈ shapes X X.length, (Y.length + records Y)
def setup (X : List Nat) : Nat :=
  let N := (shapes X X.length).card
  ∑ Y ∈ shapes X X.length, records Y * ((X.length+1) * search N)
theorem setup_bound (X : List Nat) :
    let N := (shapes X X.length).card
    setup X ≤ 2*N*(X.sum+1)*(X.length+1)*search N := by sorry
structure Cell where
  Y : List Nat
  m : Nat
  u : Nat
  r : Nat
def Eligible (X : List Nat) (z : Cell) : Prop :=
  Valid z.Y ∧ fits z.Y X ∧ z.r < z.Y.length+z.m+z.u
noncomputable def charge (z : Cell) : Nat :=
  2*(reads z.r (board z.Y z.m z.u)).card +
  (grundy z.r (board z.Y z.m z.u)+1) + 2
theorem charge_bound {z : Cell} (ok : Eligible X z) :
    charge z ≤ 12*(X.sum+1) := by sorry
def timeLimit (N A k Q : Nat) := 48*N*(A+1)*((k+1)*search N + Q*(A+1+Q))
noncomputable def totalTime (X : List Nat) (trace : Nat → Cell) (V : Nat) :=
  setup X + ∑ i ∈ range V, charge (trace i)
theorem time_bound {V : Nat} (trace : Nat → Cell)
    (ok : ∀ i < V, Eligible X (trace i))
    (visits : V ≤ (C+Q+4)*Q*(shapes X X.length).card)
    (cut : C ≤ 3*X.sum+2*Q) :
    totalTime X trace V ≤ timeLimit (shapes X X.length).card X.sum X.length Q := by sorry
def totalWords (X : List Nat) (peak : Nat) := layoutWords X + peak + (3*X.sum+4)
theorem space_bound (X : List Nat) {peak : Nat}
    (le : peak ≤ 2*Q*(shapes X X.length).card) :
    totalWords X peak ≤ 7*(shapes X X.length).card*(X.sum+1+Q) := by sorry
def workingBits (N A Q : Nat) :=
  8 + ((N*(A+1+Q)).log2+1)*3
theorem working_bits_suffice (pn : 0<N) (ka : k ≤ A) (Q : Nat) :
    let limit := 2 ^ workingBits N A Q
    timeLimit N A k Q < limit ∧ 7*N*(A+1+Q) < limit ∧ 3*A+2*Q+Q+4 < limit := by sorry
noncomputable def bitCharges (X : List Nat) (trace : Nat → Cell) (V Q L : Nat) :=
  L^2 + totalTime X trace V * (workingBits (shapes X X.length).card X.sum Q)^2
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
open Finset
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
def traceAt (xs : List Cell) (i : ℕ) := xs[i]?.getD ⟨[],0,0,0⟩
def Charged (X : List ℕ) (Q : ℕ) (xs : List Cell) (z : Report Buffer) : Prop :=
  let N := (diagrams X).card
  let time := timeLimit N X.sum X.length Q
  xs.length = z.entries ∧ totalTime X (traceAt xs) xs.length ≤ time ∧
    totalWords X z.peak ≤ 7*N*(X.sum+1+Q) ∧
    ∀ L, bitCharges X (traceAt xs) xs.length Q L ≤
      L^2 + time * (workingBits N X.sum Q)^2
theorem jump_word_cost (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let z := jumpBoard X r m Q
    let log := jumpLog X r m Q
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧ log.length = z.entries ∧
      totalTime X (traceAt log) log.length ≤ timeLimit N X.sum X.length Q ∧
      totalWords X z.peak ≤ 7*N*(X.sum+1+Q) := by sorry
end GalesNim.Threshold.Dam.Work
namespace GalesNim.Threshold.Dam.Work
def digit (p : ℕ × ℕ) (b : ℕ) : ℕ × ℕ :=
  let t := 4*p.2+b
  let trial := 4*p.1+1
  if trial ≤ t then (2*p.1+1,t-trial) else (2*p.1,t)
def rootDigits : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x => digit (rootDigits n (x/4)) (x%4)
theorem digits_correct (n x : ℕ) (fit : x < 4^n) :
    let p := rootDigits n x
    p.1^2+p.2=x ∧ p.2≤2*p.1 ∧ p.1<2^n := by sorry
theorem digit_width (n x : ℕ) (fit : x < 4^n) (b : ℕ) (hb : b < 4) :
    let p := rootDigits n x
    4*p.2+b < 2^(n+3) ∧ 4*p.1+1 < 2^(n+3) := by sorry
def stairIndex (L A : ℕ) := ((rootDigits (L+2) (8*A+1)).1-1)/2
def repeatIndex (L A k : ℕ) := min k (stairIndex L (A-k)+1)
theorem repeatIndex_correct {A L : ℕ} (k : ℕ) (fit : A < 2^L) :
    TriK A k (repeatIndex L A k) := by sorry
def digitCharge (c n : ℕ) := ∑ i ∈ Finset.range n, c*(i+3)
theorem quadratic_setup (c L : ℕ) (pos : 1≤L) : digitCharge c (L+2) ≤ 15*c*L^2 := by sorry
def cutoffFromBits (X : List ℕ) (L Q : ℕ) (tighten : Bool) :=
  if tighten then Star X.sum X.length Q (repeatIndex L X.sum X.length)
  else B X.sum X.length Q (stairIndex L X.sum)
theorem computed_cap {X : List ℕ} {L Q r m u : ℕ} (tighten : Bool)
    (bits : (X.map Nat.size).sum ≤ L)
    (vx : Valid X) (sx : X.Pairwise (· ≥ ·)) (pos : 0<Q) (size : X.length+m+u=r+Q) :
    let C := cutoffFromBits X L Q tighten
    let z := capBoard X r m Q C
    let N := (diagrams X).card
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧
    z.entries ≤ (C+Q+2)*Q*N ∧ z.peak ≤ 2*Q*N ∧ Charged X Q (capLog X r m Q C) z := by sorry
end GalesNim.Threshold.Dam.Work
namespace GalesNim
namespace Threshold.Dam.Work
open Finset
variable {X : List ℕ} {r m u Q D j C : ℕ}
def overlay (keys written : Finset Coord) (old new : Coord → ℕ) : Buffer :=
  keys.image fun x => (x, if x ∈ written then new x else old x)
theorem overlay_card (keys written : Finset Coord) (old new : Coord → ℕ) :
    (overlay keys written old new).card = keys.card := by sorry
theorem overwrite_compare {keys written : Finset Coord} {x : Coord}
    (hx : x ∈ keys) (fresh : x ∉ written) (old new : Coord → ℕ) :
    let buf := overlay keys written old new
    ((∀ y ∈ insert x written, old y = new y) ↔
      lookupKey buf x = new x ∧ ∀ y ∈ written, old y = new y) ∧
    (∀ y ∈ written, y ∈ keys → lookupKey buf y = new y) ∧
    (∀ y ∈ keys, y ≠ x → lookupKey (overlay keys (insert x written) old new) y =
      lookupKey buf y) := by sorry
theorem old_and_new_slots (X : List ℕ) (r Q h : ℕ) (written : Finset Coord)
    (old new : Coord → ℕ) :
    (specPage X r Q h).card +
    (overlay (layer X r Q (h+1)) written old new).card ≤ 2*Q*(diagrams X).card := by sorry
theorem cutoff_algorithms (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (choice : C = B X.sum X.length Q D ∨ C = Star X.sum X.length Q j)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let N := (diagrams X).card
    ∀ z ∈ [jumpBoard X r m Q, capBoard X r m Q C],
      lookupKey z.result (X,Q) = grundy r (board X m u) ∧
      z.entries ≤ (C+Q+4)*Q*N ∧ z.peak ≤ 2*Q*N := by sorry
theorem target_value_test {k h q v : ℕ} (ok : Valid X) (len : X.length≤k) (live : 0<q)
    (hi : h+2 ≤ r) (late : k+(X.sum+q)+v ≤ h) :
    G r h X q = v ↔ G r (h+2) X q = v := by sorry
end Threshold.Dam.Work
end GalesNim
namespace GalesNim.Threshold.Dam
open Finset
variable {X Y : List ℕ} {x y k : ℕ}
theorem length_lt_shapes (vx : Valid X) (sx : X.Pairwise (· ≥ ·)) :
    X.length + 1 ≤ (diagrams X).card := by sorry
def stairs : ℕ → List ℕ
  | 0 => []
  | n+1 => (n+1) :: stairs n
theorem stairs_area (k : ℕ) : 2*(stairs k).sum = k*(k+1) := by sorry
theorem stairs_lower (n : ℕ) : 2^n ≤ (diagrams (stairs n)).card := by sorry
theorem stairs_sqrt_lower (k : ℕ) :
    Real.exp (Real.log 2 * Real.sqrt (stairs k).sum) ≤ (diagrams (stairs k)).card := by sorry
theorem repeated_example :
    Tri 20 5 ∧ TriK 20 20 1 ∧ B 20 20 16 5 = 89 ∧ Star 20 20 16 1 = 62 ∧
    Work.shift 89 88 = 0 ∧ Work.shift 62 88 = 26 ∧ 26*21*16 = 8736 ∧
    Work.shift 62 60 = 0 ∧ Work.shift 62 63 = 0 ∧
    Tri 22 6 ∧ TriK 22 7 6 ∧ B 22 7 16 6 = 82 ∧ Star 22 7 16 6 = 81 ∧
    Work.shift 82 128 = 46 ∧ Work.shift 81 128 = 46 := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset Real
theorem diagrams_sqrt_bound (X : List ℕ) (h : 1 ≤ X.sum) :
    ((diagrams X).card : ℝ) ≤ exp ((1 + π ^ 2 / 6) * √(X.sum : ℝ)) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset Real
noncomputable def partitionLog (t : ℝ) :=
  ∑' j : ℕ, -log (1 - exp (-t) ^ (j + 1))
theorem partition_hasProd {t : ℝ} (ht : 0 < t) :
    HasProd (fun j : ℕ => (1 - exp (-t) ^ (j + 1))⁻¹) (exp (partitionLog t)) := by sorry
theorem partition_log_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * (exp (((n : ℝ) + 1) * t) - 1)))
      (partitionLog t) := by sorry
theorem diagrams_infinite_product (X : List ℕ) {t : ℝ} (ht : 0 < t) :
    let P := ∏' j : ℕ, (1 - exp (-t) ^ (j + 1))⁻¹
    (diagrams X).card * exp (-t) ^ X.sum ≤ P ∧
      HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * (exp (((n : ℝ) + 1) * t) - 1))) (log P) ∧
      log P ≤ t⁻¹ * (π ^ 2 / 6) := by sorry
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset Real
theorem sharp_rectangle {A k Q D j r h q : ℕ} {X : List ℕ}
    (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (td : Tri A D) (tj : TriK A k j) (live : 0 < q) (small : q ≤ Q)
    (room : min (k+2*(A+Q)-1) (2*A+Q+3*j+3) ≤ h) (hi : h+2 ≤ r) :
    G r h X q = G r (h+2) X q := by sorry
theorem stone_count (X : List ℕ) (m u : ℕ) :
    (board X m u).sum = 2*(m+X.length)+u+X.sum := by sorry
namespace Work
theorem reduce_to_stones {X : List ℕ} {m u r Q D j : ℕ}
    (vx : Valid X) (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (pos : 0<Q) (size : X.length+m+u=r+Q) :
    let C := Star X.sum X.length Q j
    let s := shift C (min (m+X.length) r)
    let e := r-s-(m-s+X.length)
    let Z := board X (m-s) (u-e)
    grundy (r-s-e) Z = grundy r (board X m u) ∧
    r-s-e ≤ C+1 ∧ (m-s)+X.length+(u-e)=r-s-e+Q ∧
    Z.sum ≤ 2*(r-s-e+Q)+X.sum ∧ Z.sum ≤ 8*(X.sum+Q) := by sorry
theorem polynomial_charge {N A k Q : ℕ} (pn : 0<N) (ka : k ≤ A) :
    timeLimit N A k Q * (workingBits N A Q)^2 ≤
      37632 * (N*(A+1+Q))^5 := by sorry
theorem all_diagrams (X : List ℕ) (vx : Valid X) :
    ((diagrams X).card : ℝ) ≤ exp ((1 + Real.pi ^ 2 / 6) * √(X.sum : ℝ)) := by sorry
theorem article_bits {X : List ℕ} {L Q r m u : ℕ}
    (bits : (X.map Nat.size).sum ≤ L) (vx : Valid X)
    (sx : X.Pairwise (· ≥ ·)) (pos : 0<Q) (size : X.length+m+u=r+Q) :
    let C := cutoffFromBits X L Q true
    let z := capBoard X r m Q C
    let xs := capLog X r m Q C
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧
    z.entries ≤ (C+Q+2)*Q*(diagrams X).card ∧ z.peak ≤ 2*Q*(diagrams X).card ∧
    xs.length = z.entries ∧
    (bitCharges X (traceAt xs) xs.length Q L : ℝ) ≤
      (L:ℝ)^2 + 37632 * (exp ((1 + Real.pi^2 / 6) * √(X.sum : ℝ)) *
         ((X.sum:ℝ)+1+Q))^5 := by sorry
theorem huge_example :
    Tri 9 3 ∧ TriK 9 2 2 ∧ Star 9 2 3 2 = 26 ∧
    shift 26 (10^100) = 10^100-26 ∧ (board [6,3] 24 3).sum = 64 ∧
    grundy 26 (board [6,3] 24 3) = 14 ∧
    grundy (10^100) (board [6,3] (10^100-2) 3) = 14 := by sorry
theorem cutoff_gap (A k Q j T : Nat) :
    let C := min (k+2*(A+Q)-1) (2*A+Q+3*j+3)
    C ≤ Star A k Q j ∧ Star A k Q j ≤ C+1 ∧
    shift (Star A k Q j) T ≤ shift C T ∧ shift C T ≤ shift (Star A k Q j) T+2 := by sorry
end Work
end GalesNim.Threshold.Dam
namespace GalesNim.Threshold.Dam
open Finset
theorem xor_triple (m n c : ℕ) :
    RootArea.actual 1 m n c = 1 + (m%2 ^^^ (2*(n%2)) ^^^ (3*(c%2))) := by sorry
def firstSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => firstSum f n + f (n+1)
def enumerateWeight : List ℕ → ℕ → (ℕ → ℕ) → ℕ
  | [], _, w => w 0
  | x::X, b, w => w 0 + firstSum (fun i => enumerateWeight X i (fun l => w (l+1))) (min x b)
def family (X : List ℕ) (b : ℕ) := (diagrams X).filter fun Y => ∀ y ∈ Y, y ≤ b
theorem enumerate_correct (X : List ℕ) (b : ℕ) (w : ℕ → ℕ) :
    enumerateWeight X b w = ∑ Y ∈ family X b, w Y.length := by sorry
theorem benchmark_counts :
    let X : List ℕ := [6,5,4,3,2,1]
    let Y : List ℕ := [7,6,5,4,3,2,1]
    (diagrams X).card = 429 ∧
    (∀ H, 6 ≤ H → (table X H H 16).card + 32032 = 429*(H+1)*16) ∧
    (table X 80 80 16).card = 523952 ∧ (table Y 8 8 20).card = 97240 ∧
    Star 21 6 16 6 = 79 ∧ Work.shift 79 2048 = 1968 ∧ 2*429*16=13728 := by sorry
theorem live_sample_count :
    ((diagrams [7,7,7,7,7,7,7,7]).sigma fun xs => Finset.range xs.length).card = 45045 := by sorry
end GalesNim.Threshold.Dam
