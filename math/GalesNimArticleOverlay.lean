module
public import GalesNimDamMemoCost
public import GalesNimDamStairs

@[expose] public section
namespace GalesNim
namespace Threshold.Dam.Work
open Finset

variable {X : List ℕ} {r m u Q D j C : ℕ}

/-- A single physical rectangle. For each key the old value is retained
until that key is processed, then replaced by the new value. -/
def overlay (keys written : Finset Coord) (old new : Coord → ℕ) : Buffer :=
  keys.image fun x => (x, if x ∈ written then new x else old x)

theorem overlay_card (keys written : Finset Coord) (old new : Coord → ℕ) :
    (overlay keys written old new).card = keys.card :=
  card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)

theorem overlay_read {keys : Finset Coord} {x : Coord} (hx : x ∈ keys)
    (written : Finset Coord) (old new : Coord → ℕ) :
    lookupKey (overlay keys written old new) x = if x ∈ written then new x else old x := by
  unfold lookupKey
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    by_cases eq : z=x
    · subst z; simp
    · simp [eq]
  · have hit : (x,if x ∈ written then new x else old x) ∈ overlay keys written old new :=
      mem_image_of_mem _ hx
    simpa using (le_sup (f:=fun y : Coord × ℕ => if y.1=x then y.2 else 0) hit)

/-- A single new equality test combines with the previous flag. Any
already written dependency remains readable from this very slot. -/
theorem overwrite_compare {keys written : Finset Coord} {x : Coord}
    (hx : x ∈ keys) (fresh : x ∉ written) (old new : Coord → ℕ) :
    let buf := overlay keys written old new
    ((∀ y ∈ insert x written, old y = new y) ↔
      lookupKey buf x = new x ∧ ∀ y ∈ written, old y = new y) ∧
    (∀ y ∈ written, y ∈ keys → lookupKey buf y = new y) ∧
    (∀ y ∈ keys, y ≠ x → lookupKey (overlay keys (insert x written) old new) y =
      lookupKey buf y) := by
  dsimp only
  rw [overlay_read hx,ite_eq_right fresh]
  refine ⟨by simp,fun y hy ok => ?_,fun y ok ne => ?_⟩
  · rw [overlay_read ok,ite_eq_left hy]
  · simp only [overlay_read ok,mem_insert,ne,false_or]

theorem old_and_new_slots (X : List ℕ) (r Q h : ℕ) (written : Finset Coord)
    (old new : Coord → ℕ) :
    (specPage X r Q h).card +
    (overlay (layer X r Q (h+1)) written old new).card ≤ 2*Q*(diagrams X).card := by
  rw [spec_card,overlay_card,layer_card]
  change width X r Q h + width X r Q (h+1) ≤ _
  rw [Nat.mul_assoc,Nat.mul_comm Q]
  have := width_le X r Q h
  have := width_le X r Q (h+1)
  omega

theorem cutoff_slope {k A D Q : ℕ} (h : 2*D+3 ≤ Q) :
    B A k Q D = Q + (k+2*A+2*D+3) := by unfold B; omega

theorem cutoff_order {k A Q D : ℕ} (live : 0<Q) :
    B A k Q D < k+3*(A+Q) := by unfold B; omega

/-- Either cutoff in the paper. All clocks are calculated from the
shape and surplus. The two algorithms need no assumed oracle. -/
theorem cutoff_algorithms (vx : Valid X) (sx : X.Pairwise (· ≥ ·))
    (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (choice : C = B X.sum X.length Q D ∨ C = Star X.sum X.length Q j)
    (pos : 0<Q) (size : X.length+m+u = r+Q) :
    let N := (diagrams X).card
    ∀ z ∈ [jumpBoard X r m Q, capBoard X r m Q C],
      lookupKey z.result (X,Q) = grundy r (board X m u) ∧
      z.entries ≤ (C+Q+4)*Q*N ∧ z.peak ≤ 2*Q*N := by
  have ka := List.length_le_sum_of_one_le X vx
  have late : Star X.sum X.length Q j ≤ C := by
    rcases choice with rfl|rfl
    · exact star_le td tj ka
    · exact le_rfl
  intro N z mem
  rcases List.mem_cons.mp mem with rfl|e
  · have g := jump_correct vx sx td tj late pos size
    exact ⟨g.1,g.2.2⟩
  · obtain rfl := List.mem_singleton.mp e
    have g := cap_correct vx sx td tj late pos size
    exact ⟨g.1,g.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (by omega))),g.2.2.2⟩

theorem target_value_test {k h q v : ℕ} (ok : Valid X) (len : X.length≤k) (live : 0<q)
    (hi : h+2 ≤ r) (late : k+(X.sum+q)+v ≤ h) :
    G r h X q = v ↔ G r (h+2) X q = v := by
  by_cases bound : min (G r h X q) (G r (h+2) X q) ≤ v
  · rw [onsets ok len live hi (.inr (by omega))]
  · omega

#print axioms overlay_card
#print axioms overwrite_compare
#print axioms old_and_new_slots
#print axioms cutoff_algorithms
#print axioms target_value_test
end Threshold.Dam.Work
end GalesNim
