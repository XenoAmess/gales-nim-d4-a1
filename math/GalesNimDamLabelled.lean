module
public import GalesNimDamSharp
public import GalesNimDamDepth

@[expose] public section
namespace GalesNim.Threshold.Dam

/-- An arbitrary permutation of the large heaps preserves every labelled
play, even when reducing one large heap produces another repeated height. -/
theorem observations_perm {X Y : List ℕ} (p : X.Perm Y) (d r m u : ℕ) :
    Obs d r X m u r Y m u := by
  have root {A B : List ℕ} (perm : A.Perm B) (m u : ℕ) :
      grundy r (board A m u) = grundy r (board B m u) :=
    grundy_perm _ _ _ (((perm.map (·+2)).append_left _).append_left _)
  induction d generalizing X Y m u with
  | zero => exact root p _ _
  | succ d ih =>
    refine ⟨root p _ _, fun a b => ⟨?_,fun _ => ih ?_ _ _⟩⟩
    · simp only [Legal,p.length_eq,p.mem_iff]
    · unfold playX nextX
      split
      · exact p
      · split
        · exact p.erase _
        · exact (p.erase _).cons _

/-- Theorem 16 in the descending diagram order of the manuscript,
directly on partial height-labelled paths, with the empty path included. -/
theorem sharp_labelled_onset (Q d M : ℕ) (hq : 3 ≤ Q) :
    (2 ≤ M ∧ ∀ h ≥ M, ∀ path : List (ℕ × ℕ), path.length ≤ d →
      readPath h path [6,3] (h-2) Q = readPath (h+2) path [6,3] h Q) ↔ Q+d ≤ M := by
  have p : [6,3].Perm [3,6] := List.Perm.swap _ _ []
  rw [← sharp_depth Q d M hq]
  refine and_congr_right (fun _ => forall_congr' fun h => forall_congr' fun _ => ?_)
  rw [← obs_iff_all_paths]
  have l := observations_perm p d h (h-2) Q
  have r := observations_perm p d (h+2) h Q
  exact ⟨fun o => (l.symm.trans o).trans r,fun o => (l.trans o).trans r.symm⟩

#print axioms observations_perm
#print axioms sharp_labelled_onset
end GalesNim.Threshold.Dam
