module
public import GalesNimSharpRank
public import GalesNimDamPaired
public import GalesNimDamRoot

@[expose] public section
namespace GaleLayers
theorem value_onset {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}
    (a : Paired k T rank G S) (x : ι) (v h : Nat)
    (lo : k+rank x+v ≤ h) (hi : h+2 ≤ T) : G h x = v ↔ G (h+2) x = v := by
  by_cases le : min (G h x) (G (h+2) x) ≤ v
  · rw [targetRank a (rank x+v) x v le_rfl h (by omega) hi le]
  · omega
end GaleLayers

namespace GalesNim.Threshold.Dam
theorem triK_max {A k j : ℕ} (ok : TriK A k j) :
    IsGreatest {i : ℕ | i ≤ k ∧ i*(i-1) ≤ 2*(A-k)} j := by
  refine ⟨⟨ok.1,ok.2.1⟩,?_⟩
  rintro i ⟨hk,h⟩
  by_contra! hi
  have g := Nat.mul_le_mul (show j+1 ≤ i by omega) (show j ≤ i-1 by omega)
  rw [Nat.mul_comm (j+1)] at g
  have := ok.2.2
  omega

theorem tri_max {A D : ℕ} (ok : Tri A D) :
    IsGreatest {i : ℕ | i*(i+1) ≤ 2*A} D := by
  refine ⟨ok.1,?_⟩
  intro i h
  change i*(i+1) ≤ 2*A at h
  by_contra! hi
  have g := Nat.mul_le_mul (show D+1 ≤ i by omega) (show D+2 ≤ i+1 by omega)
  exact (Nat.not_le_of_gt ok.2) (g.trans h)
end GalesNim.Threshold.Dam
