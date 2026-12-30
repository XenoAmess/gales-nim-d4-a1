module
public import GalesNimDamAreaEnvelope
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset
variable {A a C d : ℕ}

/-- C₀(A) in the article. The minimum is over nonnegative integer allowances. -/
noncomputable def rootCost (a : ℕ) : ℕ :=
  Classical.choose (root_area_cost (exists_tri a).choose_spec)

theorem rootCost_min (a : ℕ) : IsLeast {z | RootAreaLaw a z} (rootCost a) :=
  (Classical.choose_spec (root_area_cost (exists_tri a).choose_spec)).1

theorem rootCost_iff : RootAreaLaw a C ↔ rootCost a ≤ C := by
  refine ⟨fun h => (rootCost_min a).2 h, ?_⟩
  intro h X m u r valid area live room
  exact (show RootAreaLaw a (rootCost a) from (rootCost_min a).1)
    valid area live (by omega)

/-- M(A) includes area zero. -/
noncomputable def rootPrefix (A : ℕ) := (range (A+1)).sup rootCost

/-- The nonnegative envelope, used for C(A) only at positive areas. -/
noncomputable def depthCost (A : ℕ) := max (A-1) (rootPrefix A)

theorem prefix_le : rootPrefix A ≤ C ↔ ∀ a ≤ A, rootCost a ≤ C := by
  rw [rootPrefix,Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem root_le_depth (A : ℕ) : rootCost A ≤ depthCost A :=
  (prefix_le.mp (show rootPrefix A ≤ depthCost A from le_max_right _ _)) A le_rfl

theorem depthCost_iff : AreaLaw A (C : ℤ) ↔ depthCost A ≤ C := by
  rw [area_iff_roots, depthCost, max_le_iff, prefix_le]
  simp only [rootCost_iff, Nat.sub_le_iff_le_add]

/-- Use signed budgets also for a prescribed observation depth. -/
def FixedIntLaw (A d : ℕ) (c : ℤ) : Prop :=
  ∀ {X : List ℕ} {m u r : ℕ}, Valid X → X.sum = A → r < X.length+m+u →
    (↑(X.length+m+u-r) : ℤ) + ↑d + c ≤ ↑(min (X.length+m) r) →
    Obs d r X m u (r+2) X (m+2) u

theorem fixed_int_lower {z : ℤ} (hd : 0 < d) (hz : FixedIntLaw A d z) :
    (A : ℤ)-1 ≤ z := by
  by_contra fail
  have mass : (List.replicate A 1).sum = A := by rw [List.sum_const_nat,Nat.mul_one]
  exact area_counter A d hd (hz (by simp [Valid,List.mem_replicate]) mass
    (by rw [List.length_replicate];omega) (by rw [List.length_replicate];omega))

/-- The uniform and each fixed positive-depth optimum coincide, including
the minimization over all integers, not just natural budgets. -/
theorem depthCost_min (ha : 1 ≤ A) :
    IsLeast {z | AreaLaw A z} (depthCost A : ℤ) ∧
    ∀ d : ℕ, 0 < d → IsLeast {z | FixedIntLaw A d z} (depthCost A : ℤ) := by
  have ok : AreaLaw A (depthCost A : ℤ) := depthCost_iff.mpr le_rfl
  constructor
  · refine ⟨ok, ?_⟩
    intro z hz
    change AreaLaw A z at hz
    have h := area_lower hz
    lift z to ℕ using (by omega)
    exact_mod_cast depthCost_iff.mp hz
  · intro d hd
    refine ⟨?_,?_⟩
    · intro X m u r valid area live room
      exact ok valid area hd live room
    · intro z hz
      change FixedIntLaw A d z at hz
      have h := fixed_int_lower hd hz
      lift z to ℕ using (by omega)
      have hnat : FixedAreaLaw A d z := by
        intro X m u r valid area live room
        exact hz valid area live (by omega)
      have all : AreaLaw A (z : ℤ) := area_iff_roots.mpr ((fixed_area_iff_roots hd).mp hnat)
      exact_mod_cast depthCost_iff.mp all

/-- The envelope identity for the actual minimizers. -/
theorem root_depth_exact {z : ℤ} (ha : 1 ≤ A) (least : IsLeast {c | AreaLaw A c} z) :
    z = max ((A:ℤ)-1) (rootPrefix A : ℤ) := by
  have := least.unique (depthCost_min ha).1
  unfold depthCost at this
  omega

/-- Equation (3), with signed differences. -/
theorem root_depth_bounds {z : ℤ} (ha : 1 ≤ A) (least : IsLeast {c | AreaLaw A c} z) :
    max ((A:ℤ)-1) ((rootCost A:ℤ)-1) ≤ z ∧ z ≤ max ((A:ℤ)-1) (rootPrefix A : ℤ) := by
  have h : rootCost A ≤ rootPrefix A := prefix_le.mp le_rfl _ le_rfl
  rw [root_depth_exact ha least]
  omega

#print axioms rootCost_min
#print axioms depthCost_min
#print axioms root_depth_exact
#print axioms root_depth_bounds
end GalesNim.Threshold.Dam

