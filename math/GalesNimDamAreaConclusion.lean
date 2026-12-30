module
public import GalesNimDamAreaLimits

@[expose] public section
namespace GalesNim.Threshold.Dam
open Filter Topology Finset

/-- One statement in terms of the laws in the paper. Both optima are
witnessed here, so none of the limiting assertions is conditional on
existence of an extremizer. The value of C at zero is immaterial. -/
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
       (Tendsto f atTop (𝓝 1) ↔ Tendsto g atTop (𝓝 1))) := by
  refine ⟨rootCost,depthCost,rootCost_min,?_,root_limsup_bounds.1,root_limsup_bounds.2,
    same_limsup,fun _ => depth_limit_of_root,depth_limit_of_root,?_⟩
  · intro a ha
    obtain ⟨u,v⟩ := depthCost_min ha
    exact ⟨u,v,rfl,root_depth_bounds ha u⟩
  · intro h
    exact tendsto_order.mpr ⟨fun _ hb => rootRatio_lower hb,fun _ hb =>
      (h.eventually_lt_const hb).mono fun n hn => (ratio_mono n).trans_lt hn⟩

#print axioms area_conclusion
end GalesNim.Threshold.Dam
