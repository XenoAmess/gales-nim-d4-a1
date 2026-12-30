module
public import GalesNimDamAreaMin
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace GalesNim.Threshold.Dam
open Finset Filter Topology

def rootRatio (n : ℕ) : ℝ := (rootCost n : ℝ) / n
def depthRatio (n : ℕ) : ℝ := (depthCost n : ℝ) / n

theorem ratio_mono (n : ℕ) : rootRatio n ≤ depthRatio n :=
  div_le_div_of_nonneg_right (by exact_mod_cast root_le_depth n) (by positivity)

private theorem cast_eventually_gt (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)

theorem rootRatio_lower {c : ℝ} (h : c < 1) : ∀ᶠ n in atTop, c < rootRatio n := by
  filter_upwards [eventually_ge_atTop 8, cast_eventually_gt (4/(1-c))] with n hn large
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have bound := root_area_lower (A:=n) (C:=rootCost n) (rootCost_min n).1 hn
  have bound' : (n:ℝ) ≤ (rootCost n:ℝ) + 4 := by exact_mod_cast bound
  have := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp large
  exact (lt_div_iff₀ p).mpr (by linarith)

/-- The staircase term in Theorem 17 is sublinear. The proof is by
completing a square, with no assumption about the leading constant. -/
theorem rootRatio_upper {c : ℝ} (h : 2 < c) : ∀ᶠ n in atTop, rootRatio n < c := by
  let ε := c-2
  have pe : 0 < ε := sub_pos.mpr h
  filter_upwards [eventually_ge_atTop 1, cast_eventually_gt ((18+6*ε)/ε^2)] with n hn large
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨D,td⟩ := exists_tri n
  have ub : rootCost n ≤ 2*n+3*D+3 := rootCost_iff.mp (root_area_upper td)
  have ub' : (rootCost n:ℝ) ≤ 2*n+3*(D:ℝ)+3 := by exact_mod_cast ub
  have d : (D:ℝ)*((D:ℝ)+1) ≤ 2*n := by exact_mod_cast td.1
  have sq : (D:ℝ)^2 ≤ 2*n := by nlinarith [(Nat.cast_nonneg (α:=ℝ) D)]
  have cut := (div_lt_iff₀ (sq_pos_of_pos pe)).mp large
  have small : 3*(D:ℝ)+3 < ε*n := by
    apply lt_of_mul_lt_mul_left _ pe.le
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg ε), sq_nonneg (ε*D-6), cut]
  refine (div_lt_iff₀ p).mpr ?_
  dsimp [ε] at small
  linarith

/-- Once a slope above one bounds the tail, even the prefix envelope
fits below it eventually. The finite part includes the root at area zero. -/
theorem transfer_slope {c : ℝ} (hc : 1 < c)
    (h : ∀ᶠ n in atTop, rootRatio n < c) : ∀ᶠ n in atTop, depthRatio n < c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [cast_eventually_gt (rootPrefix N)] with n hn
  have pn : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have big : (n:ℝ) < c*n := by nlinarith
  rw [depthRatio,div_lt_iff₀ pn,depthCost,Nat.cast_max]
  refine max_lt (lt_of_le_of_lt ?_ big) ?_
  · exact_mod_cast Nat.sub_le n 1
  obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup (range (n+1))
    (show (range (n+1)).Nonempty from ⟨n,mem_range.mpr (by omega)⟩) rootCost
  unfold rootPrefix
  rw [eq]
  by_cases low : a ≤ N
  · have t : rootCost a ≤ rootPrefix N := prefix_le.mp le_rfl a low
    exact lt_of_le_of_lt (by exact_mod_cast t) (hn.trans big)
  · have pa : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
    have an : (a:ℝ) ≤ n := by exact_mod_cast (mem_range_succ_iff.mp ha)
    exact ((div_lt_iff₀ pa).mp (hN a (by omega))).trans_le
      (mul_le_mul_of_nonneg_left an (by linarith))

private theorem root_bdd : IsBoundedUnder (· ≤ ·) atTop rootRatio :=
  ⟨3, (rootRatio_upper (show (2:ℝ)<3 by norm_num)).mono fun _ h => h.le⟩

private theorem depth_bdd : IsBoundedUnder (· ≤ ·) atTop depthRatio :=
  ⟨3, (transfer_slope (by norm_num : (1:ℝ)<3)
    (rootRatio_upper (by norm_num))).mono fun _ h => h.le⟩

private theorem root_cobdd : IsCoboundedUnder (· ≤ ·) atTop rootRatio :=
  isCoboundedUnder_le_of_le _ (x:=0) (fun n => by unfold rootRatio; positivity)

private theorem depth_cobdd : IsCoboundedUnder (· ≤ ·) atTop depthRatio :=
  isCoboundedUnder_le_of_le _ (x:=0) (fun n => by unfold depthRatio; positivity)

theorem root_limsup_bounds :
    1 ≤ limsup rootRatio atTop ∧ limsup rootRatio atTop ≤ 2 := by
  refine ⟨?_, (limsup_le_iff root_cobdd root_bdd).mpr (fun _ h => rootRatio_upper h)⟩
  by_contra! h
  obtain ⟨b,hb,lt⟩ := exists_between h
  have hi := (limsup_le_iff root_cobdd root_bdd).mp le_rfl b hb
  obtain ⟨_,h₁,h₂⟩ := (hi.and (rootRatio_lower lt)).exists
  exact (not_lt_of_ge h₁.le) h₂

theorem same_limsup : limsup depthRatio atTop = limsup rootRatio atTop := by
  apply le_antisymm
  · apply (limsup_le_iff depth_cobdd depth_bdd).mpr
    intro c hc
    exact transfer_slope (lt_of_le_of_lt root_limsup_bounds.1 hc)
      ((limsup_le_iff root_cobdd root_bdd).mp le_rfl c hc)
  · exact limsup_le_limsup (Eventually.of_forall ratio_mono) root_cobdd depth_bdd

theorem depth_limit_of_root {L : ℝ} (h : Tendsto rootRatio atTop (𝓝 L)) :
    Tendsto depthRatio atTop (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact (h.eventually_const_lt hb).mono fun n hn => hn.trans_le (ratio_mono n)
  · exact (limsup_le_iff depth_cobdd depth_bdd).mp (same_limsup.trans h.limsup_eq).le b hb

#print axioms root_limsup_bounds
#print axioms same_limsup
#print axioms depth_limit_of_root
end GalesNim.Threshold.Dam
end

