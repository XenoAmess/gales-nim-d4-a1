module
public import GalesNimDamPartitions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The infinite-product identity for the partition estimate

The uniform bound on finite logarithmic sums ensures convergence.
Nonnegativity then permits summation in the other order.
-/

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset Real

/-- Sum of logarithms of the Euler factors at exp(-t). -/
noncomputable def partitionLog (t : ℝ) :=
  ∑' j : ℕ, -log (1 - exp (-t) ^ (j + 1))

private theorem log_term_nonneg {t : ℝ} (ht : 0 < t) (j : ℕ) :
    0 ≤ -log (1 - exp (-t) ^ (j + 1)) := by
  have h1 : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  exact neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (pow_lt_one₀ (exp_pos _).le h1 (Nat.succ_ne_zero _)).le)
    (sub_le_self _ (by positivity)))

private theorem log_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => -log (1 - exp (-t) ^ (j + 1))) (partitionLog t) :=
  (summable_of_sum_range_le (log_term_nonneg ht) (fun A => partition_log_bound A ht)).hasSum

/-- The product converges to a positive limit. -/
theorem partition_hasProd {t : ℝ} (ht : 0 < t) :
    HasProd (fun j : ℕ => (1 - exp (-t) ^ (j + 1))⁻¹) (exp (partitionLog t)) := by
  have h1 : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hp := (log_sum ht).exp
  rw [← Real.exp_eq_exp_ℝ] at hp
  refine hp.congr_fun fun j => ?_
  rw [Function.comp_apply, exp_neg (log _), exp_log
    (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le h1 (Nat.succ_ne_zero _)))]

private theorem geom_exp_sum {y : ℝ} (hy : 0 < y) :
    HasSum (fun j : ℕ => exp (-y) ^ (j + 1)) ((exp y - 1)⁻¹) := by
  have hl : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
  have he : 0 < exp y - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hy)
  have eq : (1 - exp (-y))⁻¹ * exp (-y) = (exp y - 1)⁻¹ := by
    rw [exp_neg]
    field_simp
  rw [← eq]
  simp_rw [pow_succ]
  exact (hasSum_geometric_of_lt_one (exp_pos _).le hl).mul_right _

/-- Reversing the two sums gives the displayed series for the logarithm
of the infinite Euler product. The index n represents the positive integer n+1. -/
theorem partition_log_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * (exp (((n : ℝ) + 1) * t) - 1)))
      (partitionLog t) := by
  let f (p : ℕ × ℕ) :=
    (exp (-t) ^ (p.1 + 1)) ^ (p.2 + 1) / ((p.2 : ℝ) + 1)
  have h1 : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hf (j : ℕ) : HasSum (fun n => f (j, n)) (-log (1 - exp (-t) ^ (j + 1))) :=
    hasSum_pow_div_log_of_abs_lt_one
      (show |exp (-t) ^ (j + 1)| < 1 by
        rw [abs_of_pos (by positivity)]
        exact pow_lt_one₀ (exp_pos _).le h1 (Nat.succ_ne_zero _))
  have hs : Summable f := by
    refine (summable_prod_of_nonneg (fun p => ?_)).mpr ⟨fun j => (hf j).summable, ?_⟩
    · change 0 ≤ f p
      unfold f
      positivity
    · simp_rw [(hf _).tsum_eq]
      exact (log_sum ht).summable
  have hall : HasSum f (partitionLog t) := by
    have h := hs.hasSum
    rw [hs.tsum_prod] at h
    simp_rw [(hf _).tsum_eq] at h
    exact h
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hall
  refine hswap.prod_fiberwise fun n => ?_
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
  refine ((geom_exp_sum (mul_pos hn ht)).div_const _).congr_fun (fun j => ?_)
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, f]
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← exp_nat_mul, Nat.cast_add_one, mul_neg]

/-- The two inequalities with the infinite product and the Lambert series. -/
theorem diagrams_infinite_product (X : List ℕ) {t : ℝ} (ht : 0 < t) :
    let P := ∏' j : ℕ, (1 - exp (-t) ^ (j + 1))⁻¹
    (diagrams X).card * exp (-t) ^ X.sum ≤ P ∧
      HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * (exp (((n : ℝ) + 1) * t) - 1))) (log P) ∧
      log P ≤ t⁻¹ * (π ^ 2 / 6) := by
  dsimp only
  rw [(partition_hasProd ht).tprod_eq, log_exp]
  refine ⟨?_, partition_log_series ht,
    tsum_le_of_sum_range_le (log_term_nonneg ht) (fun A => partition_log_bound A ht)⟩
  have h1 : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine (diagrams_euler_bound X (exp_pos _).le h1).trans ?_
  have hs := sum_le_hasSum (range X.sum) (fun j _ => log_term_nonneg ht j) (log_sum ht)
  refine le_trans ?_ (exp_le_exp.mpr hs)
  rw [exp_sum]
  refine le_of_eq (prod_congr rfl (fun _ _ => ?_))
  rw [exp_neg (log _), exp_log (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le h1 (Nat.succ_ne_zero _)))]

#print axioms partition_hasProd
#print axioms partition_log_series
#print axioms diagrams_infinite_product
end GalesNim.Threshold.Dam
