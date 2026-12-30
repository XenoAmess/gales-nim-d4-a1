module
public import GalesNimDamCountRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# The square-root exponential bound for the shape table

A subdiagram is determined by the multiplicities of parts of sizes 1 to A.
Only finitely many Euler factors are needed, so the logarithmic estimate
uses a finite sum of power series and a comparison with the Basel series.
-/

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset Real

private theorem diagram_area {Y X : List ℕ} (fit : fits Y X) : Y.sum ≤ X.sum := by
  induction Y generalizing X with
  | nil => simp
  | cons y ys ih =>
    cases X with
    | nil => contradiction
    | cons x xs =>
      rw [fits] at fit
      exact Nat.add_le_add fit.1 (ih fit.2)

private def mults (A : ℕ) (Y : List ℕ) (j : Fin A) := Y.count (j.val + 1)

private theorem mults_injective (X : List ℕ) :
    Set.InjOn (mults X.sum) ↑(diagrams X) := by
  intro Y hy Z hz eq
  obtain ⟨⟨vy,fy⟩,sy,_⟩ := mem_shapes.mp hy
  obtain ⟨⟨vz,fz⟩,sz,_⟩ := mem_shapes.mp hz
  refine List.Perm.eq_of_pairwise' sy sz (List.perm_iff_count.mpr fun j => ?_)
  by_cases hj : 0 < j ∧ j ≤ X.sum
  · have h := congrFun eq (⟨j-1, by omega⟩ : Fin X.sum)
    simpa [mults, Nat.sub_add_cancel hj.1] using h
  · rw [List.count_eq_zero_of_not_mem (show j ∉ Y from fun h =>
          hj ⟨vy j h, (List.le_sum_of_mem h).trans (diagram_area fy)⟩),
        List.count_eq_zero_of_not_mem (show j ∉ Z from fun h =>
          hj ⟨vz j h, (List.le_sum_of_mem h).trans (diagram_area fz)⟩)]

private theorem mults_area (Y : List ℕ) (A : ℕ) :
    (∑ j : Fin A, (j.val + 1) * mults A Y j) ≤ Y.sum := by
  unfold mults
  rw [Fin.sum_univ_eq_sum_range (fun j => (j + 1) * Y.count (j + 1))]
  induction Y with
  | nil => simp
  | cons y ys ih =>
    simp only [List.sum_cons, List.count_cons, beq_iff_eq, Nat.mul_add, sum_add_distrib]
    rw [Nat.add_comm y]
    refine Nat.add_le_add ih ?_
    cases y with
    | zero => simp
    | succ y =>
      simp only [Nat.succ_inj, mul_ite, mul_one, mul_zero, sum_ite_eq]
      split <;> omega

/-- The finite Euler product already dominates all subdiagrams. -/
theorem diagrams_euler_bound (X : List ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    (diagrams X).card * x ^ X.sum ≤
      ∏ j ∈ range X.sum, (1 - x ^ (j + 1))⁻¹ := by
  let w (j : Fin X.sum) (n : ℕ) := (x ^ (j.val + 1)) ^ n
  calc
    _ = ∑ _Y ∈ diagrams X, x ^ X.sum := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∏ j : Fin X.sum, ∑ n ∈ range (X.length + 1), w j n := by
      rw [prod_univ_sum _ w]
      refine sum_le_sum_of_injOn (mults X.sum) (mults_injective X) ?_ ?_ ?_
      · intro f hf
        obtain ⟨Y, hy, rfl⟩ := mem_image.mp hf
        refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_
        exact Nat.lt_succ_of_le (List.count_le_length.trans (mem_shapes.mp hy).2.2)
      · intro Y hy
        simp only [w, ← pow_mul, prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one hx h1.le
          ((mults_area Y X.sum).trans (diagram_area (mem_shapes.mp hy).1.2))
      · intro f _ _
        exact prod_nonneg (fun _ _ => pow_nonneg (pow_nonneg hx _) _)
    _ ≤ _ := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => (1 - x ^ (j + 1))⁻¹)]
      refine prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ =>
          pow_nonneg (pow_nonneg hx _) _) (fun j _ => ?_)
      exact sum_le_hasSum _ (fun _ _ => pow_nonneg (pow_nonneg hx _) _)
        (hasSum_geometric_of_lt_one (pow_nonneg hx _)
          (pow_lt_one₀ hx h1 (Nat.succ_ne_zero _)))

private theorem geom_exp_bound (A : ℕ) {y : ℝ} (hy : 0 < y) :
    (∑ j ∈ range A, exp (-y) ^ (j + 1)) ≤ y⁻¹ := by
  have he := exp_pos (-y)
  have hl : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
  have he' : 0 < exp y - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hy)
  calc
    _ ≤ (1 - exp (-y))⁻¹ * exp (-y) := by
      simp_rw [pow_succ]
      exact sum_le_hasSum _ (fun _ _ => by positivity)
        ((hasSum_geometric_of_lt_one he.le hl).mul_right _)
    _ = (exp y - 1)⁻¹ := by
      rw [exp_neg]
      field_simp
    _ ≤ y⁻¹ := (inv_le_inv₀ he' hy).mpr (by linarith [add_one_le_exp y])

/-- Logarithm of the truncated generating product, with any positive
inverse scale. The estimate is uniform in the number of Euler factors. -/
theorem partition_log_bound (A : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ j ∈ range A, -log (1 - exp (-t) ^ (j + 1))) ≤ t⁻¹ * (π ^ 2 / 6) := by
  have h1 : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hlog (j : ℕ) (_ : j ∈ range A) :=
    hasSum_pow_div_log_of_abs_lt_one
      (show |exp (-t) ^ (j + 1)| < 1 by
        rw [abs_of_pos (by positivity)]
        exact pow_lt_one₀ (exp_pos _).le h1 (Nat.succ_ne_zero _))
  refine hasSum_le (fun n => ?_) (hasSum_sum hlog) (hz.mul_left _)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have swap (j : ℕ) :
      (exp (-t) ^ (j + 1)) ^ (n + 1) = exp (-(((n : ℝ) + 1) * t)) ^ (j + 1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← exp_nat_mul, Nat.cast_add_one, mul_neg]
  simp only [swap, div_eq_mul_inv, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right (geom_exp_bound A (mul_pos hn ht))
    (inv_nonneg.mpr hn.le)).trans_eq ?_
  field_simp

/-- The bound before choosing the parameter of the Euler product. -/
theorem diagrams_exp_bound (X : List ℕ) {t : ℝ} (ht : 0 < t) :
    ((diagrams X).card : ℝ) ≤ exp (X.sum * t + t⁻¹ * (π ^ 2 / 6)) := by
  have h1 : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h := diagrams_euler_bound X (exp_pos _).le h1
  rw [← exp_nat_mul, mul_neg, exp_neg, ← div_eq_mul_inv] at h
  rw [add_comm, exp_add, ← div_le_iff₀ (exp_pos _)]
  refine h.trans ?_
  refine le_trans ?_ (exp_le_exp.mpr (partition_log_bound X.sum ht))
  rw [exp_sum]
  refine le_of_eq (prod_congr rfl (fun j _ => ?_))
  rw [exp_neg (log _), exp_log (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le h1 (Nat.succ_ne_zero _)))]

/-- The shape-count bound used for the word-operation estimate. -/
theorem diagrams_sqrt_bound (X : List ℕ) (h : 1 ≤ X.sum) :
    ((diagrams X).card : ℝ) ≤ exp ((1 + π ^ 2 / 6) * √(X.sum : ℝ)) := by
  have ha : 0 < (X.sum : ℝ) := by exact_mod_cast h
  have hs := sqrt_pos_of_pos ha
  refine (diagrams_exp_bound X (inv_pos.mpr hs)).trans_eq ?_
  congr 1
  rw [inv_inv]
  field_simp
  rw [sq_sqrt ha.le]
  ring

#print axioms diagrams_euler_bound
#print axioms partition_log_bound
#print axioms diagrams_exp_bound
#print axioms diagrams_sqrt_bound
end GalesNim.Threshold.Dam
