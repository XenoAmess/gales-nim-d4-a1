module
public import GalesNimDamWorkCost
public import GalesNimDamCountRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

variable {X Y : List ℕ} {x y k : ℕ}

private theorem prepend_mem (pos : 0 < y) (le : y ≤ x)
    (ok : Y ∈ diagrams X) (top : ∀ t ∈ X, y ≥ t) :
    y :: Y ∈ diagrams (x :: X) := by
  obtain ⟨⟨v,f⟩,sy,len⟩ := mem_shapes.mp ok
  refine mem_shapes.mpr ⟨⟨?_,by rw [fits]; exact ⟨le,f⟩⟩,List.pairwise_cons.mpr ⟨?_,sy⟩,
    Nat.succ_le_succ len⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact pos
    · exact v t ht
  · intro t ht
    cases Y with
    | nil => contradiction
    | cons a ys =>
      cases X with
      | nil => contradiction
      | cons b xs =>
        have ab := (show a ≤ b ∧ fits ys xs from f).1
        have yb := top b (by simp)
        rcases List.mem_cons.mp ht with rfl|ht
        · omega
        · have := (List.pairwise_cons.mp sy).1 t ht
          omega

private theorem prep_card (X : List ℕ) (x : ℕ) :
    ((diagrams X).image (x :: ·)).card = (diagrams X).card :=
  card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)

theorem length_lt_shapes (vx : Valid X) (sx : X.Pairwise (· ≥ ·)) :
    X.length + 1 ≤ (diagrams X).card := by
  induction X with
  | nil => exact card_pos.mpr ⟨[],empty_mem_diagrams _⟩
  | cons a X ih =>
    obtain ⟨top,sorted⟩ := List.pairwise_cons.mp sx
    have tail := ih (fun _ h => vx _ (List.mem_cons_of_mem _ h)) sorted
    have sub : insert [] ((diagrams X).image (a :: ·)) ⊆ diagrams (a :: X) := by
      intro Y h
      rcases mem_insert.mp h with rfl|h
      · exact empty_mem_diagrams _
      obtain ⟨Z,hZ,rfl⟩ := mem_image.mp h
      exact prepend_mem (vx a (by simp)) le_rfl hZ top
    have num := card_le_card sub
    rw [card_insert_of_notMem (by simp),prep_card] at num
    exact (Nat.succ_le_succ tail).trans num

theorem stairs_area (k : ℕ) : 2*(stairs k).sum = k*(k+1) := by
  induction k with
  | zero => simp [stairs]
  | succ n ih =>
    rw [stairs,List.sum_cons,mul_add,ih]
    ring

private theorem stairs_top (n : ℕ) : ∀ t ∈ stairs n, t ≤ n := by
  induction n with
  | zero => simp [stairs]
  | succ n ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_rfl
    · exact (ih t ht).trans (Nat.le_succ _)

theorem stairs_ok (n : ℕ) : Valid (stairs n) ∧ (stairs n).Pairwise (· ≥ ·) := by
  induction n with
  | zero => simp [Valid,stairs]
  | succ n ih =>
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun t h => (stairs_top n t h).trans (Nat.le_succ _),ih.2⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.succ_pos _
    · exact ih.1 y hy

/-- For a nonempty tail, either choice of the new leading row works
with every subdiagram of the tail. The last row may disappear. -/
theorem stairs_lower (n : ℕ) : 2^n ≤ (diagrams (stairs n)).card := by
  induction n with
  | zero => exact card_pos.mpr ⟨[],empty_mem_diagrams _⟩
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact length_lt_shapes (stairs_ok 1).1 (stairs_ok 1).2
    let S := diagrams (stairs n)
    have sub : S.image (n :: ·) ∪ S.image ((n+1) :: ·) ⊆ diagrams (stairs (n+1)) := by
      intro Y hy
      rcases mem_union.mp hy with ha|ha
      · obtain ⟨Z,hz,rfl⟩ := mem_image.mp ha
        exact prepend_mem (by omega) (Nat.le_succ _) hz (stairs_top _)
      · obtain ⟨Z,hz,rfl⟩ := mem_image.mp ha
        exact prepend_mem (Nat.succ_pos n) le_rfl hz (fun t ht => (stairs_top _ t ht).trans (by omega))
    have dj : Disjoint (S.image (n :: ·)) (S.image ((n+1) :: ·)) := by
      apply disjoint_left.mpr
      intro Y ha hb
      obtain ⟨_,_,rfl⟩ := mem_image.mp ha
      obtain ⟨_,_,e⟩ := mem_image.mp hb
      have := (List.cons.inj e).1
      omega
    have count := card_le_card sub
    unfold S at count dj
    rw [card_union_of_disjoint dj,prep_card,prep_card] at count
    rw [pow_succ]
    omega

theorem stairs_sqrt_lower (k : ℕ) :
    Real.exp (Real.log 2 * Real.sqrt (stairs k).sum) ≤ (diagrams (stairs k)).card := by
  have h : (stairs k).sum ≤ k^2 := by nlinarith [stairs_area k]
  have le : Real.sqrt (stairs k).sum ≤ k := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast h⟩
  calc
    _ ≤ Real.exp (Real.log 2 * k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (Real.log_nonneg (by norm_num)))
    _ = (2:ℝ)^k := by rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    _ ≤ _ := by exact_mod_cast stairs_lower k

theorem repeated_cutoffs {A D Q : ℕ} (ha : 2 ≤ A) (td : Tri A D) (hq : 2*D+3 ≤ Q) :
    TriK A A 1 ∧ B A A Q D = 3*A+Q+2*D+3 ∧ Star A A Q 1 = 2*A+Q+6 := by
  have p : 1 ≤ D := by
    by_contra! h
    have := td.2
    rw [show D=0 by omega] at this
    omega
  unfold TriK B Star
  simp only [Nat.sub_self,Nat.mul_zero,Nat.one_mul]
  omega

theorem distinct_cutoffs (Q : ℕ) :
    Tri 10 4 ∧ TriK 10 4 4 ∧ B 10 4 Q 4 = Star 10 4 Q 4 := by
  refine ⟨by unfold Tri; decide,by unfold TriK; decide,?_⟩
  unfold B Star
  omega

theorem repeated_example :
    Tri 20 5 ∧ TriK 20 20 1 ∧ B 20 20 16 5 = 89 ∧ Star 20 20 16 1 = 62 ∧
    Work.shift 89 88 = 0 ∧ Work.shift 62 88 = 26 ∧ 26*21*16 = 8736 ∧
    Work.shift 62 60 = 0 ∧ Work.shift 62 63 = 0 ∧
    Tri 22 6 ∧ TriK 22 7 6 ∧ B 22 7 16 6 = 82 ∧ Star 22 7 16 6 = 81 ∧
    Work.shift 82 128 = 46 ∧ Work.shift 81 128 = 46 := by
  unfold Tri TriK B Star Work.shift
  decide

#print axioms length_lt_shapes
#print axioms stairs_lower
#print axioms stairs_sqrt_lower
#print axioms repeated_cutoffs
#print axioms distinct_cutoffs
#print axioms repeated_example
end GalesNim.Threshold.Dam
