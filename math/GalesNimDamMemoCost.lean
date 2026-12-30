module
public import GalesNimDamTrace

@[expose] public section
namespace GalesNim.Threshold.Dam.Work
open Finset
open scoped Classical

variable {r H m u Q : ℕ} {X xs : List ℕ}

theorem option_le_reads (r : ℕ) (xs : List ℕ) :
    (optionValues r xs).card ≤ (reads r xs).card := by
  have pick (i : ℕ) (hi : i ∈ optionValues r xs) :
      ∃ ys ∈ reductions xs, grundy r ys = i := List.mem_map.mp (List.mem_toFinset.mp hi)
  choose! f hf using pick
  apply card_le_card_of_injOn (fun i => readKey r (f i))
  · intro i hi
    exact mem_image.mpr ⟨f i,List.mem_toFinset.mpr (hf i hi).1,rfl⟩
  · intro i hi j hj eq
    change readKey r (f i) = readKey r (f j) at eq
    rw [← (hf i hi).2,← (hf j hj).2]
    unfold readKey at eq
    split_ifs at eq with a b b
    · exact columns_grundy _ (Option.some.inj eq)
    · rw [grundy_at_terminal (Nat.le_of_not_gt a),grundy_at_terminal (Nat.le_of_not_gt b)]

private theorem read_positive (live : r < positiveCount xs) : 0 < (reads r xs).card := by
  have aux : ∀ ys : List ℕ, 0 < positiveCount ys → ∃ z, z ∈ reductions ys := by
    intro ys
    induction ys with
    | nil => simp [positiveCount]
    | cons a ys ih =>
      intro h
      by_cases ha : a = 0
      · simp only [positiveCount,ha,ite_true,Nat.add_zero] at h
        obtain ⟨z,hz⟩ := ih h
        exact ⟨a::z,List.mem_append_right _ (List.mem_map.mpr ⟨_,hz,rfl⟩)⟩
      · exact ⟨0::ys,List.mem_append_left _ (List.mem_map.mpr ⟨0,List.mem_range.mpr
          (Nat.pos_of_ne_zero ha),rfl⟩)⟩
  obtain ⟨z,hz⟩ := aux xs (by omega)
  exact card_pos.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hz)⟩

/-- Count height pairs, also before coalescing terminal reads. -/
theorem memo_mask (live : r < positiveCount xs) (small : ∀ a ∈ xs, a ≤ 9) :
    (∑ a ∈ xs.toFinset, a) ≤ 45 ∧ (reads r xs).card ≤ 45 ∧ grundy r xs < 64 := by
  have all : xs.toFinset ⊆ range 10 :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (small _ (List.mem_toFinset.mp ha)))
  have sum : (∑ a ∈ xs.toFinset, a) ≤ 45 :=
    (sum_le_sum_of_subset_of_nonneg all (f:=id) (by intros; exact Nat.zero_le _)).trans
      (show (∑ a ∈ range 10, id a) ≤ 45 by decide)
  have rd : (reads r xs).card ≤ 45 := by
    let q := positiveCount xs-r
    rw [reads_card (q:=q) (by unfold q;omega) (by unfold q;omega)]
    by_cases e : q=1
    · simp only [e,ite_true]
      have t : (∑ a ∈ xs.toFinset, (a-1)) ≤ 36 :=
        (sum_le_sum_of_subset_of_nonneg all (f:=fun a => a-1) (by intros; exact Nat.zero_le _)).trans
          (show (∑ a ∈ range 10, (a-1)) ≤ 36 by decide)
      omega
    · simpa only [ite_eq_right e,Nat.sub_zero,Nat.add_zero] using sum
  have out := (mex_le_card (optionValues r xs)).trans (option_le_reads _ _)
  rw [grundy_at_live live]
  exact ⟨sum,rd,by omega⟩

noncomputable def totalReads (X : List ℕ) (r H Q : ℕ) :=
  ∑ p ∈ table X r H Q, (reads r (cell r p)).card

private theorem fit_sum {Y : List ℕ} (h : fits Y X) : Y.sum ≤ X.sum := by
  induction Y generalizing X with
  | nil => simp
  | cons y ys ih =>
    cases X with
    | nil => contradiction
    | cons x X =>
      rw [fits] at h
      exact Nat.add_le_add h.1 (ih h.2)

theorem reads_linear (X : List ℕ) (r H Q : ℕ) :
    (table X r H Q).card ≤ totalReads X r H Q ∧
    totalReads X r H Q ≤ (table X r H Q).card * (3*X.sum+3) := by
  constructor
  · calc
      _ = ∑ _ ∈ table X r H Q, 1 := by simp
      _ ≤ _ := sum_le_sum (fun _ h => read_positive (cell_key h).1)
  · rw [← Nat.nsmul_eq_mul]
    apply sum_le_card_nsmul
    rintro ⟨h,Y,q⟩ hp
    obtain ⟨_,mem,lo,_⟩ := mem_table.mp hp
    obtain ⟨⟨v,f⟩,_,len⟩ := mem_shapes.mp mem
    exact read_bound v (fit_sum f) (show r < Y.length+(h-Y.length)+(r+q-h) by omega)

/-- Explicit linear bounds simultaneously for V and Z at H = r.
The lower bound counts just the empty diagram in each layer. -/
theorem memo_linear (X : List ℕ) (H Q : ℕ) :
    (H+1)*Q ≤ (table X H H Q).card ∧
    (table X H H Q).card ≤ totalReads X H H Q ∧
    totalReads X H H Q ≤ (H+1)*(diagrams X).card*Q*(3*X.sum+3) := by
  have a := reads_linear X H H Q
  refine ⟨?_,a.1,a.2.trans (Nat.mul_le_mul_right _ ?_)⟩
  · rw [rectangular_count le_rfl]
    apply Nat.mul_le_mul_right
    simpa using single_le_sum (f:=fun Y : List ℕ => H+1-Y.length)
      (fun _ _ => Nat.zero_le _) (empty_mem_diagrams X)
  · rw [rectangular_count le_rfl,Nat.mul_comm (H+1)]
    apply Nat.mul_le_mul_right
    simpa using sum_le_card_nsmul (diagrams X) (fun Y => H+1-Y.length)
      (H+1) (fun _ _ => Nat.sub_le _ _)

/-- The comparison assumes bounded expected charges per new key and per
lookup. With an arbitrary per-lookup budget this also gives the linear
collision-chain case by taking the budget proportional to V. -/
theorem memo_cost {V Z setupCost lookupCost stack tableWords c d : ℕ}
    (keyCost : setupCost ≤ c*V) (lookups : lookupCost ≤ c*Z)
    (active : stack ≤ V) (words : tableWords ≤ d*V) :
    setupCost + lookupCost ≤ c*(V+Z) ∧ tableWords+stack ≤ (d+1)*V := by
  rw [Nat.mul_add,Nat.add_mul,one_mul]
  exact ⟨Nat.add_le_add keyCost lookups,Nat.add_le_add words active⟩

#print axioms option_le_reads
#print axioms memo_mask
#print axioms reads_linear
#print axioms memo_linear
#print axioms memo_cost
end GalesNim.Threshold.Dam.Work
