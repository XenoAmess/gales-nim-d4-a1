module
public import GalesNimDamDigits
public import GalesNimDamPartitionsInfinite
public import GalesNimDamDiagonal
public import GalesNimSharpRank

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset Real

/-- Apply the improved first bound, including the one-layer saving,
or the older value-sensitive bound, to any label of the rectangle. -/
theorem sharp_rectangle {A k Q D j r h q : ℕ} {X : List ℕ}
    (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (td : Tri A D) (tj : TriK A k j) (live : 0 < q) (small : q ≤ Q)
    (room : min (k+2*(A+Q)-1) (2*A+Q+3*j+3) ≤ h) (hi : h+2 ≤ r) :
    G r h X q = G r (h+2) X q := by
  by_cases soon : k+2*(X.sum+q) ≤ h+1
  · let x : Label k := ⟨X,q,ok,len,live⟩
    exact GaleLayers.sharpRank (Label.paired k r) (X.sum+q) x le_rfl h soon hi
  · exact rectangle_period ok len area ka td tj live small (by unfold Star; omega) hi

theorem stone_count (X : List ℕ) (m u : ℕ) :
    (board X m u).sum = 2*(m+X.length)+u+X.sum := by
  have aux : (X.map (·+2)).sum = X.sum+2*X.length := by
    induction X with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simp only [board,List.sum_append,List.sum_replicate,smul_eq_mul,aux]
  omega

namespace Work
theorem reduce_to_stones {X : List ℕ} {m u r Q D j : ℕ}
    (vx : Valid X) (td : Tri X.sum D) (tj : TriK X.sum X.length j)
    (pos : 0<Q) (size : X.length+m+u=r+Q) :
    let C := Star X.sum X.length Q j
    let s := shift C (min (m+X.length) r)
    let e := r-s-(m-s+X.length)
    let Z := board X (m-s) (u-e)
    grundy (r-s-e) Z = grundy r (board X m u) ∧
    r-s-e ≤ C+1 ∧ (m-s)+X.length+(u-e)=r-s-e+Q ∧
    Z.sum ≤ 2*(r-s-e+Q)+X.sum ∧ Z.sum ≤ 8*(X.sum+Q) := by
  let C := Star X.sum X.length Q j
  let s := shift C (min (m+X.length) r)
  let e := r-s-(m-s+X.length)
  have ka := List.length_le_sum_of_one_le X vx
  have kc := k_le_star (j:=j) (Q:=Q) ka
  have hc : C ≤ 3*X.sum+2*Q := star_small ka _ _
  have c := compress_bounds kc (m:=m) (r:=r) (u:=u) (Q:=Q) (by omega)
  have t := trim_bounds kc (m:=m) (r:=r) (u:=u) (Q:=Q) (by omega)
  have l := shift_spec C (min (m+X.length) r)
  have he : e ≤ u := t.1
  have eq := remove_pairs vx td tj le_rfl pos size _ l.1
  dsimp only
  refine ⟨(trim_correct he rfl).trans eq,?_⟩
  rw [stone_count]
  dsimp only [C,s,e] at c t l hc ⊢
  omega

/-- A numerical bound for all positive N, including the cost of
addressing in the reduced table. -/
theorem polynomial_charge {N A k Q : ℕ} (pn : 0<N) (ka : k ≤ A) :
    timeLimit N A k Q * (workingBits N A Q)^2 ≤
      37632 * (N*(A+1+Q))^5 := by
  let S := N*(A+1+Q)
  have low : A+1+Q ≤ S := Nat.le_mul_of_pos_left _ pn
  have nle : N ≤ S := Nat.le_mul_of_pos_right _ (by omega)
  have levels : search N ≤ 3*S := by
    unfold search
    have := Nat.log2_le_self (2*N)
    omega
  have height : (k+1)*search N + Q*(A+1+Q) ≤ 4*S^2 := by
    have a := Nat.mul_le_mul (show k+1 ≤ S by omega) levels
    have b := Nat.mul_le_mul (show Q ≤ S by omega) low
    exact (Nat.add_le_add a b).trans (le_of_eq (by ring))
  have pre : 48*N*(A+1) ≤ 48*S := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left N (by omega))
  have t : timeLimit N A k Q ≤ 192*S^3 :=
    (Nat.mul_le_mul pre height).trans (le_of_eq (by ring))
  have w : workingBits N A Q ≤ 14*S := by
    change 8 + (S.log2+1)*3 ≤ 14*S
    have := Nat.log2_le_self S
    omega
  change _ ≤ 37632*S^5
  exact (Nat.mul_le_mul t (Nat.pow_le_pow_left w 2)).trans (le_of_eq (by ring))

theorem all_diagrams (X : List ℕ) (vx : Valid X) :
    ((diagrams X).card : ℝ) ≤ exp ((1 + Real.pi ^ 2 / 6) * √(X.sum : ℝ)) := by
  by_cases pos : 1 ≤ X.sum
  · exact diagrams_sqrt_bound X pos
  have := List.length_le_sum_of_one_le X vx
  have nil : X = [] := List.length_eq_zero_iff.mp (by omega)
  subst X
  have alone : diagrams [] = {[]} := by
    ext Y
    simp only [diagrams,mem_shapes,List.length_nil,Finset.mem_singleton]
    constructor
    · intro h
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro rfl
      simp [Valid,fits]
  simp [alone]

/-- The explicit parameter bound. The exponential here is raised
to a fixed power five and its argument is a constant times √A. -/
theorem article_bits {X : List ℕ} {L Q r m u : ℕ}
    (bits : (X.map Nat.size).sum ≤ L) (vx : Valid X)
    (sx : X.Pairwise (· ≥ ·)) (pos : 0<Q) (size : X.length+m+u=r+Q) :
    let C := cutoffFromBits X L Q true
    let z := capBoard X r m Q C
    let xs := capLog X r m Q C
    lookupKey z.result (X,Q) = grundy r (board X m u) ∧
    z.entries ≤ (C+Q+2)*Q*(diagrams X).card ∧ z.peak ≤ 2*Q*(diagrams X).card ∧
    xs.length = z.entries ∧
    (bitCharges X (traceAt xs) xs.length Q L : ℝ) ≤
      (L:ℝ)^2 + 37632 * (exp ((1 + Real.pi^2 / 6) * √(X.sum : ℝ)) *
         ((X.sum:ℝ)+1+Q))^5 := by
  obtain ⟨g,h,p,f,_,_,b⟩ := computed_cap true bits vx sx pos size
  refine ⟨g,h,p,f,?_⟩
  have t := polynomial_charge (Q:=Q) (shapes_pos X) (List.length_le_sum_of_one_le X vx)
  have n := (b L).trans (Nat.add_le_add_left t _)
  have lifted := Nat.cast_le (α:=ℝ) |>.mpr n
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at lifted
  have l : 0 ≤ (X.sum : ℝ)+1+Q := by positivity
  have e := mul_le_mul_of_nonneg_right (all_diagrams X vx) l
  have h5 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) l) e 5
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 37632 by norm_num)
  exact lifted.trans (add_le_add_right h6 _)

theorem huge_example :
    Tri 9 3 ∧ TriK 9 2 2 ∧ Star 9 2 3 2 = 26 ∧
    shift 26 (10^100) = 10^100-26 ∧ (board [6,3] 24 3).sum = 64 ∧
    grundy 26 (board [6,3] 24 3) = 14 ∧
    grundy (10^100) (board [6,3] (10^100-2) 3) = 14 := by
  have p (h : ℕ) (e : 2 ≤ h) (l : 3 ≤ h) (ev : h%2=0) :
      grundy h (board [6,3] (h-2) 3) = 14 := by
    have a := diagonal_full e (le_refl h) 3
    rw [saturated_read _ _ e (le_refl h)] at a
    change grundy h (board [6,3] (h-2) 3) = _ at a
    rw [a]
    simp [ev,not_lt.mpr l]
  refine ⟨by unfold Tri; decide,by unfold TriK; decide,rfl,by decide,by decide,?_,?_⟩
  · exact p 26 (by decide) (by decide) (by decide)
  · exact p (10^100) (by decide) (by decide) (by decide)

theorem cutoff_gap (A k Q j T : Nat) :
    let C := min (k+2*(A+Q)-1) (2*A+Q+3*j+3)
    C ≤ Star A k Q j ∧ Star A k Q j ≤ C+1 ∧
    shift (Star A k Q j) T ≤ shift C T ∧ shift C T ≤ shift (Star A k Q j) T+2 := by
  simp only [Star, shift]
  omega
end Work
end GalesNim.Threshold.Dam
