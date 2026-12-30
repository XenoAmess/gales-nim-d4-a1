module
public import GalesNimDamSharp
public import GalesNimDamCountRatio

@[expose] public section
namespace GalesNim.Threshold.Dam

/-- Read each saturated layer using the same threshold as its hard count.
This includes the stop column q = 0. -/
theorem saturated_read (X : List ℕ) (q : ℕ) {h r : ℕ} (len : X.length ≤ h) (cap : h ≤ r) :
    G r h X q = grundy h (board X (h-X.length) q) := by
  have e : board X (h-X.length) (r+q-h) =
      List.replicate (r-h) 1 ++ board X (h-X.length) q := by
    simp only [board,←List.append_assoc,←List.replicate_add,show r+q-h=r-h+q by omega]
  have eq := grundy_pad_units h (r-h) (board X (h-X.length) q) (by rw [board_hard];omega)
  rw [show h+(r-h)=r by omega] at eq
  rw [G,e,eq]

private theorem zero_middle (r : ℕ) (l t : List ℕ) :
    grundy r (l++(0::t)) = grundy r (l++t) := by
  rw [grundy_perm r _ _ List.perm_middle,grundy_zero_cons]

private theorem slots_two (x y k q : ℕ) :
    grundy (k+2) (board [x,y] k q) = twosRow k q (y+2) (x+2) :=
  grundy_perm _ _ _ (((List.Perm.swap _ _ []).append_left _).append_left _)

private theorem slots_one (x k q : ℕ) :
    grundy (k+1) (board [x] k q) = twosRow k (q+1) 0 (x+2) := by
  have eq := grundy_pad_units (k+1) 1 (board [x] k q) (by rw [board_hard];simp)
  rw [← eq,twosRow,show q+1=1+q by omega,List.replicate_add]
  simp only [board,List.map_cons,List.map_nil,← List.append_assoc,zero_middle]

private theorem slots_none (k q : ℕ) :
    grundy k (board [] k q) = twosRow k (q+2) 0 0 := by
  have eq := grundy_pad_units k 2 (board [] k q) (by rw [board_hard];simp)
  rw [← eq,twosRow,show q+2=2+q by omega,List.replicate_add]
  simp only [board,List.map_nil,← List.append_assoc,zero_middle]

def seedQ (q : ℕ) := if q < 3 then q else 3+(q-3)%2

private theorem slots_seed (k q d a b : ℕ) (ha : a≤5) (hb : b≤8)
    (proper : ¬(a=5 ∧ b=8)) :
    twosRow k (q+d) a b = twosRow (k%2) (seedQ q+d) a b := by
  have index : (if q+d<3 then q+d else if (q+d)%2=1 then 3 else 4) =
      (if seedQ q+d<3 then seedQ q+d else if (seedQ q+d)%2=1 then 3 else 4) := by
    unfold seedQ
    split_ifs <;> omega
  rw [twos_identification _ _ _ _ ha hb,twos_identification _ _ _ _ ha hb]
  simp only [twosCandidate,ite_eq_right proper,index,Nat.mod_mod]

/-- The two seed reductions for every proper subdiagram, including the
empty shape and the layers with no twos. -/
theorem diagonal_seed {Y : List ℕ} {h r : ℕ} (mem : Y ∈ diagrams [6,3])
    (proper : Y ≠ [6,3]) (len : Y.length ≤ h) (cap : h ≤ r) (q : ℕ) :
    G r h Y q = G r (Y.length+(h-Y.length)%2) Y (seedQ q) := by
  rw [saturated_read _ _ len cap, saturated_read _ _ (by omega) (by omega)]
  have fit := (mem_shapes.mp mem).1.2
  have ll : Y.length ≤ 2 := fits_length fit
  match Y with
  | [] =>
    simp only [List.length_nil,Nat.sub_zero,Nat.zero_add,slots_none]
    exact slots_seed h q 2 0 0 (by decide) (by decide) (by decide)
  | [x] =>
    change x ≤ 6 ∧ _ at fit
    simp only [List.length_cons,List.length_nil] at len ⊢
    rw [show h=(h-1)+1 by omega]
    simp only [Nat.add_sub_cancel,Nat.add_comm 1,slots_one]
    exact slots_seed _ q 1 0 (x+2) (by decide) (by omega) (by simp)
  | [x,y] =>
    simp only [fits] at fit
    simp only [List.length_cons,List.length_nil] at len ⊢
    rw [show h=(h-2)+2 by omega]
    simp only [Nat.add_sub_cancel,Nat.add_comm 2,slots_two]
    have e : ¬(y+2=5 ∧ x+2=8) := by
      rintro ⟨a,b⟩
      exact proper (by rw [show x=6 by omega,show y=3 by omega])
    exact slots_seed _ q 0 (y+2) (x+2) (by omega) (by omega) e
  | _::_::_::_ => simp at ll

theorem diagonal_full {h r : ℕ} (len : 2 ≤ h) (cap : h ≤ r) (q : ℕ) :
    G r h [6,3] q =
      if q=0 then 0 else if q=1 then 4-h%2 else
      if h%2=0 then (if q%2=0 then 13 else if h<q then 12 else 14)
      else if q%2=1 then 15 else if h<q then 14 else 12 := by
  rw [saturated_read _ _ len cap]
  change grundy h (board [6,3] (h-2) q) = _
  have e := slots_two 6 3 (h-2) q
  rw [show h-2+2=h by omega] at e
  rw [e,twos_front_exact]
  unfold twosFront
  split_ifs <;> omega

theorem root_test_fails :
    (G 6 2 [6,3] 5, G 6 3 [6,3] 5, G 6 4 [6,3] 5, G 6 5 [6,3] 5, G 6 6 [6,3] 5) =
      (12,15,12,15,14) ∧ G 6 2 [6,3] 3 = 12 ∧ G 6 4 [6,3] 3 = 14 := by
  simp only [diagonal_full (h:=2) (r:=6) (by decide) (by decide),
    diagonal_full (h:=3) (r:=6) (by decide) (by decide),
    diagonal_full (h:=4) (r:=6) (by decide) (by decide),
    diagonal_full (h:=5) (r:=6) (by decide) (by decide),
    diagonal_full (h:=6) (r:=6) (by decide) (by decide)]
  decide

#print axioms saturated_read
#print axioms diagonal_seed
#print axioms diagonal_full
#print axioms root_test_fails
end GalesNim.Threshold.Dam
