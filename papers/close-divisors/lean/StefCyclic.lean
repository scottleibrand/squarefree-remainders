import StefSlice
namespace StefPrime
open Real Finset StefWalk StefBallot StefOrder
open scoped Classical
noncomputable section

def turn (n j : ℕ) (c : ℕ → ℕ) := joinAt (n-j) (suffix c j) (trunc c j)
def below (n : ℕ) (c : ℕ → ℕ) := ∀ i ≤ n, pos c i ≤ 0
def pool (n k : ℕ) := (slice n k).filter (below n)

lemma turn_preserves {n j : ℕ} (hj : j ≤ n) (c : ℕ → ℕ) :
    count (turn n j c) n = count c n ∧ weight (turn n j c) n = weight c n := by
  let r := n-j
  have en : n=r+j := by omega
  have en' : n=j+r := by omega
  have a := join_left (n-j) (suffix c j) (trunc c j) le_rfl
  have b := cut_eq c (le_refl j)
  have d := cut_count (turn n j c) r j
  have e := cut_weight (turn n j c) r j
  rw [← en,turn,show r=n-j by rfl,a.1,join_right,b.1,add_comm (count _ _)] at d
  rw [← en,turn,show r=n-j by rfl,a.2,join_right,b.2,mul_comm (weight _ _)] at e
  exact ⟨d.trans (by simpa only [← en'] using (cut_count c j r).symm),
    e.trans (by simpa only [← en'] using (cut_weight c j r).symm)⟩

lemma turn_pos {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) (c : ℕ → ℕ) :
    pos (turn n j c) i = rotated (pos c) n j i := by
  unfold rotated
  split
  next h =>
    rw [pos,turn,(join_left _ _ _ (show i ≤ n-j by omega)).1,pos,pos,cut_count]
    push_cast;ring
  next h =>
    let r := j+i-n
    have hc : count (turn n j c) i = count (suffix c j) (n-j)+count c r := by
      have a := cut_count (turn n j c) (n-j) r
      rw [show n-j+r=i by omega,turn,join_right,(join_left _ _ _ le_rfl).1,
        (cut_eq c (show r ≤ j by omega)).1] at a
      exact a
    have e := cut_count c j (n-j)
    rw [Nat.add_sub_of_le hj] at e
    unfold pos
    rw [hc,e,show count c 0=0 by simp [count],show j+i-n=r by rfl]
    have t : (j:ℝ)+i=n+(r:ℝ) := by exact_mod_cast (show j+i=n+r by omega)
    push_cast
    linarith

lemma turn_inv {n j k : ℕ} (hj : j ≤ n) {c} (hc : c ∈ slice n k) :
    turn n (n-j) (turn n j c) = c := by
  funext i
  by_cases a : i < j
  · simp [turn,joinAt,suffix,trunc,Nat.sub_sub_self hj,a]
  by_cases b : i < n
  · simp [turn,joinAt,suffix,trunc,Nat.sub_sub_self hj,a,show i-j < n-j by omega,
      Nat.add_sub_of_le (not_lt.mp a)]
  · simp [turn,joinAt,trunc,Nat.sub_sub_self hj,a,show ¬i-j < n-j by omega,
      (mem_slice.mp hc).2 i (not_lt.mp b)]

lemma cycle_mass {n k : ℕ} (hn : 0 < n) (hk : log 3*k ≤ (n:ℝ)) :
    StefWalk.mass (n*b0) k ≤ n * pathMass n (pool n k) := by
  let A := fun j => (slice n k).filter (fun c => below n (turn n j c))
  rw [← slice_mass]
  calc
    _ ≤ ∑ c ∈ slice n k, ∑ j ∈ range n, if below n (turn n j c) then weight c n else 0 := by
      apply sum_le_sum
      intro c hc
      have h : pos c n ≤ pos c 0 := by
        rw [pos,(mem_slice.mp hc).1,pos,show count c 0=0 by simp [count]]
        push_cast;linarith
      obtain ⟨j,hj,a⟩ := rotate _ hn h
      have u : below n (turn n j c) := fun i hi => (turn_pos hj.le hi c).trans_le (a i hi)
      apply le_trans _ (single_le_sum (f:=fun j => if below n (turn n j c) then weight c n else 0)
        (fun l _ => by split; exact wnn c n;exact le_rfl) (mem_range.mpr hj))
      rw [ite_eq_left u]
    _ = ∑ j ∈ range n, pathMass n (A j) := by rw [sum_comm];simp [A,pathMass,sum_filter]
    _ ≤ ∑ _j ∈ range n, pathMass n (pool n k) := by
      apply sum_le_sum
      intro j hj
      have h := (mem_range.mp hj).le
      apply retract_wt (turn n j)
      · intro c hc
        refine mem_filter.mpr ⟨mem_slice.mpr ⟨(turn_preserves h c).1.trans
          (mem_slice.mp (mem_filter.mp hc).1).1,?_⟩,(mem_filter.mp hc).2⟩
        intro i hi
        simp [turn,joinAt,trunc,show ¬i<n-j by omega,show ¬i-(n-j)<j by omega]
      · intro c hc d hd e
        exact (turn_inv h (mem_filter.mp hc).1).symm.trans
          ((congrArg (turn n (n-j)) e).trans (turn_inv h (mem_filter.mp hd).1))
      · exact fun c _ => (turn_preserves h c).2.symm
    _ = _ := by simp

def endpt (n : ℕ) := ⌊(n:ℝ)*b0⌋₊

lemma endpt_bounds {n : ℕ} (hn : 6 ≤ n) :
    0 < endpt n ∧ endpt n ≤ n ∧ -log 3 ≤ StefGrid.height n (endpt n) ∧
    StefGrid.height n (endpt n) ≤ 0 := by
  have g : 0 < log 3 := by linarith [gpos]
  have e : (n:ℝ)*b0 = n/log 3 := by rw [b0,mul_one_div]
  have a : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 ≤ (n:ℝ)*b0 := by rw [e,le_div_iff₀ g];linarith [log_three_lt_d9]
  have u := Nat.floor_le (by linarith : 0 ≤ (n:ℝ)*b0)
  have l := Nat.lt_floor_add_one ((n:ℝ)*b0)
  change (endpt n:ℝ) ≤ _ at u
  change _ < (endpt n:ℝ)+1 at l
  rw [e, le_div_iff₀ g] at u
  rw [e, div_lt_iff₀ g] at l
  refine ⟨Nat.floor_pos.mpr h,?_,?_,?_⟩
  · have w : (endpt n:ℝ) ≤ n := by nlinarith [gpos]
    exact_mod_cast w
  · unfold StefGrid.height;linarith
  · exact sub_nonpos.mpr u

lemma pool_lower {n : ℕ} (hn : 6 ≤ n) :
    exp (-2)/(n:ℝ)^((3:ℝ)/2) ≤ pathMass n (pool n (endpt n)) := by
  obtain ⟨a,b,_,z⟩ := endpt_bounds hn
  have m := atom_lower a (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) StefGrid.bpos.le))
    (Nat.lt_floor_add_one ((n:ℝ)*b0)).le
  have w := cycle_mass (by omega : 0 < n) (k:=endpt n) (by
    unfold StefGrid.height at z;linarith)
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^((3:ℝ)/2)),
    show (3:ℝ)/2=1+1/2 by norm_num,rpow_add p,rpow_one,← sqrt_eq_rpow,
    ← mul_assoc,mul_comm (pathMass _ _)]
  exact m.trans (mul_le_mul w (sqrt_le_sqrt (by exact_mod_cast b)) (by positivity)
    ((StefGrid.mn (mul_nonneg p.le StefGrid.bpos.le) _).trans w))

#print axioms cycle_mass
#print axioms pool_lower
end
end StefPrime
