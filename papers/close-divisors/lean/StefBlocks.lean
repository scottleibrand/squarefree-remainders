import StefBridge
namespace StefWalk
open Real Finset
noncomputable section
variable {B : ℕ} {b d : ℝ} {H : ℕ → ℕ → ℝ}

theorem bridge_last (n t i j : ℕ) (hi : i ≤ B) (hj : j ≤ B) :
    bridge B b H (n+1) t i j =
      ∑ k ∈ range (B+1), bridge B b H n t i k * edge b H (t+n) k j := by
  rw [split_bridge n 1 t i j hi]
  simp [bridge,hj]

def allowed (b d : ℝ) (n : ℕ) (h : ℝ) (k : ℕ) :=
  if step b d k ≤ h then survival b d n (h-step b d k) else 0

theorem survSum (hb : 0 ≤ b) (d : ℝ) (n : ℕ) (h : ℝ)
    (S : Finset ℕ) (f : ℕ → ℕ) (G : ℕ → ℝ) (inj : Set.InjOn f S)
    (bd : ∀ i ∈ S, G i ≤ mass b (f i)*allowed b d n h (f i)) :
    ∑ i ∈ S, G i ≤ survival b d (n+1) h := by
  have a (i) : 0 ≤ allowed b d n h i ∧ allowed b d n h i ≤ 1 := by
    unfold allowed
    split
    · exact bounds hb d n _
    · simp
  let v := fun i => mass b i * allowed b d n h i
  have pm (i) : 0 ≤ mass b i := by unfold mass; positivity
  have vn (i) : 0 ≤ v i := mul_nonneg (pm i) (a i).1
  have sum : Summable v := Summable.of_nonneg_of_le vn
    (fun i => mul_le_of_le_one_right (pm i) (a i).2) (law b).summable
  apply (sum_le_sum bd).trans
  have aux := sum.sum_le_tsum (S.image f) (fun i _ => vn i)
  rw [sum_image inj] at aux
  rw [survival]
  exact aux

def linearCeiling (b d : ℝ) (H : ℕ → ℕ → ℝ) :=
  ∀ (t i j : ℕ), i ≤ j → H (t+1) j = H t i - step b d (j-i)

theorem ceiling (b d h : ℝ) :
    linearCeiling b d (fun t i => h - d*((i:ℝ)-t*b)) := by
  intro t i j hij
  unfold step
  simp only [Nat.cast_sub hij, Nat.cast_add, Nat.cast_one]
  ring

theorem forward (hb : 0 ≤ b) (lin : linearCeiling b d H) (n t i : ℕ) :
    ∑ j ∈ range (B+1), bridge B b H n t i j ≤ survival b d n (H t i) := by
  induction n generalizing i t with
  | zero => simp [bridge,survival]; split <;> norm_num
  | succ n ih =>
    simp_rw [bridge]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [← sum_filter_of_ne (p:=fun k => i ≤ k)]
    · refine survSum hb d n _ _ (fun k => k-i) _ ?_ ?_
      · intro k hk l hl eq
        simp at hk hl eq
        omega
      · intro k hk
        have h := (mem_filter.mp hk).2
        have pm : 0 ≤ mass b (k-i) := by unfold mass; positivity
        unfold edge allowed
        split
        next good =>
          have eq := lin t i k h
          rw [free,ite_eq_left h,ite_eq_left (show step b d (k-i) ≤ H t i by linarith [good.2]),← eq]
          exact mul_le_mul_of_nonneg_left (ih _ _) pm
        next =>
          rw [zero_mul]
          split
          · exact mul_nonneg pm (bounds hb d _ _).1
          · simp
    · intro k _ hk
      by_contra hh
      simp [edge,free,hh] at hk

theorem backward (hb : 0 ≤ b) (lin : linearCeiling b d H) (n t j : ℕ)
    (hj : j ≤ B) :
    ∑ i ∈ range (B+1), bridge B b H n t i j ≤ survival b (-d) n (H (t+n) j) := by
  induction n generalizing j with
  | zero => simp [bridge,survival,hj]
  | succ n ih =>
    have eq (i) (hi : i ∈ range (B+1)) := bridge_last (b:=b) (H:=H) n t i j (by simpa using hi) hj
    rw [sum_congr rfl eq,sum_comm]
    simp_rw [← sum_mul]
    rw [← sum_filter_of_ne (p:=fun k => k ≤ j)]
    · refine survSum hb (-d) n _ _ (fun k => j-k) _ ?_ ?_
      · intro k hk l hl e
        simp at hk hl e
        omega
      · intro k hk
        have h := (mem_filter.mp hk).2
        have pm : 0 ≤ mass b (j-k) := by unfold mass; positivity
        unfold edge allowed
        split
        next good =>
          have E : H (t+n.succ) j - step b (-d) (j-k) = H (t+n) k := by
            rw [show t+n.succ = t+n+1 by omega,lin _ _ _ h]
            unfold step
            ring
          rw [free,ite_eq_left h,ite_eq_left (show step b (-d) (j-k) ≤ H (t+n.succ) j by linarith [good.1]),E,mul_comm]
          exact mul_le_mul_of_nonneg_left (ih k (h.trans hj)) pm
        next =>
          rw [mul_zero]
          split
          · exact mul_nonneg pm (bounds hb (-d) _ _).1
          · simp
    · intro k _ hk
      by_contra hh
      simp [edge,free,hh] at hk

end
end StefWalk

namespace StefWalk
open Real Finset

theorem threeBlocks {B : ℕ} {b d : ℝ} {H : ℕ → ℕ → ℝ}
    (lin : linearCeiling b d H) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hd : 1 ≤ |d|) (hd' : |d| ≤ 2)
    {l m r i j : ℕ} (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (hi : i ≤ B) (hj : j ≤ B)
    (h₁ : 0 ≤ H 0 i) (h₂ : 0 ≤ H (l+m+r) j) :
    bridge B b H (l+(m+r)) 0 i j ≤
      33*(H 0 i+6)/√(l:ℝ) * (1/√(m*b) * (33*(H (l+m+r) j+6)/√(r:ℝ))) := by
  have bp : 0 < b := by linarith
  have first := (forward (B:=B) bp.le lin l 0 i).trans
    (survival_bound hb hb' hd hd' l hl h₁)
  have last := (backward bp.le lin r (l+m) j hj).trans
    (survival_bound hb hb' (by simpa using hd : 1 ≤ |-d|) (by simpa using hd' : |-d| ≤ 2) r hr h₂)
  have mid (k z : ℕ) (hz : z ≤ B) :
      bridge B b H m l k z ≤ 1/√(m*b) := by
    apply (bridge_bounds bp.le m l k z hz).2.trans
    unfold free
    split
    · rw [le_div_iff₀ (by positivity)]
      exact atom_upper (by positivity) _
    · positivity
  have inner (k : ℕ) (hk : k ≤ B) :
      bridge B b H (m+r) l k j ≤ 1/√(m*b) * (33*(H (l+m+r) j+6)/√(r:ℝ)) := by
    rw [split_bridge m r _ _ _ hk]
    apply le_trans _ (mul_le_mul_of_nonneg_left last (show 0 ≤ 1/√(m*b) by positivity))
    rw [mul_sum]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (mid k z (by simpa using hz))
      (bridge_bounds bp.le _ _ _ _ hj).1
  rw [split_bridge l (m+r) _ _ _ hi,zero_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right first (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' : k ≤ B := by simpa using hk
  exact mul_le_mul_of_nonneg_left (inner k hk') (bridge_bounds bp.le _ _ _ _ hk').1

end StefWalk
#print axioms StefWalk.mass_conv
#print axioms StefWalk.split_bridge
#print axioms StefWalk.forward
#print axioms StefWalk.backward
#print axioms StefWalk.threeBlocks
