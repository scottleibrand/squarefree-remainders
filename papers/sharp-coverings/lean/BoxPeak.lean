import BoxLaunch
import Mathlib.Tactic.LinearCombination

namespace Protected
open Real Finset Filter
open scoped Topology
noncomputable section

def past (q : ℕ) := (range q).filter Nat.Prime

@[simp] theorem in_past {p q : ℕ} : p ∈ past q ↔ p < q ∧ p.Prime := by
  simp [past]

def localLimit (b s : ℝ) (p : ℕ) := if p = 2 then 2 * width s ^ 2 else block b s p
def startLimit (b s : ℝ) (q : ℕ) := if q = 2 then width s else launch b s q

def stage (b s : ℝ) (q : ℕ) :=
  4 * startLimit b s q ^ 2 * ∏ p ∈ past q, localLimit b s p

lemma localNN (b s : ℝ) (p : ℕ) : 0 ≤ localLimit b s p := by
  unfold localLimit block
  split <;> positivity

lemma stageNN (b s : ℝ) (q : ℕ) : 0 ≤ stage b s q :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => localNN ..)

lemma split_stage (b s : ℝ) {q : ℕ} (hq : 3 ≤ q) :
    stage b s q = 4 * launch b s q ^ 2 *
      (2 * width s ^ 2 * ∏ p ∈ (past q).erase 2, block b s p) := by
  have eq (p : ℕ) (hp : p ∈ (past q).erase 2) : localLimit b s p = block b s p :=
    ite_eq_right (mem_erase.mp hp).1
  have mem : 2 ∈ past q := in_past.mpr ⟨hq,Nat.prime_two⟩
  rw [stage,startLimit,ite_eq_right (by omega : q ≠ 2),
    ← mul_prod_erase _ _ mem,prod_congr rfl eq]
  simp [localLimit]

theorem stage_bound {b K : ℝ} (hb : Budget b) (hk : scaleOK b K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, stage b (scale K q) q ≤ C * (q:ℝ)^((-3:ℝ)/2) := by
  obtain ⟨A,hA,a⟩ := earlier hb hk
  obtain ⟨B,hB,bb⟩ := width_bound hk.1
  refine ⟨32 * exp (2*K) * B^2 * A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3, reaches hk.1, bb, launch_bound hb hk.1] with q hq g w h
  have qp : 0 < q := by omega
  have qpos := Nat.cast_pos (α := ℝ) |>.mpr qp
  obtain ⟨sp,su⟩ := scale_ok hk.1 q
  have old := a q _ qp sp su g ((past q).erase 2) (by
    intro p hp
    obtain ⟨ne,hp⟩ := mem_erase.mp hp
    obtain ⟨lt,pr⟩ := in_past.mp hp
    exact ⟨pr,by have := pr.two_le; omega,lt⟩)
  have lp := launch_pos hb hq sp su
  have wp := width_pos sp
  have op : 0 ≤ ∏ p ∈ (past q).erase 2, block b (scale K q) p :=
    prod_nonneg (fun _ _ => by unfold block; positivity)
  rw [split_stage _ _ hq,Real.rpow_def_of_pos qpos]
  calc
    _ ≤ 4 * (2 * exp (K - log q)) ^ 2 *
          (2 * (B * exp (log q/8)) ^ 2 * (A * exp (log q/4))) := by gcongr
    _ = 32 * exp (2*K) * B^2 * A *
           exp (log q * (-3/2)) := by
      have eq : exp (K-log q)^2 * exp (log q/8)^2 * exp (log q/4) =
          exp (2*K) * exp (log q * (-3/2)) := by
        simp only [sq,←exp_add]
        congr 1
        ring
      linear_combination 32*B^2*A * eq

theorem stage_sum {b K : ℝ} (hb : Budget b) (hk : scaleOK b K) :
    Summable (fun q => stage b (scale K q) q) := by
  obtain ⟨C,_,ev⟩ := stage_bound hb hk
  obtain ⟨N,n⟩ := eventually_atTop.1 ev
  have h : Summable (fun q : ℕ => (q:ℝ)^((-3:ℝ)/2)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun _ => stageNN ..)
    (fun k => n (k+N) (by omega)) ((summable_nat_add_iff N).mpr (h.mul_left C))

#print axioms stage_sum
end
end Protected
