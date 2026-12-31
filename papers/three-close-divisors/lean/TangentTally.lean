import TangentRegular
import CapTarget

namespace CapHistory
open Real MeasureTheory PowerGate AiryClock PDF Tangent Finset
noncomputable section
variable {v δ : ℝ}

def tally (b : Wall) (δ : ℝ) (n j : ℕ) (u : Hist) :=
  ∑ r ∈ range j, stamp b δ r (u (n-1-r))

lemma tallyPay (b : Wall) (hd : 0 ≤ δ) (n j : ℕ) : Pay (tally b δ n j) := by
  unfold tally
  apply Pay.sum
  intro a _
  exact Pay.unit (by unfold stamp Tangent.weight;fun_prop)
    (fun _ => ⟨(exp_pos _).le,stampLe b hd _ _⟩)

def tab (b : Wall) (δ : ℝ) (n j : ℕ) (A : ℝ) (u : Hist) :=
  (A + tally b δ n j u)^2

lemma tabPay (b : Wall) (hd : 0 ≤ δ) (n j : ℕ) {A : ℝ} (p : 0 ≤ A) :
    Pay (tab b δ n j A) := by
  have k := (Pay.const p).add (tallyPay b hd n j)
  unfold tab
  simp only [sq]
  exact k.mul k

lemma tabStep (b : Wall) (δ : ℝ) (n j : ℕ) (A : ℝ) (z : Hist) :
    tab b δ (n+1) (j+1) A z =
    tab (slide b 1) δ n j (A+stamp b δ 0 (z n)) z := by
  rw [tab,tab,tally,tally,sum_range_succ']
  simp only [Nat.add_sub_cancel,Nat.sub_zero]
  rw [add_comm _ (stamp b δ 0 (z n)),←add_assoc]
  congr 2
  apply sum_congr rfl
  intro r _
  rw [show n-(r+1)=n-1-r by omega]
  simp [stamp,slide,add_comm]

variable (D : Two v δ)

/-- Sum all inserted penalties on one and the same time path. -/
def marksCost (u : Hist) :=
  ∑ a : Fin D.J, extra D (a.val+1) (u (D.N-1-a.val))

lemma marksPay : Pay (marksCost D) := by
  apply Pay.sum
  intro a _
  exact Pay.unit (by unfold extra;fun_prop) (fun _ => ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.hd) (abs_nonneg _))⟩)

lemma pathsTimes {c : ℝ} {G : ℕ → Gate c} (P : Plan v G) (n i : ℕ) (p : Trace)
    (f : Hist → ℝ) : paths P n i p (fun q => f q.1) = times P n i p.1 f := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [paths,times]
    simp_rw [ih]
    simp [advanceBy]

theorem marksId (base : D.j=0) (u : Hist) :
    times D.plan D.N 0 u (marksCost D) =
      ∑ j : Fin D.J, (insertGate D (j.val+1) j.isLt).plan.norm D.N 0 (u 0) := by
  let f : Fin D.J → Trace → ℝ := fun j => bonus D (j.val+1) 0
  let p : Trace := (u,u)
  have g : (fun q : Trace => marksCost D q.1) = (fun q => ∑ j, f j q) := by
    ext q
    unfold marksCost
    exact sum_congr rfl fun j _ => by
      simp [f,bonus,show D.N-(j.val+1)=D.N-1-j.val by omega]
  rw [← pathsTimes D.plan _ _ p, g,pathsSum _ _ _ _ _ (f:=f) (fun _ _ => bonusPay ..)]
  refine sum_congr rfl fun j _ => ?_
  have k := insertIdentity D base (j.val+1) j.isLt D.N 0 (zero_add _) p (Pay.const zero_le_one)
  rw [pathsConst] at k
  simpa [p,f] using k.symm

end
end CapHistory
#print axioms CapHistory.tabStep
#print axioms CapHistory.marksId
