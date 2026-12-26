import TerminalTop

/-! Use the old periodic estimate up through half the positions and
the pair estimate in the upper half. Then undo the reduction modulo 4. -/
namespace Terminal
open TerminalStatement Representation Real
open PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {B T k n : ℕ}

lemma ordinary (odd : Odd n) : approx B T k n = model B T k n := by
  have nd : ¬4 ∣ n := by rw [Nat.odd_iff] at odd;omega
  rw [approx,d,base,ite_eq_right nd,ite_eq_left odd]

def odd_fail (A K : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ B ≥ A, ∃ T, cycle B T ∧ ∃ k ≥ K, k+K ≤ H n ∧
    (D k n = 0 ∨ η < |fraction k n - oddEstimate B T k n|)

theorem odds : ∃ K : ℕ, 2 < K ∧ ∀ η : ℝ, 0 < η → ∃ A : ℕ, negligible (odd_fail A K η) := by
  obtain ⟨J,jp,top⟩ := upper
  obtain ⟨K,_,F,_,uniform,_,_,law⟩ := JointStatement.profiles
  refine ⟨max K J,by omega,?_⟩
  intro η ep
  have dp : 0 < η/2 := by positivity
  obtain ⟨A,s⟩ := top η ep
  obtain ⟨L,ok⟩ := uniform (η/2) dp
  refine ⟨max L A,PowerCounts.combine (N:=0) s
    (show negligible (fails F K 2 (η/2)) from law 2 (by decide) _ dp) ?_⟩
  rintro n _ ⟨odd,B,large,T,cy,k,hk,fit,bad⟩
  by_cases lo : 2*k ≤ H n
  · refine Or.inr ⟨k,by omega,by omega,by omega,?_⟩
    rcases bad with z|u
    · exact Or.inl z
    right
    by_contra! close
    have a := ok B (by omega) T cy k (by omega) n odd.pos
    rw [ordinary odd,abs_sub_comm] at a
    simp only [oddEstimate,ite_eq_left lo] at u
    exact u.not_ge ((abs_sub_le _ _ _).trans ((add_le_add close a).trans_eq (by ring)))
  refine Or.inl ⟨odd,B,by omega,T,cy,k,by omega,by omega,?_⟩
  simpa only [oddEstimate,ite_eq_right lo] using bad

lemma forms (np : 0 < n) (kp : 0 < k) :
    D k n = D (d k n) (base n) ∧ fraction k n = fraction (d k n) (base n) := by
  have odd : Odd (base n) := (PowerCounts.cases_core np).1
  obtain ⟨w,v⟩ := JointCounts.reduced_counts np kp
  have e : D k n = D (d k n) (base n) := by
    rw [Buffer.possible odd]
    exact v
  refine ⟨e,?_⟩
  rw [fraction,fraction,e,same,same,LayerStatement.wins_eq (H (base n))]
  exact congrArg (fun a : ℕ => (a:ℝ) / D (d k n) (base n)) w

theorem extension : accuracy := by
  obtain ⟨K,kp,law⟩ := odds
  refine ⟨K+2,by omega,?_⟩
  intro η ep
  obtain ⟨A,bad⟩ := law η ep
  refine ⟨A,PowerCounts.pullback (N:=0) bad bad ?_⟩
  rintro n np _ ⟨B,hb,T,cy,k,hk,le,err⟩
  have m : Odd (base n) := (PowerCounts.cases_core np).1
  have eq : H n ≤ H (base n)+2 := (PowerCounts.lengths np).2.2
  have a : d k n ≤ k ∧ k ≤ d k n + 1 := by unfold d;split <;> omega
  suffices odd_fail A K η (base n) by
    by_cases div : 4 ∣ n
    · exact Or.inr ⟨div,this⟩
    exact Or.inl ⟨div,this⟩
  refine ⟨m,B,hb,T,cy,d k n,by omega,by omega,?_⟩
  obtain ⟨sameD,sameF⟩ := forms np (by omega : 0 < k)
  rw [sameD,sameF,estimate] at err
  exact err

#print axioms extension
end
end Terminal
