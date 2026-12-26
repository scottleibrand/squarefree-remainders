import EdgeFinite

/-! Compare the same representative at both prime cutoffs, then remove all dependence of exceptions on the chosen cutoff. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open EdgeStatement
variable {A U J : ℕ}

lemma target_change (le : A ≤ B) (U r n : ℕ) (s : Finset ℕ) :
    model A U r (target A n s) = model A U r (target B n s) := by
  unfold target
  split
  · exact Terminal.common_opp le _ _ _
  rfl

lemma stable (ok : Terminal.close A J η) {M : ℕ} (ab : A ≤ M) (mb : M ≤ B)
    (cy : cycle B T) (prev : cycle M U) (odd : Odd n)
    (kp : J ≤ k) (fit : k+J+1 ≤ H n) :
    |prediction B T k n - prediction M U k n| ≤ 2*η := by
  have each (r : ℕ) (ge : J ≤ r) (y : ℕ) (yo : Odd y) :
      |model B T r y-model M U r y| ≤ 2*η := by
    have a := ok B (ab.trans mb) T cy r ge y yo
    have b := ok M ab U prev r ge y yo
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))
  rw [formula _ _ _ _ (by omega),formula _ _ _ _ (by omega),estimate,estimate]
  split
  · exact each k kp n odd
  apply contract (h:=H n) (k:=k) (r:=H n-k-1) (by omega)
    (Nat.pow_log_le_self 2 odd.pos.ne') (by omega)
  intro s xs
  rw [target_change mb]
  exact each _ (by omega) _ (target_odd odd xs)

def err (A K : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ B ≥ A, ∃ T, cycle B T ∧ ∃ k ≥ K, k+K ≤ H n ∧
    (D k n = 0 ∨ η < |fraction k n - prediction B T k n|)

theorem odds : ∃ K, 2 < K ∧ ∀ η : ℝ, 0 < η → ∃ A, few (err A K η) := by
  obtain ⟨L,lp,screen⟩ := Screen.all
  obtain ⟨J,_,cover,_⟩ := refined
  refine ⟨L+J+1,by omega,fun η ep => ?_⟩
  let δ := η/4
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨P,ok⟩ := cover δ dp
  obtain ⟨Q,_,sparse⟩ := screen δ dp
  let A := max P Q
  obtain ⟨N,bound⟩ := uniform A _ (common_cycle A) δ dp
  refine ⟨A, PowerCounts.combine (N:=2^N) sparse sparse ?_⟩
  rintro n big ⟨o,B,b,T,cy,k,kp,fit,miss⟩
  by_contra! good
  have high : N ≤ H n := Nat.le_log_of_pow_le (by decide) big
  have a := bound n o high k (by omega) (by omega)
  have z := stable (A:=P) (J:=J) ok (le_max_left P Q) b cy (common_cycle A) o
    (by omega : J ≤ k) (by omega)
  have legal : D k n ≠ 0 ∧ ScreenStatement.approximate A k n δ := by
    have d : ¬ (D k n = 0 ∨ ∃ M ≥ Q, ¬ScreenStatement.approximate M k n δ) :=
      fun w => good.1 ⟨k,by omega,by omega,w⟩
    exact ⟨fun h => d (Or.inl h),by
      by_contra f
      exact d (Or.inr ⟨A,le_max_right ..,f⟩)⟩
  have v := legal.2.2.2
  have l := miss.resolve_left legal.1
  rw [abs_le] at a z
  apply l.not_ge
  rw [abs_le]
  unfold δ at *
  constructor <;> linarith only [v,a,z,ep]

theorem all : EdgeStatement.fullLaw := by
  obtain ⟨K,kp,law⟩ := odds
  refine ⟨K+2,by omega,fun η ep => ?_⟩
  obtain ⟨A,bad⟩ := law η ep
  refine ⟨A,PowerCounts.pullback (N:=0) bad bad ?_⟩
  rintro n np _ ⟨B,hb,T,cy,k,hk,le,problem⟩
  have o : Odd (base n) := (PowerCounts.cases_core np).1
  have eq : H n ≤ H (base n)+2 := (PowerCounts.lengths np).2.2
  have a : d k n ≤ k ∧ k ≤ d k n + 1 := by unfold d;split <;> omega
  suffices err A K η (base n) by
    by_cases div : 4 ∣ n
    · exact Or.inr ⟨div,this⟩
    exact Or.inl ⟨div,this⟩
  refine ⟨o,B,hb,T,cy,d k n,by omega,by omega,?_⟩
  obtain ⟨sameD,sameF⟩ := Terminal.forms np (by omega : 0 < k)
  rwa [sameD,sameF] at problem

#print axioms stable
#print axioms odds
#print axioms all
end
end EdgeLaw
