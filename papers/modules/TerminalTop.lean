import TerminalMix

/-! Only finitely many distances from the end need their own exceptional
sets. For each of them a single suitably large cutoff suffices. -/
namespace Terminal
open TerminalStatement Representation Real
open PowerStatement JointStatement RangeStatement
open scoped Classical
noncomputable section
variable {A B T U j m r n : ℕ} {η : ℝ}

def fixed_all (A m : ℕ) (η : ℝ) (n : ℕ) :=
  ∃ B ≥ A, ∃ T, cycle B T ∧ fixed_error B T m η n

lemma cover (ok : close A r η) (large : r ≤ m+1)
    (b : A ≤ B) (cy : cycle B T)
    (few : negligible (fixed_error B T m η)) :
    negligible (fixed_all A m (3*η)) := by
  apply negligible_mono few
  rintro n ⟨C,c,V,cv,odd,k,ht,err⟩
  refine ⟨odd,k,ht,?_⟩
  rcases err with z|big
  · exact Or.inl z
  right
  by_contra! small
  have cmp := compatibility ok large b c cy cv odd (by omega : m+1+2 ≤ H n)
  exact big.not_ge ((abs_sub_le _ _ _).trans ((add_le_add small cmp).trans_eq (by ring)))

def last (A J : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ B ≥ A, ∃ T, cycle B T ∧ ∃ k : ℕ, H n < 2*k ∧ k+J ≤ H n ∧
    (D k n = 0 ∨ η < |fraction k n - reverse B T (H n) (H n-k-2) n|)

theorem upper : ∃ J : ℕ, 2 < J ∧ ∀ η : ℝ, 0 < η → ∃ A : ℕ, negligible (last A J η) := by
  obtain ⟨R,law⟩ := fixed_law
  obtain ⟨r,_,uniform,_⟩ := refined
  refine ⟨max R r+3,by omega,?_⟩
  intro η ep
  let δ := η/3
  have dp : 0 < δ := by unfold δ;positivity
  have eq : 3*δ = η := by unfold δ;ring
  obtain ⟨A,ok⟩ := uniform δ dp
  obtain ⟨L,_,lim⟩ := constant δ dp
  obtain ⟨K,_,except⟩ := RangeStatement.uniform δ dp
  have small : ∀ m ≥ max R r, negligible (fixed_all A m η) := by
    intro m big
    obtain ⟨D₀,t⟩ := law m (by omega) δ dp
    let B := max A D₀
    have c := common_cycle B
    rw [← eq]
    exact cover ok (by omega : r ≤ m+1) (le_max_left ..) c (t B (le_max_right ..) _ c)
  refine ⟨A,PowerCounts.combine (N:=2^(2*K)) (PowerCounts.finite_family small (K+L))
    (show negligible (miss (fun _ _ => 8/π^2) K K δ) from except) ?_⟩
  rintro n ge ⟨odd,B,b,T,cy,k,late,le,err⟩
  have hi : 2*K ≤ H n := Nat.le_log_of_pow_le (by decide) ge
  let m := H n-k-3
  have ht : H n = k+(m+1)+2 := by unfold m;omega
  rw [show H n-k-2=m+1 by omega] at err
  by_cases sm : m < K+L
  · exact Or.inl ⟨m,by omega,sm,B,b,T,cy,odd,k,ht,err⟩
  refine Or.inr ⟨k,by omega,by omega,?_⟩
  rcases err with z|big
  · exact Or.inl z
  right
  by_contra! tiny
  have near := many ok (by omega : r ≤ m+1) b cy (lim (m+1) (by omega)).1 odd (by omega)
  rw [abs_sub_comm] at near
  exact big.not_ge ((abs_sub_le _ _ _).trans ((add_le_add tiny near).trans_eq (by linarith only [eq])))

#print axioms upper
end
end Terminal
