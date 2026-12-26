import ScreenBridge

namespace Screen
open Finset BinaryLayer Representation Spread Filter
open scoped Classical
noncomputable section

def highError (B J : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k : ℕ, let h := Nat.log 2 n
    h ≤ 2*k ∧ k+J ≤ h ∧ η*size (viable h k n) < size (large B h k n)

theorem high_uniform : ∃ J : ℕ, 2 < J ∧ ∀ η : ℝ, 0 < η →
    ∃ B₀ : ℕ, ∀ B ≥ B₀, negligible (highError B J η) := by
  obtain ⟨r,_,tail⟩ := tails
  let j := r+1
  refine ⟨j+2,by unfold j;omega,?_⟩
  intro η ep
  obtain ⟨θ,tp,N,reduce⟩ := bridge ep j
  let δ := θ/(12*(2:ℝ)^j+1)
  have dp : 0 < δ := by unfold δ;positivity
  have eq : (12*(2:ℝ)^j+1)*δ = θ := by unfold δ;field_simp
  obtain ⟨D,t⟩ := tail δ dp
  refine ⟨max 2 D,?_⟩
  intro B ge
  obtain ⟨L,rows⟩ := eventually_atTop.mp (ready (t B (by omega)) dp (by omega))
  have f := PlusRow.sparse dp dp B r
  refine PowerCounts.combine (N:=2^(L+2*N)) f f ?_
  rintro n big ⟨odd,k,half,fit,err⟩
  have e : L+2*N ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) big
  by_cases z : PlusRow.rare B δ δ r n
  · exact Or.inl z
  have v := parents dp half rfl (by change k+j < Nat.log 2 n;omega) (rows _ (by omega)) z
  rw [eq] at v
  exact False.elim (err.not_ge (reduce (Nat.log 2 n) k n (by omega) (by omega)
    (Nat.pow_log_le_self 2 odd.pos.ne') _ (filter_subset ..) v))

def oddError (B K : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k ≥ K, let h := Nat.log 2 n
    k+K ≤ h ∧ η*size (viable h k n) < size (large B h k n)

theorem two_sides : ∃ K : ℕ, 2 < K ∧ ∀ η : ℝ, 0 < η →
    ∃ B ≥ 2, negligible (oddError B K η) := by
  obtain ⟨j,_,low⟩ := low_uniform
  obtain ⟨J,jp,high⟩ := high_uniform
  refine ⟨max j J,by omega,?_⟩
  intro η ep
  obtain ⟨A,a⟩ := low η ep
  obtain ⟨C,c⟩ := high η ep
  let B := 2+A+C
  refine ⟨B,by unfold B;omega,PowerCounts.combine (N:=0)
    (a B (by unfold B;omega)) (c B (by unfold B;omega)) ?_⟩
  rintro n _ ⟨odd,k,le,fit,bad⟩
  rcases le_total (2*k) (Nat.log 2 n) with h|h
  · exact Or.inl ⟨odd,k,by omega,h,bad⟩
  exact Or.inr ⟨odd,k,h,by omega,bad⟩

#print axioms high_uniform
#print axioms two_sides
end
end Screen
