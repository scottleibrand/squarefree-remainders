import AtomTransfer

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma perfect_one (ok : perfect n) : actual 1 n = 1 := by
  let H := Nat.log 2 n
  have hp : 0 < H := Nat.log_pos (by decide) ok.1
  have valid (i : ℕ) (hi : i ∈ range H) : represents n [1+i] := by
    have j := mem_range.mp hi
    have l := legal_all ok.2.1 (by omega : 0 < 1+i) (show 1+i ≤ H by omega)
    simpa [represents] using And.intro l (ok.2.2 (1+i) (by omega) l)
  rw [actual_eq,Representation.total,tuples_sum,pow_one]
  simp only [tuples,sum_singleton]
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => yes (valid i hi)),sum_const,card_range,
    nsmul_eq_mul,mul_one]
  exact div_self (by positivity : (H:ℝ) ≠ 0)

lemma mass_one (su : Summable weight) : mass 1 := by
  obtain ⟨c,_,_,lim,t⟩ := perfect_limit
  have cp := t.mpr su
  refine ⟨c/2,half_pos cp,?_⟩
  intro η ep N
  obtain ⟨X,⟨ge,xp⟩,le⟩ := (((eventually_ge_atTop N).and
    (eventually_gt_atTop 0)).and (lim.eventually (lt_mem_nhds
      (show c/2 < c by linarith)))).exists
  have h : c/2 ≤ allRate X := le.le
  refine ⟨X,ge,xp,((le_div_iff₀ (by positivity : (0:ℝ) < X)).mp h).trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨i,ok⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨i,ok.2.1,by rw [perfect_one ok];simpa using ep.le⟩

theorem answer : dichotomy := by
  have suffices' : (∃ z : ℝ, 0 < z ∧ mass z) → Summable weight := by
    rintro ⟨z,zp,m⟩
    by_contra no
    exact no_cluster (finite_diffuse no zp) m
  exact ⟨⟨suffices',fun h => ⟨1,zero_lt_one,mass_one h⟩⟩,
    ⟨fun h => suffices' ⟨1,zero_lt_one,h⟩,mass_one⟩⟩

theorem all_answer : allClaim := by
  obtain ⟨c,b,l,f,q⟩ := perfect_limit
  exact ⟨answer,c,b,l,f,q,answer.1.trans q.symm⟩

end
end LocalLaw
