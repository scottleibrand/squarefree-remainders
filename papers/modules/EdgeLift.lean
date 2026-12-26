import EdgeContraction

/-! Return to all positive inputs. The first power becomes compulsory for multiples of four, shifting the lower buffer by one. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open EdgeStatement
variable {P : ℕ → Prop}

lemma lift_segment (c : interval r (r+1) z η) : allNumbers (r+1) (r+2) z η := by
  intro δ dp
  have bad := c δ dp
  refine PowerCounts.pullback (N:=0) bad bad ?_
  rintro n np _ ⟨k,hk,le,problem⟩
  have o : Odd (base n) := (PowerCounts.cases_core np).1
  have bp := o.pos
  have eq : H n ≤ H (base n)+2 := (PowerCounts.lengths np).2.2
  have a : d k n ≤ k ∧ k ≤ d k n + 1 := by unfold d;split <;> omega
  have u : d k n + (r+1) ≤ H (base n) := by
    by_cases div : 4 ∣ n
    · rw [d,ite_eq_left div];omega
    have t : n ≤ base n*2 := by
      have cases : n = base n ∧ ¬4 ∣ n ∨ n = 2*base n ∧ ¬4 ∣ n ∨
          n = 2*base n+2 ∧ 4 ∣ n := (PowerCounts.cases_core np).2
      omega
    have v := Nat.log_mono_right (b:=2) t
    rw [Nat.log_mul_base (by decide) bp.ne'] at v
    unfold H at *
    omega
  have p : Odd (base n) ∧ ∃ j ≥ r, j+(r+1) ≤ H (base n) ∧
      EdgeStatement.fails j (base n) z (η+δ) := by
    refine ⟨o,d k n,by omega,u,?_⟩
    obtain ⟨sameD,sameF⟩ := Terminal.forms np (by omega : 0 < k)
    unfold EdgeStatement.fails at *
    rwa [sameD,sameF] at problem
  by_cases div : 4 ∣ n
  · exact Or.inr ⟨div,p⟩
  exact Or.inl ⟨div,p⟩

lemma forward (f : few P) : few (fun m => P (2*m+2)) := by
  intro ε ep
  let e := (423:ℝ)/709+ε
  obtain ⟨C,cp,u⟩ := f ε ep
  refine ⟨C*4^e,by positivity,fun X xp => ?_⟩
  let A := (Ioc 0 X).filter (fun m => P (2*m+2))
  let g (m : ℕ) := 2*m+2
  have inj : Function.Injective g := by intro a b h;unfold g at h;omega
  have sub : A.image g ⊆ (Ioc 0 (4*X)).filter P := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨i,b⟩ := mem_filter.mp hm
    obtain ⟨l,q⟩ := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold g;omega),b⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj] at le
  exact (Nat.cast_le (α:=ℝ) |>.mpr le).trans ((u (4*X) (by omega)).trans_eq (by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
    unfold e;ring))

lemma reduce (c : allNumbers (r+1) (r+2) z η) : edge (fun _ => r) z η := by
  intro δ dp
  have f := forward (c δ dp)
  refine PowerCounts.combine (N:=2^(2*r+3)) f f ?_
  rintro n large ⟨o,bad⟩
  have nn : 2*r+3 ≤ H (2*n+2) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have div : 4 ∣ 2*n+2 := by rw [Nat.odd_iff] at o;omega
  have x : base (2*n+2) = n := by
    rw [base,ite_eq_right (by rw [Nat.odd_iff]; omega : ¬Odd (2*n+2)),ite_eq_left div]
    omega
  have y : d (r+1) (2*n+2) = r := by simp [d,div]
  obtain ⟨sameD,sameF⟩ := Terminal.forms (by omega : 0 < 2*n+2) (by omega : 0 < r+1)
  refine Or.inl ⟨r+1,le_rfl,by omega,?_⟩
  rw [EdgeStatement.fails,sameD,sameF,x,y]
  exact bad

lemma from_band (c : interval r (r+1) z η) (g : ℕ → ℕ)
    (bounds : ∀ h, 2*r+1 ≤ h → r ≤ g h ∧ g h+(r+1) ≤ h) : edge g z η := by
  intro δ dp
  have f := c δ dp
  refine PowerCounts.combine (N:=2^(2*r+1)) f f ?_
  rintro n big ⟨o,bad⟩
  obtain ⟨l,u⟩ := bounds (H n) (Nat.le_log_of_pow_le (by decide) big)
  exact Or.inl ⟨o,g (H n),l,u,bad⟩

#print axioms lift_segment
#print axioms reduce
#print axioms from_band
end
end EdgeLaw
