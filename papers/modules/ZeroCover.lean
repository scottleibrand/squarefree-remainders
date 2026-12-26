import ZeroPositive
import Rotate

/-! With one chosen power the finite obstruction is exactly the order-cover problem. The exponent-zero convention is harmless. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open ZeroStatement (obstructs)

theorem one : obstructs 1 ↔ ShiftGap.OrderCover := by
  rw [ShiftGap.order_criterion]
  constructor
  · rintro ⟨B,x,bad⟩ no
    apply no x
    refine ⟨primes B,fun _ m => (prime_mem.mp m).1,fun i => ?_⟩
    let t := (modulus B).totient
    have cy : cycle B t := common_cycle B
    have pos : 0 < i+t := Nat.add_pos_right _ cy.1
    obtain ⟨p,pr,odd,le,z⟩ := bad {i+t} (by simp) (by simpa using pos)
    simp only [ZeroStatement.sumAt,sum_singleton] at z
    have e : i ≡ i+t [MOD t] := by simp [Nat.ModEq]
    exact ⟨p,prime_mem.mpr ⟨⟨pr,odd⟩,le⟩,(step cy e pr odd le).trans z⟩
  intro yes
  unfold ShiftGap.NoCover at yes
  push Not at yes
  obtain ⟨n,s,hs,hit⟩ := yes
  refine ⟨s.sup id,n,fun t w _ => ?_⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp w
  obtain ⟨p,m,a⟩ := hit i
  exact ⟨p,(hs p m).1,(hs p m).2,le_sup (f:=id) m,by
    simpa only [ZeroStatement.sumAt,sum_singleton,ShiftGap.Hit] using a⟩

theorem zero : obstructs 0 := by
  refine ⟨3,0,fun s l _ => ⟨3,by decide,by decide,le_rfl,?_⟩⟩
  simp [ZeroStatement.sumAt,card_eq_zero.mp l,Nat.ModEq]

#print axioms one
#print axioms zero

end
end NoHit
