import PrefixCesaro

/-! A cell of 2^w consecutive odd inputs is indexed from the high end of its binary block. Cell zero can always be recovered by subtraction. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

def cell (g : ℕ → ℝ) (d b w : ℕ) :=
  box w (fun i => g (input (w+d) (b*2^w+i)))

lemma flip (m d b w : ℕ) (e : b+m+1=2^(d+1)) (g : ℕ → ℝ) :
    cell g d b w = (∑ i ∈ range (2^w), g (2*(m*2^w+i)+1)) / (2:ℝ)^w := by
  apply congrArg (fun x : ℝ => x / (2:ℝ)^w)
  refine sum_nbij' (fun i => 2^w-1-i) (fun i => 2^w-1-i) ?_ ?_ ?_ ?_ ?_
  · intro i q;rw [mem_range] at q ⊢;omega
  · intro i q;rw [mem_range] at q ⊢;omega
  · intro i q;rw [mem_range] at q;omega
  · intro i q;rw [mem_range] at q;omega
  intro i q
  rw [mem_range] at q
  have v : 2^(w+d+2) = (b*2^w + m*2^w + 2^w)*2 := by
    rw [show w+d+2=(d+1+w)+1 by omega,pow_succ,pow_add _ (d+1),← e,Nat.succ_mul,Nat.add_mul b m]
  apply congrArg g
  rw [input,v]
  omega

lemma increment (pos : 0 < m) (e : b+m+1=2^(d+1)) (w : ℕ) (g : ℕ → ℝ) :
    firstN g ((m+1)*2^w) =
      ((m:ℝ)*firstN g (m*2^w)+cell g d b w)/((m:ℝ)+1) := by
  rw [firstN,firstN,flip m d b w e g,Nat.succ_mul,sum_range_add]
  push_cast
  field_simp

lemma dyadic_limit (z0 : Tendsto (fun h => block h g) atTop (𝓝 z))
    (u : ∀ d b : ℕ, 0 < b → b < 2^d → Tendsto (cell g d b) atTop (𝓝 z))
    (m : ℕ) (p : 0 < m) :
    Tendsto (fun w : ℕ => firstN g (m*2^w)) atTop (𝓝 z) := by
  have powers (m d : ℕ) (e : m = 2^d) :
      Tendsto (fun w : ℕ => firstN g (m*2^w)) atTop (𝓝 z) := by
    simp only [e,← pow_add]
    exact (full z0).comp (tendsto_atTop_mono (fun w => Nat.le_add_left w d) tendsto_id)
  induction m, p using Nat.le_induction with
  | base => exact powers _ 0 rfl
  | succ m mp ih =>
    let d := Nat.log 2 m
    have lo : 2^d ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hi : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
    by_cases e : m+1=2^(d+1)
    · exact powers _ _ e
    let b := 2^(d+1)-(m+1)
    have fit : b+m+1=2^(d+1) := by unfold b;omega
    have l := u d b (by omega) (by rw [pow_succ] at fit;omega)
    have t := ((ih.const_mul (m:ℝ)).add l).div_const ((m:ℝ)+1)
    have iden : ((m:ℝ)*z+z)/((m:ℝ)+1)=z := by field_simp
    rw [iden] at t
    exact t.congr (fun w => (increment mp fit w g).symm)

#print axioms dyadic_limit

end
end Stopping
