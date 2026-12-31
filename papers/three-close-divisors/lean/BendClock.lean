import BendGrid
namespace TripleBend
open Tangent Real Set MeasureTheory Finset AiryClock
noncomputable section

def penalty (l : Rates) (i : ℕ) (y z : ℝ) :=
  exp (-(l (i+1)-l i)*(y+(z-1/l i)))

def walk (l : Rates) (s : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,_,y => exp (s*y)
  | n+1,i,y => ∫ z in Ioi (max (1/l i-y) 0),
      gap (l i) z * (penalty l i y z * walk l s n (i+1) (y+(z-1/l i)))

def meter (v : ℝ) (l : Rates) (i n : ℕ) (y : ℝ) :=
  exp (-cost v (slide l i) n + (v-l i)*y)

lemma costStep (v : ℝ) (l : Rates) (i n : ℕ) :
    cost v (slide l i) (n+1) = entropy v (l i) + cost v (slide l (i+1)) n := by
  rw [cost,cost,sum_range_succ',add_comm]
  simp only [slide,Nat.add_zero]
  congr 1
  apply sum_congr rfl
  exact fun j _ => by rw [show i+(j+1)=i+1+j by omega]

lemma meterStep {v : ℝ} (hv : 0 < v) {l : Rates} (p : ∀ i, 0 < l i)
    (i n : ℕ) (y z : ℝ) :
    gap v z * meter v l (i+1) n (y+(z-1/l i)) =
      meter v l i (n+1) y * (gap (l i) z * penalty l i y z) := by
  rw [single_ratio hv (p i),meter,meter,costStep,penalty]
  rw [mul_right_comm _ (gap (l i) z), ←exp_add,mul_comm (gap (l i) z),←mul_assoc,←exp_add]
  congr 2;ring

def scaled (v : ℝ) (b : Wall) (V : ℝ → ℝ) (n i : ℕ) (x : ℝ) :=
  v^n * exp (v*x) * mass (slide b i) V n x

theorem volumeStep (v : ℝ) (b : Wall) (V : ℝ → ℝ) (n i : ℕ) (x : ℝ) :
    scaled v b V (n+1) i x =
    ∫ z in Ioi (max (b i-x) 0), gap v z * scaled v b V n (i+1) (x+z) := by
  rw [scaled,massStep,Tangent.after,
      show slide (slide b i) 1 = slide b (i+1) by ext;simp [slide, Nat.add_assoc],
      show slide b i 0=b i by simp [slide],
      shiftIoi _ _ x,←max_sub_sub_right,sub_self,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [scaled,←mul_assoc (gap v z),gap,mul_mul_mul_comm v,←exp_add,
    show -v*z+v*(x+z)=v*x by ring,pow_succ,mul_comm v (v^n)]

end
end TripleBend
#print axioms TripleBend.volumeStep
