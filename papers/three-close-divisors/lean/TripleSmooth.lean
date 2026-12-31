import TripleMonotone
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

def tangentWeight (a x : ℝ) := (1+a*x)*exp (a*x)
def tilt (v : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x*exp (-(v*x))
def price (a b : ℝ) := exp (a+2*b)*(1+a/b)
def inflation (a b : ℝ) := 1 + price a b * (exp (-b)/b)

variable {a b : ℝ} {f : ℝ → ℝ}

lemma decay (pa : 0 < a) (pb : 0 < b) (pf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (shape : decreasing (tangentWeight a) f)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioi (1:ℝ)) :
    tilt (a+2*b) f y ≤ tilt (a+2*b) f x * (price a b * exp (-b*y)) := by
  have py : 0 < y := lt_trans zero_lt_one hy
  have p : 1 ≤ tangentWeight a x := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg pa.le hx.1))
    (one_le_exp (mul_nonneg pa.le hx.1))
  have u : f y ≤ f x * tangentWeight a y :=
    (le_mul_of_one_le_right (pf y py.le) p).trans (shape x y hx.1 (hx.2.trans (le_of_lt hy)))
  have w : 1+a*y ≤ (1+a/b)*exp (b*y) := by
    have z := mul_le_mul_of_nonneg_left (add_one_le_exp (b*y))
      (show 0 ≤ 1+a/b by positivity)
    apply le_trans _ z
    field_simp
    linarith only [pa,show 0 < b^2*y by positivity]
  have e : f x ≤ tilt (a+2*b) f x * exp (a+2*b) := by
    rw [tilt,mul_assoc,←exp_add]
    exact le_mul_of_one_le_right (pf x hx.1) (one_le_exp (by nlinarith [hx.2]))
  unfold tangentWeight at u
  have px : 0 ≤ f x := pf _ hx.1
  refine (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans ?_
  calc
    _ ≤ tilt (a+2*b) f x * ((1+a/b)*exp (b*y) * exp (a*y)) *
        exp (a+2*b) * exp (-((a+2*b)*y)) := by
          rw [mul_right_comm (tilt _ _ _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul e (mul_le_mul_of_nonneg_right w (exp_pos _).le) (by positivity)
              (px.trans e)) (exp_pos _).le
    _ = _ := by
      have eq : exp (b*y) * exp (a*y) * exp (-((a+2*b)*y)) = exp (-b*y) := by
        rw [←exp_add,←exp_add];congr 1;ring
      rw [←eq,price]
      ring

theorem smoothMass (pa : 0 < a) (pb : 0 < b) (pf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (shape : decreasing (tangentWeight a) f)
    (int : IntegrableOn (tilt (a+2*b) f) (Ici (0:ℝ))) :
    (∫ y in Ici (0:ℝ), tilt (a+2*b) f y) ≤
      (∫ x in Icc (0:ℝ) 1, tilt (a+2*b) f x) * inflation a b := by
  have lo := int.mono_set (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self)
  have hi := int.mono_set (show Ioi (1:ℝ) ⊆ Ici 0 from fun u h => show 0 ≤ u from (zero_le_one.trans (le_of_lt (show 1 < u from h))))
  have t := compare measurableSet_Icc measurableSet_Ioi
    (continuous_const (y:=(1:ℝ))).integrableOn_Icc lo
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr pb) 1).const_mul (price a b)) hi
    (fun x hx y hy => by rw [mul_one];exact decay pa pb pf shape hx hy)
  rw [setIntegral_const,volume_real_Icc,smul_eq_mul,sub_zero,max_eq_left zero_le_one,
    one_mul,mul_one,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr pb),
    mul_one,neg_div_neg_eq] at t
  have all : Ici (0:ℝ) = Icc 0 1 ∪ Ioi 1 := by ext x;simp
  rw [all,setIntegral_union (t:=Ioi (1:ℝ)) (disjoint_left.mpr fun _ h h' => not_lt_of_ge h.2 h')
    measurableSet_Ioi lo hi,inflation,mul_add,mul_one]
  exact add_le_add le_rfl t
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.smoothMass
