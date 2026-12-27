import PackIdeal

namespace Pack
open Finset Real Filter NumberField IsDedekindDomain MvPolynomial
open scoped Classical Topology
noncomputable section
variable {k n m d p : ℕ} {s : ℚ} {S : Finset ℕ}

def parts (y : Fin (k+1) → ℚ) (s : ℚ) : Fin (k+2) → ℚ :=
  Fin.snoc y (-s)

variable {y : Fin (k+1) → ℚ}

@[simp] lemma piece (i : Fin (k+1)) : parts y s i.castSucc = y i := by
  simp [parts]

@[simp] lemma bottom : parts y s (Fin.last (k+1)) = -s := by simp [parts]

lemma denominator (dp : 0 < d) (cop : m.Coprime d) :
    (-(m:ℚ)/d).den = d := by
  have t := Rat.den_div_eq_of_coprime (a:=-(m:ℤ)) (b:=(d:ℤ))
    (by positivity) (by simpa using cop)
  simpa using t

lemma size (dp : 0 < d) (cop : m.Coprime d)
    (eq : y (Fin.last k) / s = (m:ℚ)/d) :
    log d ≤ Height.logHeight (parts y s) := by
  have h := Height.logHeight_comp_le ![(Fin.last k).castSucc, Fin.last (k+1)] (parts y s)
  have e : parts y s ∘ ![(Fin.last k).castSucc, Fin.last (k+1)] = ![y (Fin.last k),-s] := by
    ext i
    fin_cases i <;> simp
  rw [e,← Height.logHeight₁_div_eq_logHeight,div_neg,eq,← neg_div,
    Rat.logHeight₁_eq_log_max,denominator dp cop] at h
  exact (log_le_log (by positivity : 0 < (d:ℝ)) (Nat.cast_le.mpr (le_max_right ..))).trans h

lemma level (w : Place) (ev : ∀ p ∈ S, (p : 𝓞 ℚ) ∉ w.asIdeal)
    (sp : 0 < s) (good : ∀ i, supported S (y i / s)) (i : Fin (k+2)) :
    w.valuation ℚ (parts y s i) = w.valuation ℚ s := by
  cases i using Fin.lastCases with
  | last => rw [bottom,Valuation.map_neg]
  | cast i =>
    obtain ⟨a,b,ap,bp,A,B,e⟩ := good i
    rw [piece,← div_mul_cancel₀ (y i) sp.ne',e,map_mul,map_div₀,value_one ev ap A,
      value_one ev bp B,div_one,one_mul]

#print axioms size
#print axioms level
end
end Pack
