import TripleMeanBounds
namespace TripleCount.Tent
noncomputable section
variable {w p q x u v ε : ℝ}

def mapMean (w p q u v : ℝ) := moved w (q-2*w) (p+2*w) u v

structure Tight (w p q u v ε : ℝ) : Prop where
  lo : 1 ≤ p
  hw : 0 ≤ w
  gap : 6*w ≤ q-p
  small : 8*w ≤ ε
  pu : 0 ≤ u
  pv : 0 ≤ v
  sm : u+v ≤ 1

lemma Tight.left (t : Tight w p q u v ε) : mapMean w p q u v p = p := by
  have a : pulse w (q-2*w) p = 0 := out (by linarith [t.gap,t.hw,neg_le_abs (p-(q-2*w))])
  have b : pulse w (p+2*w) p = 0 := out (by linarith [t.hw,neg_le_abs (p-(p+2*w))])
  simp [mapMean,moved,a,b]

lemma Tight.right (t : Tight w p q u v ε) : mapMean w p q u v q = q := by
  have a : pulse w (q-2*w) q = 0 := out (by linarith [t.hw,le_abs_self (q-(q-2*w))])
  have b : pulse w (p+2*w) q = 0 := out (by linarith [t.gap,t.hw,le_abs_self (q-(p+2*w))])
  simp [mapMean,moved,a,b]

lemma Tight.bounds (t : Tight w p q u v ε) (hx : x ∈ Set.Icc p q) :
    mapMean w p q u v x ∈ Set.Icc p q := by
  have a : Monotone (mapMean w p q u v) := mono t.pu t.pv t.sm
  exact ⟨t.left.ge.trans (a hx.1), (a hx.2).trans t.right.le⟩

lemma recipDiff {a b : ℝ} (h : a ≤ b) (l : 1 ≤ a) :
    a⁻¹-b⁻¹ ≤ b-a := by
  rw [deltaInv (by linarith : 0 < b) (by linarith : 0 < a)]
  exact div_le_self (sub_nonneg.mpr h) (one_le_mul_of_one_le_of_one_le (l.trans h) l)

lemma Tight.close (t : Tight w p q u v ε) : |mapMean w p q u v x - x| ≤ w :=
  (deviation t.hw t.pu t.pv).trans (mul_le_of_le_one_left t.hw t.sm)

theorem Tight.early (t : Tight w p q u v ε) (hx : x ∈ Set.Icc p q)
    (before : pulse w (p+2*w) x = 0) :
    ((mapMean w p q u v x)⁻¹-(q⁻¹+ε/2))*(x-mapMean w p q u v x) ≤ 0 := by
  have e : x - mapMean w p q u v x = u*pulse w (q-2*w) x := by
    rw [mapMean,moved,before];ring
  rw [e]
  by_cases h : w ≤ |x-(q-2*w)|
  · simp [out h]
  have z := (abs_lt.mp (not_le.mp h)).1
  have f := t.bounds hx
  apply mul_nonpos_of_nonpos_of_nonneg _ (mul_nonneg t.pu nn)
  linarith only [recipDiff f.2 (t.lo.trans f.1),t.small,z,(abs_le.mp (t.close (x:=x))).1]

theorem Tight.late (t : Tight w p q u v ε) (hx : x ∈ Set.Icc p q)
    (after : pulse w (q-2*w) x = 0) :
    ((mapMean w p q u v x)⁻¹-(p⁻¹-ε/2))*(x-mapMean w p q u v x) ≤ 0 := by
  have e : x - mapMean w p q u v x = -(v*pulse w (p+2*w) x) := by
    rw [mapMean,moved,after];ring
  rw [e]
  by_cases h : w ≤ |x-(p+2*w)|
  · simp [out h]
  have z := (abs_lt.mp (not_le.mp h)).2
  have f := t.bounds hx
  apply mul_nonpos_of_nonneg_of_nonpos _ (neg_nonpos.mpr (mul_nonneg t.pv nn))
  linarith only [recipDiff f.1 t.lo,t.small,z,(abs_le.mp (t.close (x:=x))).2]
end
end TripleCount.Tent
#print axioms TripleCount.Tent.Tight.early
#print axioms TripleCount.Tent.Tight.late
