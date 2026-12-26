import TwinSylvester

/-! Extract bounded integral coefficients. A graph obtained by
eliminating the common factor may initially have arbitrary height.
A second kernel computation restores a uniform bound. -/
namespace PairBound.Twins
open Finset Matrix Binary ShortKernel

variable {ι : Type} {p : ι → Point} {S : Finset ι} {Y : ℕ}

lemma linear_singular {f : Form} (ok : proper f) (m : ∀ i ∈ S, maps (left f) (right f) (p i)) :
    singular S (row4 ∘ p) := by
  intro A hs
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let v : Fin 4 → ℤ := ![-f.b,-f.a,f.d,f.c]
  refine ⟨v,?_,?_⟩
  · intro e
    apply ok
    have a := congrFun e 1
    have b := congrFun e 0
    have c := congrFun e 3
    have d := congrFun e 2
    simp [v] at a b c d
    exact ⟨a,b,c,d⟩
  ext j
  obtain ⟨i,hi,e⟩ := hs j
  have r := m i hi
  simp only [maps,xy,left,right,Form.x,Form.y] at r
  simp [mulVec,dotProduct,e,row4,v,Fin.sum_univ_succ]
  linear_combination r

lemma pick_linear (hy : 1 ≤ Y) (small : ∀ i ∈ S, ∀ j, (row4 (p i) j).natAbs ≤ Y)
    (h : singular S (row4 ∘ p)) :
    ∃ f : Form, proper f ∧ f.det.natAbs ≤ 2*(24*Y^4)^2 ∧
      ∀ i ∈ S, maps (left f) (right f) (p i) := by
  obtain ⟨v,vn,bd,z⟩ := short hy small h
  simp only [Fintype.card_fin,show Nat.factorial 4 = 24 by decide] at bd
  refine ⟨⟨-v 1,-v 0,v 3,v 2⟩,?_,?_,?_⟩
  · rintro ⟨a,b,c,d⟩
    apply vn
    ext i
    fin_cases i <;> simp_all
  · unfold Form.det
    apply (Int.natAbs_sub_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_neg,sq,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (bd _) (bd _)) (Nat.mul_le_mul (bd _) (bd _))
  intro i hi
  have e := z i hi
  simp only [maps,left,right,xy,Form.x,Form.y]
  simp [row4,Fin.sum_univ_succ] at e
  linear_combination e

lemma pick_quadratic (hy : 1 ≤ Y) (small : ∀ i ∈ S, ∀ j, (row6 (p i) j).natAbs ≤ Y)
    (h : singular S (row6 ∘ p)) :
    ∃ f g : Quad, valid f g ∧ (syl f g).det.natAbs ≤ 24*(720*Y^6)^4 ∧
      ∀ i ∈ S, qm f g (p i) := by
  obtain ⟨v,vn,bd,z⟩ := short hy small h
  simp only [Fintype.card_fin,show Nat.factorial 6 = 720 by decide] at bd
  let f : Quad := ⟨-v 2,-v 1,-v 0⟩
  let g : Quad := ⟨v 5,v 4,v 3⟩
  refine ⟨f,g,?_,?_,?_⟩
  · unfold valid
    by_contra! all
    obtain ⟨a,b,c⟩ := Quad.all_zero all.1
    obtain ⟨d,e,k⟩ := Quad.all_zero all.2
    apply vn
    simp [f,g] at a b c d e k
    ext i
    fin_cases i <;> simp [a,b,c,d,e,k]
  · have k (i j) : (syl f g i j).natAbs ≤ 720*Y^6 := by
      fin_cases i <;> fin_cases j <;> simp [syl,f,g,bd]
    simpa [Nat.factorial] using determinant (syl f g) _ k
  intro i hi
  have e := z i hi
  simp only [qm,maps,xy,Quad.eval,f,g]
  simp [row6,Fin.sum_univ_succ] at e
  linear_combination e

end PairBound.Twins
