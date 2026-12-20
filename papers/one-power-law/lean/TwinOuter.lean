import TwinRepeat

/-! Complete the lower range by counting q,r and the upper range
by counting s,v and invoking the uniform binary quadratic bound. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

def span (D E : ℕ) := Icc (1:ℤ) ↑D ×ˢ Icc (1:ℤ) ↑E

lemma span_card (D E : ℕ) : (span D E).card = D*E := by
  simp [span,card_product,Int.card_Icc]

lemma lower (one : Set.InjOn (xy ∘ p) ↑S) (r : ∀ i ∈ S, Range D E R X (p i)) :
    S.card ≤ R*D*(R*E) := by
  rw [← span_card]
  apply card_le_card_of_injOn (xy ∘ p) _ one
  intro i hi
  obtain ⟨up,vp,_,_,_,_,du,ev,_⟩ := r i hi
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨up,show (p i).u ≤ ↑(R*D) by omega⟩,
    mem_Icc.mpr ⟨vp,show (p i).v ≤ ↑(R*E) by omega⟩⟩

lemma upper (b : Limits R J Z) (a : Data p S M J Z Y h) (rz : M ≤ Z)
    (dp : 0 < D) (ep : 0 < E) (r : ∀ i ∈ S, Range D E R X (p i)) :
    S.card ≤ R^10*(X/D^2*(X/E^2)) := by
  let key (i) := ((p i).s,(p i).r)
  have u (i) (hi : i ∈ S) : key i ∈ span (X/D^2) (X/E^2) := by
    have z := r i hi
    have l := (Nat.le_div_iff_mul_le (by positivity : 0 < D^2)).mpr
      ((mul_comm _ _).trans_le z.ds)
    have j := (Nat.le_div_iff_mul_le (by positivity : 0 < E^2)).mpr
      ((mul_comm _ _).trans_le z.er)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨z.sp,show (p i).s ≤ ↑(X/D^2) by omega⟩,
      mem_Icc.mpr ⟨z.rp,show (p i).r ≤ ↑(X/E^2) by omega⟩⟩
  apply (card_le_mul_card_image_of_maps_to u (R^10) ?_).trans
  · rw [span_card]
  rintro ⟨s,v⟩ hv
  obtain ⟨hs,ht⟩ := mem_product.mp hv
  have sub : (S.filter fun i => key i = (s,v)) ⊆ S := filter_subset ..
  exact fixed_cofactors b (a.toPositions.sub sub) (s:=s) (r:=v) (mem_Icc.mp hs).1
    (mem_Icc.mp ht).1 a.hn (a.hr.trans rz) (fun i hi => a.eq i (sub hi))
    (fun i hi => Prod.mk.inj (mem_filter.mp hi).2)

lemma rectangle (w : Setup k j R) (a : Data p S R (bits k j) (R^(4200*k)) ((R^(42*k))^3) h)
    (u : i ≤ 21*k) (v : m ≤ 21*k) (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (p q)) :
    S.card ≤ R^(24*k+23) := by
  have rp := w.pos
  have kp := w.kp
  by_cases lo : 24*k ≤ i+m
  · by_cases hi : i+m ≤ 30*k
    · exact critical w.large kp u v lo hi w.budget a ar
    apply (upper w.limit a (Nat.le_self_pow (by omega) _) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*k) : R^(42*k)/(R^i)^2 ≤ R^(42*k-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

end PairBound.Twins
