import TwinCost

/-! Count the exceptional set once for the entire rectangle. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

theorem bad_sum {L : ℕ} {tt : ℕ → Finset ℤ} (inj : Set.InjOn (xy ∘ p) ↑S)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (bad : ∀ i ∈ S, Bad (p i) D E R Z tt)
    (c : tauCap Z R) (c' : tauCap (4*R^2*D*E) R)
    (size : ∀ m ∈ Icc 1 Z, (tt m).card ≤ L) :
    S.card^2 ≤ Z*(4*R^2*D*E*R)*((2*R)^2*L)^2 := by
  unfold Bad at bad
  choose! a b t info using bad
  let m (i) := (a i*b i).natAbs
  have nz (i) (hi : i ∈ S) := mul_ne_zero (info i hi).1.an (info i hi).1.bn
  have maps : Set.MapsTo m ↑S ↑(Icc 1 Z) :=
    fun i hi => mem_Icc.mpr ⟨Int.natAbs_pos.mpr (nz i hi),(info i hi).2.1⟩
  let W := 4*R^2*D*E
  let C := (2*R)^2*L
  have main : S.card ≤ (∑ d ∈ Icc 1 Z, Nat.sqrt (W/d))*C := by
    rw [card_eq_sum_card_fiberwise maps,sum_mul]
    apply sum_le_sum
    intro d hd
    let U := S.filter (fun i => m i = d)
    let key (i) := (a i,b i,t i)
    let box := signed d ×ˢ signed d ×ˢ tt d
    have mk (i) (hi : i ∈ U) : key i ∈ box := by
      obtain ⟨hs,he⟩ := mem_filter.mp hi
      unfold box
      rw [← he]
      exact mem_product.mpr ⟨onlist (nz i hs) (dvd_mul_right ..),mem_product.mpr
        ⟨onlist (nz i hs) (dvd_mul_left ..),(info i hs).2.2.1⟩⟩
    apply (card_le_mul_card_image_of_maps_to mk (Nat.sqrt (W/d)) ?_).trans
    · have z := mem_Icc.mp hd
      have e := (signed_card d).trans (Nat.mul_le_mul_left 2 (c d (by omega) z.2))
      unfold box C
      rw [card_product,card_product,← mul_assoc (signed d).card,sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul e e) (size d hd))
    rintro ⟨x,y,z⟩ _
    let T := U.filter (fun i => key i = (x,y,z))
    have sub : T ⊆ S := (filter_subset ..).trans (filter_subset ..)
    have eq (i) (hi : i ∈ T) : a i = x ∧ b i = y ∧ t i = z := by
      simpa only [key,Prod.mk.injEq] using (mem_filter.mp hi).2
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · simp [empty]
    have dir := (info i (sub hi)).1
    have e : (a i*b i).natAbs = d := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [(eq i hi).1,(eq i hi).2.1] at dir e
    rw [← e]
    apply line_cost (p:=p) (fun _ hu _ hv => inj (sub hu) (sub hv))
      (fun j h => ar j (sub h)) dir (t:=z)
    intro j hj
    rw [← (eq j hj).1,← (eq j hj).2.1,← (eq j hj).2.2]
    exact (info j (sub hj)).2.2.2
  apply (Nat.pow_le_pow_left main 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (divisor_weight c' Z)

end PairBound.Twins
