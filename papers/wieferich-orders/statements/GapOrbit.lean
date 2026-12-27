import GapLeak

/-! Move all coordinates of a residue simultaneously. Every row whose
period is coprime to the modulus misses the entire translated family. -/
namespace FuturePair.GapDebit
open Finset ShiftGap Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {s : Finset ℕ} {M L n a : ℕ}

def untouchedBy (s : Finset ℕ) (M : ℕ) :=
  s.filter (fun p => M.Coprime (period p))

/-- One copy of all gaps in the chosen class for each destination class. -/
theorem weightedOrbit (hs : Good s) (full : ∀ p ∈ s, period p ∣ L) (m : M ∣ L)
    {Z : ℕ} (keep : Z ∣ L) (cz : M.Coprime Z) (a n : ℕ) (w : ℕ → ℕ) :
    M*(∑ x ∈ pocket s n L a M, w ((1+x)%Z)) ≤
      ∑ x ∈ left (untouchedBy s M) n L, w ((1+x)%Z) := by
  let D := Z * cycle (untouchedBy s M)
  have cp : M.Coprime D := cz.mul_right
    (Nat.Coprime.prod_right (fun p hp => (mem_filter.mp hp).2))
  let V := pocket s n L a M
  let U := range M ×ˢ V
  let f (x : ℕ × ℕ) := (x.2+x.1*D)%L
  have slide (x : ℕ × ℕ) : f x ≡ x.2+x.1*D [MOD L] := by simp [Nat.ModEq,f]
  have restr (x) (hx : x ∈ U) : 1+x.2 ≡ a [MOD M] :=
    (mem_filter.mp (mem_product.mp hx).2).2
  have before (x) (hx : x ∈ U) : x.2 ∈ left s n L :=
    (mem_filter.mp (mem_product.mp hx).2).1
  have inj : Set.InjOn f U := by
    intro x hx y hy e
    have lift : x.2+x.1*D ≡ y.2+y.1*D [MOD L] := by
      have v := slide x
      rw [e] at v
      exact v.symm.trans (slide y)
    have first : x.2 ≡ y.2 [MOD M] :=
      Nat.ModEq.add_left_cancel' 1 ((restr x hx).trans (restr y hy).symm)
    have eq : x.1 = y.1 := (Nat.ModEq.cancel_right_of_coprime cp
      (Nat.ModEq.add_left_cancel first (lift.of_dvd m))).eq_of_lt_of_lt
        (mem_range.mp (mem_product.mp hx).1) (mem_range.mp (mem_product.mp hy).1)
    rw [eq] at lift
    exact Prod.ext eq ((Nat.ModEq.add_right_cancel' _ lift).eq_of_lt_of_lt
      (left_mem.mp (before x hx)).1 (left_mem.mp (before y hy)).1)
  have inc : U.image f ⊆ left (untouchedBy s M) n L := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have lo := (left_mem.mp (before x hx)).1
    refine left_mem.mpr ⟨Nat.mod_lt _ (by omega),?_⟩
    intro p hp h
    have mem := (mem_filter.mp hp).1
    have dv : period p ∣ D := (dvd_prod_of_mem period hp).trans (dvd_mul_left ..)
    have same : 1+f x ≡ 1+x.2 [MOD period p] := by
      apply Nat.ModEq.add_left
      apply ((slide x).of_dvd (full p mem)).trans
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
        (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_right dv _))
    exact (left_mem.mp (before x hx)).2 p mem
      (((periodic (hs p mem)).mpr same).symm.trans h)
  have z := sum_le_sum_of_subset (f:=fun x => w ((1+x)%Z)) inc
  rw [sum_image inj] at z
  refine le_trans ?_ z
  have eq (x : ℕ × ℕ) : (1+f x)%Z = (1+x.2)%Z := by
    change 1+f x ≡ 1+x.2 [MOD Z]
    apply Nat.ModEq.add_left
    apply ((slide x).of_dvd keep).trans
    exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_right (dvd_mul_right Z _) _))
  simp only [eq,U,sum_product,sum_const,card_range,smul_eq_mul,V,le_refl]

theorem orbit (hs : Good s) (full : ∀ p ∈ s, period p ∣ L) (m : M ∣ L)
    (a n : ℕ) :
    M*(pocket s n L a M).card ≤ count (untouchedBy s M) n L := by
  simpa [count] using weightedOrbit hs full m (one_dvd L) (Nat.coprime_one_right M)
    a n (fun _ => 1)

/-- Charge the orbit first to the initial wheel, then its residual hits
to the rows sharing factors. All remaining slots have zero local credit. -/
theorem wheelBound {w : ℕ → ℕ} {W : Finset ℕ} (hs : Good s)
    (full : ∀ p ∈ s, period p ∣ L) (m : M ∣ L)
    (price : ∀ p ∈ s \ W, ((left W n L).filter fun i => Hit p n (1+i)).card ≤ w p) :
    M*(pocket s n L a M).card + count W n L ≤ L + count s n L +
      ∑ p ∈ (s \ W) with ¬ M.Coprime (period p), w p := by
  let V := left (untouchedBy s M) n L
  let P := (s \ W).filter fun p => ¬ M.Coprime (period p)
  let A p := (left W n L).filter fun i => Hit p n (1+i)
  have inc : V ∩ left W n L ⊆ left s n L ∪ P.biUnion A := by
    intro i h
    obtain ⟨x,y⟩ := mem_inter.mp h
    by_cases good : ∀ p ∈ s, ¬ Hit p n (1+i)
    · exact mem_union_left _ (left_mem.mpr ⟨(left_mem.mp x).1,good⟩)
    push Not at good
    obtain ⟨p,hp,h⟩ := good
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hp,fun e => (left_mem.mp y).2 p e h⟩,
      fun c => (left_mem.mp x).2 p (mem_filter.mpr ⟨hp,c⟩) h⟩,mem_filter.mpr ⟨y,h⟩⟩)
  have o : M*(pocket s n L a M).card ≤ V.card := orbit hs full m a n
  have u : (V ∪ left W n L).card ≤ L := by
    apply le_trans _ (card_range L).le -- restrict the union to one period
    apply card_le_card
    intro i h
    rcases mem_union.mp h with h|h <;> exact mem_range.mpr (left_mem.mp h).1
  have amt := (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (s:=P) (fun p hp => price p (mem_filter.mp hp).1))) _))
  have id := card_union_add_card_inter V (left W n L)
  change _ ≤ L + _ + ∑ p ∈ P, w p
  unfold count
  omega

/-- Combine the ordinary and orbit charges, allowing any number of
copies of the ordinary demand. -/
theorem combinedPrice {k C W V G X Z g : ℕ}
    (global : C ≤ G+W) (both : M*X+C ≤ L+G+V)
    (budget : k*W+V ≤ Z) (gap : g ≤ G) (mult : k+1 ≤ M)
    (strict : L + Z < (k+1)*C + (M-(k+1))*g) : X < G := by
  by_contra! ge
  have a := Nat.mul_le_mul_left M ge
  have z := Nat.mul_le_mul_left k global
  have b := Nat.mul_le_mul_left (M-(k+1)) gap
  rw [Nat.sub_mul M (k+1) G,add_mul,one_mul] at b
  rw [mul_add] at z
  rw [add_mul,one_mul] at strict
  have c := Nat.mul_le_mul_right G mult
  rw [add_mul,one_mul] at c
  omega

#print axioms weightedOrbit
#print axioms orbit
#print axioms wheelBound
#print axioms combinedPrice
end
end FuturePair.GapDebit
