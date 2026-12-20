import ModLevel

/-! After removing special points the level and bin sums are uniform
in both offsets. The special points cost only one global count. -/
namespace PairBound.Modular
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R X Q V D L Y Z A B t : ℕ} {h K : ℤ} {f : Form}

theorem mod_bin (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (reg : ∀ i ∈ S, ¬special h R D (p i))
    (same : ∀ i ∈ S, ∀ j ∈ S, bucket Y (p i) = bucket Y (p j)) :
    S.card ≤ (R+1)^2*(4*B)*(2*R) := by
  have rp : 0 < R := lt_of_lt_of_le (by decide) s.scale.large
  have bp : 0 < B := lt_of_lt_of_le (by have := s.ap; positivity) s.budget
  by_cases n : 2 < S.card
  · have inj' := simple_swap s.scale box inj
    have g := all_wedges box s.qz s.vz
    have f := flat_box s.scale box (fun i hi j hj => .inl (same i hi j hj))
    obtain ⟨m,mn,ms,mm⟩ := link n inj inj' f g
    let N := h^3*m.det^2
    have nn : N ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ mn)
    have ns : N.natAbs ≤ Z^15 := by
      rw [show Z^15 = Z^3*(Z^6)^2 by ring]
      simp only [N,Int.natAbs_mul,Int.natAbs_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (small.trans s.rz) _) (Nat.pow_le_pow_left ms _)
    let F := fun i => (m.cubic false).eval (p i).u (p i).v
    have fd (i) (hi : i ∈ S) : F i ∣ N := divides (mm i hi) (eq i hi)
    have maps (i) (hi : i ∈ S) : F i ∈ signed N.natAbs := onlist nn (fd i hi)
    apply (card_le_mul_card_image_of_maps_to maps ((R+1)^2*(4*B)) ?_).trans
    · exact Nat.mul_le_mul_left _ ((signed_card _).trans
        (Nat.mul_le_mul_left _ (s.tau _ (Int.natAbs_ne_zero.mpr nn) ns)))
    intro K _
    let T := S.filter (fun i => F i = K)
    have sub : T ⊆ S := filter_subset ..
    rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
    · change T.card ≤ _
      simp [e]
    have d : K ∣ N := by rw [← (mem_filter.mp hi).2]; exact fd i (sub hi)
    exact mod_level s (p:=p) (S:=T) (fun i a j b => inj i (sub a) j (sub b))
      (fun i a => box i (sub a)) (fun i a => pr i (sub a)) hn small
      (fun i a => reg i (sub a)) (fun i a => eq i (sub a))
      (fun i a j b => same i (sub a) j (sub b)) (ne_zero_of_dvd_ne_zero nn d)
      ((Int.natAbs_le_of_dvd_ne_zero d nn).trans ns)
      (f:=m) (fun _ a => (mem_filter.mp a).2) (fun i a => mm i (sub a))
  exact (le_of_not_gt n).trans ((Nat.le_mul_of_pos_right 2 rp).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem regular_count (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (reg : ∀ i ∈ S, ¬special h R D (p i)) :
    S.card ≤ (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) := by
  let K := 2*R^2
  have togrid (j : ι) (hj : j ∈ S) : bucket Y (p j) ∈ range (K*Y^2+1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    have a := (box j hj).rangeU s.scale
    have n := a.1
    have le := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*(p j).U by positivity)
    have d := le.trans (mul_le_mul_of_nonneg_left a.2 (sq_nonneg _))
    rw [mul_comm _ (K:ℝ)] at d
    unfold bucket
    exact_mod_cast d
  apply (card_le_mul_card_image_of_maps_to togrid ((R+1)^2*(4*B)*(2*R)) ?_).trans
  · rw [card_range]
  intro a _
  have sub : group Y p S a ⊆ S := filter_subset ..
  exact mod_bin s (p:=p) (S:=group Y p S a) (fun i l j r => inj i (sub l) j (sub r))
    (fun i l => box i (sub l)) (fun i l => pr i (sub l)) hn small
    (fun i l => eq i (sub l)) (fun i l => reg i (sub l))
    (fun _ l _ r => (mem_filter.mp l).2.trans (mem_filter.mp r).2.symm)

theorem all_count (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (one : ∀ i ∈ S, ∀ j ∈ S, (p i).u = (p j).u → (p i).s = (p j).s → i = j) :
    S.card ≤ (2*D+1)*(4*R+1)*Q + (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) := by
  let F := fun i => special h R D (p i)
  have e := card_filter_add_card_filter_not (s:=S) F
  rw [← e]
  apply Nat.add_le_add
  · have sub : S.filter F ⊆ S := filter_subset ..
    exact special_count (p:=p) (fun i l => box i (sub l))
      (fun i l j r => one i (sub l) j (sub r)) (fun _ l => (mem_filter.mp l).2)
  have sub : (S.filter fun i => ¬F i) ⊆ S := filter_subset ..
  exact regular_count s (p:=p) (fun i l j r => inj i (sub l) j (sub r))
    (fun i l => box i (sub l)) (fun i l => pr i (sub l)) hn small
    (fun i l => eq i (sub l)) (fun _ l => (mem_filter.mp l).2)

end
end PairBound.Modular
