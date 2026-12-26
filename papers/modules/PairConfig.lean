import PairBox
import PairTotal

/-! Verify the hypotheses of the counting theorem for coordinate boxes
in both orientations. -/
namespace PairBound
open Finset
noncomputable section

variable {ι : Type} {p : ι → Point} {S : Finset ι} {R X Q V Y Z : ℕ}

theorem simple_swap (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i))
    (inj : simple p S) : simple (Point.swap ∘ p) S := by
  intro i hi j hj e
  have bi := box i hi
  have bj := box j hj
  apply inj i hi j hj
  apply bi.rigid bj s
  unfold Point.V
  have a := bi.sp
  have b := bj.sp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  change (p i).r*(p j).s = (p j).r*(p i).s at e
  exact_mod_cast e

lemma coord_wedge {a b c d : ℤ} {N : ℕ} (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) (aa : a ≤ N) (bb : b ≤ N) (cc : c ≤ N)
    (dd : d ≤ N) : (a*b-c*d).natAbs ≤ 2*N^2 := by
  have up {n : ℤ} (h : 0 < n) (hi : n ≤ N) : n.natAbs ≤ N := by omega
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,sq]
  exact Nat.add_le_add (Nat.mul_le_mul (up ap aa) (up bp bb))
    (Nat.mul_le_mul (up cp cc) (up dp dd))

lemma all_wedges (box : ∀ i ∈ S, Box R X Q V (p i))
    (qz : 2*Q^2 ≤ Z) (vz : 2*V^2 ≤ Z) : wedges p S Z := by
  intro i hi j hj
  have a := box i hi
  have b := box j hj
  exact ⟨(coord_wedge a.up b.vp b.up a.vp a.uq b.vq b.uq a.vq).trans qz,
    (coord_wedge a.rp b.sp b.rp a.sp a.rv b.sv b.rv a.sv).trans vz⟩

lemma flat_box (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i))
    (same : ∀ i ∈ S, ∀ j ∈ S,
      bucket Y (p i) = bucket Y (p j) ∨ bucket Y (p i).swap = bucket Y (p j).swap) :
    flat p S := by
  rcases S.eq_empty_or_nonempty with empty|⟨z,hz⟩
  · simp [empty,flat]
  have close (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      |(p i).U-(p j).U| ≤ (R:ℝ)^2*step Y := by
    have a := box i hi
    have b := box j hj
    apply same_box s.real s.close' (a.toBand s.xp) (b.toBand s.xp)
    rcases same i hi j hj with d|d
    · exact .inl (bucket_spread s.yp (a.rangeU s).1 (b.rangeU s).1 d)
    · exact .inr (bucket_spread (p:=(p i).swap) (p':=(p j).swap)
        s.yp (a.rangeV s).1 (b.rangeV s).1 d)
  exact force_flat (fun i h => (box i h).base) (fun i h => (box i h).den)
    (fun i hi j hj => near_band s.real s.close' s.curv'
      ((box i hi).toBand s.xp) ((box j hj).toBand s.xp) ((box z hz).toBand s.xp)
      (close i hi j hj) (close i hi z hz) (close j hj z hz)) s.tiny'

lemma direct_bins (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i)) (l : ℕ) :
    flat p (group Y p S l) :=
  flat_box s (fun i h => box i (mem_filter.mp h).1)
    (fun _ hi _ hj => .inl ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

lemma reverse_bins (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i)) (l : ℕ) :
    flat (Point.swap ∘ p) (group Y (Point.swap ∘ p) S l) := by
  let T := group Y (Point.swap ∘ p) S l
  have f : flat p T := flat_box s (fun i h => box i (mem_filter.mp h).1)
    (fun _ hi _ hj => .inr ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  intro a ha b hb c hc d hd
  simp only [Function.comp_apply,cross_swap,f a ha b hb c hc d hd,neg_zero]

end
end PairBound

namespace PairBound
open Finset

variable {ι : Type} {p : ι → Point} {S : Finset ι} {R X Q V W Y Z m : ℕ} {h : ℤ}

/-- A finite uniform estimate for the points in the box. The cheaper of
Q and V may always be used for W. -/
theorem points_bound (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i))
    (inj : simple p S) (qz : 2*Q^2 ≤ Z) (vz : 2*V^2 ≤ Z)
    (nz : h ≠ 0) (small : h.natAbs ≤ Z) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (τ : tauCap (Z^15) R) (power : Y = 2^m) (choose : W = Q ∨ W = V) :
    S.card ≤ 9*(2*R^2+1)*Y*(2*R)*(4*Y+(m+13)*W) := by
  have g := all_wedges box qz vz
  have rp : 1 ≤ R := le_trans (by decide) s.large
  have inj' := simple_swap s box inj
  rcases choose with rfl|rfl
  · exact total inj inj' (direct_bins s box) g nz small eq rp τ power
      (fun i hi => ⟨(box i hi).vp,(box i hi).vq⟩) (fun i hi => (box i hi).rangeU s)
  exact total (rev:=true) inj' inj (reverse_bins s box)
    (fun i hi j hj => (g i hi j hj).symm) nz small
    (fun i hi => (swapped (p i)).trans (eq i hi)) rp τ power
    (fun i hi => ⟨(box i hi).sp,(box i hi).sv⟩) (fun i hi => (box i hi).rangeV s)

end PairBound
