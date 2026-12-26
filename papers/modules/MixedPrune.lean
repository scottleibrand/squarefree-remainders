import MixedQuartic
import TwinPrune

/-! Remove pure levels which contain three or more points. A single
exceptional set covers all possible choices of the auxiliary graph. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A B F : Fn}

variable {W N : ℕ}

structure Close (p : ι → Point) (S : Finset ι) (D E R X W N : ℕ) : Prop where
  inj : Set.InjOn (xy ∘ p) ↑S
  ar : ∀ i ∈ S, Range D E R X (p i)
  np : 0 < N
  units : ∀ i ∈ S, UnitPair N (p i)
  div : ∀ i ∈ S, ∀ j ∈ S, (N:ℤ) ∣ Twins.cross (p i) (p j)
  near : ∀ i ∈ S, ∀ j ∈ S, (Twins.cross (p i) (p j)).natAbs ≤ N*W
  td : 4*W ≤ D
  te : 4*W ≤ E

lemma pure_link (r : Close p S D E R X W N) (sub : T ⊆ S) (np : 0 < n)
    (kn : K ≠ 0) (pure : Pure n F K) (lev : ∀ i ∈ T, F (xy (p i)) = K)
    (many : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ a b t : ℤ, ∃ g k u,
      Link D E R X W N g (p i) (p j) a b t k u ∧ constantLine F n K (a,b) t := by
  obtain ⟨v,w,vn,wn,e⟩ := pure
  obtain ⟨i,hi,j,hj,ne,same⟩ := line_direction p (v:=v) (t:=w) e kn np lev many
  let d := content v
  let u := divideBy d v
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => vn (Prod.ext
    (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  obtain ⟨cp,tn,eq⟩ := normalize_line np kn (lev i hi) vn wn e
  have m (z) : wedge v z = d * wedge u z := by
    calc
      _ = wedge (mulBy d u) z := by rw [show mulBy d u = v from inflate rfl]
      _ = _ := by simp only [wedge,mulBy]; ring
  rw [m,m] at same
  have same' := mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) same.symm
  have e1 := sub hi
  have e2 := sub hj
  obtain ⟨g,k,v,w⟩ := linked (r.ar i e1) (r.ar j e2) cp rfl same'
    (fun e => ne (r.inj e1 e2 e)) tn r.np (r.units i e1) (r.units j e2)
    (r.div i e1 j e2) (r.near i e1 j e2) r.td r.te
  exact ⟨i,hi,j,hj,u.1,u.2,_,g,k,v,w,eq⟩

noncomputable def intercept (N W : ℕ) (_m : ℕ) : Finset ℤ :=
  (N.divisors ×ˢ intercept4 W 0).image (fun p => (p.1:ℤ)*p.2)

lemma intercept_card {m : ℕ} (cap : N.divisors.card ≤ R) :
    (intercept N W m).card ≤ R*(2*W+1) := by
  apply card_image_le.trans
  rw [card_product,intercept4,Int.card_Icc]
  exact Nat.mul_le_mul cap (by omega)

theorem prune3 (r : Close p S D E R X W N) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : (R^12*W^3*X)^2 ≤ (Z*(D*E))^3)
    (clean : ∀ i ∈ S, ¬ Bad (p i) D E R Z (intercept3 h)) : regular3 p S := by
  intro f U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,_,_,a,b,t,g,v,w,q,e⟩ := pure_link r (tu.trans us) (by decide : 0 < 3) kn pure lev many
  have eqi := eq i (us (tu hi))
  obtain ⟨l,j⟩ := cubic_eval kn e (m i (tu hi)) eqi (lev i hi) q.l
  apply clean i (us (tu hi))
  refine ⟨a,b,t,q.dir,q.cubic_product hn rp dp ep l j cost,?_,q.l⟩
  have k := onlist (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0)
    (pow_ne_zero 2 hn)) q.dir.an) q.dir.bn) (cubic_intercept q.dir.cop eqi q.l l j)
  rw [mul_assoc (2*h^2) a b,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at k
  exact k

theorem prune4 (r : Close p S D E R X W N) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : R^14*W^3*X ≤ Z^2*(D*E))
    (clean : ∀ i ∈ S, ¬ Bad (p i) D E R Z (intercept N W)) : regular4 p S := by
  intro f g U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,j,hj,a,b,t,g,v,w,q,e⟩ := pure_link r (tu.trans us) (by decide : 0 < 4) kn pure lev many
  obtain ⟨l,u⟩ := quartic_pair q.tn kn e (m i (tu hi)) (m j (tu hj))
    (eq i (us (tu hi))) (eq j (us (tu hj))) (lev i hi) (lev j hj) q.l q.m
  apply clean i (us (tu hi))
  refine ⟨a,b,t,q.dir,q.quartic_product hn rp dp ep l u cost,?_,q.l⟩
  refine mem_image.mpr ⟨(g,w),mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨q.gn,r.np.ne'⟩,mem_Icc.mpr ?_⟩,q.et.symm⟩
  have := q.tw
  omega

end PairBound.Mixed
