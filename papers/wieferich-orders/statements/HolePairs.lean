import JointSupply

/-! A prime serving two positions must supply a square at their distance. -/
namespace FuturePair.Cooperate
open Finset ShiftGap Strip Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {u v s : Finset ℕ} {r b a n D x y m : ℕ}
def service (u : Finset ℕ) (r D n x : ℕ) : Finset ℕ :=
  u.filter (fun p => ∃ j < r, Hit p n (r*x+j*D))

theorem sharedDiv (rows : ∀ p ∈ u, Allowed p ∧ r ∣ period p ∧ 2^b ≤ p)
    (cop : r.Coprime D) (xy : x < y) :
    service u r D n x ∩ service u r D n y ⊆
      u.filter (fun p => period p ∣ r*(y-x)) := by
  intro p hp
  refine mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hp).1).1,?_⟩
  obtain ⟨a,c⟩ := mem_inter.mp hp
  obtain ⟨mem,i,il,hi⟩ := mem_filter.mp a
  obtain ⟨_,j,jl,hj⟩ := mem_filter.mp c
  obtain ⟨ok,d,_⟩ := rows p mem
  have e := (periodic ok).mp (Nat.ModEq.trans hi (Nat.ModEq.symm hj))
  have base : r*x ≡ r*y [MOD r] := by simp [Nat.ModEq]
  have f : i % r = j % r := Nat.ModEq.cancel_right_of_coprime cop
    (Nat.ModEq.add_left_cancel base (e.of_dvd d))
  have aij : i = j := by rwa [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] at f
  rw [aij] at e
  rw [Nat.mul_sub]
  exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left r xy.le)).mp
    (Nat.ModEq.add_right_cancel' (j*D) e)

def shortCap (u : Finset ℕ) (r b : ℕ) :=
  ∀ d, 0 < d → d ≤ r →
    2*b*(u.filter (fun p => period p ∣ r*d)).card ≤ (r+1)*(d-1)

theorem sharedCost (rows : ∀ p ∈ u, Allowed p ∧ r ∣ period p ∧ 2^b ≤ p)
    (sub : v ⊆ u) (large : ∀ p ∈ v, 2^(b+a) ≤ p)
    (cop : r.Coprime D) (xy : x < y) (rp : 0 < r) :
    2*b*(service u r D n x ∩ service u r D n y).card +
    2*a*(service v r D n x ∩ service v r D n y).card ≤ r*(y-x) := by
  let upperBand := service v r D n x ∩ service v r D n y
  let allRows := service u r D n x ∩ service u r D n y
  have hit (p : ℕ) (hp : p ∈ allRows) : p^2 ∣ 2^(r*(y-x))-1 :=
    Reverse.square (rows p (mem_filter.mp (mem_inter.mp hp).1).1).1
      (mem_filter.mp (sharedDiv rows cop xy hp)).2
  have dv : modulus allRows ∣ 2^(r*(y-x))-1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact sameClass (fun p hp => (rows p (mem_filter.mp (mem_inter.mp hp).1).1).1)
      (fun p hp => Nat.modEq_zero_iff_dvd.mpr (hit p hp))
  have incl : upperBand ⊆ allRows := by
    intro p hp
    obtain ⟨l,h⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub (mem_filter.mp l).1,(mem_filter.mp l).2⟩,
      mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
  have lb : 2^(2*b*allRows.card + 2*a*upperBand.card) ≤ modulus allRows := by
    have ex : 2*b*allRows.card + 2*a*upperBand.card =
        b*2*(allRows \ upperBand).card + (b+a)*2*upperBand.card := by
      have size := card_sdiff_add_card_eq_card incl
      rw [← size]; ring
    rw [ex,pow_add,pow_mul,pow_mul,← prod_const,pow_mul,pow_mul,← prod_const]
    unfold modulus
    rw [← prod_sdiff incl]
    apply Nat.mul_le_mul
    · exact prod_le_prod (fun p hp => Nat.pow_le_pow_left
        (rows p (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hp).1).1).1).2.2 _)
    · exact prod_le_prod (fun p hp => Nat.pow_le_pow_left
        (large p (mem_filter.mp (mem_inter.mp hp).1).1) _)
  have gt : 1 < (2:ℕ)^(r*(y-x)) := one_lt_pow₀ (by decide)
    (mul_pos rp (Nat.sub_pos_of_lt xy)).ne'
  have bound := lb.trans (Nat.le_of_dvd (by omega) dv)
  change 2*b*allRows.card + 2*a*upperBand.card ≤ r*(y-x)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)

theorem load (hs : Good s) (cover : Covers s n) (pr : r.Prime)
    (hx : hole s r n (r*x)) :
    r ≤ (service u r (cycle (rest s r)) n x).card + (active s r \ u).card := by
  let D := cycle (rest s r)
  have cp : r.Coprime D := Nat.Coprime.prod_right (fun p hp =>
    pr.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2)
  have pick (i : ℕ) : ∃ p ∈ active s r, Hit p n (r*x+i*D) := by
    obtain ⟨p,mem,hit⟩ := cover (r*x+i*D)
    refine ⟨p,mem_filter.mpr ⟨mem,?_⟩,hit⟩
    by_contra h
    have e : r*x+i*D ≡ r*x [MOD D] := Nat.ModEq.add_right_cancel' 0
      (by simp [Nat.ModEq,Nat.add_mod])
    exact transport hs hx e ⟨p,mem_filter.mpr ⟨mem,h⟩,hit⟩
  choose f mem hit using pick
  let v := service u r D n x ∪ (active s r \ u)
  have inc : (range r).card ≤ v.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      by_cases h : f i ∈ u
      · exact mem_union_left _ (mem_filter.mpr ⟨h,i,mem_range.mp hi,hit i⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem i,h⟩)
    intro i hi j hj eq
    have h := hit i
    rw [eq] at h
    have a := mem_filter.mp (mem j)
    have z : i%r = j%r := unique (hs _ a.1) a.2 cp h (hit j)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at z
  rw [card_range] at inc
  exact inc.trans (card_union_le ..)

theorem repeatCount (a : ℕ → Finset ℕ) (m : ℕ) :
    ∑ i ∈ range m, (a i).card ≤ ((range m).biUnion a).card +
      ∑ j ∈ range m, ∑ i ∈ range j, (a i ∩ a j).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun j => ∑ i ∈ range j, (a i ∩ a j).card),
      range_add_one,biUnion_insert,union_comm (a m)]
    have h : ((range m).biUnion a ∩ a m).card ≤ ∑ i ∈ range m, (a i ∩ a m).card := by
      rw [biUnion_inter]
      exact card_biUnion_le
    have eq := card_union_add_card_inter ((range m).biUnion a) (a m)
    omega

lemma serviceCost (hs : Good s) (cover : Covers s n) (pr : r.Prime)
    (u : Finset ℕ) (X : ℕ → ℕ) (holes : ∀ i, hole s r n (r*X i)) (k m : ℕ) :
    let A := fun i => service u r (cycle (rest s r)) n (X (k+i))
    m*r ≤ u.card + m*(active s r \ u).card +
      ∑ j ∈ range m, ∑ i ∈ range j, (A i ∩ A j).card := by
  let D := cycle (rest s r)
  let a i := service u r D n (X (k+i))
  have rep := repeatCount a m
  have lim : ((range m).biUnion a).card ≤ u.card := by
    apply card_le_card
    intro p hp
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp mem).1
  have ld : ∑ _i ∈ range m, r ≤
      ∑ i ∈ range m, ((a i).card + (active s r \ u).card) :=
    sum_le_sum fun i _ => load hs cover pr (holes (k+i))
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_const,card_range,smul_eq_mul] at ld
  change m*r ≤ u.card + m*(active s r \ u).card +
      ∑ j ∈ range m, ∑ i ∈ range j, (a i ∩ a j).card
  omega

theorem improved {t : ℕ}
    (bonus : t = 0 ∨ (t = 1 ∧ a = 0 ∧ shortCap u r b))
    (rows : ∀ p ∈ u, Allowed p ∧ r ∣ period p ∧ 2^b ≤ p)
    (sub : v ⊆ u) (large : ∀ p ∈ v, 2^(b+a) ≤ p)
    (cop : r.Coprime D) (xy : x < y) (rp : 0 < r) :
    2*b*(service u r D n x ∩ service u r D n y).card +
    2*a*(service v r D n x ∩ service v r D n y).card + t*(r+1) ≤ (r+t)*(y-x) := by
  have z := sharedCost rows sub large cop (n:=n) xy rp
  rcases bonus with h|⟨h,ha,cap⟩
  · simpa [h] using z
  rw [h,one_mul]
  by_cases big : r < y-x
  · rw [add_mul,one_mul]
    exact Nat.add_le_add z big
  have p := Nat.sub_pos_of_lt xy
  have c := (Nat.mul_le_mul_left (2*b) (card_le_card (sharedDiv rows cop (n:=n) xy))).trans
    (cap _ p (le_of_not_gt big))
  rw [ha,mul_zero,zero_mul,add_zero]
  apply (Nat.add_le_add_right c (r+1)).trans
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel p]

theorem window {t : ℕ} (hs : Good s) (cover : Covers s n) (pr : r.Prime)
    (sub : u ⊆ active s r) (big : ∀ p ∈ u, 2^b ≤ p)
    (inc : v ⊆ u) (large : ∀ p ∈ v, 2^(b+a) ≤ p)
    (bonus : t = 0 ∨ (t = 1 ∧ a = 0 ∧ shortCap u r b))
    (X : ℕ → ℕ) (strict : StrictMono X)
    (holes : ∀ i, hole s r n (r*X i)) (k m : ℕ) :
    2*(b+a)*(m*r) + ∑ j ∈ range m, ∑ _i ∈ range j, t*(r+1) ≤ 2*b*(u.card + m*(active s r \ u).card) +
      2*a*(v.card + m*(active s r \ v).card) +
      (r+t)*∑ j ∈ range m, ∑ i ∈ range j, (X (k+j)-X (k+i)) := by
  let D := cycle (rest s r)
  let A i := service u r D n (X (k+i))
  let B i := service v r D n (X (k+i))
  have cp : r.Coprime D := Nat.Coprime.prod_right (fun p hp =>
    pr.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2)
  have c : 2*b*(∑ j ∈ range m, ∑ i ∈ range j, (A i ∩ A j).card) +
      2*a*(∑ j ∈ range m, ∑ i ∈ range j, (B i ∩ B j).card) +
      (∑ j ∈ range m, ∑ _i ∈ range j, t*(r+1)) ≤
      (r+t)*∑ j ∈ range m, ∑ i ∈ range j, (X (k+j)-X (k+i)) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun i hi => ?_
    apply improved bonus _ inc large cp (strict (Nat.add_lt_add_left (mem_range.mp hi) k)) pr.pos
    intro p hp
    obtain ⟨h,d⟩ := mem_filter.mp (sub hp)
    exact ⟨hs p h,d,big p hp⟩
  have lo := Nat.mul_le_mul_left (2*b) (serviceCost hs cover pr u X holes k m)
  have hi := Nat.mul_le_mul_left (2*a) (serviceCost hs cover pr v X holes k m)
  dsimp [A,B,D] at c
  nlinarith only [c,lo,hi]
#print axioms sharedCost
#print axioms load
#print axioms window
end
end FuturePair.Cooperate
