import PairMirrorStatement
import PairDyad

/-! Assign a pair to each represented summand. Its two congruences
are 0≡n (mod v²) and m≡n (mod u²). The existing injectivity and
dyadic bin lemmas only need the positive sizes of the remainders,
so we supply their actual (point-dependent) difference. -/
namespace PairMirror
open Finset PairDyad
open scoped Classical

structure Candidate (X m : ℕ) (p : ℕ × ℕ) : Prop where
  up : p.1.Prime
  vp : p.2.Prime
  ord : p.2 < p.1
  top : (p.1:ℝ) ≤ (X:ℝ)^(1-(5/8:ℝ))
  prod : (X:ℝ)^(5/8:ℝ) < (p.2:ℝ)*p.1
  sum : ∃ h j : ℕ, 0 < h ∧ 0 < j ∧ p.1^2*h+p.2^2*j=m

structure Row (X U V m u v : ℕ) : Prop where
  up : u.Prime
  vp : v.Prime
  ord : v < u
  boxU : u ∈ Ioc U (2*U)
  boxV : v ∈ Ioc V (2*V)
  free : ¬ v ∣ m
  sum : ∃ h j : ℕ, h ∈ Icc 1 (X/U^2) ∧ j ∈ Icc 1 (X/V^2) ∧ u^2*h+v^2*j=m

variable {X U V m u v n : ℕ} {p : ℕ × ℕ} {S : Finset ℕ}

theorem differences (mx : m ≤ X) (a : Candidate X m p) :
    ∃ t : ℤ, Admissible (5/8) X t p := by
  obtain ⟨h,j,hp,jp,e⟩ := a.sum
  exact ⟨_,a.up,a.vp,a.ord,a.top,a.prod,h,j,hp,jp,by omega,by omega,rfl⟩

theorem assign (mx : m ≤ X) (xp : 1 ≤ X) (hits : ∀ n ∈ S, hit X m n) :
    ∃ A : Finset (ℕ × ℕ), A.card = S.card ∧ ∀ p ∈ A, Candidate X m p := by
  have each (n : ℕ) (hn : n ∈ S) :
      ∃ p : ℕ × ℕ, Candidate X m p ∧ 0 ≡ n [MOD p.2^2] ∧ m ≡ n [MOD p.1^2] := by
    obtain ⟨np,nm,v,u,vp,up,ord,top,prod,vd,ud⟩ := hits n hn
    rw [show (3/8:ℝ) = 1-5/8 by norm_num] at top
    refine ⟨(u,v),⟨up,vp,ord,top,prod,?_⟩, Nat.modEq_zero_iff_dvd.mpr vd |>.symm,
      ((Nat.modEq_iff_dvd' nm.le).mpr ud).symm⟩
    obtain ⟨h,he⟩ := ud
    obtain ⟨j,je⟩ := vd
    have pos (a b : ℕ) (e : 0 < a*b) : 0 < b := Nat.pos_of_mul_pos_left e
    exact ⟨h,j,pos (u^2) h (by omega),pos (v^2) j (by omega),by dsimp;omega⟩
  choose! f hf using each
  refine ⟨S.image f, card_image_iff.mpr ?_, ?_⟩
  · intro n hn k hk e
    have at_k := (hf k hk).2
    rw [← e] at at_k
    obtain ⟨_,a⟩ := differences mx (hf n hn).1
    exact PairDyad.unique xp (by norm_num) a ((hits n hn).2.1.le.trans mx)
      ((hits k hk).2.1.le.trans mx) (hf n hn).2 at_k
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    exact (hf n hn).1

theorem fits (mx : m ≤ X) (a : Candidate X m p) (free : ¬ p.2 ∣ m) :
    Row X (2^(bin p).1) (2^(bin p).2) m p.1 p.2 := by
  obtain ⟨lu,hu⟩ := slot a.up
  obtain ⟨lv,hv⟩ := slot a.vp
  obtain ⟨h,j,hp,jp,s⟩ := a.sum
  refine ⟨a.up,a.vp,a.ord,mem_Ioc.mpr ⟨lu,hu⟩,mem_Ioc.mpr ⟨lv,hv⟩,
    free,h,j,mem_Icc.mpr ⟨hp,?_⟩,mem_Icc.mpr ⟨jp,?_⟩,s⟩
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lu.le _)).trans (by omega)
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lv.le _)).trans (by omega)

theorem Row.multiplier (r : Row X U V m u v) :
    ∃ h : ℕ, h ∈ Icc 1 (X/U^2) ∧ (h:ZMod (v^2))*u^2=(m:ZMod (v^2)) := by
  obtain ⟨h,j,hh,_,e⟩ := r.sum
  refine ⟨h,hh,?_⟩
  have z : (v:ZMod (v^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [← e, Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,z,
    zero_mul,add_zero,mul_comm]

end PairMirror
