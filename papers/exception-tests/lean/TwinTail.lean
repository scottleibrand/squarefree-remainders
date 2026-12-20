import TwinHead

/-! Map every term of the large-divisor sum to its integral point,
including the two cofactor coordinates. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}


abbrev Entry := (Σ _ : Index, ℕ)
def events (P : Finset ℕ) (X h T : ℕ) := (tail P T).sigma (occurrences X h)
def witness (h : ℕ) (w : Entry) : Point :=
  ⟨rad w.1.1,rad w.1.2,↑((1+w.2)/(rad w.1.2)^2:ℕ),↑((h+1+w.2)/(rad w.1.1)^2:ℕ)⟩

variable {w : Entry}

lemma get (m : w ∈ events P X h T) :
    w.1 ∈ pairs P ∧ T < size w.1 ∧ w.2 < X ∧
      (rad w.1.1)^2 ∣ h+1+w.2 ∧ (rad w.1.2)^2 ∣ 1+w.2 := by
  obtain ⟨a,b⟩ := mem_sigma.mp m
  obtain ⟨q,r⟩ := mem_filter.mp a
  obtain ⟨i,t⟩ := mem_filter.mp b
  exact ⟨q,lt_of_not_ge r,mem_range.mp i,t⟩

lemma values (m : w ∈ events P X h T) :
    (witness h w).u^2*(witness h w).s = (↑(h+1+w.2):ℤ) ∧
    (witness h w).v^2*(witness h w).r = (↑(1+w.2):ℤ) := by
  obtain ⟨_,_,_,a,b⟩ := get m
  simp only [witness,← Int.natCast_pow,← Int.natCast_mul,Nat.mul_div_cancel' a,Nat.mul_div_cancel' b,and_self]

lemma witness_inj (a : Primes P) : Set.InjOn (witness h) ↑(events P X h T) := by
  rintro ⟨z,i⟩ u ⟨y,j⟩ v e
  have r := (values u).2
  rw [e,(values v).2] at r
  have ij : i = j := by simpa using r.symm
  obtain ⟨p,q⟩ := mem_product.mp (get u).1
  obtain ⟨f,g⟩ := mem_product.mp (get v).1
  have s : rad z.1 = rad y.1 := Int.ofNat_inj.mp (congrArg Point.u e)
  have t : rad z.2 = rad y.2 := Int.ofNat_inj.mp (congrArg Point.v e)
  have zy : z = y := Prod.ext (a.inj p f s) (a.inj q g t)
  rw [zy,ij]

lemma volume (a : Primes P) (m : w ∈ events P X h T) {L : ℕ} (up : X+h ≤ L) :
    Volume L (witness h w) := by
  obtain ⟨u,_,i,f,g⟩ := get m
  obtain ⟨b,c⟩ := member u
  have l := (a.sub b).pos
  have r := (a.sub c).pos
  have v := Nat.div_pos (Nat.le_of_dvd (by omega) f) (pow_pos l 2)
  have d := Nat.div_pos (Nat.le_of_dvd (by omega) g) (pow_pos r 2)
  constructor <;> simp only [witness,Int.natAbs_natCast,Nat.mul_div_cancel' f,
    Nat.mul_div_cancel' g] <;> omega

theorem tail_count (s : Setup k j R) (a : Primes P) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    ∑ z ∈ tail P (R^(21*k)), (occurrences X h z).card ≤ R^(24*k+29) := by
  rw [← card_sigma]
  apply full s (h:=h) (by positivity) (by simpa using hr) (witness_inj a)
  · intro w m
    change (witness h w).u^2*(witness h w).s - (witness h w).v^2*(witness h w).r = (h:ℤ)
    rw [(values m).1,(values m).2]
    push_cast;ring
  · exact fun w m => volume a m up
  intro w m
  have g := (get m).2.1
  rw [show R^(42*k) = (R^(21*k))^2 by rw [← pow_mul];congr 1;omega]
  apply Nat.pow_le_pow_left
  simp only [witness,Int.natAbs_mul,Int.natAbs_natCast]
  exact g.le.trans (Nat.le_mul_of_pos_left _ s.pos)

end
end PairBound.Correlation
