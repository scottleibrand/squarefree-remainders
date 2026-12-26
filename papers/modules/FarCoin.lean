import FarDraw

/-! Couple two blocks of powers at every odd prime by multiplying by a unit. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L M : ℕ} {ε : ℝ} {D E : Record}


def shown (S : Record) (a : ℕ) := ∃ p > 2, (p,a%(p^2)) ∈ S
def clear (S : Record) := ∀ t : ℕ, (2,t) ∉ S
def matches' (b L : ℕ) (D E : Record) :=
  clear D ∧ clear E ∧ ∀ i < L, (shown D (2^(b+i)) ↔ shown E (2^(1+i)))
def oneClass (j b L : ℕ) : Test := fun S =>
  if (2,j) ∈ S ∧ ∀ i < L, shown S (2^(b+i)) then 1 else 0

lemma drawn (ha : a ∈ H) (lt : t < p^2) :
    shown (draw (mask 1 H) p t D) a ↔ shown D a ∨ 2 < p ∧ a ≡ t [MOD p^2] := by
  unfold shown
  constructor
  · rintro ⟨q,w,v⟩
    rcases (mark ha lt).mp v with u|⟨rfl,e⟩
    · exact Or.inl ⟨q,w,u⟩
    exact Or.inr ⟨w,e⟩
  rintro (⟨q,w,v⟩|⟨gt,e⟩)
  · exact ⟨q,w,(mark ha lt).mpr (.inl v)⟩
  exact ⟨p,gt,(mark ha lt).mpr (.inr ⟨rfl,e⟩)⟩

lemma clean (empty : clear D) (gt : 2 < p) (f : Masks) (t : ℕ) : clear (draw f p t D) := by
  intro i
  unfold draw
  split <;> simp [gt.ne,empty i]

lemma rotate (u : matches' b L D E) (ps : ∀ i < L, 2^(b+i) ∈ H)
    (eq : c*2^b=2) (hp : p.Prime) (gt : 2 < p) (cop : c.Coprime (p^2)) (lt : t < p^2) :
    matches' b L (draw (mask 1 H) p t D) (draw (mask 1 (cuts L)) p (c*t%(p^2)) E) := by
  refine ⟨clean u.1 gt _ _,clean u.2.1 gt _ _,?_⟩
  intro i hi
  have e : 2^(1+i) = c*2^(b+i) := by rw [pow_add,pow_one,pow_add,← mul_assoc,eq]
  have w : 2^(1+i) ≡ c*t%(p^2) [MOD p^2] ↔ 2^(b+i) ≡ t [MOD p^2] := by
    rw [e]
    have h : c*t%(p^2) ≡ c*t [MOD p^2] := Nat.mod_mod ..
    exact ⟨fun a => Nat.ModEq.cancel_left_of_coprime cop.symm (a.trans h),
      fun a => (a.mul_left _).trans h.symm⟩
  rw [drawn (ps i hi) lt,drawn (pow_cut hi) (Nat.mod_lt _ (pow_pos hp.pos _)),w,u.2.2 i hi]

def after (F : Test) (D : Record) : Test := fun S => F (D ∪ S)

lemma joined (f : Masks) (t p : ℕ) (F : Test) (D : Record) :
    (fun s => after F D (draw f p t s)) = after F (draw f p t D) := by
  funext s
  unfold after draw
  split <;> simp

lemma oneClass_le (j b L : ℕ) : Bounded (oneClass j b L) 1 := by
  intro s
  unfold oneClass
  split <;> norm_num

end
end PairBound.Law.Far
