import PairMirrorStatement
import PairInputFinite

/-! For a fixed input n, move it to X and fold all centers to its
left. Every prime hit is unchanged. For a fixed pair of centers,
the four possible orders reduce to ordinary or reflected counting. -/
namespace PairFull
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section
variable {P H S : Finset ℕ} {k R T Y b N X n a c B : ℕ} {F : Test}

def fold (X n a : ℕ) := X - (n-a+(a-n))

def ordinary (X B : ℕ) : Prop :=
  ∀ a b : ℕ, a ≠ b → ∀ S : Finset ℕ,
    (∀ n ∈ S, PairInput.represented (5/8) X a b n) → S.card ≤ B

def reflected (X B : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ X → ∀ S : Finset ℕ,
    (∀ n ∈ S, PairMirror.hit X m n) → S.card ≤ B

def event (X n a b : ℕ) :=
  PairInput.represented (5/8) X (fold X n a) (fold X n b) X

lemma four (o : ordinary X B) (r : reflected X B) (ax : a ≤ X) (bx : b ≤ X)
    (ab : a ≠ b) (nx : ∀ n ∈ S, n ≤ X) (obs : ∀ n ∈ S, event X n a b) :
    S.card ≤ B*4 := by
  let g (n) (d : Bool × Bool) := (d.1=true ↔ a<n) ∧ (d.2=true ↔ b<n)
  have cases4 : (univ : Finset (Bool×Bool)).card = 4 := by decide
  rw [← cases4]
  apply select univ g B
  · intro n _
    exact ⟨(decide (a<n),decide (b<n)),mem_univ _,by simp [g]⟩
  rintro ⟨i,j⟩ _ V sub dir
  have fx (n) (m : n ∈ V) := nx n (sub m)
  have rep (n) (m : n ∈ V) := obs n (sub m)
  have signs (n) (m : n ∈ V) :
      (if i then a<n else n<a) ∧ (if j then b<n else n<b) := by
    obtain ⟨ai,bj⟩ := dir n m
    obtain ⟨_,la,lb,_⟩ := rep n m
    unfold fold at la lb
    cases i <;> cases j <;> simp at ai bj ⊢ <;> omega
  cases i <;> cases j
  · have inj : Set.InjOn (fun n => X-n) ↑V := by
      intro n mn t mt h
      have := fx n mn
      have := fx t mt
      dsimp only at h
      omega
    rw [← card_image_of_injOn inj]
    apply o (X-a) (X-b) (by omega)
    intro z hz
    obtain ⟨n,m,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,_,q,s,pq,ps,qs,sm,big,d,e⟩ := rep n m
    obtain ⟨an,bn⟩ := signs n m
    simp only [Bool.false_eq_true,↓reduceIte] at an bn
    unfold fold at d e
    rw [show X-(X-(n-a+(a-n))) = X-n-(X-a) by omega] at d
    rw [show X-(X-(n-b+(b-n))) = X-n-(X-b) by omega] at e
    exact ⟨by omega,by omega,by omega,q,s,pq,ps,qs,sm,big,d,e⟩
  · have inj : Set.InjOn (fun n => a-n) ↑V := by
      intro n mn t mt h
      have u := (signs n mn).1
      have v := (signs t mt).1
      simp at u v h
      omega
    rw [← card_image_of_injOn inj]
    apply r (a-b) (by omega)
    intro z hz
    obtain ⟨n,m,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,_,q,s,pq,ps,qs,sm,big,d,e⟩ := rep n m
    obtain ⟨an,bn⟩ := signs n m
    simp at an bn
    unfold fold at d e
    rw [show X-(X-(n-a+(a-n))) = a-n by omega] at d
    rw [show X-(X-(n-b+(b-n))) = a-b-(a-n) by omega] at e
    rw [show (1:ℝ)-5/8 = 3/8 by norm_num] at sm
    exact ⟨by omega,by omega,q,s,pq,ps,qs,sm,big,d,e⟩
  · have inj : Set.InjOn (fun n => n-a) ↑V := by
      intro n mn t mt h
      have u := (signs n mn).1
      have v := (signs t mt).1
      simp at u v h
      omega
    rw [← card_image_of_injOn inj]
    apply r (b-a) (by omega)
    intro z hz
    obtain ⟨n,m,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,_,q,s,pq,ps,qs,sm,big,d,e⟩ := rep n m
    obtain ⟨an,bn⟩ := signs n m
    simp at an bn
    unfold fold at d e
    rw [show X-(X-(n-a+(a-n))) = n-a by omega] at d
    rw [show X-(X-(n-b+(b-n))) = b-a-(n-a) by omega] at e
    rw [show (1:ℝ)-5/8 = 3/8 by norm_num] at sm
    exact ⟨by omega,by omega,q,s,pq,ps,qs,sm,big,d,e⟩
  apply o a b ab
  intro n m
  obtain ⟨_,_,_,q,s,pq,ps,qs,sm,big,d,e⟩ := rep n m
  obtain ⟨an,bn⟩ := signs n m
  simp at an bn
  have := fx n m
  unfold fold at d e
  rw [show X-(X-(n-a+(a-n))) = n-a by omega] at d
  rw [show X-(X-(n-b+(b-n))) = n-b by omega] at e
  exact ⟨by omega,an,bn,q,s,pq,ps,qs,sm,big,d,e⟩

#print axioms four
end
end PairFull
