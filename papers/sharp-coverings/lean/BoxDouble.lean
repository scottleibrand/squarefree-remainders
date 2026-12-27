import BoxAnswer
namespace Protected
open Finset
noncomputable section

def only (S : Finset ℕ) (a : ℕ → ℕ) :=
  ∀ d ∈ S, ∃ x : ℕ, ∀ m ∈ S, x ≡ a m [MOD m] → m = d

lemma exclusives {S : Finset ℕ} {a : ℕ → ℕ} (h : Minimal S a) : only S a := by
  intro d hd
  have g := h.2.2 _ (erase_ssubset hd)
  unfold Covers at g
  push Not at g
  obtain ⟨x,hx⟩ := g
  exact ⟨x,fun m hm hit => by_contra (fun ne => hx m (mem_erase.mpr ⟨ne,hm⟩) hit)⟩

lemma from_only {S : Finset ℕ} {a : ℕ → ℕ} (h : ∀ d ∈ S, 1 < d) (c : Covers S a)
    (u : only S a) : Minimal S a := by
  refine ⟨h,c,fun T sub cv => ?_⟩
  obtain ⟨i,hi,ht⟩ := exists_of_ssubset sub
  obtain ⟨x,hx⟩ := u _ hi
  obtain ⟨m,hm,t⟩ := cv x
  exact ht ((hx m (sub.1 hm) t) ▸ hm)

def enlarged (S : Finset ℕ) := insert 2 (S.image (2 * ·))
def residue (a : ℕ → ℕ) (d : ℕ) := if d = 2 then 1 else 2 * a (d/2)

lemma residue_two (a : ℕ → ℕ) : residue a 2 = 1 := by simp [residue]
lemma residue_double (a : ℕ → ℕ) {m : ℕ} (hm : 1 < m) :
    residue a (2*m) = 2 * a m := by
  simp [residue,show 2*m ≠ 2 by omega]

theorem double {S : Finset ℕ} {a : ℕ → ℕ} (h : Minimal S a) :
    Minimal (enlarged S) (residue a) := by
  apply from_only
  · intro d hd
    rcases mem_insert.mp hd with rfl|t
    · norm_num
    obtain ⟨m,hm,rfl⟩ := mem_image.mp t
    have := h.1 m hm
    omega
  · intro x
    by_cases c : x%2 = 1
    · exact ⟨2,mem_insert_self ..,by rw [residue_two]; exact c⟩
    obtain ⟨m,hm,e⟩ := h.2.1 (x/2)
    refine ⟨2*m,mem_insert_of_mem (mem_image_of_mem _ hm),?_⟩
    rw [residue_double a (h.1 _ hm)]
    simpa only [show 2*(x/2) = x by omega] using e.mul_left' 2
  intro d hd
  rcases mem_insert.mp hd with rfl|t
  · refine ⟨1,?_⟩
    intro m hm hit
    rcases mem_insert.mp hm with e|r
    · exact e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp r
    rw [residue_double a (h.1 _ hj)] at hit
    have z := hit.of_dvd (Nat.dvd_mul_right 2 j)
    unfold Nat.ModEq at z
    omega
  obtain ⟨m,hm,rfl⟩ := mem_image.mp t
  obtain ⟨x,hx⟩ := exclusives h _ hm
  refine ⟨2*x,?_⟩
  intro k hk hit
  rcases mem_insert.mp hk with rfl|t
  · rw [residue_two,Nat.ModEq] at hit
    omega
  obtain ⟨j,hj,rfl⟩ := mem_image.mp t
  rw [residue_double a (h.1 _ hj)] at hit
  exact congrArg (2*·) (hx j hj (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hit))

theorem rank_double {S : Finset ℕ} {a : ℕ → ℕ} (h : Minimal S a) {d : ℕ} (hd : d ∈ S) :
    ((enlarged S).filter (· < 2*d)).card = (S.filter (· < d)).card+1 := by
  have g := h.1 d hd
  have eq : (enlarged S).filter (· < 2*d) = insert 2 ((S.filter (· < d)).image (2*·)) := by
    ext n
    simp only [enlarged,mem_filter,mem_insert,mem_image]
    constructor
    · rintro ⟨e|⟨m,hm,rfl⟩,lt⟩
      · exact Or.inl e
      exact Or.inr ⟨m,⟨hm,by omega⟩,rfl⟩
    rintro (rfl|⟨m,⟨hm,lt⟩,rfl⟩)
    · exact ⟨Or.inl rfl,by omega⟩
    exact ⟨Or.inr ⟨m,hm,rfl⟩,by omega⟩
  have ne : 2 ∉ (S.filter (· < d)).image (2*·) := by
    intro t
    obtain ⟨m,hm,e⟩ := mem_image.mp t
    have := h.1 m (mem_filter.mp hm).1
    omega
  rw [eq,card_insert_of_notMem ne,card_image_of_injective]
  exact fun i j (e : 2*i = 2*j) => by omega

#print axioms double
end
end Protected
