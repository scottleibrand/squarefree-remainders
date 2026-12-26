import HoleAverage

namespace FuturePair.Cooperate
open Finset ShiftGap Strip Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {s v u : Finset ℕ} {a b r n : ℕ}

lemma repeatSorted (A : Finset ℕ) (D : ℕ) (bound : ∀ i ∈ A, i < D)
    (hp : 0 < A.card) :
    ∃ X : ℕ → ℕ, StrictMono X ∧ (∀ i, X (i+A.card) = X i + D) ∧
    ∀ i, X i % D ∈ A := by
  let idx (i : ℕ) : Fin A.card := ⟨i%A.card,Nat.mod_lt i hp⟩
  let f := A.orderEmbOfFin (k:=A.card) rfl
  have mem (i) : f (idx i) ∈ A := A.orderEmbOfFin_mem rfl _
  refine ⟨fun i => f (idx i) + D*(i/A.card), ?_, ?_, ?_⟩
  · intro i j lt
    dsimp only
    rcases (Nat.div_le_div_right (c:=A.card) lt.le).eq_or_lt with e|l
    · have h : idx i < idx j := by
        change i%A.card < j%A.card
        have a := Nat.mod_add_div i A.card
        rw [e] at a
        have b := Nat.mod_add_div j A.card
        omega
      rw [e]
      exact Nat.add_lt_add_right (f.strictMono h) _
    · have step := Nat.mul_le_mul_left D l
      rw [Nat.mul_succ] at step
      have := bound _ (mem i)
      omega
  · intro i
    dsimp only
    have eq : idx (i+A.card) = idx i := Fin.ext (Nat.add_mod_right ..)
    rw [eq,Nat.add_div_right _ hp,Nat.mul_succ,add_assoc]
  · intro i
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound _ (mem i))]
    exact mem i

theorem allHoles {t : ℕ} (hs : Good s) (cover : Covers s n) (pr : r.Prime)
    (sub : u ⊆ active s r) (big : ∀ p ∈ u, 2^b ≤ p)
    (inc : v ⊆ u) (large : ∀ p ∈ v, 2^(b+a) ≤ p)
    (bonus : t = 0 ∨ (t = 1 ∧ a = 0 ∧ shortCap u r b)) (m : ℕ) :
    let D := cycle (rest s r)
    let K := count (rest s r) n D
    12*(b+a)*K*(m*r) + 3*K*t*(r+1)*(m*m-m) ≤ 12*b*K*(u.card+m*(active s r \ u).card) +
      12*a*K*(v.card+m*(active s r \ v).card) + (r+t)*D*(m^3-m) := by
  let D := cycle (rest s r)
  let H := left (rest s r) n D
  change 12*(b+a)*H.card*(m*r) + 3*H.card*t*(r+1)*(m*m-m) ≤ 12*b*H.card*(u.card+m*(active s r \ u).card) +
      12*a*H.card*(v.card+m*(active s r \ v).card) + (r+t)*D*(m^3-m)
  by_cases zero : H.card = 0
  · simp [zero]
  have pos : 0 < D := cycle_pos (s:=rest s r) (fun p hp => hs _ (mem_filter.mp hp).1)
  have cp : r.Coprime D := Nat.Coprime.prod_right (fun p hp =>
    pr.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2)
  have chooseY (i : ℕ) : ∃ y, y < D ∧ r*y ≡ 1+i [MOD D] := by
    obtain ⟨z,a,c⟩ := Nat.chineseRemainder cp 0 (1+i)
    obtain ⟨y,hy⟩ := Nat.modEq_zero_iff_dvd.mp a
    rw [hy] at c
    have red : y%D ≡ y [MOD D] := by simp [Nat.ModEq]
    exact ⟨y%D,Nat.mod_lt _ pos,(red.mul_left r).trans c⟩
  choose y below eq using chooseY
  have size : (H.image y).card = H.card := by
    apply card_image_of_injOn
    intro i hi j hj e
    have a := eq i
    rw [e] at a
    have z : i%D = j%D := Nat.ModEq.add_left_cancel' 1 (a.symm.trans (eq j))
    rwa [Nat.mod_eq_of_lt (left_mem.mp hi).1,Nat.mod_eq_of_lt (left_mem.mp hj).1] at z
  obtain ⟨X,strict,per,whereX⟩ := repeatSorted (H.image y) D
    (by intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact below j)
    (by rw [size];omega)
  rw [size] at per
  apply budget hs cover pr sub big inc large bonus X strict _ per
  intro i
  obtain ⟨j,hj,ej⟩ := mem_image.mp (whereX i)
  have a : X i ≡ y j [MOD D] := by rw [ej];simp [Nat.ModEq]
  refine transport hs (x:=1+j) ?_ ((a.mul_left r).trans (eq j))
  rintro ⟨p,hp,hit⟩
  exact (left_mem.mp hj).2 p hp hit

#print axioms allHoles
end
end FuturePair.Cooperate

namespace FuturePair.Cooperate
open ShiftGap Strip Envelope Orders

theorem supplier73 {s : Finset ℕ} {p : ℕ} (hs : Good s)
    (hp : p ∈ active s 73) (hw : W p) : p ≡ 1 [MOD 146] := by
  obtain ⟨mem,dv⟩ := Finset.mem_filter.mp hp
  have a := hs p mem
  have d : 73 ∣ p-1 := by
    rw [Spread.Binary.period_eq ⟨a,hw⟩] at dv
    exact dv.trans (ord_dvd a)
  have ge := a.2
  have odd := a.1.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := odd
  exact ((Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mpr (by omega)).symm

/-- If the q-1 nonordinary residues each have a unique large supplier. -/
theorem singleLimit {s u : Finset ℕ} {r n x : ℕ}
    (good : Good s) (cover : Covers s n) (pr : r.Prime)
    (singles : ∀ p ∈ u, ∃ a, alone s r n a p) (hx : hole s r n x)
    (extra : ∀ p ∈ u, W p ∧ 2^64 ≤ p) (many : u.card = r-1) :
    fraction (rest s r) n ≤ 1/128 := by
  have e := jointHoles good cover pr singles hx extra
  rw [many] at e
  have pos : (0:ℝ) < ↑(r-1) := by exact_mod_cast Nat.sub_pos_of_lt pr.one_lt
  apply le_of_mul_le_mul_left _ pos
  norm_num at e
  linarith

#print axioms supplier73
#print axioms singleLimit
end FuturePair.Cooperate
