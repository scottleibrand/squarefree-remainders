import ZeroOmit

/-! Retain only the d top periods. Their scaled value is compared against one binary slice number. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open DyadicEdge (root root_eq)
variable {w u d b L : ℕ}

lemma top_band (cy : cycle B T) (e : h = w+d*T) (lt : i < 2^h) (size : k+d = h+1) :
    (screened B (h+1) k (input h i)).Nonempty ↔
      ∃ s ∈ page B (d*T) d (root B w i), i ≤ 2^w * value s := by
  have fit : w+1+d*T = h+1 := by omega
  have scale (s : Finset ℕ) : value (raise (w+1) s) = 2*(2^w*value s) := by
    rw [raise_val,pow_succ',mul_assoc]
  rw [mirror lt size (root_eq B w i)]
  constructor
  · rintro ⟨t,m,cut⟩
    obtain ⟨v,mv,l,pos⟩ := maximize cy m fit
    let s := v.image (fun j => j-(w+1))
    have back : raise (w+1) s = v := by
      unfold raise s
      rw [image_image]
      refine (image_congr (g:=id) (fun a ma => ?_)).trans image_id
      exact Nat.add_sub_of_le (pos a ma).le
    have ps (j : ℕ) (hj : j ∈ s) : 0 < j := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact Nat.sub_pos_of_lt (pos a ha)
    refine ⟨s,(raised _ (w+1) _ _ _ _ ps).mp ?_,?_⟩
    · rwa [back,fit]
    have pay := cut.trans l
    rw [← back,scale] at pay
    omega
  rintro ⟨s,m,z⟩
  have pos (j) (j' : j ∈ s) := (slots_mem.mp ((layer_mem.mp (mem_filter.mp m).1).1 j')).1
  have g := (raised B (w+1) _ _ _ _ pos).mpr m
  rw [fit] at g
  exact ⟨_,g,by rw [scale]; omega⟩

def upper (B L d b x : ℕ) := flag (¬∃ s ∈ page B L d x, b < value s)

lemma upper_mod (L d b : ℕ) (m : x ≡ y [MOD modulus B]) :
    upper B L d b x = upper B L d b y := by
  simp only [upper,page,mem_filter,test_eq m]

lemma slice_fit (lt : b < 2^L) (hi : j < 2^w) (eq : h = w+L) :
    b*2^w+j < 2^h := by
  have a := Nat.mul_le_mul_right (2^w) lt
  rw [Nat.succ_mul] at a
  rw [eq,add_comm w L,pow_add]
  omega

lemma upper_formula (cy : cycle B T) (e : h = w+d*T)
    (size : k+d = h+1) (lt : b < 2^(d*T)) (hj : 0 < j) (hi : j < 2^w) :
    blank B h k (input h (b*2^w+j)) =
      upper B (d*T) d b (root B w (b*2^w+j)) := by
  have cut (s : Finset ℕ) : b*2^w+j ≤ 2^w * value s ↔ b < value s := by
    rw [Nat.mul_comm (2^w)]
    constructor
    · intro m
      by_contra! g
      have := Nat.mul_le_mul_right (2^w) g
      omega
    intro g
    have z := Nat.mul_le_mul_right (2^w) g
    rw [Nat.succ_mul] at z
    omega
  rw [blank,upper,top_band cy e (slice_fit lt hi e) size]
  simp only [cut]

#print axioms top_band
#print axioms upper_formula

end
end NoHit
