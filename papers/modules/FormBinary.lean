import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-! Elementary homogeneous binary forms. The degree is an upper index,
so the zero form is homogeneous of any degree. -/
namespace Binary

abbrev Vec := ℤ × ℤ
abbrev Fn := Vec → ℤ

def Hom : ℕ → Fn → Prop
  | 0, F => ∀ x, F x = F (0,0)
  | n+1, F => ∃ G H : Fn, Hom n G ∧ Hom n H ∧ ∀ x, F x = x.1*G x + x.2*H x

variable {m n : ℕ} {F G : Fn}

lemma constant (c : ℤ) : Hom 0 (fun _ => c) := fun _ => rfl

lemma zero (n : ℕ) : Hom n (fun _ => 0) := by
  induction n with
  | zero => exact constant 0
  | succ _ ih => exact ⟨_,_,ih,ih,fun x => by simp⟩

lemma lin (a b : ℤ) : Hom 1 (fun x => a*x.1+b*x.2) :=
  ⟨_,_,constant a,constant b,fun _ => by ring⟩

lemma fst : Hom 1 Prod.fst := by simpa using lin 1 0
lemma snd : Hom 1 Prod.snd := by simpa using lin 0 1

lemma Hom.add (hf : Hom n F) (hg : Hom n G) : Hom n (fun z => F z + G z) := by
  induction n generalizing F G with
  | zero => exact fun z => by dsimp only; rw [show F z = _ from hf z,show G z = _ from hg z]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := hf
    obtain ⟨u,v,hu,hv,e⟩ := hg
    exact ⟨_,_,ih ha hu,ih hb hv,fun x => by dsimp only; rw [h x,e x];ring⟩

lemma Hom.scale (hf : Hom n F) (b : ℤ) : Hom n (fun z => b*F z) := by
  induction n generalizing F with
  | zero => exact fun z => by dsimp only; rw [show F z = _ from hf z]
  | succ n ih =>
    obtain ⟨a,c,ha,hc,h⟩ := hf
    exact ⟨_,_,ih ha,ih hc,fun x => by dsimp only; rw [h x];ring⟩

lemma Hom.sub (hf : Hom n F) (hg : Hom n G) : Hom n (fun z => F z-G z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Hom.mul (hf : Hom n F) (hg : Hom m G) : Hom (n+m) (fun z => F z * G z) := by
  induction n generalizing F with
  | zero =>
    have e : F = (fun _ => F (0,0)) := funext (fun x => hf x)
    rw [zero_add,e]
    exact hg.scale _
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := hf
    rw [Nat.succ_add]
    exact ⟨_,_,ih ha,ih hb,fun x => by dsimp only; rw [h x];ring⟩

lemma Hom.power (hf : Hom 1 F) (d : ℕ) : Hom d (fun z => F z ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact constant 1
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

def wedge (v x : Vec) : ℤ := v.2*x.1 - v.1*x.2

lemma hom_wedge (v : Vec) : Hom 1 (wedge v) := by
  unfold wedge
  simpa only [neg_mul,sub_eq_add_neg] using lin v.2 (-v.1)

lemma wedge_self (v : Vec) : wedge v v = 0 := by unfold wedge;ring

lemma wedge_sub (v x y : Vec) : wedge v (x-y) = wedge v x - wedge v y := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma const_eq {f : Fn} (hf : Hom 0 f) (x y : Vec) : f x = f y :=
  (hf x).trans (hf y).symm

end Binary
