import EdgeSlice

/-! Retain a split family with its true weight. The target is the completed sum minus the input, modulo the finite sieve. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open Terminal TerminalStatement
def target (B n : ℕ) (s : Finset ℕ) :=
  if value s < n then opposite B (n-value s) else value s - n
def choices (h r n : ℕ) (s : Finset ℕ) :=
  if value s < n then layer (run h s) r else high (run h s) r (value s-n)

lemma target_odd (odd : Odd n) (m : s ∈ layer h k) : Odd (target B n s) := by
  have ev := even_value s (layer_mem.mp m).1
  rw [target]
  split
  · exact opposite_odd _ (Nat.Odd.sub_even (by omega) odd ev)
  rw [Nat.odd_iff] at odd ⊢
  rw [Nat.even_iff] at ev
  omega

lemma target_residue (B n : ℕ) (s : Finset ℕ) :
    n + target B n s ≡ value s [MOD modulus B] := by
  rw [target]
  split
  next l =>
    have p := (Terminal.zero B (n-value s)).add_left (value s)
    rwa [← add_assoc,Nat.add_sub_of_le l.le,add_zero] at p
  next l => rw [Nat.add_sub_of_le (le_of_not_gt l)]

lemma turn (B n : ℕ) (inc : t ⊆ s) :
    test B n t ↔ test B (target B n s) (s \ t) := by
  have eq : value t + value (s \ t) = value s := by rw [add_comm]; exact sum_sdiff inc
  have p (q : ℕ) (pr : q.Prime) (g : 2 < q) (l : q ≤ B) :
      value t ≡ n [MOD q^2] ↔ value (s \ t) ≡ target B n s [MOD q^2] := by
    have z := Nat.ModEq.of_dvd (divides ⟨pr,g⟩ l) (target_residue B n s)
    rw [← eq] at z
    refine ⟨fun a => Nat.ModEq.add_left_cancel' n (((a.add_right _).symm.trans z.symm)),?_⟩
    intro a
    have v := (a.add_left (value t)).symm.trans z.symm
    rw [add_comm (value t),add_comm n] at v
    exact Nat.ModEq.add_left_cancel' _ v
  exact ⟨fun f q pr g l a => f q pr g l ((p q pr g l).mpr a),
    fun f q pr g l a => f q pr g l ((p q pr g l).mp a)⟩

lemma group (xs : s ∈ layer h (k+r)) (n : ℕ) (P Q : Finset ℕ → Prop)
    (eq : ∀ t ⊆ s, P t ↔ Q (s \ t)) :
    size (part h ((viable h k n).filter P) s) = size ((choices h r n s).filter Q) := by
  obtain ⟨inc,len⟩ := layer_mem.mp xs
  have mem (t) (sub : t ⊆ s) :
      value t < n ↔ (value s < n ∨ value s-n < value (s \ t)) := by
    have a : value (s \ t)+value t = value s := sum_sdiff sub
    omega
  have ch (u) : u ∈ choices h r n s ↔
      u ∈ layer (run h s) r ∧ (value s < n ∨ value s-n < value u) := by
    unfold choices
    split <;> simp_all only [high,mem_filter,true_or,and_true,false_or]
  rw [size,size,Nat.cast_inj]
  apply card_bij (fun t _ => s \ t)
  · intro t ht
    obtain ⟨v,sub,ok⟩ := mem_filter.mp ht
    obtain ⟨m,p⟩ := mem_filter.mp v
    obtain ⟨g,lt⟩ := mem_filter.mp m
    have d := (layer_mem.mp g).2
    exact mem_filter.mpr ⟨(ch _).mpr ⟨layer_mem.mpr ⟨ok,by
      rw [card_sdiff_of_subset sub,len,d,Nat.add_sub_cancel_left]⟩,(mem t sub).mp lt⟩,
      (eq t sub).mp p⟩
  · intro a ha b hb e
    have z := congrArg (fun u => s \ u) e
    simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp ha).2.1,
      Finset.sdiff_sdiff_eq_self (mem_filter.mp hb).2.1] using z
  intro u hu
  obtain ⟨a,ok⟩ := mem_filter.mp hu
  obtain ⟨m,cut⟩ := (ch _).mp a
  obtain ⟨p,sz⟩ := layer_mem.mp m
  have sub := p.trans (filled h s)
  have l : (s \ u).card = k := by rw [card_sdiff_of_subset sub,len,sz,Nat.add_sub_cancel]
  have b := Finset.sdiff_sdiff_eq_self sub
  exact ⟨s \ u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨layer_mem.mpr ⟨sdiff_subset.trans inc,l⟩,(mem _ sdiff_subset).mpr (by rwa [b])⟩,
    (eq _ sdiff_subset).mpr (by rwa [b])⟩,sdiff_subset,by rwa [b]⟩,b⟩

lemma group_size (xs : s ∈ layer h (k+r)) (n : ℕ) :
    size (part h (viable h k n) s) = size (choices h r n s) := by
  simpa only [filter_true] using group xs n (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)

lemma group_count (xs : s ∈ layer h (k+r)) (B n : ℕ) :
    size (part h (screened B h k n) s) = count B (target B n s) (choices h r n s) :=
  group xs n _ _ (fun _ sub => turn B n sub)

#print axioms turn
#print axioms group_size
#print axioms group_count
end
end EdgeLaw
