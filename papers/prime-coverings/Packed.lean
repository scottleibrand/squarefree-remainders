import Check
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Verify all weighted class bounds of one modulus with a single
base-B digit packing. Direct use of the kernel. -/
namespace Packed
open GoldbachResidueCoverings.Cert
abbrev Weights := List (ℕ × ℕ)

def B : ℕ := 2097152
def C : ℕ := 1048576

def pack : Weights → ℕ
  | [] => 0
  | (p,w)::xs => w * B^p + pack xs

def lower (q r : ℕ) : Weights → ℕ
  | [] => 0
  | (p,w)::xs => (if p % q ≤ r then w * B^(p%q) else 0) + lower q r xs

lemma bp (r : ℕ) : 0 < B^r := pow_pos (by decide) _
lemma upper (q r : ℕ) (xs : Weights) :
    lower q r xs ≤ sumWeights xs * B^r := by
  induction xs with
  | nil => simp [lower,sumWeights]
  | cons pw xs ih =>
    obtain ⟨p,w⟩ := pw
    rw [lower,sumWeights,add_mul]
    refine Nat.add_le_add ?_ ih
    split
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by assumption))
    exact Nat.zero_le _

lemma hit (q r : ℕ) (xs : Weights) :
    hitWeight false q r xs * B^r ≤ lower q r xs := by
  induction xs with
  | nil => simp [lower,hitWeight]
  | cons pw xs ih =>
    obtain ⟨p,w⟩ := pw
    rw [lower,hitWeight,add_mul]
    refine Nat.add_le_add ?_ ih
    by_cases h : p%q=r
    · simp [covers,h]
    simp [covers,h]

lemma wrap {q : ℕ} (hq : 0 < q) (xs : Weights) :
    pack xs ≡ lower q (q-1) xs [MOD B^q-1] := by
  have e : B^q ≡ 1 [MOD B^q-1] := by
    simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt (bp q))] using
      (show B^q-1+1 ≡ 1 [MOD B^q-1] by simp [Nat.ModEq])
  induction xs with
  | nil => exact Nat.ModEq.rfl
  | cons pw xs ih =>
    obtain ⟨p,w⟩ := pw
    have h : p%q ≤ q-1 := by have := Nat.mod_lt p hq; omega
    rw [pack,lower,ite_eq_left h]
    refine Nat.ModEq.add (Nat.ModEq.mul_left _ ?_) ih
    calc
      B^p = B^(p%q) * (B^q)^(p/q) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ ≡ B^(p%q) [MOD B^q-1] := by
        simpa using (e.pow (p/q)).mul_left (B^(p%q))

lemma no_wrap {q : ℕ} (hq : 0 < q) {xs : Weights} (small : sumWeights xs < C) :
    pack xs % (B^q-1) = lower q (q-1) xs := by
  have bound := (upper q (q-1) xs).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
  have pos := bp (q-1)
  have big : B^q = B^(q-1)*B := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have lt : lower q (q-1) xs < B^q-1 := by
    rw [big]
    unfold C at bound
    change lower q (q-1) xs < B^(q-1)*2097152-1
    omega
  exact Eq.trans (wrap hq xs) (Nat.mod_eq_of_lt lt)

lemma below {q r : ℕ} (hr : r < q) (xs : Weights) :
    lower q (q-1) xs ≡ lower q r xs [MOD B^(r+1)] := by
  induction xs with
  | nil => exact Nat.ModEq.rfl
  | cons pw xs ih =>
    obtain ⟨p,w⟩ := pw
    have h : p%q ≤ q-1 := by have := Nat.mod_lt p (by omega : 0<q); omega
    rw [lower,lower,ite_eq_left h]
    apply Nat.ModEq.add _ ih
    split
    · exact Nat.ModEq.rfl
    · rw [Nat.ModEq,Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow B (by omega)) _)

def rep : ℕ → ℕ
  | 0 => 0
  | n+1 => B^n + rep n

lemma rep_cast {q r : ℕ} (hr : r < q) :
    rep q ≡ rep (r+1) [MOD B^(r+1)] := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : r=q
    · subst q
      exact Nat.ModEq.rfl
    have lt : r<q := by omega
    have div : B^(r+1) ∣ B^q := pow_dvd_pow B lt
    rw [rep]
    exact (Nat.ModEq.add (show B^q ≡ 0 [MOD B^(r+1)] by
      rw [Nat.ModEq,Nat.zero_mod,Nat.mod_eq_zero_of_dvd div]) (ih lt)).trans
        (by rw [zero_add])

lemma rep_size (r : ℕ) : rep r * 2097151 + 1 = B^r := by
  induction r with
  | zero => simp [rep]
  | succ r ih =>
    rw [rep,pow_succ,add_mul,add_assoc,ih]
    exact (Nat.mul_succ (B^r) 2097151).symm

lemma offset (r : ℕ) (v d : ℕ) (small : v ≤ (C-1)*B^r) (hd : d ≤ C) :
    v+d*rep (r+1) < B^(r+1) := by
  have e := Nat.mul_le_mul_right (rep r) hd
  have h := Nat.mul_le_mul_right (B^r) hd
  rw [pow_succ,rep,mul_add]
  have sz := rep_size r
  unfold C at *
  change v+(d*B^r+d*rep r) < B^r*2097152
  omega

lemma digit {q r : ℕ} (lt : r < q) (x v d : ℕ)
    (h : x ≡ v [MOD B^(r+1)]) (small : v ≤ (C-1)*B^r) (hd : d ≤ C)
    (big : C*B^r ≤ v+d*rep (r+1)) :
    (x+d*rep q).testBit (21*r+20) = true := by
  have p : 2^(21*r+20) = C*B^r := by
    rw [pow_add,pow_mul,mul_comm]
    rfl
  have p' : 2^(21*r+20+1) = B^(r+1) := by
    rw [show 21*r+20+1=21*(r+1) by omega,pow_mul]
    rfl
  have h' : (x+d*rep q) % 2^(21*r+20+1) = v+d*rep (r+1) := by
    rw [p']
    exact Eq.trans (h.add ((rep_cast lt).mul_left d)) (Nat.mod_eq_of_lt (offset r v d small hd))
  have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (n:=v+d*rep (r+1)) (i:=21*r+20) (by rw [p]; exact big) (by rw [p']; exact offset r v d small hd)
  rw [← h',Nat.testBit_mod_two_pow] at hb
  simpa only [Nat.lt_succ_self,decide_true,Bool.true_and] using hb

def good (x q a : ℕ) : Bool :=
  decide (0 < q ∧ a < C) &&
    (((x % (B^q-1)+(C-1-a)*rep q) &&& (C*rep q)) == 0)

theorem price {q a : ℕ} {xs : Weights} (small : sumWeights xs < C)
    (ok : good (pack xs) q a) (r : ℕ) (hr : r < q) : hitWeight false q r xs ≤ a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  by_contra! hn
  have marker := digit hr 0 0 C Nat.ModEq.rfl (Nat.zero_le _) le_rfl
    (by rw [zero_add,rep,mul_add];omega)
  have high := Nat.mul_le_mul_right (B^r) (show C ≤ hitWeight false q r xs+(C-1-a) by omega)
  rw [add_mul] at high
  have h1 := hit q r xs
  have h2 := (upper q r xs).trans (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt small))
  have hitbit := digit hr (lower q (q-1) xs) (lower q r xs) (C-1-a)
    (below hr xs) h2 (by omega) (by rw [rep,mul_add];omega)
  have e := ok.2
  rw [no_wrap ok.1.1 small] at e
  rw [zero_add] at marker
  have contra := congrArg (fun n : ℕ => n.testBit (21*r+20)) e
  simp only [Nat.testBit_and,hitbit,marker,Bool.and_self,Nat.zero_testBit] at contra
  contradiction

def marks : List ℕ → ℕ
  | [] => 0
  | p::ps => 2^p ||| marks ps

lemma marks_eq (p : ℕ) (ps : List ℕ) :
    (marks ps).testBit p = true ↔ p ∈ ps := by
  induction ps with
  | nil => simp [marks]
  | cons q ps ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,
      List.mem_cons,eq_comm (a:=q)]

def tally (a : ℕ → ℕ) (xs : Weights) : List ℕ → ℕ
  | [] => 0
  | q::qs => hitWeight false q (a q % q) xs + tally a xs qs

lemma charge (a : ℕ → ℕ) (qs : List ℕ) (p w : ℕ) (xs : Weights) :
    tally a ((p,w)::xs) qs = tally a xs qs +
      ((qs.filter fun q => p%q == a q%q).length)*w := by
  induction qs with
  | nil => simp [tally]
  | cons q qs ih =>
    rw [tally,tally,ih,hitWeight,List.filter_cons]
    by_cases h : p%q=a q%q
    · simp only [covers,Bool.false_eq_true,↓reduceIte,h,Nat.beq_refl,beq_self_eq_true,
        List.length_cons,add_mul,one_mul,Bool.true_and]
      omega
    · simp [covers,h]
      omega

lemma tally_ok {a : ℕ → ℕ} {ps qs : List ℕ}
    (h : Compatible false ps (qs.map fun q => (q, [])) a)
    {xs : Weights} (ok : ∀ e ∈ xs, e.1 ∈ ps) :
    sumWeights xs ≤ tally a xs qs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons pw xs ih =>
    obtain ⟨p,w⟩ := pw
    obtain ⟨q,b,hq,hitq⟩ := h.2 p (ok (p,w) List.mem_cons_self)
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hq
    have he : k=q := congrArg Prod.fst eq
    subst k
    have good : q ∈ (qs.filter fun q => p%q == a q%q) := by
      exact List.mem_filter.mpr ⟨hk,beq_iff_eq.mpr ((covers_eq_true _ _ _ _).mp hitq).2⟩
    have len := List.length_pos_of_mem good
    have le := Nat.mul_le_mul_right w (show 1 ≤ (qs.filter fun q => p%q == a q%q).length from len)
    have tail := ih (fun e he => ok e (List.mem_cons_of_mem _ he))
    rw [sumWeights,charge]
    omega

def prices (x : ℕ) : List ℕ → List ℕ → Bool
  | [],[] => true
  | q::qs,c::cs => good x q c && prices x qs cs
  | _,_ => false

lemma price_all {xs : Weights} (a : ℕ → ℕ) (qs cs : List ℕ) (small : sumWeights xs < C)
    (ok : prices (pack xs) qs cs) : tally a xs qs ≤ cs.sum := by
  induction qs generalizing cs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [prices,Bool.and_eq_true] at ok
      have pos : 0 < q := by
        have v := ok.1
        simp only [good,Bool.and_eq_true,decide_eq_true_eq] at v
        exact v.1.1
      rw [tally,List.sum_cons]
      exact Nat.add_le_add (price small ok.1 _ (Nat.mod_lt _ pos)) (ih _ ok.2)

def enough (ps qs : List ℕ) (xs : Weights) (cs : List ℕ) : Bool :=
  decide (cs.sum < sumWeights xs ∧ sumWeights xs < C) &&
    (xs.all fun e => (marks ps).testBit e.1) && prices (pack xs) qs cs

theorem enough_sound {ps qs : List ℕ} {xs : Weights} {cs : List ℕ}
    (ok : enough ps qs xs cs) : Endpoint.Fails ps qs := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,marks_eq] at ok
  intro a ha
  exact Nat.not_lt_of_ge ((tally_ok ha ok.1.2).trans
    (price_all a qs cs ok.1.1.2 ok.2)) ok.1.1.1

inductive Tree where
  | stop (xs : Weights) (cs : List ℕ)
  | node (children : List Tree)

def check (ps : List ℕ) : List ℕ → Tree → Bool
  | qs, .stop xs cs => enough ps qs xs cs
  | [], .node _ => false
  | q::qs, .node children =>
    decide (0 < q) && (List.range q).all fun r =>
      check (ps.filter (fun p => p%q != r)) qs (children[r]?.getD (.stop [] []))

theorem sound {ps qs : List ℕ} (tree : Tree) (ok : check ps qs tree = true) :
    Endpoint.Fails ps qs := by
  induction qs generalizing ps tree with
  | nil =>
    cases tree with
    | stop xs cs => exact enough_sound ok
    | node _ => contradiction
  | cons q qs ih =>
    cases tree with
    | stop xs cs => exact enough_sound ok
    | node children =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      exact Endpoint.branch ok.1 (fun r hr => ih _ (ok.2 _ (List.mem_range.mpr hr)))

#print axioms price
#print axioms sound
end Packed
