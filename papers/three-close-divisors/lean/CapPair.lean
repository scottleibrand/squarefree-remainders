import CapFubini
import CapWitness
namespace CapHistory
open Finset PowerBoxes
noncomputable section

def consZ (x : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => x
  | i+1 => f i

def coeffs : Word → ℕ → ℤ
  | [] => fun _ => 0
  | a::s => consZ a (coeffs s)

def total (n : ℕ) (h : Hist) (f : ℕ → ℤ) := ∑ i ∈ range n, (f i : ℝ) * h i

lemma totalStep (n : ℕ) (h : Hist) (a : ℤ) (f : ℕ → ℤ) :
    total (n+1) h (consZ a f) = a*h 0 + total n (dropH 1 h) f := by
  unfold total
  rw [sum_range_succ',add_comm]
  rfl

lemma totalDot (s : Word) (h : Hist) : total s.length h (coeffs s) = dot s h := by
  induction s generalizing h with
  | nil => simp [total,dot]
  | cons a s ih => rw [List.length_cons,coeffs,totalStep,ih];rfl

lemma ternary (s : Word) {n k : ℕ} (hs : s ∈ words n k) :
    ∀ i ∈ range n, coeffs s i ∈ ({-1,0,1} : Finset ℤ) := by
  induction n generalizing s k with
  | zero => simp
  | succ n ih =>
    cases s with
    | nil => simp [coeffs]
    | cons a s =>
      obtain ⟨ha,k',e⟩ : a ∈ ({-1,0,1} : Finset ℤ) ∧ ∃ k', s ∈ words n k' := by
        rcases (exactly ..).mp hs with ⟨rfl,h⟩|⟨h,_,r⟩
        · exact ⟨by decide,k,(exactly ..).mpr h⟩
        · exact ⟨by rcases h with rfl|rfl <;> decide,k-1,(exactly ..).mpr r⟩
      rintro (_|i) hi
      · exact ha
      · exact ih s e i (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi)))

lemma compatible (s d : Word) (hd : d ∈ extWords s) :
    d.length = s.length ∧ ∀ i ∈ range s.length, coeffs d i ∈ Triple.digit (coeffs s i) := by
  induction s generalizing d with
  | nil =>
    simp [extWords] at hd
    simp [hd]
  | cons a s ih =>
    obtain ⟨b,hb,r,hr,rfl⟩ := (extMem ..).mp hd
    obtain ⟨len,dig⟩ := ih r hr
    refine ⟨by simp [len],?_⟩
    rintro (_|i) hi
    · exact hb
    · exact dig i (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi)))

/-- Partial witness. The two differences are realizable, and the pair
is already distinguished. A later nonzero third digit will finish it. -/
def Pair (n : ℕ) (h : Hist) (U V : ℝ) :=
  ∃ s d : ℕ → ℤ, (∀ i ∈ range n, s i ∈ ({-1,0,1} : Finset ℤ) ∧ d i ∈ Triple.digit (s i)) ∧
    (∃ i ∈ range n, s i ≠ 0) ∧ total n h s = U ∧ total n h d = V

theorem beginPair {n k : ℕ} {s d : Word} (hs : s ∈ words n k) (hd : d ∈ extWords s)
    (h : Hist) : Pair (n+1) h (h 0 + dot s (dropH 1 h)) (dot d (dropH 1 h)) := by
  have len := (validInfo ((exactly ..).mp hs)).1
  obtain ⟨len',dig⟩ := compatible s d hd
  rw [len] at dig len'
  refine ⟨consZ 1 (coeffs s),consZ 0 (coeffs d),?_,⟨0,by simp,by simp [consZ]⟩,?_,?_⟩
  · rintro (_|i) hi
    · change (1:ℤ) ∈ ({-1,0,1} : Finset ℤ) ∧ 0 ∈ Triple.digit 1
      decide
    have z := mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi))
    exact ⟨ternary s hs i z,dig i z⟩
  · rw [totalStep,←len,totalDot];simp
  · rw [totalStep,←len',totalDot];simp

lemma pairShift {n : ℕ} {h : Hist} {U V : ℝ} (hp : Pair n (dropH 1 h) U V)
    {a : ℤ} (ha : a ∈ ({-1,0,1}:Finset ℤ)) :
    Pair (n+1) h U (a*h 0+V) := by
  obtain ⟨s,d,z,⟨i,hi,hz⟩,hs,hd⟩ := hp
  refine ⟨consZ 0 s,consZ a d,?_,⟨i+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)),hz⟩,
    by rw [totalStep,hs];simp,by rw [totalStep,hd]⟩
  rintro (_|j) hj
  · exact ⟨by change (0:ℤ) ∈ ({-1,0,1}:Finset ℤ);decide,by simpa [consZ,Triple.digit] using ha⟩
  · exact z j (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hj)))

theorem pairMore {n j k : ℕ} {h : Hist} {U V : ℝ} (hp : Pair n (dropH j h) U V)
    {r : Word} (hr : r ∈ words j k) {b : ℤ} (hb : b = 1 ∨ b = -1) :
    Pair (n+j) h U (b*dot r h+V) := by
  induction j generalizing h r k with
  | zero =>
    have e : r = [] := by simpa [words] using hr
    simpa [e,dot] using hp
  | succ j ih =>
    cases r with
    | nil => have e := (validInfo ((exactly ..).mp hr)).1; simp at e
    | cons a r =>
      have z : a ∈ ({-1,0,1} : Finset ℤ) := ternary _ hr 0 (by simp)
      obtain ⟨k',e⟩ : ∃ k', r ∈ words j k' := by
        rcases (exactly ..).mp hr with ⟨_,e⟩|⟨_,_,e⟩
        · exact ⟨k,(exactly ..).mpr e⟩
        · exact ⟨k-1,(exactly ..).mpr e⟩
      have q : b*a ∈ ({-1,0,1} : Finset ℤ) := by
        simp at z;rcases hb with rfl|rfl <;> rcases z with rfl|rfl|rfl <;> decide
      have p := pairShift (ih (h:=dropH 1 h) (by rw [dropDrop];exact hp) e) q
      change Pair (n+j+1) h U (b*(a*h 0+dot r (dropH 1 h))+V)
      convert p using 1
      push_cast;ring

theorem pairEnd {n : ℕ} {h : Hist} {U V W : ℝ} (hp : Pair n (dropH 1 h) U V)
    {a : ℤ} (ha : a = 1 ∨ a = -1) (hu : |U| < W/2) (hv : |a*h 0+V| < W/2) :
    ¬ Free W (range (n+1)) h := by
  obtain ⟨s,d,z,⟨i,hi,hz⟩,hs,hd⟩ := hp
  apply CapWitness.kill _ h (consZ 0 s) (consZ a d) W _
    ⟨i+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)),hz⟩
    ⟨0,by simp,rfl,show a ≠ 0 by omega⟩
  · change |total (n+1) h (consZ 0 s)| < W/2
    simpa [totalStep,hs] using hu
  · change |total (n+1) h (consZ a d)| < W/2
    rw [totalStep,hd];exact hv
  rintro (_|j) hj
  · change (0:ℤ) ∈ ({-1,0,1}:Finset ℤ) ∧ a ∈ Triple.digit 0
    rcases ha with rfl|rfl <;> decide
  · exact z j (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hj)))

def seedAt (s : Word) (w : ℝ) (hw : 0 < w) (h : Hist) (n : ℕ) :=
  restartModel (extWords s) (extNe s) w hw (fun r => dot r (dropH 1 h)) n

/-- Any subsequent kill for the actual restart set violates triple
freeness. Both orientations of the symmetric patch are included. -/
theorem later {n k j N : ℕ} {s : Word} (hs : s ∈ words n k)
    {w W : ℝ} (hw : 0 < w) (small : w < W/2) (h : Hist)
    (hit : |dropH j h 0 + dot s (dropH 1 (dropH j h))| ≤ w)
    {y : ℝ} (kill : y ∈ (seedAt s w hw (dropH j h) N).build j h N) :
    ¬ Free W (range (n+1+j+1)) (push y h) := by
  obtain ⟨v,hv,z⟩ := (window ..).mp kill
  obtain ⟨d,hd,e⟩ := (patchMem (extWords s) w (y-dot v h)
    (fun r => dot r (dropH 1 (dropH j h)))).mp z
  have a := beginPair hs hd (dropH j h)
  rcases e with e|e
  · apply pairEnd (a:= -1) (h:=push y h) _ (Or.inr rfl) (hit.trans_lt small)
    · change |((-1:ℤ):ℝ)*y + (↑(1:ℤ)*dot v h + dot d (dropH 1 (dropH j h)))| < W/2
      rw [show ((-1:ℤ):ℝ)*y+(↑(1:ℤ)*dot v h+dot d (dropH 1 (dropH j h))) =
        -((y-dot v h)-dot d (dropH 1 (dropH j h))) by push_cast;ring,abs_neg]
      exact e.trans_lt small
    · rw [dropPush 0,dropZero]
      exact pairMore a hv (Or.inl rfl)
  · apply pairEnd (a:=1) (h:=push y h) _ (Or.inl rfl) (hit.trans_lt small)
    · change |((1:ℤ):ℝ)*y + (↑(-1:ℤ)*dot v h + dot d (dropH 1 (dropH j h)))| < W/2
      rw [show ((1:ℤ):ℝ)*y+(↑(-1:ℤ)*dot v h+dot d (dropH 1 (dropH j h))) =
        (y-dot v h)+dot d (dropH 1 (dropH j h)) by push_cast;ring]
      exact e.trans_lt small
    · rw [dropPush 0,dropZero]
      exact pairMore a hv (Or.inr rfl)

theorem freeDrop {n r : ℕ} {W : ℝ} {h : Hist}
    (f : Free W (range (n+r)) h) : Free W (range n) (dropH r h) := by
  let e : ℕ ↪ ℕ := ⟨fun i => i+r,fun _ _ z => Nat.add_right_cancel z⟩
  have inc (U : Finset ℕ) (hu : U ⊆ range n) : U.map e ⊆ range (n+r) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_range.mpr (Nat.add_lt_add_right (mem_range.mp (hu hi)) _)
  intro a ha b hb c hc ab ac bc
  have z := f _ (inc a ha) _ (inc b hb) _ (inc c hc)
    ((map_injective e).ne ab) ((map_injective e).ne ac) ((map_injective e).ne bc)
  simp only [sum_map] at z
  exact z

theorem freeMeas (n : ℕ) (W : ℝ) : MeasurableSet {h | Free W (range n) h} := by
  have m (a b : Finset ℕ) : MeasurableSet {h : Hist |
      W ≤ |(∑ i ∈ a, h i) - ∑ i ∈ b, h i|} := by
    apply measurableSet_le measurable_const
    exact continuous_abs.measurable.comp
      ((Finset.measurable_fun_sum a fun i _ => measurable_pi_apply i).sub
        (Finset.measurable_fun_sum b fun i _ => measurable_pi_apply i))
  simp only [Free,Set.ofPred_forall,Set.ofPred_or]
  repeat' apply MeasurableSet.iInter; intro
  exact (m _ _).union ((m _ _).union (m _ _))
end
end CapHistory
#print axioms CapHistory.later
#print axioms CapHistory.freeDrop
#print axioms CapHistory.freeMeas
