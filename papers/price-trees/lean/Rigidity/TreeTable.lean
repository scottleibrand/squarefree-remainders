import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The local law of branching.tex §4.1. Root types are in lexicographic
order. A word w is represented by the binary numeral 1w, hence the parent
is obtained by division by two. Rows follow forward split order. -/
namespace Rigidity

-- BEGIN depth5.json
-- SHA256 823978475f7d3261ddf297b23a7b2d8e7f93d3e5d486894dbe3a1c7dc7aa5588
def treeDen : ℕ := 1000000000
def treeRatios : List ℕ := [170092635, 116348953, 174419120, 115952235, 169395488, 116716298, 173902029, 116317810]
def treeLaw : List (List (ℕ × List ℕ)) := [
  [(1, [333333333]),
   (2, [384193297, 362701039]),
   (3, [372546606, 366342816]),
   (4, [384191881, 368578225, 367636787]),
   (6, [385476523, 368035088, 367759534]),
   (5, [372544863, 368012737, 367913782]),
   (7, [372883449, 367896637, 367868135]),
   (8, [384191856, 368578037, 367889260, 367883750]),
   (10, [385476632, 368034949, 367833302, 367831689]),
   (12, [384067047, 368646995, 367878699, 367878108]),
   (9, [372544890, 368012713, 367940292, 367940079]),
   (13, [372514892, 368031849, 367811937, 367811875]),
   (14, [385385270, 368015632, 367934112, 367934089]),
   (11, [372883501, 367896622, 367875762, 367875754]),
   (15, [372881000, 367906989, 367884033, 367884030]),
   (16, [384191860, 368578037, 367889252, 367885220, 367885219]),
   (18, [385476631, 368034951, 367833301, 367832122, 367832121]),
   (24, [384194759, 368564969, 367884743, 367880244, 367880244]),
   (20, [384067044, 368647005, 367878699, 367878266, 367878266]),
   (17, [0, 368012713, 367940291, 367940136, 367940136]),
   (26, [385479497, 368033205, 367833738, 367832419, 367832419]),
   (21, [0, 368031850, 367811935, 367811889, 367811889]),
   (25, [0, 368011478, 367939955, 367939482, 367939482]),
   (22, [385385266, 0, 367934115, 367934098, 367934098]),
   (28, [384071160, 368638826, 367873699, 367873524, 367873524]),
   (19, [0, 0, 367875762, 367875756, 367875756]),
   (27, [0, 0, 367875735, 367875685, 367875685]),
   (29, [0, 368030110, 0, 367811098, 367811098]),
   (30, [385385374, 0, 0, 367934088, 367934088]),
   (23, [0, 0, 0, 367884031, 367884031]),
   (31, [0, 0, 0, 0, 367884085])],
  [(1, [333333333]),
   (2, [385477992, 363435118]),
   (3, [372883924, 366609049]),
   (4, [384066987, 368647131, 367681467]),
   (5, [372514847, 368031861, 367755508]),
   (6, [385385240, 368015669, 367913235]),
   (7, [372880986, 367906993, 367878147]),
   (8, [384194760, 368564962, 367884745, 367879092]),
   (10, [385479500, 368033202, 367833737, 367832081]),
   (9, [372548407, 368011477, 367939955, 367939361]),
   (12, [384071160, 368638823, 367873699, 367873479]),
   (11, [372884420, 367896368, 367875735, 367875672]),
   (13, [372516541, 368030110, 367811117, 367811093]),
   (14, [385385376, 368015403, 367934095, 367934086]),
   (15, [372881092, 367906984, 367884087, 367884085]),
   (16, [384191907, 368578419, 367888933, 367884950, 367884950]),
   (20, [384066927, 368647271, 367878761, 367877597, 367877597]),
   (18, [385476410, 368035232, 367833371, 367832943, 367832942]),
   (17, [0, 368012763, 367940268, 367940114, 367940114]),
   (24, [384194669, 368565403, 367884639, 367880159, 367880159]),
   (21, [0, 368031873, 367811900, 367811855, 367811855]),
   (26, [385479407, 368033345, 367833728, 367832415, 367832415]),
   (22, [385385208, 0, 367934169, 367934152, 367934152]),
   (19, [0, 0, 367875771, 367875765, 367875765]),
   (25, [0, 368011522, 367939942, 367939471, 367939471]),
   (28, [384071158, 368638838, 367873696, 367873521, 367873521]),
   (23, [0, 0, 0, 367884033, 367884033]),
   (29, [0, 368030112, 367811113, 0, 367811063]),
   (27, [0, 0, 367875738, 0, 367875720]),
   (30, [385385369, 0, 0, 0, 367934094]),
   (31, [0, 0, 0, 0, 367884086])],
  [(1, [333333333]),
   (2, [384069070, 362630040]),
   (3, [372515692, 366318486]),
   (4, [384194714, 368565182, 367626255]),
   (6, [385479454, 368033273, 367758019]),
   (5, [372548351, 368011499, 367912807]),
   (7, [372884397, 367896377, 367867907]),
   (8, [384191906, 368578413, 367888938, 367883443]),
   (12, [384066928, 368647266, 367878762, 367877155]),
   (10, [385476414, 368035227, 367833370, 367832779]),
   (9, [372544836, 368012762, 367940268, 367940056]),
   (13, [372514803, 368031873, 367811901, 367811839]),
   (14, [385385210, 368015707, 367934168, 367934145]),
   (11, [372883396, 367896652, 367875771, 367875763]),
   (15, [372880971, 367906997, 367884035, 367884033]),
   (16, [384191852, 368578037, 367889267, 367885230, 367885229]),
   (24, [384194761, 368564956, 367884747, 367880247, 367880247]),
   (18, [385476634, 368034947, 367833302, 367832121, 367832121]),
   (20, [384067050, 368646984, 367878699, 367878266, 367878266]),
   (17, [0, 368012712, 367940292, 367940136, 367940136]),
   (26, [385479504, 368033199, 367833736, 367832418, 367832418]),
   (25, [0, 368011476, 367939955, 367939482, 367939482]),
   (21, [0, 368031848, 367811939, 367811894, 367811894]),
   (28, [384071161, 368638820, 367873699, 367873524, 367873524]),
   (22, [385385274, 0, 367934110, 367934093, 367934093]),
   (19, [0, 0, 367875762, 367875756, 367875756]),
   (27, [0, 0, 367875735, 367875685, 367875685]),
   (29, [0, 368030110, 0, 367811099, 367811099]),
   (30, [385385378, 0, 0, 367934087, 367934087]),
   (23, [0, 0, 0, 367884031, 367884031]),
   (31, [0, 0, 0, 0, 367884085])],
  [(1, [333333333]),
   (2, [385385306, 363382166]),
   (3, [372881038, 366607843]),
   (4, [384071159, 368638830, 367674957]),
   (5, [372516539, 368030111, 367754284]),
   (6, [385385373, 368015408, 367913003]),
   (7, [372881091, 367906985, 367878148]),
   (8, [384194669, 368565403, 367884639, 367878997]),
   (10, [385479407, 368033345, 367833727, 367832074]),
   (9, [372548294, 368011522, 367939942, 367939349]),
   (12, [384071158, 368638838, 367873696, 367873476]),
   (13, [372516538, 368030112, 367811113, 367811050]),
   (11, [372884374, 367896387, 367875738, 367875715]),
   (14, [385385369, 368015412, 367934101, 367934092]),
   (15, [372881089, 367906985, 367884088, 367884085]),
   (16, [384191905, 368578407, 367888944, 367884958, 367884957]),
   (20, [384066929, 368647261, 367878762, 367877597, 367877597]),
   (18, [385476418, 368035223, 367833370, 367832941, 367832940]),
   (17, [0, 368012762, 367940269, 367940115, 367940115]),
   (24, [384194669, 368565403, 367884639, 367880159, 367880159]),
   (21, [0, 368031872, 367811902, 367811857, 367811857]),
   (26, [385479407, 368033345, 367833727, 367832415, 367832415]),
   (22, [385385212, 0, 367934167, 367934150, 367934150]),
   (25, [0, 368011522, 367939942, 367939471, 367939471]),
   (28, [384071158, 368638837, 367873696, 367873521, 367873521]),
   (19, [0, 0, 367875771, 367875765, 367875765]),
   (29, [0, 368030112, 367811113, 367811063, 367811063]),
   (27, [0, 0, 367875738, 367875720, 367875720]),
   (23, [0, 0, 0, 367884033, 367884033]),
   (30, [385385369, 0, 0, 0, 367934094]),
   (31, [0, 0, 0, 0, 367884086])]]
-- END depth5.json

/-- Membership in the subtree of u among vertices of depth at most four. -/
def treeBelow (u x : ℕ) : Bool :=
  (x == u) || (x / 2 == u) || (x / 4 == u) || (x / 8 == u) || (x / 16 == u)

/-- A non-root stop needs a fixed vertex under the next ancestor but
outside the current subtree. It must occur later in forward order. -/
def treePossible (w h : ℕ) (later : List (ℕ × List ℕ)) : Bool :=
  (h == w.log2) || later.any (fun x =>
    treeBelow (w / 2^(h+1)) x.1 && !(treeBelow (w / 2^h) x.1))

def treeRowCheck (w : ℕ) (row : List ℕ) (later : List (ℕ × List ℕ)) : Bool :=
  (row.length == w.log2 + 1) &&
  (List.range (w.log2+1)).all fun h =>
    let p := row.getD h 0
    decide (p < treeDen) && (decide (0 < p) || !treePossible w h later)

def treeBlockCheck : List (ℕ × List ℕ) → Bool
  | [] => true
  | (w, row) :: later => treeRowCheck w row later && treeBlockCheck later

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
theorem treeTableChecked : treeLaw.all treeBlockCheck = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
theorem treeTableDomain :
    treeLaw.length = 4 ∧
    (treeLaw.all fun rows => (rows.length == 31) &&
      (List.range 31).all (fun n => rows.any fun r => r.1 == n+1)) = true := by
  decide +kernel

theorem treeRatioBox :
    treeRatios.length = 8 ∧
    (treeRatios.all fun n => decide (115000000 < n ∧ n < 175000000)) = true := by
  decide +kernel

/-- Every word 1 through 31 has an actual row, for every type. -/
theorem treeRowExists (i : ℕ) (hi : i < 4) (w : ℕ) (hw : w < 31) :
    ∃ (row : List ℕ) (pre later : List (ℕ × List ℕ)), treeLaw[i]'(treeTableDomain.1.symm ▸ hi) =
      pre ++ (w+1, row) :: later := by
  have hi' : i < treeLaw.length := by rw [treeTableDomain.1]; exact hi
  have h := List.all_eq_true.mp treeTableDomain.2 _ (List.getElem_mem hi')
  have e := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 w (List.mem_range.mpr hw)
  obtain ⟨⟨u,r⟩,hu,he⟩ := List.any_eq_true.mp e
  change (u == w+1) = true at he
  have hu' : u = w+1 := beq_iff_eq.mp he
  subst u
  exact ⟨r,List.mem_iff_append.mp hu⟩

/-- A table entry is positive if its height is possible in the later rows.
The index is checked separately, so no default value can be used. -/
theorem treeNumerator {w h : ℕ} {row : List ℕ} (pre later : List (ℕ × List ℕ))
    (ht : pre ++ (w,row) :: later ∈ treeLaw) (hh : h ≤ w.log2)
    (hp : treePossible w h later = true) :
    h < row.length ∧ 0 < row.getD h 0 ∧ row.getD h 0 < treeDen := by
  have hcheck := List.all_eq_true.mp treeTableChecked _ ht
  have entry : treeRowCheck w row later = true := by
    clear ht
    induction pre with
    | nil => exact (Bool.and_eq_true _ _ ▸ hcheck).1
    | cons a pre ih =>
      rcases a with ⟨x,y⟩
      exact ih (Bool.and_eq_true _ _ ▸ hcheck).2
  unfold treeRowCheck at entry
  rw [Bool.and_eq_true, beq_iff_eq] at entry
  have hh' := Nat.lt_succ_of_le hh
  have e := List.all_eq_true.mp entry.2 h (List.mem_range.mpr hh')
  simp [hp] at e
  exact ⟨entry.1.symm ▸ hh', e.2, e.1⟩

def treeErase (w : ℕ) (s : List ℕ) : List ℕ :=
  s.filter fun v => v != 2*w && v != 2*w+1

/-- Reverse traversal, allowing arbitrary fixed/free decisions. An inactive
tail is represented by declaring every vertex on it free. -/
def treeState (marked : ℕ → Bool) : List (ℕ × List ℕ) → List ℕ
  | [] => []
  | (v,_) :: tail =>
    let rest := treeErase v (treeState marked tail)
    if marked v then v :: rest else rest

theorem treeState_later (marked : ℕ → Bool) (tail : List (ℕ × List ℕ))
    (x : ℕ) (hx : x ∈ treeState marked tail) : ∃ row, (x,row) ∈ tail := by
  induction tail with
  | nil => simp [treeState] at hx
  | cons p tail ih =>
    rcases p with ⟨v,r⟩
    have aux (hy : x ∈ treeErase v (treeState marked tail)) :
        ∃ row, (x,row) ∈ (v,r) :: tail := by
      obtain ⟨row,hrow⟩ := ih (List.mem_filter.mp hy).1
      exact ⟨row,List.mem_cons_of_mem _ hrow⟩
    simp only [treeState] at hx
    split at hx
    · rcases List.mem_cons.mp hx with e|hy
      · subst x
        exact ⟨r,List.mem_cons_self⟩
      · exact aux hy
    · exact aux hx

def treeClear (w h : ℕ) (s : List ℕ) : Prop :=
  ∀ v ∈ s, treeBelow (w / 2^h) v = false

def treeStop (w h : ℕ) (s : List ℕ) : Prop :=
  h ≤ w.log2 ∧ treeClear w h s ∧
    ∀ i : ℕ, i ≤ w.log2 → treeClear w i s → i ≤ h

theorem treeStop_possible {w h : ℕ} (marked : ℕ → Bool) (later : List (ℕ × List ℕ))
    (hs : treeStop w h (treeErase w (treeState marked later))) :
    treePossible w h later = true := by
  unfold treePossible
  rw [Bool.or_eq_true, beq_iff_eq]
  rcases hs.1.eq_or_lt with e|lt
  · exact Or.inl e
  right
  have obs : ¬ treeClear w (h+1) (treeErase w (treeState marked later)) :=
    fun emp => (Nat.not_succ_le_self h) (hs.2.2 _ lt emp)
  unfold treeClear at obs
  push Not at obs
  obtain ⟨x,hx,inside⟩ := obs
  obtain ⟨r,hr⟩ := treeState_later marked later x (List.mem_filter.mp hx).1
  refine List.any_eq_true.mpr ⟨(x,r), hr, ?_⟩
  simp [hs.2.1 x hx, inside]

/-- The zero and both signed outcomes in the two-free case form a
strictly positive normalized law at the actual maximal cleared height. -/
theorem treeLaw_valid {w h : ℕ} {row : List ℕ} (pre later : List (ℕ × List ℕ))
    (ht : pre ++ (w,row) :: later ∈ treeLaw) (marked : ℕ → Bool)
    (hs : treeStop w h (treeErase w (treeState marked later))) :
    let p := (row.getD h 0 : ℝ) / treeDen
    h < row.length ∧ 0 < p ∧ p < 1 ∧ 0 < (1-p)/2 ∧ p + (1-p)/2 + (1-p)/2 = 1 := by
  obtain ⟨hl,hpos,hlt⟩ := treeNumerator pre later ht hs.1 (treeStop_possible marked later hs)
  have h₀ : 0 < (row.getD h 0 : ℝ) := by exact_mod_cast hpos
  have h₁ : (row.getD h 0 : ℝ) < treeDen := by exact_mod_cast hlt
  have hd := h₀.trans h₁
  have hp := (div_lt_one hd).mpr h₁
  exact ⟨hl,div_pos h₀ hd, hp, by linarith, by linarith⟩


/-- Setting every possible mark gives a superset of the fixed positions. -/
theorem treeState_max (marked : ℕ → Bool) (tail : List (ℕ × List ℕ)) :
    treeState marked tail ⊆ treeState (fun _ => true) tail := by
  induction tail with
  | nil => exact List.Subset.refl _
  | cons p tail ih =>
    rcases p with ⟨w,r⟩
    intro x hx
    have aux (hy : x ∈ treeErase w (treeState marked tail)) :
        x ∈ treeErase w (treeState (fun _ => true) tail) := by
      obtain ⟨hm,hf⟩ := List.mem_filter.mp hy
      exact List.mem_filter.mpr ⟨ih hm,hf⟩
    simp only [treeState, ite_true, List.mem_cons] at hx ⊢
    split at hx
    · exact (List.mem_cons.mp hx).imp_right aux
    · exact Or.inr (aux hx)

/-- After the two children are removed, no later fixed vertex lies under w. -/
def treeClearedCheck : List (ℕ × List ℕ) → Bool
  | [] => true
  | (w,_) :: later =>
    (treeErase w (treeState (fun _ => true) later)).all (fun x => !(treeBelow w x)) &&
    treeClearedCheck later

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
theorem treeClearedTable : treeLaw.all treeClearedCheck = true := by
  decide +kernel

theorem treeStop_exists {w : ℕ} {row : List ℕ} (pre later : List (ℕ × List ℕ))
    (ht : pre ++ (w,row) :: later ∈ treeLaw) (marked : ℕ → Bool) :
    ∃ h, treeStop w h (treeErase w (treeState marked later)) := by
  classical
  have allCheck := List.all_eq_true.mp treeClearedTable _ ht
  have clearAll : (treeErase w (treeState (fun _ => true) later)).all
      (fun x => !(treeBelow w x)) = true := by
    clear ht
    induction pre with
    | nil => exact (Bool.and_eq_true _ _ ▸ allCheck).1
    | cons a pre ih =>
      rcases a with ⟨x,y⟩
      exact ih (Bool.and_eq_true _ _ ▸ allCheck).2
  let P := fun i => treeClear w i (treeErase w (treeState marked later))
  have h0 : P 0 := by
    intro x hx
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hx
    have hmax : x ∈ treeErase w (treeState (fun _ => true) later) :=
      List.mem_filter.mpr ⟨treeState_max marked later hm,hf⟩
    simpa using List.all_eq_true.mp clearAll x hmax
  exact ⟨Nat.findGreatest P w.log2,Nat.findGreatest_le _,
    Nat.findGreatest_spec (Nat.zero_le _) h0, fun _ hi hp => Nat.le_findGreatest hi hp⟩

/-- Nonvacuous normalized transition for any type, word and history.
The history may even contain arbitrary free/fixed decisions. -/
theorem treeLaw_total (i : ℕ) (hi : i < 4) (w : ℕ) (hw : w < 31) (marked : ℕ → Bool) :
    ∃ (row : List ℕ) (pre later : List (ℕ × List ℕ)) (h : ℕ),
      treeLaw[i]'(treeTableDomain.1.symm ▸ hi) = pre ++ (w+1, row) :: later ∧
      treeStop (w+1) h (treeErase (w+1) (treeState marked later)) ∧
      let p := (row.getD h 0 : ℝ) / treeDen
      h < row.length ∧ 0 < p ∧ p < 1 ∧ 0 < (1-p)/2 ∧ p + (1-p)/2 + (1-p)/2 = 1 := by
  obtain ⟨row,pre,later,e⟩ := treeRowExists i hi w hw
  have ht : pre ++ (w+1,row) :: later ∈ treeLaw := e ▸ List.getElem_mem _
  obtain ⟨h,hs⟩ := treeStop_exists pre later ht marked
  exact ⟨row,pre,later,h,e,hs,treeLaw_valid pre later ht marked hs⟩

/-- The inactive suffix contributes no fixed representative, so every active
prefix is covered without changing the checked table. -/
theorem treeState_padding (marked : ℕ → Bool) (active inactive : List (ℕ × List ℕ))
    (hoff : ∀ v ∈ inactive, marked v.1 = false) :
    treeState marked (active ++ inactive) = treeState marked active := by
  have empty : treeState marked inactive = [] := by
    induction inactive with
    | nil => rfl
    | cons p tail ih =>
      rcases p with ⟨v,r⟩
      have h : marked v = false := hoff (v,r) List.mem_cons_self
      have ht := ih (fun x hx => hoff x (List.mem_cons_of_mem _ hx))
      simp [treeState,h,ht,treeErase]
  induction active with
  | nil => exact empty
  | cons p tail ih =>
    rcases p with ⟨v,r⟩
    simp only [List.cons_append,treeState,ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
theorem treeTableSize :
    let entries := treeLaw.flatMap fun rows => rows.flatMap Prod.snd
    entries.length = 516 ∧ (entries.filter (· == 0)).length = 78 := by
  decide +kernel

end Rigidity
