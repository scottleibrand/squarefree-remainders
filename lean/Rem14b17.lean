import Basic
namespace Sieve.Rem14b17
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr6547 : Nat.Prime 6547 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr13789 : Nat.Prime 13789 := 
  lucas 7 [2, 2, 3, 3, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr816917 : Nat.Prime 816917 := 
  lucas 2 [2, 2, 131, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr131, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item217336756870038649 : Certify.Good 14 217336756870038649 :=
  ⟨5, by decide, by decide, by decide, success [7, 421, 6547, 13789, 816917] ⟨pr7, pr421, pr6547, pr13789, pr816917, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr16061 : Nat.Prime 16061 := 
  lucas 12 [2, 2, 5, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr21787 : Nat.Prime 21787 := 
  lucas 23 [2, 3, 3631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87149 : Nat.Prime 87149 := 
  lucas 2 [2, 2, 21787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr21787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2614471 : Nat.Prime 2614471 := 
  lucas 3 [2, 3, 5, 87149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr87149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3963538037 : Nat.Prime 3963538037 := 
  lucas 2 [2, 2, 379, 2614471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr379, pr2614471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item217520699536682173 : Certify.Good 14 217520699536682173 :=
  ⟨2, by decide, by decide, by decide, success [3, 17, 67, 16061, 3963538037] ⟨pr3, pr17, pr67, pr16061, pr3963538037, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr13099 : Nat.Prime 13099 := 
  lucas 3 [2, 3, 37, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr235783 : Nat.Prime 235783 := 
  lucas 6 [2, 3, 3, 13099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6761 : Nat.Prime 6761 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr10385500858342373 : Nat.Prime 10385500858342373 := 
  lucas 2 [2, 2, 7, 7, 43, 773, 6761, 235783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr43, pr773, pr6761, pr235783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item218095518025190857 : Certify.Good 14 218095518025190857 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 10385500858342373] ⟨pr3, pr7, pr10385500858342373, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [217336756870038649, 217520699536682173, 218095518025190857]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item217336756870038649 (
  cons item217520699536682173 (
  cons item218095518025190857 (nil)))
end Sieve.Rem14b17
