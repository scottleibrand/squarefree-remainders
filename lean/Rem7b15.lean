import Basic
namespace Sieve.Rem7b15
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item44977867363429603 : PrimeCert.Good 11 44977867363429603 :=
  composite 9619 (by decide +kernel)
theorem item44980244342785231 : PrimeCert.Good 11 44980244342785231 :=
  composite 107 (by decide +kernel)
theorem item45000662925507451 : PrimeCert.Good 11 45000662925507451 :=
  composite 37 (by decide +kernel)
theorem item45044220933910879 : PrimeCert.Good 11 45044220933910879 :=
  composite 137 (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr6417353 : Nat.Prime 6417353 := 
  lucas 3 [2, 2, 2, 29, 139, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr139, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12834707 : Nat.Prime 12834707 := 
  lucas 2 [2, 6417353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6417353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr57622057 : Nat.Prime 57622057 := 
  lucas 7 [2, 2, 2, 3, 31, 41, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr41, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item45113295318272287 : PrimeCert.Good 11 45113295318272287 :=
  fun _ => ⟨11, by decide, by decide, success [61, 12834707, 57622057] ⟨pr61, pr12834707, pr57622057, trivial⟩ (by decide +kernel)⟩
theorem item45119378499101251 : PrimeCert.Good 11 45119378499101251 :=
  composite 307 (by decide +kernel)
theorem item45150616340830807 : PrimeCert.Good 11 45150616340830807 :=
  composite 20921 (by decide +kernel)
theorem item45161200570404823 : PrimeCert.Good 11 45161200570404823 :=
  composite 92269 (by decide +kernel)
theorem item45172429446633631 : PrimeCert.Good 11 45172429446633631 :=
  composite 29399 (by decide +kernel)
theorem item45176359599099079 : PrimeCert.Good 11 45176359599099079 :=
  composite 13 (by decide +kernel)
theorem item45255917861946079 : PrimeCert.Good 11 45255917861946079 :=
  composite 109 (by decide +kernel)
theorem item45296884726214479 : PrimeCert.Good 11 45296884726214479 :=
  composite 43 (by decide +kernel)
theorem item45323423207373931 : PrimeCert.Good 11 45323423207373931 :=
  composite 29 (by decide +kernel)
theorem item45402526453775803 : PrimeCert.Good 11 45402526453775803 :=
  composite 13 (by decide +kernel)
theorem item45513848721442903 : PrimeCert.Good 11 45513848721442903 :=
  composite 67 (by decide +kernel)
theorem item45526391157263587 : PrimeCert.Good 11 45526391157263587 :=
  composite 229 (by decide +kernel)
theorem item45560496153461587 : PrimeCert.Good 11 45560496153461587 :=
  composite 5839 (by decide +kernel)
theorem item45597263983705627 : PrimeCert.Good 11 45597263983705627 :=
  composite 709 (by decide +kernel)
theorem item45743217303021739 : PrimeCert.Good 11 45743217303021739 :=
  composite 270239 (by decide +kernel)
theorem item45818224293473431 : PrimeCert.Good 11 45818224293473431 :=
  composite 426551 (by decide +kernel)
theorem item45828929505148927 : PrimeCert.Good 11 45828929505148927 :=
  composite 83 (by decide +kernel)
theorem item45846550046605039 : PrimeCert.Good 11 45846550046605039 :=
  composite 89 (by decide +kernel)
theorem item45889434403550791 : PrimeCert.Good 11 45889434403550791 :=
  composite 103872305893 (by decide +kernel)
theorem item45965452054617439 : PrimeCert.Good 11 45965452054617439 :=
  composite 43 (by decide +kernel)
theorem item46037367417539383 : PrimeCert.Good 11 46037367417539383 :=
  composite 2333 (by decide +kernel)
theorem item46067663343142627 : PrimeCert.Good 11 46067663343142627 :=
  composite 113 (by decide +kernel)
theorem item46112496621751627 : PrimeCert.Good 11 46112496621751627 :=
  composite 89 (by decide +kernel)
theorem item46172409154862803 : PrimeCert.Good 11 46172409154862803 :=
  composite 109 (by decide +kernel)
theorem item46196890855249327 : PrimeCert.Good 11 46196890855249327 :=
  composite 317 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1973 : Nat.Prime 1973 := by norm_num
theorem pr182368337 : Nat.Prime 182368337 := 
  lucas 3 [2, 2, 2, 2, 53, 109, 1973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr53, pr109, pr1973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7307134526917 : Nat.Prime 7307134526917 := 
  lucas 5 [2, 2, 3, 3, 3, 7, 53, 182368337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr53, pr182368337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46290697228019203 : PrimeCert.Good 11 46290697228019203 :=
  fun _ => ⟨3, by decide, by decide, success [5, 7, 181, 7307134526917] ⟨pr5, pr7, pr181, pr7307134526917, trivial⟩ (by decide +kernel)⟩
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr71413 : Nat.Prime 71413 := 
  lucas 2 [2, 2, 3, 11, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7699 : Nat.Prime 7699 := by norm_num
theorem pr323359 : Nat.Prime 323359 := 
  lucas 3 [2, 3, 7, 7699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46308954266131937 : Nat.Prime 46308954266131937 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 2161, 71413, 323359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr2161, pr71413, pr323359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46308954266131939 : PrimeCert.Good 11 46308954266131939 :=
  fun _ => ⟨1, by decide, by decide, success [46308954266131937] ⟨pr46308954266131937, trivial⟩ (by decide +kernel)⟩
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr67759 : Nat.Prime 67759 := 
  lucas 6 [2, 3, 23, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr11030504921 : Nat.Prime 11030504921 := 
  lucas 3 [2, 2, 2, 5, 101, 1307, 2089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr101, pr1307, pr2089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46339790942406419 : Nat.Prime 46339790942406419 := 
  lucas 2 [2, 31, 67759, 11030504921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr67759, pr11030504921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46339790942406427 : PrimeCert.Good 11 46339790942406427 :=
  fun _ => ⟨3, by decide, by decide, success [46339790942406419] ⟨pr46339790942406419, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr16993 : Nat.Prime 16993 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 3, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr151573 : Nat.Prime 151573 := 
  lucas 5 [2, 2, 3, 17, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18181 : Nat.Prime 18181 := 
  lucas 2 [2, 2, 3, 3, 5, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3599839 : Nat.Prime 3599839 := 
  lucas 11 [2, 3, 3, 11, 18181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr18181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46360166379610903 : PrimeCert.Good 11 46360166379610903 :=
  fun _ => ⟨11, by decide, by decide, success [5, 16993, 151573, 3599839] ⟨pr5, pr16993, pr151573, pr3599839, trivial⟩ (by decide +kernel)⟩
theorem item46400895612711439 : PrimeCert.Good 11 46400895612711439 :=
  composite 179 (by decide +kernel)
theorem item46408412215428127 : PrimeCert.Good 11 46408412215428127 :=
  composite 107 (by decide +kernel)
theorem item46443142991726539 : PrimeCert.Good 11 46443142991726539 :=
  composite 102877 (by decide +kernel)
theorem item46472005170884203 : PrimeCert.Good 11 46472005170884203 :=
  composite 83 (by decide +kernel)
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr22697 : Nat.Prime 22697 := 
  lucas 3 [2, 2, 2, 2837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr15761 : Nat.Prime 15761 := 
  lucas 3 [2, 2, 2, 2, 5, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2490239 : Nat.Prime 2490239 := 
  lucas 11 [2, 79, 15761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr15761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2151566497 : Nat.Prime 2151566497 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 2490239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr2490239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73153260899 : Nat.Prime 73153260899 := 
  lucas 2 [2, 17, 2151566497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr2151566497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6641438250498413 : Nat.Prime 6641438250498413 := 
  lucas 2 [2, 2, 22697, 73153260899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr22697, pr73153260899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46490067753489403 : PrimeCert.Good 11 46490067753489403 :=
  fun _ => ⟨9, by decide, by decide, success [7, 6641438250498413] ⟨pr7, pr6641438250498413, trivial⟩ (by decide +kernel)⟩
theorem item46542502912964587 : PrimeCert.Good 11 46542502912964587 :=
  composite 29 (by decide +kernel)
theorem item46564206880757227 : PrimeCert.Good 11 46564206880757227 :=
  composite 32143 (by decide +kernel)
theorem item46604566801165039 : PrimeCert.Good 11 46604566801165039 :=
  composite 21149 (by decide +kernel)
theorem item46650731675845903 : PrimeCert.Good 11 46650731675845903 :=
  composite 6589433 (by decide +kernel)
theorem item46668460649968483 : PrimeCert.Good 11 46668460649968483 :=
  composite 35363 (by decide +kernel)
theorem item46686723464508523 : PrimeCert.Good 11 46686723464508523 :=
  composite 11 (by decide +kernel)
theorem item46691609837358427 : PrimeCert.Good 11 46691609837358427 :=
  composite 3413 (by decide +kernel)
theorem item46711334743314739 : PrimeCert.Good 11 46711334743314739 :=
  composite 22279 (by decide +kernel)
theorem item46756296427292323 : PrimeCert.Good 11 46756296427292323 :=
  composite 17 (by decide +kernel)
theorem item46775606558125327 : PrimeCert.Good 11 46775606558125327 :=
  composite 17713 (by decide +kernel)
theorem item46813055494548823 : PrimeCert.Good 11 46813055494548823 :=
  composite 293 (by decide +kernel)
theorem item46819588479635239 : PrimeCert.Good 11 46819588479635239 :=
  composite 1783 (by decide +kernel)
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr86719 : Nat.Prime 86719 := 
  lucas 6 [2, 3, 97, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr46365881 : Nat.Prime 46365881 := 
  lucas 6 [2, 2, 2, 5, 11, 167, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr167, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46902665063732983 : PrimeCert.Good 11 46902665063732983 :=
  fun _ => ⟨11, by decide, by decide, success [5, 2333, 86719, 46365881] ⟨pr5, pr2333, pr86719, pr46365881, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1618079 : Nat.Prime 1618079 := 
  lucas 11 [2, 7, 7, 11, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr11, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38833897 : Nat.Prime 38833897 := 
  lucas 5 [2, 2, 2, 3, 1618079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1618079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr129629 : Nat.Prime 129629 := 
  lucas 3 [2, 2, 23, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr402886933 : Nat.Prime 402886933 := 
  lucas 2 [2, 2, 3, 7, 37, 129629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr37, pr129629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46937008976303707 : PrimeCert.Good 11 46937008976303707 :=
  fun _ => ⟨2, by decide, by decide, success [3, 38833897, 402886933] ⟨pr3, pr38833897, pr402886933, trivial⟩ (by decide +kernel)⟩
theorem item47030823212812531 : PrimeCert.Good 11 47030823212812531 :=
  composite 1381 (by decide +kernel)
theorem item47047890507626023 : PrimeCert.Good 11 47047890507626023 :=
  composite 8329 (by decide +kernel)
theorem item47080258889339239 : PrimeCert.Good 11 47080258889339239 :=
  composite 127 (by decide +kernel)
theorem item47120520170333887 : PrimeCert.Good 11 47120520170333887 :=
  composite 7127 (by decide +kernel)
theorem item47152615885345951 : PrimeCert.Good 11 47152615885345951 :=
  composite 3539651 (by decide +kernel)
theorem item47216361345017803 : PrimeCert.Good 11 47216361345017803 :=
  composite 1621 (by decide +kernel)
theorem item47219648421554179 : PrimeCert.Good 11 47219648421554179 :=
  composite 83 (by decide +kernel)
theorem item47224007544791023 : PrimeCert.Good 11 47224007544791023 :=
  composite 31 (by decide +kernel)
theorem item47231283870457639 : PrimeCert.Good 11 47231283870457639 :=
  composite 103 (by decide +kernel)
theorem item47231670364927531 : PrimeCert.Good 11 47231670364927531 :=
  composite 7 (by decide +kernel)
theorem item47239437212799703 : PrimeCert.Good 11 47239437212799703 :=
  composite 113 (by decide +kernel)
theorem item47239912781042227 : PrimeCert.Good 11 47239912781042227 :=
  composite 89 (by decide +kernel)
theorem item47255186660139439 : PrimeCert.Good 11 47255186660139439 :=
  composite 67 (by decide +kernel)
theorem item47295805359522679 : PrimeCert.Good 11 47295805359522679 :=
  composite 71 (by decide +kernel)
theorem item47302156014655039 : PrimeCert.Good 11 47302156014655039 :=
  composite 13411 (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr9795572587 : Nat.Prime 9795572587 := 
  lucas 2 [2, 3, 3, 47, 59, 443, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr59, pr443, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item47339504441961379 : PrimeCert.Good 11 47339504441961379 :=
  fun _ => ⟨6, by decide, by decide, success [3, 5, 19, 31, 547, 9795572587] ⟨pr3, pr5, pr19, pr31, pr547, pr9795572587, trivial⟩ (by decide +kernel)⟩
theorem item47365986769152487 : PrimeCert.Good 11 47365986769152487 :=
  composite 67 (by decide +kernel)
theorem item47399049289469203 : PrimeCert.Good 11 47399049289469203 :=
  composite 41 (by decide +kernel)
theorem item47429347970930587 : PrimeCert.Good 11 47429347970930587 :=
  composite 223 (by decide +kernel)
theorem item47517486343163251 : PrimeCert.Good 11 47517486343163251 :=
  composite 899684413 (by decide +kernel)
theorem item47535940023834607 : PrimeCert.Good 11 47535940023834607 :=
  composite 31 (by decide +kernel)
theorem item47583988113001579 : PrimeCert.Good 11 47583988113001579 :=
  composite 23 (by decide +kernel)
theorem item47741152423996627 : PrimeCert.Good 11 47741152423996627 :=
  composite 277 (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr20411 : Nat.Prime 20411 := 
  lucas 6 [2, 5, 13, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr14797 : Nat.Prime 14797 := 
  lucas 2 [2, 2, 3, 3, 3, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137682030623 : Nat.Prime 137682030623 := 
  lucas 5 [2, 73, 101, 631, 14797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr101, pr631, pr14797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item47773874759782903 : PrimeCert.Good 11 47773874759782903 :=
  fun _ => ⟨1, by decide, by decide, success [17, 20411, 137682030623] ⟨pr17, pr20411, pr137682030623, trivial⟩ (by decide +kernel)⟩
theorem item47815691729609239 : PrimeCert.Good 11 47815691729609239 :=
  composite 373 (by decide +kernel)
theorem item47828797716916231 : PrimeCert.Good 11 47828797716916231 :=
  composite 59 (by decide +kernel)
theorem item47843108532944467 : PrimeCert.Good 11 47843108532944467 :=
  composite 641 (by decide +kernel)
theorem item47862609442188487 : PrimeCert.Good 11 47862609442188487 :=
  composite 107 (by decide +kernel)
theorem item47868229080775807 : PrimeCert.Good 11 47868229080775807 :=
  composite 11 (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr31643 : Nat.Prime 31643 := 
  lucas 2 [2, 13, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr14112779 : Nat.Prime 14112779 := 
  lucas 2 [2, 223, 31643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr31643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item47872043860867423 : PrimeCert.Good 11 47872043860867423 :=
  fun _ => ⟨9, by decide, by decide, success [7, 101, 719, 6673, 14112779] ⟨pr7, pr101, pr719, pr6673, pr14112779, trivial⟩ (by decide +kernel)⟩
theorem item47916107852896627 : PrimeCert.Good 11 47916107852896627 :=
  composite 351733 (by decide +kernel)
theorem item47922238453293079 : PrimeCert.Good 11 47922238453293079 :=
  composite 17 (by decide +kernel)
def entries : List ℕ := [44977867363429603, 44980244342785231, 45000662925507451, 45044220933910879, 45113295318272287, 45119378499101251, 45150616340830807, 45161200570404823, 45172429446633631, 45176359599099079, 45255917861946079, 45296884726214479, 45323423207373931, 45402526453775803, 45513848721442903, 45526391157263587, 45560496153461587, 45597263983705627, 45743217303021739, 45818224293473431, 45828929505148927, 45846550046605039, 45889434403550791, 45965452054617439, 46037367417539383, 46067663343142627, 46112496621751627, 46172409154862803, 46196890855249327, 46290697228019203, 46308954266131939, 46339790942406427, 46360166379610903, 46400895612711439, 46408412215428127, 46443142991726539, 46472005170884203, 46490067753489403, 46542502912964587, 46564206880757227, 46604566801165039, 46650731675845903, 46668460649968483, 46686723464508523, 46691609837358427, 46711334743314739, 46756296427292323, 46775606558125327, 46813055494548823, 46819588479635239, 46902665063732983, 46937008976303707, 47030823212812531, 47047890507626023, 47080258889339239, 47120520170333887, 47152615885345951, 47216361345017803, 47219648421554179, 47224007544791023, 47231283870457639, 47231670364927531, 47239437212799703, 47239912781042227, 47255186660139439, 47295805359522679, 47302156014655039, 47339504441961379, 47365986769152487, 47399049289469203, 47429347970930587, 47517486343163251, 47535940023834607, 47583988113001579, 47741152423996627, 47773874759782903, 47815691729609239, 47828797716916231, 47843108532944467, 47862609442188487, 47868229080775807, 47872043860867423, 47916107852896627, 47922238453293079]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item44977867363429603 (
  cons item44980244342785231 (
  cons item45000662925507451 (
  cons item45044220933910879 (
  cons item45113295318272287 (
  cons item45119378499101251 (
  cons item45150616340830807 (
  cons item45161200570404823 (
  cons item45172429446633631 (
  cons item45176359599099079 (
  cons item45255917861946079 (
  cons item45296884726214479 (
  cons item45323423207373931 (
  cons item45402526453775803 (
  cons item45513848721442903 (
  cons item45526391157263587 (
  cons item45560496153461587 (
  cons item45597263983705627 (
  cons item45743217303021739 (
  cons item45818224293473431 (
  cons item45828929505148927 (
  cons item45846550046605039 (
  cons item45889434403550791 (
  cons item45965452054617439 (
  cons item46037367417539383 (
  cons item46067663343142627 (
  cons item46112496621751627 (
  cons item46172409154862803 (
  cons item46196890855249327 (
  cons item46290697228019203 (
  cons item46308954266131939 (
  cons item46339790942406427 (
  cons item46360166379610903 (
  cons item46400895612711439 (
  cons item46408412215428127 (
  cons item46443142991726539 (
  cons item46472005170884203 (
  cons item46490067753489403 (
  cons item46542502912964587 (
  cons item46564206880757227 (
  cons item46604566801165039 (
  cons item46650731675845903 (
  cons item46668460649968483 (
  cons item46686723464508523 (
  cons item46691609837358427 (
  cons item46711334743314739 (
  cons item46756296427292323 (
  cons item46775606558125327 (
  cons item46813055494548823 (
  cons item46819588479635239 (
  cons item46902665063732983 (
  cons item46937008976303707 (
  cons item47030823212812531 (
  cons item47047890507626023 (
  cons item47080258889339239 (
  cons item47120520170333887 (
  cons item47152615885345951 (
  cons item47216361345017803 (
  cons item47219648421554179 (
  cons item47224007544791023 (
  cons item47231283870457639 (
  cons item47231670364927531 (
  cons item47239437212799703 (
  cons item47239912781042227 (
  cons item47255186660139439 (
  cons item47295805359522679 (
  cons item47302156014655039 (
  cons item47339504441961379 (
  cons item47365986769152487 (
  cons item47399049289469203 (
  cons item47429347970930587 (
  cons item47517486343163251 (
  cons item47535940023834607 (
  cons item47583988113001579 (
  cons item47741152423996627 (
  cons item47773874759782903 (
  cons item47815691729609239 (
  cons item47828797716916231 (
  cons item47843108532944467 (
  cons item47862609442188487 (
  cons item47868229080775807 (
  cons item47872043860867423 (
  cons item47916107852896627 (
  cons item47922238453293079 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b15
