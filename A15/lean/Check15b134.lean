import Extra
namespace Sieve.Check15b134
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr141311 : Nat.Prime 141311 := 
  lucas 7 [2, 5, 13, 1087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr1087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr35072813 : Nat.Prime 35072813 := 
  lucas 2 [2, 2, 83, 149, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr83, pr149, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2193875324958593173 : Extra.Classified 2193875324958593173 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 223, 397, 141311, 35072813] ⟨pr5, pr223, pr397, pr141311, pr35072813, trivial⟩ (by decide +kernel)⟩
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr2161613 : Nat.Prime 2161613 := 
  lucas 2 [2, 2, 251, 2153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr251, pr2153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr52361 : Nat.Prime 52361 := 
  lucas 6 [2, 2, 2, 5, 7, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4987 : Nat.Prime 4987 := by norm_num
theorem pr179533 : Nat.Prime 179533 := 
  lucas 2 [2, 2, 3, 3, 4987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr4987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr338418986869 : Nat.Prime 338418986869 := 
  lucas 2 [2, 2, 3, 3, 52361, 179533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr52361, pr179533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2194592644388579107 : Extra.Classified 2194592644388579107 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 2161613, 338418986869] ⟨pr3, pr2161613, pr338418986869, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr11783 : Nat.Prime 11783 := 
  lucas 5 [2, 43, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr7039 : Nat.Prime 7039 := by norm_num
theorem pr408263 : Nat.Prime 408263 := 
  lucas 5 [2, 29, 7039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr7039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr14833011317 : Nat.Prime 14833011317 := 
  lucas 2 [2, 2, 31, 293, 408263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr293, pr408263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr186302622141521 : Nat.Prime 186302622141521 := 
  lucas 6 [2, 2, 2, 2, 5, 157, 14833011317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr157, pr14833011317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2195203796693546039 : Extra.Classified 2195203796693546039 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11783, 186302622141521] ⟨pr11783, pr186302622141521, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr928712467 : Nat.Prime 928712467 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 3, 11, 79, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr11, pr79, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr5737 : Nat.Prime 5737 := by norm_num
theorem pr2364366863 : Nat.Prime 2364366863 := 
  lucas 5 [2, 11, 11, 13, 131, 5737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr13, pr131, pr5737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2195816982229781149 : Extra.Classified 2195816982229781149 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [928712467, 2364366863] ⟨pr928712467, pr2364366863, trivial⟩ (by decide +kernel)⟩
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr19919 : Nat.Prime 19919 := 
  lucas 7 [2, 23, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr990173491 : Nat.Prime 990173491 := 
  lucas 2 [2, 3, 5, 1657, 19919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1657, pr19919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr13267 : Nat.Prime 13267 := 
  lucas 3 [2, 3, 3, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53069 : Nat.Prime 53069 := 
  lucas 2 [2, 2, 13267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr20913911763563843 : Nat.Prime 20913911763563843 := 
  lucas 2 [2, 199, 53069, 990173491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr199, pr53069, pr990173491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2195960735174203523 : Extra.Classified 2195960735174203523 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 7, 20913911763563843] ⟨pr3, pr5, pr7, pr20913911763563843, trivial⟩ (by decide +kernel)⟩
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr1179127 : Nat.Prime 1179127 := 
  lucas 3 [2, 3, 3, 13, 5039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr5039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7074763 : Nat.Prime 7074763 := 
  lucas 2 [2, 3, 1179127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1179127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7074763001 : Nat.Prime 7074763001 := 
  lucas 7 [2, 2, 2, 5, 5, 5, 7074763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr7074763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2905180678730641 : Nat.Prime 2905180678730641 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 29, 59, 7074763001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr29, pr59, pr7074763001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313759513302909229 : Nat.Prime 313759513302909229 := 
  lucas 6 [2, 2, 3, 3, 3, 2905180678730641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr2905180678730641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2196316593120364859 : Extra.Classified 2196316593120364859 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 313759513302909229] ⟨pr7, pr313759513302909229, trivial⟩ (by decide +kernel)⟩
theorem pr8231 : Nat.Prime 8231 := by norm_num
theorem pr1135879 : Nat.Prime 1135879 := 
  lucas 3 [2, 3, 23, 8231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr8231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr9662671 : Nat.Prime 9662671 := 
  lucas 3 [2, 3, 3, 5, 101, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr101, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2196321357694736189 : Extra.Classified 2196321357694736189 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 13, 733, 1135879, 9662671] ⟨pr3, pr7, pr13, pr733, pr1135879, pr9662671, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2193875324958593173, 2194592644388579107, 2195203796693546039, 2195816982229781149, 2195960735174203523, 2196316593120364859, 2196321357694736189]
theorem checked : Safe Extra.Classified entries :=
  cons item2193875324958593173 (
  cons item2194592644388579107 (
  cons item2195203796693546039 (
  cons item2195816982229781149 (
  cons item2195960735174203523 (
  cons item2196316593120364859 (
  cons item2196321357694736189 (nil)))))))
end Sieve.Check15b134
