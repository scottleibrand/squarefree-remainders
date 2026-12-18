import Extra
namespace Sieve.Check15b47
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr212573 : Nat.Prime 212573 := 
  lucas 2 [2, 2, 19, 2797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr2797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr6079 : Nat.Prime 6079 := by norm_num
theorem pr2541023 : Nat.Prime 2541023 := 
  lucas 7 [2, 11, 19, 6079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr6079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4146949537 : Nat.Prime 4146949537 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 17, 2541023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr2541023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1434844539803 : Nat.Prime 1434844539803 := 
  lucas 2 [2, 173, 4146949537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr173, pr4146949537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item915027625078629421 : Extra.Classified 915027625078629421 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 212573, 1434844539803] ⟨pr3, pr212573, pr1434844539803, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr4283 : Nat.Prime 4283 := by norm_num
theorem pr137998261 : Nat.Prime 137998261 := 
  lucas 2 [2, 2, 3, 3, 5, 179, 4283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr179, pr4283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item916296836760384059 : Extra.Classified 916296836760384059 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 73, 1439, 2039, 137998261] ⟨pr31, pr73, pr1439, pr2039, pr137998261, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr144253 : Nat.Prime 144253 := 
  lucas 2 [2, 2, 3, 3, 4007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr4007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1994143 : Nat.Prime 1994143 := 
  lucas 3 [2, 3, 163, 2039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr163, pr2039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr259238591 : Nat.Prime 259238591 := 
  lucas 19 [2, 5, 13, 1994143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr1994143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183314919779797747 : Nat.Prime 183314919779797747 := 
  lucas 3 [2, 3, 19, 43, 144253, 259238591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr43, pr144253, pr259238591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item916574598898996927 : Extra.Classified 916574598898996927 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 183314919779797747] ⟨pr5, pr183314919779797747, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr2381 : Nat.Prime 2381 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1236761 : Nat.Prime 1236761 := 
  lucas 6 [2, 2, 2, 5, 7, 7, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr7, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183350175372159317 : Nat.Prime 183350175372159317 := 
  lucas 2 [2, 2, 71, 271, 809, 2381, 1236761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr271, pr809, pr2381, pr1236761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item916750876860797609 : Extra.Classified 916750876860797609 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 183350175372159317] ⟨pr5, pr183350175372159317, trivial⟩ (by decide +kernel)⟩
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr27191 : Nat.Prime 27191 := 
  lucas 26 [2, 5, 2719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163147 : Nat.Prime 163147 := 
  lucas 2 [2, 3, 27191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr27191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr978883 : Nat.Prime 978883 := 
  lucas 3 [2, 3, 163147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr163147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3915533 : Nat.Prime 3915533 := 
  lucas 2 [2, 2, 978883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr978883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr4162447 : Nat.Prime 4162447 := 
  lucas 3 [2, 3, 3, 71, 3257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr71, pr3257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item917376703993171039 : Extra.Classified 917376703993171039 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 11, 17, 43, 3915533, 4162447] ⟨pr7, pr11, pr17, pr43, pr3915533, pr4162447, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr42961 : Nat.Prime 42961 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4483 : Nat.Prime 4483 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1237309 : Nat.Prime 1237309 := 
  lucas 2 [2, 2, 3, 23, 4483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr4483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14847709 : Nat.Prime 14847709 := 
  lucas 10 [2, 2, 3, 1237309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1237309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326649599 : Nat.Prime 326649599 := 
  lucas 11 [2, 11, 14847709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr14847709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6651733682330887 : Nat.Prime 6651733682330887 := 
  lucas 3 [2, 3, 79, 42961, 326649599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr42961, pr326649599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr917939248161662407 : Nat.Prime 917939248161662407 := 
  lucas 3 [2, 3, 23, 6651733682330887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr6651733682330887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item917939248161662423 : Extra.Classified 917939248161662423 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [917939248161662407] ⟨pr917939248161662407, trivial⟩ (by decide +kernel)⟩
theorem pr6737 : Nat.Prime 6737 := by norm_num
theorem pr404221 : Nat.Prime 404221 := 
  lucas 6 [2, 2, 3, 5, 6737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr6737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr45053 : Nat.Prime 45053 := 
  lucas 2 [2, 2, 7, 1609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr28403 : Nat.Prime 28403 := 
  lucas 5 [2, 11, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr757547092529 : Nat.Prime 757547092529 := 
  lucas 3 [2, 2, 2, 2, 37, 28403, 45053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr28403, pr45053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item918649329867494759 : Extra.Classified 918649329867494759 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 404221, 757547092529] ⟨pr3, pr404221, pr757547092529, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr14737 : Nat.Prime 14737 := 
  lucas 10 [2, 2, 2, 2, 3, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88423 : Nat.Prime 88423 := 
  lucas 6 [2, 3, 14737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr12893 : Nat.Prime 12893 := 
  lucas 3 [2, 2, 11, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96387165491 : Nat.Prime 96387165491 := 
  lucas 2 [2, 5, 7, 7, 11, 19, 73, 12893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr11, pr19, pr73, pr12893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3469937957677 : Nat.Prime 3469937957677 := 
  lucas 2 [2, 2, 3, 3, 96387165491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr96387165491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item920466972095020121 : Extra.Classified 920466972095020121 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 88423, 3469937957677] ⟨pr3, pr88423, pr3469937957677, trivial⟩ (by decide +kernel)⟩
theorem pr3371 : Nat.Prime 3371 := by norm_num
theorem pr67421 : Nat.Prime 67421 := 
  lucas 2 [2, 2, 5, 3371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr221671 : Nat.Prime 221671 := 
  lucas 13 [2, 3, 3, 3, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2347 : Nat.Prime 2347 := by norm_num
theorem pr192496879691 : Nat.Prime 192496879691 := 
  lucas 6 [2, 5, 37, 2347, 221671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr2347, pr221671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item921461580920938873 : Extra.Classified 921461580920938873 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [71, 67421, 192496879691] ⟨pr71, pr67421, pr192496879691, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr8161 : Nat.Prime 8161 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3851993 : Nat.Prime 3851993 := 
  lucas 3 [2, 2, 2, 59, 8161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr59, pr8161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11054988790421 : Nat.Prime 11054988790421 := 
  lucas 10 [2, 2, 5, 17, 23, 367, 3851993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr23, pr367, pr3851993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66329932742527 : Nat.Prime 66329932742527 := 
  lucas 3 [2, 3, 11054988790421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11054988790421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item921654415457412673 : Extra.Classified 921654415457412673 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 397, 66329932742527] ⟨pr5, pr7, pr397, pr66329932742527, trivial⟩ (by decide +kernel)⟩
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr40824647 : Nat.Prime 40824647 := 
  lucas 5 [2, 4517, 4519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4517, pr4519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17717896799 : Nat.Prime 17717896799 := 
  lucas 7 [2, 7, 31, 40824647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31, pr40824647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr238341147740149 : Nat.Prime 238341147740149 := 
  lucas 6 [2, 2, 3, 19, 59, 17717896799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr59, pr17717896799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item921665218311158231 : Extra.Classified 921665218311158231 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 1289, 238341147740149] ⟨pr3, pr1289, pr238341147740149, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr10231303 : Nat.Prime 10231303 := 
  lucas 3 [2, 3, 31, 67, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr67, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr10498597 : Nat.Prime 10498597 := 
  lucas 2 [2, 2, 3, 359, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr359, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167977553 : Nat.Prime 167977553 := 
  lucas 3 [2, 2, 2, 2, 10498597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr10498597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item922903902922617191 : Extra.Classified 922903902922617191 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 179, 10231303, 167977553] ⟨pr3, pr179, pr10231303, pr167977553, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr2760577 : Nat.Prime 2760577 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110423081 : Nat.Prime 110423081 := 
  lucas 3 [2, 2, 2, 5, 2760577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr2760577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr31284625616597 : Nat.Prime 31284625616597 := 
  lucas 2 [2, 2, 11, 47, 137, 110423081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr47, pr137, pr110423081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item923052878817696533 : Extra.Classified 923052878817696533 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 281, 31284625616597] ⟨pr3, pr5, pr7, pr281, pr31284625616597, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr9277 : Nat.Prime 9277 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr111318451 : Nat.Prime 111318451 := 
  lucas 10 [2, 3, 5, 5, 313, 2371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr313, pr2371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24490059221 : Nat.Prime 24490059221 := 
  lucas 10 [2, 2, 5, 11, 111318451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr111318451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item923090357174640673 : Extra.Classified 923090357174640673 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [17, 239, 9277, 24490059221] ⟨pr17, pr239, pr9277, pr24490059221, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr1333117 : Nat.Prime 1333117 := 
  lucas 2 [2, 2, 3, 3, 19, 1949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr1949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3679402921 : Nat.Prime 3679402921 := 
  lucas 14 [2, 2, 2, 3, 5, 23, 1333117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr23, pr1333117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr80910070232791 : Nat.Prime 80910070232791 := 
  lucas 3 [2, 3, 5, 733, 3679402921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr733, pr3679402921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item923426631566843699 : Extra.Classified 923426631566843699 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [101, 113, 80910070232791] ⟨pr101, pr113, pr80910070232791, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr1341409 : Nat.Prime 1341409 := 
  lucas 14 [2, 2, 2, 2, 2, 3, 89, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr89, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1958431 : Nat.Prime 1958431 := 
  lucas 12 [2, 3, 5, 97, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr97, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4332049373 : Nat.Prime 4332049373 := 
  lucas 2 [2, 2, 7, 79, 1958431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr79, pr1958431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item923956952764462571 : Extra.Classified 923956952764462571 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 53, 1341409, 4332049373] ⟨pr3, pr53, pr1341409, pr4332049373, trivial⟩ (by decide +kernel)⟩
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr3853 : Nat.Prime 3853 := by norm_num
theorem pr4027 : Nat.Prime 4027 := by norm_num
theorem pr426863 : Nat.Prime 426863 := 
  lucas 5 [2, 53, 4027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr4027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87080053 : Nat.Prime 87080053 := 
  lucas 2 [2, 2, 3, 17, 426863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr426863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162839699111 : Nat.Prime 162839699111 := 
  lucas 11 [2, 5, 11, 17, 87080053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr17, pr87080053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item924191664273808571 : Extra.Classified 924191664273808571 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 491, 3853, 162839699111] ⟨pr3, pr491, pr3853, pr162839699111, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr5172889 : Nat.Prime 5172889 := 
  lucas 11 [2, 2, 2, 3, 7, 41, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr41, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62074669 : Nat.Prime 62074669 := 
  lucas 6 [2, 2, 3, 5172889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5172889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14525472547 : Nat.Prime 14525472547 := 
  lucas 2 [2, 3, 3, 13, 62074669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr62074669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3191 : Nat.Prime 3191 := by norm_num
theorem pr29849904185975189 : Nat.Prime 29849904185975189 := 
  lucas 3 [2, 2, 7, 23, 3191, 14525472547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr3191, pr14525472547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item925347029765230867 : Extra.Classified 925347029765230867 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [31, 29849904185975189] ⟨pr31, pr29849904185975189, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr820927 : Nat.Prime 820927 := 
  lucas 3 [2, 3, 3, 59, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr59, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr5689 : Nat.Prime 5689 := by norm_num
theorem pr56891 : Nat.Prime 56891 := 
  lucas 2 [2, 5, 5689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113783 : Nat.Prime 113783 := 
  lucas 5 [2, 56891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr56891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86719030753 : Nat.Prime 86719030753 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 17, 467, 113783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr467, pr113783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item925469918866584407 : Extra.Classified 925469918866584407 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 820927, 86719030753] ⟨pr13, pr820927, pr86719030753, trivial⟩ (by decide +kernel)⟩
theorem pr3881 : Nat.Prime 3881 := by norm_num
theorem pr280829161 : Nat.Prime 280829161 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 5, 67, 3881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr67, pr3881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2808291611 : Nat.Prime 2808291611 := 
  lucas 6 [2, 5, 280829161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr280829161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr2616287 : Nat.Prime 2616287 := 
  lucas 5 [2, 811, 1613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr811, pr1613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44083781004410143 : Nat.Prime 44083781004410143 := 
  lucas 3 [2, 3, 2616287, 2808291611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2616287, pr2808291611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item925759401092613067 : Extra.Classified 925759401092613067 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 44083781004410143] ⟨pr3, pr7, pr44083781004410143, trivial⟩ (by decide +kernel)⟩
theorem pr3761 : Nat.Prime 3761 := by norm_num
theorem pr22567 : Nat.Prime 22567 := 
  lucas 3 [2, 3, 3761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr4111 : Nat.Prime 4111 := by norm_num
theorem pr15860239 : Nat.Prime 15860239 := 
  lucas 3 [2, 3, 643, 4111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr643, pr4111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3869898317 : Nat.Prime 3869898317 := 
  lucas 2 [2, 2, 61, 15860239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr15860239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9955847466450247 : Nat.Prime 9955847466450247 := 
  lucas 3 [2, 3, 19, 22567, 3869898317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr22567, pr3869898317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item925893814379873483 : Extra.Classified 925893814379873483 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 31, 9955847466450247] ⟨pr3, pr31, pr9955847466450247, trivial⟩ (by decide +kernel)⟩
theorem pr20521 : Nat.Prime 20521 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90901 : Nat.Prime 90901 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr7091681 : Nat.Prime 7091681 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 127, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr127, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14183363 : Nat.Prime 14183363 := 
  lucas 2 [2, 7091681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7091681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item926007371127048809 : Extra.Classified 926007371127048809 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 20521, 90901, 14183363] ⟨pr5, pr7, pr20521, pr90901, pr14183363, trivial⟩ (by decide +kernel)⟩
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr21221 : Nat.Prime 21221 := 
  lucas 2 [2, 2, 5, 1061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6997 : Nat.Prime 6997 := by norm_num
theorem pr587749 : Nat.Prime 587749 := 
  lucas 6 [2, 2, 3, 7, 6997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr6997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr22589713646519177 : Nat.Prime 22589713646519177 := 
  lucas 3 [2, 2, 2, 31, 67, 109, 21221, 587749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr67, pr109, pr21221, pr587749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item926178259507286321 : Extra.Classified 926178259507286321 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [41, 22589713646519177] ⟨pr41, pr22589713646519177, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr61687 : Nat.Prime 61687 := 
  lucas 6 [2, 3, 3, 23, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr13007 : Nat.Prime 13007 := 
  lucas 5 [2, 7, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1508813 : Nat.Prime 1508813 := 
  lucas 2 [2, 2, 29, 13007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr13007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54317269 : Nat.Prime 54317269 := 
  lucas 2 [2, 2, 3, 3, 1508813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1508813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217269077 : Nat.Prime 217269077 := 
  lucas 2 [2, 2, 54317269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr54317269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr116456225273 : Nat.Prime 116456225273 := 
  lucas 3 [2, 2, 2, 67, 217269077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr67, pr217269077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item926714736725607103 : Extra.Classified 926714736725607103 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 43, 61687, 116456225273] ⟨pr3, pr43, pr61687, pr116456225273, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [915027625078629421, 916296836760384059, 916574598898996927, 916750876860797609, 917376703993171039, 917939248161662423, 918649329867494759, 920466972095020121, 921461580920938873, 921654415457412673, 921665218311158231, 922903902922617191, 923052878817696533, 923090357174640673, 923426631566843699, 923956952764462571, 924191664273808571, 925347029765230867, 925469918866584407, 925759401092613067, 925893814379873483, 926007371127048809, 926178259507286321, 926714736725607103]
theorem checked : Safe Extra.Classified entries :=
  cons item915027625078629421 (
  cons item916296836760384059 (
  cons item916574598898996927 (
  cons item916750876860797609 (
  cons item917376703993171039 (
  cons item917939248161662423 (
  cons item918649329867494759 (
  cons item920466972095020121 (
  cons item921461580920938873 (
  cons item921654415457412673 (
  cons item921665218311158231 (
  cons item922903902922617191 (
  cons item923052878817696533 (
  cons item923090357174640673 (
  cons item923426631566843699 (
  cons item923956952764462571 (
  cons item924191664273808571 (
  cons item925347029765230867 (
  cons item925469918866584407 (
  cons item925759401092613067 (
  cons item925893814379873483 (
  cons item926007371127048809 (
  cons item926178259507286321 (
  cons item926714736725607103 (nil))))))))))))))))))))))))
end Sieve.Check15b47
