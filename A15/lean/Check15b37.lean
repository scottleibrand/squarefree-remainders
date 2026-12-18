import Extra
namespace Sieve.Check15b37
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr3733 : Nat.Prime 3733 := by norm_num
theorem pr642077 : Nat.Prime 642077 := 
  lucas 2 [2, 2, 43, 3733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr3733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr88606627 : Nat.Prime 88606627 := 
  lucas 2 [2, 3, 23, 642077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr642077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr9103 : Nat.Prime 9103 := by norm_num
theorem pr198420186892927 : Nat.Prime 198420186892927 := 
  lucas 5 [2, 3, 41, 9103, 88606627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr9103, pr88606627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr253580998849160707 : Nat.Prime 253580998849160707 := 
  lucas 2 [2, 3, 3, 71, 198420186892927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr71, pr198420186892927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item760742996547482129 : Extra.Classified 760742996547482129 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 253580998849160707] ⟨pr3, pr253580998849160707, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr39659 : Nat.Prime 39659 := 
  lucas 2 [2, 79, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79319 : Nat.Prime 79319 := 
  lucas 7 [2, 39659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr675812157421 : Nat.Prime 675812157421 := 
  lucas 2 [2, 2, 3, 5, 211, 673, 79319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr211, pr673, pr79319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr36283003107618649 : Nat.Prime 36283003107618649 := 
  lucas 11 [2, 2, 2, 3, 2237, 675812157421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2237, pr675812157421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item761943065259992141 : Extra.Classified 761943065259992141 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 36283003107618649] ⟨pr3, pr7, pr36283003107618649, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr814403 : Nat.Prime 814403 := 
  lucas 2 [2, 17, 17, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr386027023 : Nat.Prime 386027023 := 
  lucas 3 [2, 3, 79, 814403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr814403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr11923 : Nat.Prime 11923 := 
  lucas 5 [2, 3, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3067 : Nat.Prime 3067 := by norm_num
theorem pr658221139 : Nat.Prime 658221139 := 
  lucas 3 [2, 3, 3, 3067, 11923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3067, pr11923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item762273440291517599 : Extra.Classified 762273440291517599 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 386027023, 658221139] ⟨pr3, pr386027023, pr658221139, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr65371 : Nat.Prime 65371 := 
  lucas 2 [2, 3, 5, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr358429 : Nat.Prime 358429 := 
  lucas 2 [2, 2, 3, 7, 17, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr17, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1433717 : Nat.Prime 1433717 := 
  lucas 2 [2, 2, 358429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr358429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14407928361268097 : Nat.Prime 14407928361268097 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 1201, 65371, 1433717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr1201, pr65371, pr1433717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item763620203147209157 : Extra.Classified 763620203147209157 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [53, 14407928361268097] ⟨pr53, pr14407928361268097, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr406481 : Nat.Prime 406481 := 
  lucas 3 [2, 2, 2, 2, 5, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr812963 : Nat.Prime 812963 := 
  lucas 2 [2, 406481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr406481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr24091 : Nat.Prime 24091 := 
  lucas 7 [2, 3, 5, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6938209 : Nat.Prime 6938209 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 3, 24091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr24091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item764395895679540637 : Extra.Classified 764395895679540637 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 199, 227, 812963, 6938209] ⟨pr3, pr199, pr227, pr812963, pr6938209, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr4133 : Nat.Prime 4133 := by norm_num
theorem pr8069 : Nat.Prime 8069 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr45673 : Nat.Prime 45673 := 
  lucas 5 [2, 2, 2, 3, 11, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr28745764087 : Nat.Prime 28745764087 := 
  lucas 3 [2, 3, 13, 8069, 45673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr8069, pr45673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item764755786008002783 : Extra.Classified 764755786008002783 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [41, 157, 4133, 28745764087] ⟨pr41, pr157, pr4133, pr28745764087, trivial⟩ (by decide +kernel)⟩
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr41392009 : Nat.Prime 41392009 := 
  lucas 19 [2, 2, 2, 3, 3, 7, 17, 4831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr17, pr4831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr999553 : Nat.Prime 999553 := 
  lucas 35 [2, 2, 2, 2, 2, 2, 2, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3083 : Nat.Prime 3083 := by norm_num
theorem pr6163243799 : Nat.Prime 6163243799 := 
  lucas 11 [2, 3083, 999553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3083, pr999553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item765327128392208621 : Extra.Classified 765327128392208621 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 41392009, 6163243799] ⟨pr3, pr41392009, pr6163243799, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr384509 : Nat.Prime 384509 := 
  lucas 2 [2, 2, 97, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769019 : Nat.Prime 769019 := 
  lucas 2 [2, 384509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr384509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1538039 : Nat.Prime 1538039 := 
  lucas 23 [2, 769019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr769019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5923 : Nat.Prime 5923 := by norm_num
theorem pr852913 : Nat.Prime 852913 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 5923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1223077243 : Nat.Prime 1223077243 := 
  lucas 2 [2, 3, 239, 852913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr239, pr852913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item765624183396832523 : Extra.Classified 765624183396832523 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 37, 1538039, 1223077243] ⟨pr11, pr37, pr1538039, pr1223077243, trivial⟩ (by decide +kernel)⟩
theorem pr353321 : Nat.Prime 353321 := 
  lucas 3 [2, 2, 2, 5, 11, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr22369 : Nat.Prime 22369 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6129107 : Nat.Prime 6129107 := 
  lucas 2 [2, 137, 22369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr22369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr15028862967568181 : Nat.Prime 15028862967568181 := 
  lucas 3 [2, 2, 5, 347, 353321, 6129107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr347, pr353321, pr6129107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item766472011345981327 : Extra.Classified 766472011345981327 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 15028862967568181] ⟨pr3, pr17, pr15028862967568181, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr13711 : Nat.Prime 13711 := 
  lucas 6 [2, 3, 5, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44560751 : Nat.Prime 44560751 := 
  lucas 7 [2, 5, 5, 5, 13, 13711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr13, pr13711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89121503 : Nat.Prime 89121503 := 
  lucas 5 [2, 44560751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr44560751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2518217188769 : Nat.Prime 2518217188769 := 
  lucas 3 [2, 2, 2, 2, 2, 883, 89121503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr883, pr89121503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item767766647597836567 : Extra.Classified 767766647597836567 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 31, 281, 2518217188769] ⟨pr5, pr7, pr31, pr281, pr2518217188769, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr56209 : Nat.Prime 56209 := 
  lucas 7 [2, 2, 2, 2, 3, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13729 : Nat.Prime 13729 := 
  lucas 23 [2, 2, 2, 2, 2, 3, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14003581 : Nat.Prime 14003581 := 
  lucas 6 [2, 2, 3, 5, 17, 13729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr13729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97603783269197 : Nat.Prime 97603783269197 := 
  lucas 2 [2, 2, 31, 56209, 14003581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr56209, pr14003581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item771362699176464403 : Extra.Classified 771362699176464403 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 1129, 97603783269197] ⟨pr7, pr1129, pr97603783269197, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr43313 : Nat.Prime 43313 := 
  lucas 3 [2, 2, 2, 2, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7207 : Nat.Prime 7207 := by norm_num
theorem pr624313583 : Nat.Prime 624313583 := 
  lucas 5 [2, 7207, 43313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7207, pr43313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr346039 : Nat.Prime 346039 := 
  lucas 3 [2, 3, 7, 7, 11, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr11, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1728294783581897 : Nat.Prime 1728294783581897 := 
  lucas 3 [2, 2, 2, 346039, 624313583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr346039, pr624313583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item772547768261108023 : Extra.Classified 772547768261108023 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 149, 1728294783581897] ⟨pr3, pr149, pr1728294783581897, trivial⟩ (by decide +kernel)⟩
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr20431 : Nat.Prime 20431 := 
  lucas 3 [2, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18714797 : Nat.Prime 18714797 := 
  lucas 2 [2, 2, 229, 20431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr229, pr20431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr121239769968349 : Nat.Prime 121239769968349 := 
  lucas 2 [2, 2, 3, 367, 1471, 18714797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr367, pr1471, pr18714797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item773146013088163621 : Extra.Classified 773146013088163621 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 911, 121239769968349] ⟨pr7, pr911, pr121239769968349, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr10139 : Nat.Prime 10139 := 
  lucas 2 [2, 37, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr11132623 : Nat.Prime 11132623 := 
  lucas 6 [2, 3, 3, 61, 10139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr61, pr10139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr345618709 : Nat.Prime 345618709 := 
  lucas 2 [2, 2, 3, 173, 229, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr173, pr229, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item773376200597785171 : Extra.Classified 773376200597785171 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 67, 11132623, 345618709] ⟨pr3, pr67, pr11132623, pr345618709, trivial⟩ (by decide +kernel)⟩
theorem pr22189 : Nat.Prime 22189 := 
  lucas 2 [2, 2, 3, 43, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr12569 : Nat.Prime 12569 := 
  lucas 3 [2, 2, 2, 1571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25565347 : Nat.Prime 25565347 := 
  lucas 2 [2, 3, 3, 113, 12569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr113, pr12569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr262914028549 : Nat.Prime 262914028549 := 
  lucas 2 [2, 2, 3, 857, 25565347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr857, pr25565347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item775895317470010469 : Extra.Classified 775895317470010469 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 19, 22189, 262914028549] ⟨pr7, pr19, pr22189, pr262914028549, trivial⟩ (by decide +kernel)⟩
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr40289 : Nat.Prime 40289 := 
  lucas 3 [2, 2, 2, 2, 2, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr40757417 : Nat.Prime 40757417 := 
  lucas 3 [2, 2, 2, 7, 7, 173, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr173, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6419619236837 : Nat.Prime 6419619236837 := 
  lucas 2 [2, 2, 13, 13, 233, 40757417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr13, pr233, pr40757417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item775920118298777687 : Extra.Classified 775920118298777687 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 40289, 6419619236837] ⟨pr3, pr40289, pr6419619236837, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr9413 : Nat.Prime 9413 := by norm_num
theorem pr2287 : Nat.Prime 2287 := by norm_num
theorem pr39190033 : Nat.Prime 39190033 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 7, 17, 2287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr17, pr2287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18576075643 : Nat.Prime 18576075643 := 
  lucas 2 [2, 3, 79, 39190033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr39190033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item777237587122516139 : Extra.Classified 777237587122516139 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 127, 9413, 18576075643] ⟨pr5, pr7, pr127, pr9413, pr18576075643, trivial⟩ (by decide +kernel)⟩
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr20173 : Nat.Prime 20173 := 
  lucas 2 [2, 2, 3, 41, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr7121 : Nat.Prime 7121 := by norm_num
theorem pr14243 : Nat.Prime 14243 := 
  lucas 2 [2, 7121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr365190521 : Nat.Prime 365190521 := 
  lucas 3 [2, 2, 2, 5, 641, 14243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr641, pr14243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item780230372351506409 : Extra.Classified 780230372351506409 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 43, 821, 20173, 365190521] ⟨pr3, pr43, pr821, pr20173, pr365190521, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr522757 : Nat.Prime 522757 := 
  lucas 2 [2, 2, 3, 3, 13, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr4729 : Nat.Prime 4729 := by norm_num
theorem pr2355043 : Nat.Prime 2355043 := 
  lucas 2 [2, 3, 83, 4729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr4729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr6881435647 : Nat.Prime 6881435647 := 
  lucas 3 [2, 3, 487, 2355043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr487, pr2355043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item780618148030575299 : Extra.Classified 780618148030575299 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 31, 522757, 6881435647] ⟨pr7, pr31, pr522757, pr6881435647, trivial⟩ (by decide +kernel)⟩
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr467557 : Nat.Prime 467557 := 
  lucas 2 [2, 2, 3, 47, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1870229 : Nat.Prime 1870229 := 
  lucas 2 [2, 2, 467557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr467557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr2414393 : Nat.Prime 2414393 := 
  lucas 3 [2, 2, 2, 89, 3391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr3391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14486359 : Nat.Prime 14486359 := 
  lucas 21 [2, 3, 2414393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2414393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item781112767808769349 : Extra.Classified 781112767808769349 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [11, 2621, 1870229, 14486359] ⟨pr11, pr2621, pr1870229, pr14486359, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr1780381 : Nat.Prime 1780381 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 7, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr30631 : Nat.Prime 30631 := 
  lucas 3 [2, 3, 5, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr981627307399 : Nat.Prime 981627307399 := 
  lucas 3 [2, 3, 3, 30631, 1780381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr30631, pr1780381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5045564360030861 : Nat.Prime 5045564360030861 := 
  lucas 3 [2, 2, 5, 257, 981627307399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr257, pr981627307399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item782062475804783471 : Extra.Classified 782062475804783471 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 31, 5045564360030861] ⟨pr5, pr31, pr5045564360030861, trivial⟩ (by decide +kernel)⟩
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr337541 : Nat.Prime 337541 := 
  lucas 2 [2, 2, 5, 7, 2411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr2411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2700329 : Nat.Prime 2700329 := 
  lucas 3 [2, 2, 2, 337541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr337541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197479 : Nat.Prime 197479 := 
  lucas 3 [2, 3, 3, 3, 3, 23, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr23, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13823531 : Nat.Prime 13823531 := 
  lucas 2 [2, 5, 7, 197479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr197479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item782583231618223631 : Extra.Classified 782583231618223631 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 599, 2700329, 13823531] ⟨pr5, pr7, pr599, pr2700329, pr13823531, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr394879 : Nat.Prime 394879 := 
  lucas 3 [2, 3, 11, 31, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr31, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3908512343 : Nat.Prime 3908512343 := 
  lucas 5 [2, 7, 7, 101, 394879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr101, pr394879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7817024687 : Nat.Prime 7817024687 := 
  lucas 5 [2, 3908512343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3908512343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13746081571595761 : Nat.Prime 13746081571595761 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 17, 431, 7817024687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr17, pr431, pr7817024687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item783526649580958441 : Extra.Classified 783526649580958441 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 19, 13746081571595761] ⟨pr3, pr19, pr13746081571595761, trivial⟩ (by decide +kernel)⟩
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr765644233 : Nat.Prime 765644233 := 
  lucas 10 [2, 2, 2, 3, 17, 17, 167, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr17, pr167, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item785303400510596083 : Extra.Classified 785303400510596083 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 43, 1289, 3701, 765644233] ⟨pr5, pr43, pr1289, pr3701, pr765644233, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [760742996547482129, 761943065259992141, 762273440291517599, 763620203147209157, 764395895679540637, 764755786008002783, 765327128392208621, 765624183396832523, 766472011345981327, 767766647597836567, 771362699176464403, 772547768261108023, 773146013088163621, 773376200597785171, 775895317470010469, 775920118298777687, 777237587122516139, 780230372351506409, 780618148030575299, 781112767808769349, 782062475804783471, 782583231618223631, 783526649580958441, 785303400510596083]
theorem checked : Safe Extra.Classified entries :=
  cons item760742996547482129 (
  cons item761943065259992141 (
  cons item762273440291517599 (
  cons item763620203147209157 (
  cons item764395895679540637 (
  cons item764755786008002783 (
  cons item765327128392208621 (
  cons item765624183396832523 (
  cons item766472011345981327 (
  cons item767766647597836567 (
  cons item771362699176464403 (
  cons item772547768261108023 (
  cons item773146013088163621 (
  cons item773376200597785171 (
  cons item775895317470010469 (
  cons item775920118298777687 (
  cons item777237587122516139 (
  cons item780230372351506409 (
  cons item780618148030575299 (
  cons item781112767808769349 (
  cons item782062475804783471 (
  cons item782583231618223631 (
  cons item783526649580958441 (
  cons item785303400510596083 (nil))))))))))))))))))))))))
end Sieve.Check15b37
