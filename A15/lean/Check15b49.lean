import Extra
namespace Sieve.Check15b49
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2081 : Nat.Prime 2081 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr212973703 : Nat.Prime 212973703 := 
  lucas 3 [2, 3, 37, 461, 2081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr461, pr2081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr229507 : Nat.Prime 229507 := 
  lucas 3 [2, 3, 29, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111081389 : Nat.Prime 111081389 := 
  lucas 2 [2, 2, 11, 11, 229507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr229507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2221627781 : Nat.Prime 2221627781 := 
  lucas 2 [2, 2, 5, 111081389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr111081389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4443255563 : Nat.Prime 4443255563 := 
  lucas 2 [2, 2221627781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2221627781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item946296590627459821 : Extra.Classified 946296590627459821 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [212973703, 4443255563] ⟨pr212973703, pr4443255563, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr3541 : Nat.Prime 3541 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr23203 : Nat.Prime 23203 := 
  lucas 3 [2, 3, 3, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr14831 : Nat.Prime 14831 := 
  lucas 11 [2, 5, 1483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29663 : Nat.Prime 29663 := 
  lucas 5 [2, 14831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr593261 : Nat.Prime 593261 := 
  lucas 2 [2, 2, 5, 29663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item947425568326347959 : Extra.Classified 947425568326347959 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 11, 19, 31, 3541, 23203, 593261] ⟨pr3, pr11, pr19, pr31, pr3541, pr23203, pr593261, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr2945483 : Nat.Prime 2945483 := 
  lucas 2 [2, 967, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr967, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr34228933 : Nat.Prime 34228933 := 
  lucas 5 [2, 2, 3, 29, 41, 2399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr41, pr2399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item947815779180870335 : Extra.Classified 947815779180870335 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 17, 79, 2945483, 34228933] ⟨pr7, pr17, pr79, pr2945483, pr34228933, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr80071 : Nat.Prime 80071 := 
  lucas 3 [2, 3, 5, 17, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr359243 : Nat.Prime 359243 := 
  lucas 2 [2, 13, 41, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr41, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6203 : Nat.Prime 6203 := by norm_num
theorem pr942857 : Nat.Prime 942857 := 
  lucas 3 [2, 2, 2, 19, 6203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr6203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item949243082524268737 : Extra.Classified 949243082524268737 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 80071, 359243, 942857] ⟨pr5, pr7, pr80071, pr359243, pr942857, trivial⟩ (by decide +kernel)⟩
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr26497 : Nat.Prime 26497 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr4094750990801 : Nat.Prime 4094750990801 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 211, 1831, 26497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr211, pr1831, pr26497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item949429438482073873 : Extra.Classified 949429438482073873 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 79, 587, 4094750990801] ⟨pr5, pr79, pr587, pr4094750990801, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr6691 : Nat.Prime 6691 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr443293 : Nat.Prime 443293 := 
  lucas 5 [2, 2, 3, 17, 41, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr41, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr3857561 : Nat.Prime 3857561 := 
  lucas 3 [2, 2, 2, 5, 7, 23, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr23, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item949670173062310673 : Extra.Classified 949670173062310673 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [83, 6691, 443293, 3857561] ⟨pr83, pr6691, pr443293, pr3857561, trivial⟩ (by decide +kernel)⟩
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr3067 : Nat.Prime 3067 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2280521 : Nat.Prime 2280521 := 
  lucas 12 [2, 2, 2, 5, 11, 71, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr71, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4561043 : Nat.Prime 4561043 := 
  lucas 2 [2, 2280521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2280521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27366259 : Nat.Prime 27366259 := 
  lucas 2 [2, 3, 4561043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4561043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr602057699 : Nat.Prime 602057699 := 
  lucas 2 [2, 11, 27366259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr27366259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item949725216068711567 : Extra.Classified 949725216068711567 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 17, 2017, 3067, 602057699] ⟨pr3, pr5, pr17, pr2017, pr3067, pr602057699, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr499679 : Nat.Prime 499679 := 
  lucas 11 [2, 229, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr229, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2278536241 : Nat.Prime 2278536241 := 
  lucas 17 [2, 2, 2, 2, 3, 5, 19, 499679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr19, pr499679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr177725826799 : Nat.Prime 177725826799 := 
  lucas 3 [2, 3, 13, 2278536241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr2278536241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item950864630846009807 : Extra.Classified 950864630846009807 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 359, 2129, 177725826799] ⟨pr7, pr359, pr2129, pr177725826799, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr7321 : Nat.Prime 7321 := by norm_num
theorem pr1098151 : Nat.Prime 1098151 := 
  lucas 3 [2, 3, 5, 5, 7321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr55073 : Nat.Prime 55073 := 
  lucas 3 [2, 2, 2, 2, 2, 1721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54301979 : Nat.Prime 54301979 := 
  lucas 2 [2, 17, 29, 55073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr29, pr55073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr108603959 : Nat.Prime 108603959 := 
  lucas 7 [2, 54301979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr54301979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item950888253691617221 : Extra.Classified 950888253691617221 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 17, 67, 1098151, 108603959] ⟨pr7, pr17, pr67, pr1098151, pr108603959, trivial⟩ (by decide +kernel)⟩
theorem pr3061 : Nat.Prime 3061 := by norm_num
theorem pr6079 : Nat.Prime 6079 := by norm_num
theorem pr1702121 : Nat.Prime 1702121 := 
  lucas 12 [2, 2, 2, 5, 7, 6079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr6079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr279221 : Nat.Prime 279221 := 
  lucas 3 [2, 2, 5, 23, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60870179 : Nat.Prime 60870179 := 
  lucas 2 [2, 109, 279221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr279221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item951436028567719109 : Extra.Classified 951436028567719109 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 3061, 1702121, 60870179] ⟨pr3, pr3061, pr1702121, pr60870179, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr298679 : Nat.Prime 298679 := 
  lucas 17 [2, 23, 43, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr43, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr278573124437 : Nat.Prime 278573124437 := 
  lucas 2 [2, 2, 431, 541, 298679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr431, pr541, pr298679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31757336185819 : Nat.Prime 31757336185819 := 
  lucas 2 [2, 3, 19, 278573124437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr278573124437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item951862637497553399 : Extra.Classified 951862637497553399 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 97, 103, 31757336185819] ⟨pr3, pr97, pr103, pr31757336185819, trivial⟩ (by decide +kernel)⟩
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr3727991 : Nat.Prime 3727991 := 
  lucas 7 [2, 5, 7, 19, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7455983 : Nat.Prime 7455983 := 
  lucas 5 [2, 3727991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3727991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr402623083 : Nat.Prime 402623083 := 
  lucas 2 [2, 3, 3, 3, 7455983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7455983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr24337 : Nat.Prime 24337 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2366286511 : Nat.Prime 2366286511 := 
  lucas 3 [2, 3, 5, 7, 463, 24337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr463, pr24337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item952721570320134437 : Extra.Classified 952721570320134437 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [402623083, 2366286511] ⟨pr402623083, pr2366286511, trivial⟩ (by decide +kernel)⟩
theorem pr15439 : Nat.Prime 15439 := 
  lucas 3 [2, 3, 31, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61757 : Nat.Prime 61757 := 
  lucas 2 [2, 2, 15439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr15439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2223253 : Nat.Prime 2223253 := 
  lucas 11 [2, 2, 3, 3, 61757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr61757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr990001 : Nat.Prime 990001 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr5, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr642698626429877 : Nat.Prime 642698626429877 := 
  lucas 2 [2, 2, 73, 990001, 2223253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr990001, pr2223253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item953122062995507623 : Extra.Classified 953122062995507623 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1483, 642698626429877] ⟨pr1483, pr642698626429877, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr402043 : Nat.Prime 402043 := 
  lucas 3 [2, 3, 37, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4020431 : Nat.Prime 4020431 := 
  lucas 7 [2, 5, 402043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr402043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr129206899 : Nat.Prime 129206899 := 
  lucas 3 [2, 3, 3, 53, 167, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr53, pr167, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item953222719651616639 : Extra.Classified 953222719651616639 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 367, 4020431, 129206899] ⟨pr5, pr367, pr4020431, pr129206899, trivial⟩ (by decide +kernel)⟩
theorem pr3847 : Nat.Prime 3847 := by norm_num
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr18803 : Nat.Prime 18803 := 
  lucas 5 [2, 7, 17, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37607 : Nat.Prime 37607 := 
  lucas 5 [2, 18803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr18803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr6399959261 : Nat.Prime 6399959261 := 
  lucas 13 [2, 2, 5, 67, 127, 37607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr67, pr127, pr37607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82674673733599 : Nat.Prime 82674673733599 := 
  lucas 6 [2, 3, 2153, 6399959261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2153, pr6399959261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item954148409559466123 : Extra.Classified 954148409559466123 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 3847, 82674673733599] ⟨pr3, pr3847, pr82674673733599, trivial⟩ (by decide +kernel)⟩
theorem pr6211 : Nat.Prime 6211 := by norm_num
theorem pr204137 : Nat.Prime 204137 := 
  lucas 3 [2, 2, 2, 17, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr228061 : Nat.Prime 228061 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5017343 : Nat.Prime 5017343 := 
  lucas 5 [2, 11, 228061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr228061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150520291 : Nat.Prime 150520291 := 
  lucas 2 [2, 3, 5, 5017343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5017343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item954219551795293781 : Extra.Classified 954219551795293781 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 6211, 204137, 150520291] ⟨pr5, pr6211, pr204137, pr150520291, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr10631 : Nat.Prime 10631 := 
  lucas 11 [2, 5, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr12163 : Nat.Prime 12163 := 
  lucas 5 [2, 3, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr235037813 : Nat.Prime 235037813 := 
  lucas 2 [2, 2, 4831, 12163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4831, pr12163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item956619815435674931 : Extra.Classified 956619815435674931 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [173, 2213, 10631, 235037813] ⟨pr173, pr2213, pr10631, pr235037813, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr8375897 : Nat.Prime 8375897 := 
  lucas 3 [2, 2, 2, 29, 79, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr79, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr11912123 : Nat.Prime 11912123 := 
  lucas 2 [2, 31, 229, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr229, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23824247 : Nat.Prime 23824247 := 
  lucas 5 [2, 11912123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11912123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item956839559883026789 : Extra.Classified 956839559883026789 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 137, 8375897, 23824247] ⟨pr5, pr7, pr137, pr8375897, pr23824247, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr2377 : Nat.Prime 2377 := by norm_num
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr13394891 : Nat.Prime 13394891 := 
  lucas 2 [2, 5, 503, 2663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr503, pr2663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58075532374369 : Nat.Prime 58075532374369 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 19, 2377, 13394891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr2377, pr13394891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item957723604385719187 : Extra.Classified 957723604385719187 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 23, 239, 58075532374369] ⟨pr3, pr23, pr239, pr58075532374369, trivial⟩ (by decide +kernel)⟩
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1131129239 : Nat.Prime 1131129239 := 
  lucas 7 [2, 17, 17, 41, 59, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr41, pr59, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3882035548249 : Nat.Prime 3882035548249 := 
  lucas 19 [2, 2, 2, 3, 11, 13, 1131129239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr13, pr1131129239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr958567745715836077 : Nat.Prime 958567745715836077 := 
  lucas 5 [2, 2, 3, 3, 19, 19, 19, 3882035548249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr19, pr19, pr3882035548249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item958567745715840173 : Extra.Classified 958567745715840173 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [958567745715836077] ⟨pr958567745715836077, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr16111 : Nat.Prime 16111 := 
  lucas 7 [2, 3, 3, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item958633562164327949 : Extra.Classified 958633562164327949 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 223, 673, 2671, 4241, 16111] ⟨pr5, pr7, pr223, pr673, pr2671, pr4241, pr16111, trivial⟩ (by decide +kernel)⟩
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr153841 : Nat.Prime 153841 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr1178729743 : Nat.Prime 1178729743 := 
  lucas 5 [2, 3, 1277, 153841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1277, pr153841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr210881823401159 : Nat.Prime 210881823401159 := 
  lucas 7 [2, 7, 13, 983, 1178729743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr983, pr1178729743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item958879651005086357 : Extra.Classified 958879651005086357 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [4547, 210881823401159] ⟨pr4547, pr210881823401159, trivial⟩ (by decide +kernel)⟩
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr494381 : Nat.Prime 494381 := 
  lucas 2 [2, 2, 5, 19, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68224579 : Nat.Prime 68224579 := 
  lucas 3 [2, 3, 23, 494381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr494381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4657 : Nat.Prime 4657 := by norm_num
theorem pr959469830442484327 : Nat.Prime 959469830442484327 := 
  lucas 5 [2, 3, 3, 3, 3, 7, 2663, 4657, 68224579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr2663, pr4657, pr68224579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item959469830442484391 : Extra.Classified 959469830442484391 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [959469830442484327] ⟨pr959469830442484327, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr16699 : Nat.Prime 16699 := 
  lucas 3 [2, 3, 11, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66797 : Nat.Prime 66797 := 
  lucas 2 [2, 2, 16699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr16699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112218961 : Nat.Prime 112218961 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 7, 66797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr66797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1150468788173 : Nat.Prime 1150468788173 := 
  lucas 2 [2, 2, 11, 233, 112218961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr233, pr112218961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item960377980771964407 : Extra.Classified 960377980771964407 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 127, 313, 1150468788173] ⟨pr3, pr7, pr127, pr313, pr1150468788173, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [946296590627459821, 947425568326347959, 947815779180870335, 949243082524268737, 949429438482073873, 949670173062310673, 949725216068711567, 950864630846009807, 950888253691617221, 951436028567719109, 951862637497553399, 952721570320134437, 953122062995507623, 953222719651616639, 954148409559466123, 954219551795293781, 956619815435674931, 956839559883026789, 957723604385719187, 958567745715840173, 958633562164327949, 958879651005086357, 959469830442484391, 960377980771964407]
theorem checked : Safe Extra.Classified entries :=
  cons item946296590627459821 (
  cons item947425568326347959 (
  cons item947815779180870335 (
  cons item949243082524268737 (
  cons item949429438482073873 (
  cons item949670173062310673 (
  cons item949725216068711567 (
  cons item950864630846009807 (
  cons item950888253691617221 (
  cons item951436028567719109 (
  cons item951862637497553399 (
  cons item952721570320134437 (
  cons item953122062995507623 (
  cons item953222719651616639 (
  cons item954148409559466123 (
  cons item954219551795293781 (
  cons item956619815435674931 (
  cons item956839559883026789 (
  cons item957723604385719187 (
  cons item958567745715840173 (
  cons item958633562164327949 (
  cons item958879651005086357 (
  cons item959469830442484391 (
  cons item960377980771964407 (nil))))))))))))))))))))))))
end Sieve.Check15b49
