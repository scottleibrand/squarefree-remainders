import Extra
namespace Sieve.Check15b99
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7297 : Nat.Prime 7297 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr261529 : Nat.Prime 261529 := 
  lucas 13 [2, 2, 2, 3, 17, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr94951 : Nat.Prime 94951 := 
  lucas 6 [2, 3, 3, 5, 5, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9115297 : Nat.Prime 9115297 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 94951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr94951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145844753 : Nat.Prime 145844753 := 
  lucas 3 [2, 2, 2, 2, 9115297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr9115297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr291689507 : Nat.Prime 291689507 := 
  lucas 2 [2, 145844753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr145844753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1669960737783159889 : Extra.Classified 1669960737783159889 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7297, 261529, 291689507] ⟨pr3, pr7297, pr261529, pr291689507, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1318903 : Nat.Prime 1318903 := 
  lucas 3 [2, 3, 13, 37, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr37, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr130132919784233 : Nat.Prime 130132919784233 := 
  lucas 3 [2, 2, 2, 31, 191, 2083, 1318903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr191, pr2083, pr1318903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr22903393882025009 : Nat.Prime 22903393882025009 := 
  lucas 3 [2, 2, 2, 2, 11, 130132919784233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr130132919784233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1671947753387833849 : Extra.Classified 1671947753387833849 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [73, 22903393882025009] ⟨pr73, pr22903393882025009, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr3931 : Nat.Prime 3931 := by norm_num
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr30253 : Nat.Prime 30253 := 
  lucas 2 [2, 2, 3, 2521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3517 : Nat.Prime 3517 := by norm_num
theorem pr2989451 : Nat.Prime 2989451 := 
  lucas 2 [2, 5, 5, 17, 3517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr3517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23915609 : Nat.Prime 23915609 := 
  lucas 3 [2, 2, 2, 2989451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2989451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr334818527 : Nat.Prime 334818527 := 
  lucas 5 [2, 7, 23915609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23915609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60775589383987 : Nat.Prime 60775589383987 := 
  lucas 2 [2, 3, 30253, 334818527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr30253, pr334818527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1672361893079170283 : Extra.Classified 1672361893079170283 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 3931, 60775589383987] ⟨pr7, pr3931, pr60775589383987, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr1094519 : Nat.Prime 1094519 := 
  lucas 19 [2, 29, 113, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr113, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34985205317 : Nat.Prime 34985205317 := 
  lucas 2 [2, 2, 61, 131, 1094519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr131, pr1094519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3428550121067 : Nat.Prime 3428550121067 := 
  lucas 2 [2, 7, 7, 34985205317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr34985205317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr79679504813597081 : Nat.Prime 79679504813597081 := 
  lucas 11 [2, 2, 2, 5, 7, 83, 3428550121067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr83, pr3428550121067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1673269601085540749 : Extra.Classified 1673269601085540749 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 79679504813597081] ⟨pr3, pr7, pr79679504813597081, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr697799183 : Nat.Prime 697799183 := 
  lucas 5 [2, 97, 113, 139, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr113, pr139, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2237144180699 : Nat.Prime 2237144180699 := 
  lucas 2 [2, 7, 229, 697799183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr229, pr697799183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1673672438762162203 : Extra.Classified 1673672438762162203 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [149, 5021, 2237144180699] ⟨pr149, pr5021, pr2237144180699, trivial⟩ (by decide +kernel)⟩
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr449131 : Nat.Prime 449131 := 
  lucas 3 [2, 3, 5, 11, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr412249 : Nat.Prime 412249 := 
  lucas 7 [2, 2, 2, 3, 89, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr89, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr131095183 : Nat.Prime 131095183 := 
  lucas 3 [2, 3, 53, 412249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr412249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3061703353070597 : Nat.Prime 3061703353070597 := 
  lucas 3 [2, 2, 13, 449131, 131095183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr449131, pr131095183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1674751734129618607 : Extra.Classified 1674751734129618607 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [547, 3061703353070597] ⟨pr547, pr3061703353070597, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr101723 : Nat.Prime 101723 := 
  lucas 2 [2, 181, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr181, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr31957 : Nat.Prime 31957 := 
  lucas 2 [2, 2, 3, 2663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr26953 : Nat.Prime 26953 := 
  lucas 7 [2, 2, 2, 3, 1123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr5491884845897 : Nat.Prime 5491884845897 := 
  lucas 3 [2, 2, 2, 797, 26953, 31957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr797, pr26953, pr31957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1675953006537545689 : Extra.Classified 1675953006537545689 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 101723, 5491884845897] ⟨pr3, pr101723, pr5491884845897, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr44753 : Nat.Prime 44753 := 
  lucas 3 [2, 2, 2, 2, 2797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr11933 : Nat.Prime 11933 := 
  lucas 2 [2, 2, 19, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739847 : Nat.Prime 739847 := 
  lucas 5 [2, 31, 11933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr11933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1676711562751962587 : Extra.Classified 1676711562751962587 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 53, 293, 1087, 44753, 739847] ⟨pr3, pr53, pr293, pr1087, pr44753, pr739847, trivial⟩ (by decide +kernel)⟩
theorem pr204751 : Nat.Prime 204751 := 
  lucas 3 [2, 3, 3, 5, 5, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3907 : Nat.Prime 3907 := by norm_num
theorem pr468841 : Nat.Prime 468841 := 
  lucas 11 [2, 2, 2, 3, 5, 3907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr3907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2730609686971 : Nat.Prime 2730609686971 := 
  lucas 2 [2, 3, 3, 3, 5, 11, 37, 53, 468841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr11, pr37, pr53, pr468841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1677285192050997671 : Extra.Classified 1677285192050997671 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 204751, 2730609686971] ⟨pr3, pr204751, pr2730609686971, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr549979 : Nat.Prime 549979 := 
  lucas 3 [2, 3, 11, 13, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2199917 : Nat.Prime 2199917 := 
  lucas 2 [2, 2, 549979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr549979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr51940040371 : Nat.Prime 51940040371 := 
  lucas 7 [2, 3, 5, 787, 2199917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr787, pr2199917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1678319878033633907 : Extra.Classified 1678319878033633907 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [29, 47, 151, 157, 51940040371] ⟨pr29, pr47, pr151, pr157, pr51940040371, trivial⟩ (by decide +kernel)⟩
theorem pr4133 : Nat.Prime 4133 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr75533 : Nat.Prime 75533 := 
  lucas 2 [2, 2, 23, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr12037 : Nat.Prime 12037 := 
  lucas 5 [2, 2, 3, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409259 : Nat.Prime 409259 := 
  lucas 2 [2, 17, 12037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr12037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr896277211 : Nat.Prime 896277211 := 
  lucas 7 [2, 3, 5, 73, 409259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr73, pr409259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr406191039470779 : Nat.Prime 406191039470779 := 
  lucas 10 [2, 3, 75533, 896277211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr75533, pr896277211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1678787566132729639 : Extra.Classified 1678787566132729639 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [4133, 406191039470779] ⟨pr4133, pr406191039470779, trivial⟩ (by decide +kernel)⟩
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr6525751 : Nat.Prime 6525751 := 
  lucas 3 [2, 3, 5, 5, 5, 7, 11, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr7, pr11, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1053595550453 : Nat.Prime 1053595550453 := 
  lucas 2 [2, 2, 181, 223, 6525751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr181, pr223, pr6525751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88502026238053 : Nat.Prime 88502026238053 := 
  lucas 5 [2, 2, 3, 7, 1053595550453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1053595550453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1678794935709627389 : Extra.Classified 1678794935709627389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 6323, 88502026238053] ⟨pr3, pr6323, pr88502026238053, trivial⟩ (by decide +kernel)⟩
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr83423 : Nat.Prime 83423 := 
  lucas 5 [2, 53, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr12811426577 : Nat.Prime 12811426577 := 
  lucas 3 [2, 2, 2, 2, 13, 17, 1193, 3037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr17, pr1193, pr3037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1679033961392256589 : Extra.Classified 1679033961392256589 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1571, 83423, 12811426577] ⟨pr1571, pr83423, pr12811426577, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr245437 : Nat.Prime 245437 := 
  lucas 2 [2, 2, 3, 113, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr113, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr3499 : Nat.Prime 3499 := by norm_num
theorem pr676909543 : Nat.Prime 676909543 := 
  lucas 3 [2, 3, 19, 1697, 3499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr1697, pr3499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr996831885031747 : Nat.Prime 996831885031747 := 
  lucas 2 [2, 3, 245437, 676909543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr245437, pr676909543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1679661726278494207 : Extra.Classified 1679661726278494207 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 337, 996831885031747] ⟨pr5, pr337, pr996831885031747, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr2482297 : Nat.Prime 2482297 := 
  lucas 7 [2, 2, 2, 3, 293, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr293, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr34781 : Nat.Prime 34781 := 
  lucas 2 [2, 2, 5, 37, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6444849739 : Nat.Prime 6444849739 := 
  lucas 2 [2, 3, 89, 347, 34781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr347, pr34781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1679793273119901739 : Extra.Classified 1679793273119901739 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 7, 2482297, 6444849739] ⟨pr3, pr5, pr7, pr2482297, pr6444849739, trivial⟩ (by decide +kernel)⟩
theorem pr19141 : Nat.Prime 19141 := 
  lucas 2 [2, 2, 3, 5, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr5209 : Nat.Prime 5209 := by norm_num
theorem pr1600272777451 : Nat.Prime 1600272777451 := 
  lucas 2 [2, 3, 5, 5, 107, 5209, 19141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr107, pr5209, pr19141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr336006074535831569 : Nat.Prime 336006074535831569 := 
  lucas 3 [2, 2, 2, 2, 11, 1193, 1600272777451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr1193, pr1600272777451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1680030372679157909 : Extra.Classified 1680030372679157909 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 336006074535831569] ⟨pr5, pr336006074535831569, trivial⟩ (by decide +kernel)⟩
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr950329 : Nat.Prime 950329 := 
  lucas 11 [2, 2, 2, 3, 3, 67, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr67, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr314433455573 : Nat.Prime 314433455573 := 
  lucas 2 [2, 2, 181, 457, 950329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr181, pr457, pr950329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1680835794544484629 : Extra.Classified 1680835794544484629 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 1013, 1759, 314433455573] ⟨pr3, pr1013, pr1759, pr314433455573, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr17054135587 : Nat.Prime 17054135587 := 
  lucas 3 [2, 3, 3, 31, 79, 263, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr79, pr263, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16030887451781 : Nat.Prime 16030887451781 := 
  lucas 2 [2, 2, 5, 47, 17054135587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr47, pr17054135587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1680918703756513139 : Extra.Classified 1680918703756513139 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 67, 313, 16030887451781] ⟨pr5, pr67, pr313, pr16030887451781, trivial⟩ (by decide +kernel)⟩
theorem pr22751 : Nat.Prime 22751 := 
  lucas 21 [2, 5, 5, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr56123 : Nat.Prime 56123 := 
  lucas 2 [2, 11, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112247 : Nat.Prime 112247 := 
  lucas 5 [2, 56123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr56123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39286451 : Nat.Prime 39286451 := 
  lucas 2 [2, 5, 5, 7, 112247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr112247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278855229199 : Nat.Prime 278855229199 := 
  lucas 3 [2, 3, 7, 13, 13, 39286451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr13, pr39286451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1681222359669217177 : Extra.Classified 1681222359669217177 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 53, 22751, 278855229199] ⟨pr5, pr53, pr22751, pr278855229199, trivial⟩ (by decide +kernel)⟩
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr968147 : Nat.Prime 968147 := 
  lucas 2 [2, 367, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr367, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr2201550887 : Nat.Prime 2201550887 := 
  lucas 5 [2, 457, 919, 2621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr457, pr919, pr2621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1681694235524550937 : Extra.Classified 1681694235524550937 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 263, 968147, 2201550887] ⟨pr3, pr263, pr968147, pr2201550887, trivial⟩ (by decide +kernel)⟩
theorem pr4297 : Nat.Prime 4297 := by norm_num
theorem pr17189 : Nat.Prime 17189 := 
  lucas 2 [2, 2, 4297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr6905057 : Nat.Prime 6905057 := 
  lucas 3 [2, 2, 2, 2, 2, 19, 41, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr19, pr41, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138101141 : Nat.Prime 138101141 := 
  lucas 2 [2, 2, 5, 6905057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr6905057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1918501050773 : Nat.Prime 1918501050773 := 
  lucas 2 [2, 2, 23, 151, 138101141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr151, pr138101141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1681832842648592971 : Extra.Classified 1681832842648592971 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 17, 17189, 1918501050773] ⟨pr3, pr17, pr17189, pr1918501050773, trivial⟩ (by decide +kernel)⟩
theorem pr6547 : Nat.Prime 6547 := by norm_num
theorem pr60611 : Nat.Prime 60611 := 
  lucas 10 [2, 5, 11, 19, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr19, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5555483039 : Nat.Prime 5555483039 := 
  lucas 13 [2, 7, 6547, 60611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr6547, pr60611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11110966079 : Nat.Prime 11110966079 := 
  lucas 11 [2, 5555483039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5555483039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44932746823477 : Nat.Prime 44932746823477 := 
  lucas 2 [2, 2, 3, 337, 11110966079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr337, pr11110966079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1681967511843215053 : Extra.Classified 1681967511843215053 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [11, 41, 83, 44932746823477] ⟨pr11, pr41, pr83, pr44932746823477, trivial⟩ (by decide +kernel)⟩
theorem pr5651 : Nat.Prime 5651 := by norm_num
theorem pr2893313 : Nat.Prime 2893313 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr1137029 : Nat.Prime 1137029 := 
  lucas 2 [2, 2, 17, 23, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr23, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22740581 : Nat.Prime 22740581 := 
  lucas 2 [2, 2, 5, 1137029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1137029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27698027659 : Nat.Prime 27698027659 := 
  lucas 10 [2, 3, 7, 29, 22740581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr29, pr22740581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1682920333503029623 : Extra.Classified 1682920333503029623 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 2893313, 27698027659] ⟨pr3, pr7, pr2893313, pr27698027659, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr9533 : Nat.Prime 9533 := by norm_num
theorem pr228793 : Nat.Prime 228793 := 
  lucas 10 [2, 2, 2, 3, 9533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr9533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1027738157 : Nat.Prime 1027738157 := 
  lucas 2 [2, 2, 1123, 228793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1123, pr228793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10698754214371 : Nat.Prime 10698754214371 := 
  lucas 10 [2, 3, 5, 347, 1027738157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr347, pr1027738157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1684229984688925937 : Extra.Classified 1684229984688925937 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 43, 523, 10698754214371] ⟨pr7, pr43, pr523, pr10698754214371, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1669960737783159889, 1671947753387833849, 1672361893079170283, 1673269601085540749, 1673672438762162203, 1674751734129618607, 1675953006537545689, 1676711562751962587, 1677285192050997671, 1678319878033633907, 1678787566132729639, 1678794935709627389, 1679033961392256589, 1679661726278494207, 1679793273119901739, 1680030372679157909, 1680835794544484629, 1680918703756513139, 1681222359669217177, 1681694235524550937, 1681832842648592971, 1681967511843215053, 1682920333503029623, 1684229984688925937]
theorem checked : Safe Extra.Classified entries :=
  cons item1669960737783159889 (
  cons item1671947753387833849 (
  cons item1672361893079170283 (
  cons item1673269601085540749 (
  cons item1673672438762162203 (
  cons item1674751734129618607 (
  cons item1675953006537545689 (
  cons item1676711562751962587 (
  cons item1677285192050997671 (
  cons item1678319878033633907 (
  cons item1678787566132729639 (
  cons item1678794935709627389 (
  cons item1679033961392256589 (
  cons item1679661726278494207 (
  cons item1679793273119901739 (
  cons item1680030372679157909 (
  cons item1680835794544484629 (
  cons item1680918703756513139 (
  cons item1681222359669217177 (
  cons item1681694235524550937 (
  cons item1681832842648592971 (
  cons item1681967511843215053 (
  cons item1682920333503029623 (
  cons item1684229984688925937 (nil))))))))))))))))))))))))
end Sieve.Check15b99
