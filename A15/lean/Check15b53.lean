import Extra
namespace Sieve.Check15b53
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr558209 : Nat.Prime 558209 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 7, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr20389 : Nat.Prime 20389 := 
  lucas 6 [2, 2, 3, 1699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22762646603 : Nat.Prime 22762646603 := 
  lucas 2 [2, 20389, 558209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20389, pr558209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44842413807911 : Nat.Prime 44842413807911 := 
  lucas 11 [2, 5, 197, 22762646603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr197, pr22762646603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr200445589721362171 : Nat.Prime 200445589721362171 := 
  lucas 3 [2, 3, 5, 149, 44842413807911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr149, pr44842413807911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1002227948606810983 : Extra.Classified 1002227948606810983 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 200445589721362171] ⟨pr5, pr200445589721362171, trivial⟩ (by decide +kernel)⟩
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr121349 : Nat.Prime 121349 := 
  lucas 2 [2, 2, 23, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr74483864756449 : Nat.Prime 74483864756449 := 
  lucas 26 [2, 2, 2, 2, 2, 3, 7, 577, 1583, 121349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr577, pr1583, pr121349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1002925238945586041 : Extra.Classified 1002925238945586041 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 2693, 74483864756449] ⟨pr5, pr2693, pr74483864756449, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr37223 : Nat.Prime 37223 := 
  lucas 5 [2, 37, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637813 : Nat.Prime 1637813 := 
  lucas 2 [2, 2, 11, 37223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr37223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr7621 : Nat.Prime 7621 := by norm_num
theorem pr579197 : Nat.Prime 579197 := 
  lucas 2 [2, 2, 19, 7621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr7621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr25183 : Nat.Prime 25183 := 
  lucas 5 [2, 3, 3, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87515508307 : Nat.Prime 87515508307 := 
  lucas 2 [2, 3, 25183, 579197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr25183, pr579197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1003338260447688139 : Extra.Classified 1003338260447688139 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 1637813, 87515508307] ⟨pr7, pr1637813, pr87515508307, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr34283 : Nat.Prime 34283 := 
  lucas 2 [2, 61, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr74611 : Nat.Prime 74611 := 
  lucas 2 [2, 3, 3, 5, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr412558540061 : Nat.Prime 412558540061 := 
  lucas 2 [2, 2, 5, 83, 3331, 74611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr83, pr3331, pr74611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1004205854452701721 : Extra.Classified 1004205854452701721 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [71, 34283, 412558540061] ⟨pr71, pr34283, pr412558540061, trivial⟩ (by decide +kernel)⟩
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr21107 : Nat.Prime 21107 := 
  lucas 2 [2, 61, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr686201 : Nat.Prime 686201 := 
  lucas 3 [2, 2, 2, 5, 5, 47, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr47, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29952176840477 : Nat.Prime 29952176840477 := 
  lucas 2 [2, 2, 11, 47, 21107, 686201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr47, pr21107, pr686201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1004506154699078173 : Extra.Classified 1004506154699078173 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 1597, 29952176840477] ⟨pr3, pr7, pr1597, pr29952176840477, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr75557 : Nat.Prime 75557 := 
  lucas 2 [2, 2, 13, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr42703 : Nat.Prime 42703 := 
  lucas 5 [2, 3, 11, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2818399 : Nat.Prime 2818399 := 
  lucas 6 [2, 3, 11, 42703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr42703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr192080695465187 : Nat.Prime 192080695465187 := 
  lucas 2 [2, 11, 41, 75557, 2818399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr41, pr75557, pr2818399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr200916407456585603 : Nat.Prime 200916407456585603 := 
  lucas 2 [2, 523, 192080695465187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr523, pr192080695465187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1004582037282928031 : Extra.Classified 1004582037282928031 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 200916407456585603] ⟨pr5, pr200916407456585603, trivial⟩ (by decide +kernel)⟩
theorem pr9103 : Nat.Prime 9103 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr160591 : Nat.Prime 160591 := 
  lucas 7 [2, 3, 5, 53, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr53, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr137453599 : Nat.Prime 137453599 := 
  lucas 3 [2, 3, 3, 3, 3, 59, 73, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr59, pr73, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1004689503887666683 : Extra.Classified 1004689503887666683 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 9103, 160591, 137453599] ⟨pr5, pr9103, pr160591, pr137453599, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr112691 : Nat.Prime 112691 := 
  lucas 2 [2, 5, 59, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr59, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr676147 : Nat.Prime 676147 := 
  lucas 14 [2, 3, 112691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr112691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1006300928875539739 : Extra.Classified 1006300928875539739 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [307, 1163, 1429, 2917, 676147] ⟨pr307, pr1163, pr1429, pr2917, pr676147, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr5779 : Nat.Prime 5779 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr15349 : Nat.Prime 15349 := 
  lucas 2 [2, 2, 3, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373216798319 : Nat.Prime 373216798319 := 
  lucas 7 [2, 7, 13, 13, 43, 239, 15349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr13, pr43, pr239, pr15349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1007234882785728983 : Extra.Classified 1007234882785728983 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [467, 5779, 373216798319] ⟨pr467, pr5779, pr373216798319, trivial⟩ (by decide +kernel)⟩
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr14779433 : Nat.Prime 14779433 := 
  lucas 3 [2, 2, 2, 23, 47, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr47, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3546620537011 : Nat.Prime 3546620537011 := 
  lucas 2 [2, 3, 5, 19, 421, 14779433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr421, pr14779433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1007293431819179173 : Extra.Classified 1007293431819179173 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 43, 1321, 3546620537011] ⟨pr5, pr43, pr1321, pr3546620537011, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr4235383 : Nat.Prime 4235383 := 
  lucas 5 [2, 3, 3, 3, 41, 1913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr41, pr1913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr451783 : Nat.Prime 451783 := 
  lucas 5 [2, 3, 3, 19, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7653896151557 : Nat.Prime 7653896151557 := 
  lucas 2 [2, 2, 451783, 4235383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr451783, pr4235383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61231169212457 : Nat.Prime 61231169212457 := 
  lucas 3 [2, 2, 2, 7653896151557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7653896151557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1008416125759954349 : Extra.Classified 1008416125759954349 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [43, 383, 61231169212457] ⟨pr43, pr383, pr61231169212457, trivial⟩ (by decide +kernel)⟩
theorem pr5591 : Nat.Prime 5591 := by norm_num
theorem pr699931 : Nat.Prime 699931 := 
  lucas 3 [2, 3, 3, 5, 7, 11, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr2149501 : Nat.Prime 2149501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257940121 : Nat.Prime 257940121 := 
  lucas 14 [2, 2, 2, 3, 5, 2149501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2149501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1009400743675760773 : Extra.Classified 1009400743675760773 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5591, 699931, 257940121] ⟨pr5591, pr699931, pr257940121, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr26597 : Nat.Prime 26597 := 
  lucas 2 [2, 2, 61, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr212777 : Nat.Prime 212777 := 
  lucas 3 [2, 2, 2, 26597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr26597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25533241 : Nat.Prime 25533241 := 
  lucas 11 [2, 2, 2, 3, 5, 212777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr212777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr30341 : Nat.Prime 30341 := 
  lucas 2 [2, 2, 5, 37, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217241561 : Nat.Prime 217241561 := 
  lucas 3 [2, 2, 2, 5, 179, 30341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr179, pr30341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5648280587 : Nat.Prime 5648280587 := 
  lucas 2 [2, 13, 217241561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr217241561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1009532366244447277 : Extra.Classified 1009532366244447277 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 25533241, 5648280587] ⟨pr7, pr25533241, pr5648280587, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr10111 : Nat.Prime 10111 := 
  lucas 12 [2, 3, 5, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr465107 : Nat.Prime 465107 := 
  lucas 2 [2, 23, 10111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr10111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr29303 : Nat.Prime 29303 := 
  lucas 7 [2, 7, 7, 13, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr13, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr486136771 : Nat.Prime 486136771 := 
  lucas 2 [2, 3, 5, 7, 79, 29303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr79, pr29303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr28195932719 : Nat.Prime 28195932719 := 
  lucas 11 [2, 29, 486136771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr486136771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1009787677293466849 : Extra.Classified 1009787677293466849 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 11, 465107, 28195932719] ⟨pr7, pr11, pr465107, pr28195932719, trivial⟩ (by decide +kernel)⟩
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr248291 : Nat.Prime 248291 := 
  lucas 2 [2, 5, 7, 3547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr3547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr496583 : Nat.Prime 496583 := 
  lucas 5 [2, 248291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr248291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr40531 : Nat.Prime 40531 := 
  lucas 2 [2, 3, 5, 7, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr321631 : Nat.Prime 321631 := 
  lucas 6 [2, 3, 5, 71, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr71, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2033620065517 : Nat.Prime 2033620065517 := 
  lucas 2 [2, 2, 3, 13, 40531, 321631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr40531, pr321631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1009861152994628923 : Extra.Classified 1009861152994628923 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [496583, 2033620065517] ⟨pr496583, pr2033620065517, trivial⟩ (by decide +kernel)⟩
theorem pr3203 : Nat.Prime 3203 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1794681546071 : Nat.Prime 1794681546071 := 
  lucas 28 [2, 5, 7, 17, 293, 1607, 3203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr17, pr293, pr1607, pr3203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5233291388343037 : Nat.Prime 5233291388343037 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 3, 1794681546071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr1794681546071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1010025237950206157 : Extra.Classified 1010025237950206157 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [193, 5233291388343037] ⟨pr193, pr5233291388343037, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr28771 : Nat.Prime 28771 := 
  lucas 2 [2, 3, 5, 7, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr460337 : Nat.Prime 460337 := 
  lucas 3 [2, 2, 2, 2, 28771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr28771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr4358470717 : Nat.Prime 4358470717 := 
  lucas 2 [2, 2, 3, 3, 263, 460337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr263, pr460337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12119 : Nat.Prime 12119 := 
  lucas 7 [2, 73, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105640613238647 : Nat.Prime 105640613238647 := 
  lucas 5 [2, 12119, 4358470717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12119, pr4358470717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr202196133738770359 : Nat.Prime 202196133738770359 := 
  lucas 6 [2, 3, 11, 29, 105640613238647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr105640613238647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1010980668693859987 : Extra.Classified 1010980668693859987 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 202196133738770359] ⟨pr5, pr202196133738770359, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr14657 : Nat.Prime 14657 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr126397 : Nat.Prime 126397 := 
  lucas 5 [2, 2, 3, 3, 3511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4979791028353 : Nat.Prime 4979791028353 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 14657, 126397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr14657, pr126397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49797910283531 : Nat.Prime 49797910283531 := 
  lucas 7 [2, 5, 4979791028353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4979791028353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr298787461701187 : Nat.Prime 298787461701187 := 
  lucas 2 [2, 3, 49797910283531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr49797910283531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1011993132781920433 : Extra.Classified 1011993132781920433 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 1129, 298787461701187] ⟨pr3, pr1129, pr298787461701187, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr21433 : Nat.Prime 21433 := 
  lucas 5 [2, 2, 2, 3, 19, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1628909 : Nat.Prime 1628909 := 
  lucas 2 [2, 2, 19, 21433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr21433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr466183 : Nat.Prime 466183 := 
  lucas 5 [2, 3, 3, 3, 89, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr89, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19579687 : Nat.Prime 19579687 := 
  lucas 5 [2, 3, 7, 466183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr466183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20049599489 : Nat.Prime 20049599489 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19579687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr19579687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1012428164674852787 : Extra.Classified 1012428164674852787 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 1628909, 20049599489] ⟨pr31, pr1628909, pr20049599489, trivial⟩ (by decide +kernel)⟩
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr5801 : Nat.Prime 5801 := by norm_num
theorem pr34807 : Nat.Prime 34807 := 
  lucas 3 [2, 3, 5801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr208843 : Nat.Prime 208843 := 
  lucas 2 [2, 3, 34807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr34807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326176009633 : Nat.Prime 326176009633 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 11, 17, 29, 208843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr17, pr29, pr208843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1014632777581290499 : Extra.Classified 1014632777581290499 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 797, 1301, 326176009633] ⟨pr3, pr797, pr1301, pr326176009633, trivial⟩ (by decide +kernel)⟩
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr144253 : Nat.Prime 144253 := 
  lucas 2 [2, 2, 3, 3, 4007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr4007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr40559 : Nat.Prime 40559 := 
  lucas 7 [2, 7, 2897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81119 : Nat.Prime 81119 := 
  lucas 11 [2, 40559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr40559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2584613579 : Nat.Prime 2584613579 := 
  lucas 2 [2, 89, 179, 81119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr179, pr81119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1015238589091079357 : Extra.Classified 1015238589091079357 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 389, 144253, 2584613579] ⟨pr7, pr389, pr144253, pr2584613579, trivial⟩ (by decide +kernel)⟩
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr84509 : Nat.Prime 84509 := 
  lucas 2 [2, 2, 37, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3791918831 : Nat.Prime 3791918831 := 
  lucas 7 [2, 5, 7, 641, 84509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr641, pr84509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1016051525515294699 : Extra.Classified 1016051525515294699 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 19, 1657, 2837, 3791918831] ⟨pr3, pr19, pr1657, pr2837, pr3791918831, trivial⟩ (by decide +kernel)⟩
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr7867 : Nat.Prime 7867 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr10597 : Nat.Prime 10597 := 
  lucas 5 [2, 2, 3, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr11467007 : Nat.Prime 11467007 := 
  lucas 5 [2, 29, 211, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr211, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1016191192880042671 : Extra.Classified 1016191192880042671 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1063, 7867, 10597, 11467007] ⟨pr1063, pr7867, pr10597, pr11467007, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr169489 : Nat.Prime 169489 := 
  lucas 14 [2, 2, 2, 2, 3, 3, 11, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24181 : Nat.Prime 24181 := 
  lucas 17 [2, 2, 3, 5, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr2670307831 : Nat.Prime 2670307831 := 
  lucas 3 [2, 3, 3, 3, 5, 409, 24181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr409, pr24181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1016964795516904721 : Extra.Classified 1016964795516904721 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 107, 169489, 2670307831] ⟨pr3, pr7, pr107, pr169489, pr2670307831, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1002227948606810983, 1002925238945586041, 1003338260447688139, 1004205854452701721, 1004506154699078173, 1004582037282928031, 1004689503887666683, 1006300928875539739, 1007234882785728983, 1007293431819179173, 1008416125759954349, 1009400743675760773, 1009532366244447277, 1009787677293466849, 1009861152994628923, 1010025237950206157, 1010980668693859987, 1011993132781920433, 1012428164674852787, 1014632777581290499, 1015238589091079357, 1016051525515294699, 1016191192880042671, 1016964795516904721]
theorem checked : Safe Extra.Classified entries :=
  cons item1002227948606810983 (
  cons item1002925238945586041 (
  cons item1003338260447688139 (
  cons item1004205854452701721 (
  cons item1004506154699078173 (
  cons item1004582037282928031 (
  cons item1004689503887666683 (
  cons item1006300928875539739 (
  cons item1007234882785728983 (
  cons item1007293431819179173 (
  cons item1008416125759954349 (
  cons item1009400743675760773 (
  cons item1009532366244447277 (
  cons item1009787677293466849 (
  cons item1009861152994628923 (
  cons item1010025237950206157 (
  cons item1010980668693859987 (
  cons item1011993132781920433 (
  cons item1012428164674852787 (
  cons item1014632777581290499 (
  cons item1015238589091079357 (
  cons item1016051525515294699 (
  cons item1016191192880042671 (
  cons item1016964795516904721 (nil))))))))))))))))))))))))
end Sieve.Check15b53
