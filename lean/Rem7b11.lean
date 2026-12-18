import Basic
namespace Sieve.Rem7b11
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item34469604754652923 : PrimeCert.Good 11 34469604754652923 :=
  composite 753373 (by decide +kernel)
theorem item34508580436122487 : PrimeCert.Good 11 34508580436122487 :=
  composite 5099 (by decide +kernel)
theorem item34543535952547987 : PrimeCert.Good 11 34543535952547987 :=
  composite 139 (by decide +kernel)
theorem item34572095367267823 : PrimeCert.Good 11 34572095367267823 :=
  composite 503647 (by decide +kernel)
theorem item34588090706031331 : PrimeCert.Good 11 34588090706031331 :=
  composite 7 (by decide +kernel)
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr172597 : Nat.Prime 172597 := 
  lucas 2 [2, 2, 3, 19, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr210709 : Nat.Prime 210709 := 
  lucas 2 [2, 2, 3, 3, 3, 1951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr1951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5023 : Nat.Prime 5023 := by norm_num
theorem pr34708281238713011 : Nat.Prime 34708281238713011 := 
  lucas 2 [2, 5, 19, 5023, 172597, 210709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr5023, pr172597, pr210709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item34708281238713139 : PrimeCert.Good 11 34708281238713139 :=
  fun _ => ⟨7, by decide, by decide, success [34708281238713011] ⟨pr34708281238713011, trivial⟩ (by decide +kernel)⟩
theorem item34722535788075139 : PrimeCert.Good 11 34722535788075139 :=
  composite 53 (by decide +kernel)
theorem item34879269585306031 : PrimeCert.Good 11 34879269585306031 :=
  composite 35099 (by decide +kernel)
theorem item34897321043305063 : PrimeCert.Good 11 34897321043305063 :=
  composite 7 (by decide +kernel)
theorem item34928191744213579 : PrimeCert.Good 11 34928191744213579 :=
  composite 7 (by decide +kernel)
theorem item34938159677602927 : PrimeCert.Good 11 34938159677602927 :=
  composite 1228001 (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr27773 : Nat.Prime 27773 := 
  lucas 2 [2, 2, 53, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55547 : Nat.Prime 55547 := 
  lucas 2 [2, 27773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr52727 : Nat.Prime 52727 := 
  lucas 5 [2, 41, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54836081 : Nat.Prime 54836081 := 
  lucas 6 [2, 2, 2, 2, 5, 13, 52727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr13, pr52727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item34998307802117431 : PrimeCert.Good 11 34998307802117431 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 5, 383, 55547, 54836081] ⟨pr2, pr3, pr5, pr383, pr55547, pr54836081, trivial⟩ (by decide +kernel)⟩
theorem item35043867806199883 : PrimeCert.Good 11 35043867806199883 :=
  composite 31 (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr16381 : Nat.Prime 16381 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163811 : Nat.Prime 163811 := 
  lucas 6 [2, 5, 16381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr16381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr275096330473 : Nat.Prime 275096330473 := 
  lucas 5 [2, 2, 2, 3, 167, 419, 163811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr167, pr419, pr163811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item35084410506876103 : PrimeCert.Good 11 35084410506876103 :=
  fun _ => ⟨11, by decide, by decide, success [5, 23, 1109, 275096330473] ⟨pr5, pr23, pr1109, pr275096330473, trivial⟩ (by decide +kernel)⟩
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr4217 : Nat.Prime 4217 := by norm_num
theorem pr151813 : Nat.Prime 151813 := 
  lucas 2 [2, 2, 3, 3, 4217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr4217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr35401 : Nat.Prime 35401 := 
  lucas 13 [2, 2, 2, 3, 5, 5, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39823800216331 : Nat.Prime 39823800216331 := 
  lucas 3 [2, 3, 5, 13, 19, 35401, 151813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr19, pr35401, pr151813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item35084767990587739 : PrimeCert.Good 11 35084767990587739 :=
  fun _ => ⟨7, by decide, by decide, success [881, 39823800216331] ⟨pr881, pr39823800216331, trivial⟩ (by decide +kernel)⟩
theorem item35131759929346039 : PrimeCert.Good 11 35131759929346039 :=
  composite 313 (by decide +kernel)
theorem item35200794778441531 : PrimeCert.Good 11 35200794778441531 :=
  composite 41 (by decide +kernel)
theorem item35224913582516851 : PrimeCert.Good 11 35224913582516851 :=
  composite 61 (by decide +kernel)
theorem item35237774668547887 : PrimeCert.Good 11 35237774668547887 :=
  composite 67 (by decide +kernel)
theorem item35299679979868207 : PrimeCert.Good 11 35299679979868207 :=
  composite 31 (by decide +kernel)
theorem item35325280206733651 : PrimeCert.Good 11 35325280206733651 :=
  composite 53 (by decide +kernel)
theorem item35540610464450851 : PrimeCert.Good 11 35540610464450851 :=
  composite 117281 (by decide +kernel)
theorem item35620933145929783 : PrimeCert.Good 11 35620933145929783 :=
  composite 137 (by decide +kernel)
theorem item35643460233461551 : PrimeCert.Good 11 35643460233461551 :=
  composite 3547949 (by decide +kernel)
theorem item35644807451727151 : PrimeCert.Good 11 35644807451727151 :=
  composite 97 (by decide +kernel)
theorem item35692215271254007 : PrimeCert.Good 11 35692215271254007 :=
  composite 5471 (by decide +kernel)
theorem item35719236122457427 : PrimeCert.Good 11 35719236122457427 :=
  composite 41 (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr301991 : Nat.Prime 301991 := 
  lucas 14 [2, 5, 13, 23, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr23, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr330097 : Nat.Prime 330097 := 
  lucas 5 [2, 2, 2, 2, 3, 13, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr358417 : Nat.Prime 358417 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 19, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr19, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item35729272876212007 : PrimeCert.Good 11 35729272876212007 :=
  fun _ => ⟨11, by decide, by decide, success [301991, 330097, 358417] ⟨pr301991, pr330097, pr358417, trivial⟩ (by decide +kernel)⟩
theorem item35798143086494251 : PrimeCert.Good 11 35798143086494251 :=
  composite 103 (by decide +kernel)
theorem item35817831427901623 : PrimeCert.Good 11 35817831427901623 :=
  composite 131 (by decide +kernel)
theorem item35857819282488487 : PrimeCert.Good 11 35857819282488487 :=
  composite 571 (by decide +kernel)
theorem item35897294311162855 : PrimeCert.Good 11 35897294311162855 :=
  composite 5 (by decide +kernel)
theorem item35940155922592783 : PrimeCert.Good 11 35940155922592783 :=
  composite 43 (by decide +kernel)
theorem item35969680955785039 : PrimeCert.Good 11 35969680955785039 :=
  composite 613 (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr9380611 : Nat.Prime 9380611 := 
  lucas 7 [2, 3, 3, 3, 3, 5, 37, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr37, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281418331 : Nat.Prime 281418331 := 
  lucas 2 [2, 3, 5, 9380611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr9380611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14633753213 : Nat.Prime 14633753213 := 
  lucas 2 [2, 2, 13, 281418331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr281418331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7218332912363659 : Nat.Prime 7218332912363659 := 
  lucas 2 [2, 3, 229, 359, 14633753213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr229, pr359, pr14633753213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36091664561818303 : PrimeCert.Good 11 36091664561818303 :=
  fun _ => ⟨3, by decide, by decide, success [5, 7218332912363659] ⟨pr5, pr7218332912363659, trivial⟩ (by decide +kernel)⟩
theorem item36158272420300279 : PrimeCert.Good 11 36158272420300279 :=
  composite 43 (by decide +kernel)
theorem item36177138252850939 : PrimeCert.Good 11 36177138252850939 :=
  composite 35515201 (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1303 : Nat.Prime 1303 := by norm_num
theorem pr18713687 : Nat.Prime 18713687 := 
  lucas 5 [2, 43, 167, 1303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr167, pr1303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3217 : Nat.Prime 3217 := by norm_num
theorem pr2657243 : Nat.Prime 2657243 := 
  lucas 2 [2, 7, 59, 3217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr3217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5314487 : Nat.Prime 5314487 := 
  lucas 5 [2, 2657243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2657243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5171589606745589 : Nat.Prime 5171589606745589 := 
  lucas 2 [2, 2, 13, 5314487, 18713687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr5314487, pr18713687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36201127247219131 : PrimeCert.Good 11 36201127247219131 :=
  fun _ => ⟨3, by decide, by decide, success [7, 5171589606745589] ⟨pr7, pr5171589606745589, trivial⟩ (by decide +kernel)⟩
theorem item36223781468772031 : PrimeCert.Good 11 36223781468772031 :=
  composite 1621381 (by decide +kernel)
theorem item36297606085806787 : PrimeCert.Good 11 36297606085806787 :=
  composite 463 (by decide +kernel)
theorem item36309123016443439 : PrimeCert.Good 11 36309123016443439 :=
  composite 101 (by decide +kernel)
theorem item36382804183278079 : PrimeCert.Good 11 36382804183278079 :=
  composite 23 (by decide +kernel)
theorem item36384845400909007 : PrimeCert.Good 11 36384845400909007 :=
  composite 89 (by decide +kernel)
theorem item36421851899071627 : PrimeCert.Good 11 36421851899071627 :=
  composite 11981 (by decide +kernel)
theorem item36422815391767879 : PrimeCert.Good 11 36422815391767879 :=
  composite 89669 (by decide +kernel)
theorem item36423488777439031 : PrimeCert.Good 11 36423488777439031 :=
  composite 5651 (by decide +kernel)
theorem pr9461 : Nat.Prime 9461 := by norm_num
theorem pr75689 : Nat.Prime 75689 := 
  lucas 3 [2, 2, 2, 9461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151379 : Nat.Prime 151379 := 
  lucas 2 [2, 75689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr75689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr302759 : Nat.Prime 302759 := 
  lucas 7 [2, 151379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr301819667 : Nat.Prime 301819667 := 
  lucas 2 [2, 17, 43, 43, 4801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr43, pr43, pr4801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36460069603939951 : PrimeCert.Good 11 36460069603939951 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 19, 302759, 301819667] ⟨pr3, pr7, pr19, pr302759, pr301819667, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr8951 : Nat.Prime 8951 := by norm_num
theorem pr17903 : Nat.Prime 17903 := 
  lucas 5 [2, 8951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr17449 : Nat.Prime 17449 := 
  lucas 14 [2, 2, 2, 3, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174491 : Nat.Prime 174491 := 
  lucas 6 [2, 5, 17449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19086174563 : Nat.Prime 19086174563 := 
  lucas 2 [2, 7, 13, 601, 174491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr601, pr174491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36561876802548631 : PrimeCert.Good 11 36561876802548631 :=
  fun _ => ⟨3, by decide, by decide, success [107, 17903, 19086174563] ⟨pr107, pr17903, pr19086174563, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr17053 : Nat.Prime 17053 := 
  lucas 2 [2, 2, 3, 7, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr10640309 : Nat.Prime 10640309 := 
  lucas 2 [2, 2, 7, 211, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr211, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85122473 : Nat.Prime 85122473 := 
  lucas 3 [2, 2, 2, 10640309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10640309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36590318162865331 : PrimeCert.Good 11 36590318162865331 :=
  fun _ => ⟨11, by decide, by decide, success [7, 13, 277, 17053, 85122473] ⟨pr7, pr13, pr277, pr17053, pr85122473, trivial⟩ (by decide +kernel)⟩
theorem item36601068691791223 : PrimeCert.Good 11 36601068691791223 :=
  composite 3613 (by decide +kernel)
theorem item36603247296588487 : PrimeCert.Good 11 36603247296588487 :=
  composite 31 (by decide +kernel)
theorem item36675701073839923 : PrimeCert.Good 11 36675701073839923 :=
  composite 2606771 (by decide +kernel)
theorem item36807572934176227 : PrimeCert.Good 11 36807572934176227 :=
  composite 9941 (by decide +kernel)
theorem item36814345253591083 : PrimeCert.Good 11 36814345253591083 :=
  composite 19 (by decide +kernel)
theorem item36815666156361187 : PrimeCert.Good 11 36815666156361187 :=
  composite 2053 (by decide +kernel)
theorem item36842873349880123 : PrimeCert.Good 11 36842873349880123 :=
  composite 50261 (by decide +kernel)
theorem item36857197463253451 : PrimeCert.Good 11 36857197463253451 :=
  composite 37 (by decide +kernel)
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr139981 : Nat.Prime 139981 := 
  lucas 10 [2, 2, 3, 5, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75589741 : Nat.Prime 75589741 := 
  lucas 6 [2, 2, 3, 3, 3, 5, 139981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr139981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6841 : Nat.Prime 6841 := by norm_num
theorem pr449885193817471 : Nat.Prime 449885193817471 := 
  lucas 3 [2, 3, 5, 29, 6841, 75589741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29, pr6841, pr75589741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36890585893032623 : Nat.Prime 36890585893032623 := 
  lucas 5 [2, 41, 449885193817471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr449885193817471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36890585893032631 : PrimeCert.Good 11 36890585893032631 :=
  fun _ => ⟨3, by decide, by decide, success [36890585893032623] ⟨pr36890585893032623, trivial⟩ (by decide +kernel)⟩
theorem item36893002499023651 : PrimeCert.Good 11 36893002499023651 :=
  composite 249911 (by decide +kernel)
theorem item36915928490801203 : PrimeCert.Good 11 36915928490801203 :=
  composite 15809 (by decide +kernel)
theorem item36972698947795339 : PrimeCert.Good 11 36972698947795339 :=
  composite 41 (by decide +kernel)
theorem item37022624566386307 : PrimeCert.Good 11 37022624566386307 :=
  composite 51449 (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr89603 : Nat.Prime 89603 := 
  lucas 2 [2, 71, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23834399 : Nat.Prime 23834399 := 
  lucas 7 [2, 7, 19, 89603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr89603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2311849 : Nat.Prime 2311849 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 7, 11, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9247397 : Nat.Prime 9247397 := 
  lucas 2 [2, 2, 2311849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2311849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73979177 : Nat.Prime 73979177 := 
  lucas 3 [2, 2, 2, 9247397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9247397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37028233668502339 : PrimeCert.Good 11 37028233668502339 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 23834399, 73979177] ⟨pr3, pr7, pr23834399, pr73979177, trivial⟩ (by decide +kernel)⟩
theorem pr71809 : Nat.Prime 71809 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287237 : Nat.Prime 287237 := 
  lucas 2 [2, 2, 71809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr13831 : Nat.Prime 13831 := 
  lucas 6 [2, 3, 5, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr3701894813 : Nat.Prime 3701894813 := 
  lucas 2 [2, 2, 7, 11, 11, 79, 13831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr11, pr79, pr13831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37216240614060883 : PrimeCert.Good 11 37216240614060883 :=
  fun _ => ⟨11, by decide, by decide, success [5, 7, 287237, 3701894813] ⟨pr5, pr7, pr287237, pr3701894813, trivial⟩ (by decide +kernel)⟩
theorem pr3739 : Nat.Prime 3739 := by norm_num
theorem pr82706681 : Nat.Prime 82706681 := 
  lucas 3 [2, 2, 2, 5, 7, 79, 3739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr79, pr3739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12902242237 : Nat.Prime 12902242237 := 
  lucas 2 [2, 2, 3, 13, 82706681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr82706681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9754095131173 : Nat.Prime 9754095131173 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 12902242237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr12902242237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12407209006852057 : Nat.Prime 12407209006852057 := 
  lucas 5 [2, 2, 2, 3, 53, 9754095131173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr53, pr9754095131173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37221627020556427 : PrimeCert.Good 11 37221627020556427 :=
  fun _ => ⟨8, by decide, by decide, success [3, 12407209006852057] ⟨pr3, pr12407209006852057, trivial⟩ (by decide +kernel)⟩
theorem item37300910429488003 : PrimeCert.Good 11 37300910429488003 :=
  composite 73 (by decide +kernel)
def entries : List ℕ := [34469604754652923, 34508580436122487, 34543535952547987, 34572095367267823, 34588090706031331, 34708281238713139, 34722535788075139, 34879269585306031, 34897321043305063, 34928191744213579, 34938159677602927, 34998307802117431, 35043867806199883, 35084410506876103, 35084767990587739, 35131759929346039, 35200794778441531, 35224913582516851, 35237774668547887, 35299679979868207, 35325280206733651, 35540610464450851, 35620933145929783, 35643460233461551, 35644807451727151, 35692215271254007, 35719236122457427, 35729272876212007, 35798143086494251, 35817831427901623, 35857819282488487, 35897294311162855, 35940155922592783, 35969680955785039, 36091664561818303, 36158272420300279, 36177138252850939, 36201127247219131, 36223781468772031, 36297606085806787, 36309123016443439, 36382804183278079, 36384845400909007, 36421851899071627, 36422815391767879, 36423488777439031, 36460069603939951, 36561876802548631, 36590318162865331, 36601068691791223, 36603247296588487, 36675701073839923, 36807572934176227, 36814345253591083, 36815666156361187, 36842873349880123, 36857197463253451, 36890585893032631, 36893002499023651, 36915928490801203, 36972698947795339, 37022624566386307, 37028233668502339, 37216240614060883, 37221627020556427, 37300910429488003]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item34469604754652923 (
  cons item34508580436122487 (
  cons item34543535952547987 (
  cons item34572095367267823 (
  cons item34588090706031331 (
  cons item34708281238713139 (
  cons item34722535788075139 (
  cons item34879269585306031 (
  cons item34897321043305063 (
  cons item34928191744213579 (
  cons item34938159677602927 (
  cons item34998307802117431 (
  cons item35043867806199883 (
  cons item35084410506876103 (
  cons item35084767990587739 (
  cons item35131759929346039 (
  cons item35200794778441531 (
  cons item35224913582516851 (
  cons item35237774668547887 (
  cons item35299679979868207 (
  cons item35325280206733651 (
  cons item35540610464450851 (
  cons item35620933145929783 (
  cons item35643460233461551 (
  cons item35644807451727151 (
  cons item35692215271254007 (
  cons item35719236122457427 (
  cons item35729272876212007 (
  cons item35798143086494251 (
  cons item35817831427901623 (
  cons item35857819282488487 (
  cons item35897294311162855 (
  cons item35940155922592783 (
  cons item35969680955785039 (
  cons item36091664561818303 (
  cons item36158272420300279 (
  cons item36177138252850939 (
  cons item36201127247219131 (
  cons item36223781468772031 (
  cons item36297606085806787 (
  cons item36309123016443439 (
  cons item36382804183278079 (
  cons item36384845400909007 (
  cons item36421851899071627 (
  cons item36422815391767879 (
  cons item36423488777439031 (
  cons item36460069603939951 (
  cons item36561876802548631 (
  cons item36590318162865331 (
  cons item36601068691791223 (
  cons item36603247296588487 (
  cons item36675701073839923 (
  cons item36807572934176227 (
  cons item36814345253591083 (
  cons item36815666156361187 (
  cons item36842873349880123 (
  cons item36857197463253451 (
  cons item36890585893032631 (
  cons item36893002499023651 (
  cons item36915928490801203 (
  cons item36972698947795339 (
  cons item37022624566386307 (
  cons item37028233668502339 (
  cons item37216240614060883 (
  cons item37221627020556427 (
  cons item37300910429488003 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b11
