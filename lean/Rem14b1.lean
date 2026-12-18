import Basic
namespace Sieve.Rem14b1
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr141851 : Nat.Prime 141851 := 
  lucas 2 [2, 5, 5, 2837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr2837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr59243 : Nat.Prime 59243 := 
  lucas 2 [2, 19, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr700963177 : Nat.Prime 700963177 := 
  lucas 5 [2, 2, 2, 3, 17, 29, 59243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr29, pr59243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4205779063 : Nat.Prime 4205779063 := 
  lucas 3 [2, 3, 700963177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr700963177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12528473283177889 : Certify.Good 14 12528473283177889 :=
  ⟨4, by decide, by decide, by decide, success [3, 7, 141851, 4205779063] ⟨pr3, pr7, pr141851, pr4205779063, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr77587 : Nat.Prime 77587 := 
  lucas 2 [2, 3, 67, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr26993 : Nat.Prime 26993 := 
  lucas 3 [2, 2, 2, 2, 7, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5813 : Nat.Prime 5813 := by norm_num
theorem pr1569103091 : Nat.Prime 1569103091 := 
  lucas 2 [2, 5, 5813, 26993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5813, pr26993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4382712054771013 : Nat.Prime 4382712054771013 := 
  lucas 2 [2, 2, 3, 3, 77587, 1569103091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr77587, pr1569103091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item13148136164313103 : Certify.Good 14 13148136164313103 :=
  ⟨6, by decide, by decide, by decide, success [3, 4382712054771013] ⟨pr3, pr4382712054771013, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr249176539 : Nat.Prime 249176539 := 
  lucas 2 [2, 3, 3, 13, 227, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr227, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item13729828384369021 : Certify.Good 14 13729828384369021 :=
  ⟨11, by decide, by decide, by decide, success [37, 479, 3109, 249176539] ⟨pr37, pr479, pr3109, pr249176539, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr78707 : Nat.Prime 78707 := 
  lucas 2 [2, 23, 29, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr29, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr258241 : Nat.Prime 258241 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 3, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr927601673 : Nat.Prime 927601673 := 
  lucas 3 [2, 2, 2, 449, 258241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr449, pr258241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14674757720239523 : Certify.Good 14 14674757720239523 :=
  ⟨9, by decide, by decide, by decide, success [3, 67, 78707, 927601673] ⟨pr3, pr67, pr78707, pr927601673, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr68111 : Nat.Prime 68111 := 
  lucas 7 [2, 5, 7, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr8837 : Nat.Prime 8837 := by norm_num
theorem pr140402257 : Nat.Prime 140402257 := 
  lucas 5 [2, 2, 2, 2, 3, 331, 8837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr331, pr8837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item15731033218136923 : Certify.Good 14 15731033218136923 :=
  ⟨3, by decide, by decide, by decide, success [5, 7, 47, 68111, 140402257] ⟨pr5, pr7, pr47, pr68111, pr140402257, trivial⟩ (by decide +kernel)⟩
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr50221 : Nat.Prime 50221 := 
  lucas 13 [2, 2, 3, 3, 3, 3, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14813 : Nat.Prime 14813 := 
  lucas 2 [2, 2, 7, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18397747 : Nat.Prime 18397747 := 
  lucas 5 [2, 3, 3, 3, 23, 14813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr14813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item16803937795706273 : Certify.Good 14 16803937795706273 :=
  ⟨2, by decide, by decide, by decide, success [13, 1399, 50221, 18397747] ⟨pr13, pr1399, pr50221, pr18397747, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr152377 : Nat.Prime 152377 := 
  lucas 5 [2, 2, 2, 3, 7, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr1117489 : Nat.Prime 1117489 := 
  lucas 11 [2, 2, 2, 2, 3, 31, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr31, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20114803 : Nat.Prime 20114803 := 
  lucas 3 [2, 3, 3, 1117489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1117489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr343283733713873 : Nat.Prime 343283733713873 := 
  lucas 3 [2, 2, 2, 2, 7, 152377, 20114803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr152377, pr20114803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item18194037886835273 : Certify.Good 14 18194037886835273 :=
  ⟨2, by decide, by decide, by decide, success [53, 343283733713873] ⟨pr53, pr343283733713873, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr24473 : Nat.Prime 24473 := 
  lucas 3 [2, 2, 2, 7, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48947 : Nat.Prime 48947 := 
  lucas 2 [2, 24473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr24473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr164893 : Nat.Prime 164893 := 
  lucas 14 [2, 2, 3, 7, 13, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr215197 : Nat.Prime 215197 := 
  lucas 2 [2, 2, 3, 79, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19105446687208121 : Certify.Good 14 19105446687208121 :=
  ⟨6, by decide, by decide, by decide, success [11, 48947, 164893, 215197] ⟨pr11, pr48947, pr164893, pr215197, trivial⟩ (by decide +kernel)⟩
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr2971 : Nat.Prime 2971 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr4079 : Nat.Prime 4079 := by norm_num
theorem pr1868183 : Nat.Prime 1868183 := 
  lucas 5 [2, 229, 4079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr229, pr4079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4195939019 : Nat.Prime 4195939019 := 
  lucas 2 [2, 1123, 1868183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1123, pr1868183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19484568732180883 : Certify.Good 14 19484568732180883 :=
  ⟨12, by decide, by decide, by decide, success [3, 521, 2971, 4195939019] ⟨pr3, pr521, pr2971, pr4195939019, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr24247 : Nat.Prime 24247 := 
  lucas 3 [2, 3, 3, 3, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1386809735183 : Nat.Prime 1386809735183 := 
  lucas 5 [2, 17, 1297, 1297, 24247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1297, pr1297, pr24247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61019628348053 : Nat.Prime 61019628348053 := 
  lucas 2 [2, 2, 11, 1386809735183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1386809735183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item20075457726513533 : Certify.Good 14 20075457726513533 :=
  ⟨12, by decide, by decide, by decide, success [7, 47, 61019628348053] ⟨pr7, pr47, pr61019628348053, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr2591 : Nat.Prime 2591 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr2297 : Nat.Prime 2297 := by norm_num
theorem pr16593529 : Nat.Prime 16593529 := 
  lucas 19 [2, 2, 2, 3, 7, 43, 2297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr43, pr2297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item20348164578499591 : Certify.Good 14 20348164578499591 :=
  ⟨5, by decide, by decide, by decide, success [317, 1493, 2591, 16593529] ⟨pr317, pr1493, pr2591, pr16593529, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr100537 : Nat.Prime 100537 := 
  lucas 7 [2, 2, 2, 3, 59, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr59, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6917 : Nat.Prime 6917 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1424903 : Nat.Prime 1424903 := 
  lucas 5 [2, 103, 6917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr6917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88343987 : Nat.Prime 88343987 := 
  lucas 2 [2, 31, 1424903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr1424903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21272005413340537 : Certify.Good 14 21272005413340537 :=
  ⟨5, by decide, by decide, by decide, success [5, 479, 100537, 88343987] ⟨pr5, pr479, pr100537, pr88343987, trivial⟩ (by decide +kernel)⟩
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr2939 : Nat.Prime 2939 := by norm_num
theorem pr1904473 : Nat.Prime 1904473 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 2939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr2939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr4994897 : Nat.Prime 4994897 := 
  lucas 3 [2, 2, 2, 2, 263, 1187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr263, pr1187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21298815455915191 : Certify.Good 14 21298815455915191 :=
  ⟨5, by decide, by decide, by decide, success [2239, 1904473, 4994897] ⟨pr2239, pr1904473, pr4994897, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr40063 : Nat.Prime 40063 := 
  lucas 3 [2, 3, 11, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160253 : Nat.Prime 160253 := 
  lucas 2 [2, 2, 40063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr40063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8974169 : Nat.Prime 8974169 := 
  lucas 3 [2, 2, 2, 7, 160253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr160253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1357801 : Nat.Prime 1357801 := 
  lucas 17 [2, 2, 2, 3, 5, 5, 31, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr31, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143926907 : Nat.Prime 143926907 := 
  lucas 2 [2, 53, 1357801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr1357801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21957614580110323 : Certify.Good 14 21957614580110323 :=
  ⟨9, by decide, by decide, by decide, success [17, 8974169, 143926907] ⟨pr17, pr8974169, pr143926907, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr5641 : Nat.Prime 5641 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr26513 : Nat.Prime 26513 := 
  lucas 3 [2, 2, 2, 2, 1657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2053 : Nat.Prime 2053 := by norm_num
theorem pr979761403 : Nat.Prime 979761403 := 
  lucas 2 [2, 3, 3, 2053, 26513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2053, pr26513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item22002326449879871 : Certify.Good 14 22002326449879871 :=
  ⟨3, by decide, by decide, by decide, success [3, 1327, 5641, 979761403] ⟨pr3, pr1327, pr5641, pr979761403, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr1089469 : Nat.Prime 1089469 := 
  lucas 2 [2, 2, 3, 3, 53, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr53, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr175267 : Nat.Prime 175267 := 
  lucas 2 [2, 3, 3, 7, 13, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6819638971 : Nat.Prime 6819638971 := 
  lucas 2 [2, 3, 5, 1297, 175267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1297, pr175267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item22289355750289709 : Certify.Good 14 22289355750289709 :=
  ⟨9, by decide, by decide, by decide, success [3, 1089469, 6819638971] ⟨pr3, pr1089469, pr6819638971, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr4904327 : Nat.Prime 4904327 := 
  lucas 5 [2, 7, 137, 2557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr137, pr2557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr42804007 : Nat.Prime 42804007 := 
  lucas 6 [2, 3, 7, 43, 137, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr43, pr137, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item22461958654496939 : Certify.Good 14 22461958654496939 :=
  ⟨4, by decide, by decide, by decide, success [107, 4904327, 42804007] ⟨pr107, pr4904327, pr42804007, trivial⟩ (by decide +kernel)⟩
theorem pr139021 : Nat.Prime 139021 := 
  lucas 2 [2, 2, 3, 5, 7, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9419 : Nat.Prime 9419 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr25364726509 : Nat.Prime 25364726509 := 
  lucas 2 [2, 2, 3, 11, 23, 887, 9419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr23, pr887, pr9419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24683607508070207 : Certify.Good 14 24683607508070207 :=
  ⟨14, by decide, by decide, by decide, success [7, 139021, 25364726509] ⟨pr7, pr139021, pr25364726509, trivial⟩ (by decide +kernel)⟩
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr196139 : Nat.Prime 196139 := 
  lucas 2 [2, 281, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr281, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9414673 : Nat.Prime 9414673 := 
  lucas 5 [2, 2, 2, 2, 3, 196139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr196139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37658693 : Nat.Prime 37658693 := 
  lucas 2 [2, 2, 9414673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr9414673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68237551717 : Nat.Prime 68237551717 := 
  lucas 2 [2, 2, 3, 151, 37658693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr151, pr37658693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24941575765636483 : Certify.Good 14 24941575765636483 :=
  ⟨12, by decide, by decide, by decide, success [3, 73, 1669, 68237551717] ⟨pr3, pr73, pr1669, pr68237551717, trivial⟩ (by decide +kernel)⟩
theorem pr729613 : Nat.Prime 729613 := 
  lucas 7 [2, 2, 3, 3, 13, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr27653 : Nat.Prime 27653 := 
  lucas 2 [2, 2, 31, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11826690347 : Nat.Prime 11826690347 := 
  lucas 2 [2, 281, 761, 27653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr281, pr761, pr27653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item25886721072438157 : Certify.Good 14 25886721072438157 :=
  ⟨10, by decide, by decide, by decide, success [3, 729613, 11826690347] ⟨pr3, pr729613, pr11826690347, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr6247 : Nat.Prime 6247 := by norm_num
theorem pr24989 : Nat.Prime 24989 := 
  lucas 2 [2, 2, 6247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr12265709 : Nat.Prime 12265709 := 
  lucas 2 [2, 2, 7, 13, 31, 1087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr31, pr1087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26420666041924031 : Certify.Good 14 26420666041924031 :=
  ⟨5, by decide, by decide, by decide, success [3, 59, 487, 24989, 12265709] ⟨pr3, pr59, pr487, pr24989, pr12265709, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr15241 : Nat.Prime 15241 := 
  lucas 11 [2, 2, 2, 3, 5, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr43177 : Nat.Prime 43177 := 
  lucas 5 [2, 2, 2, 3, 7, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr1454347 : Nat.Prime 1454347 := 
  lucas 2 [2, 3, 3, 43, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5817389 : Nat.Prime 5817389 := 
  lucas 2 [2, 2, 1454347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1454347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26797363791560203 : Certify.Good 14 26797363791560203 :=
  ⟨13, by decide, by decide, by decide, success [7, 15241, 43177, 5817389] ⟨pr7, pr15241, pr43177, pr5817389, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [12528473283177889, 13148136164313103, 13729828384369021, 14674757720239523, 15731033218136923, 16803937795706273, 18194037886835273, 19105446687208121, 19484568732180883, 20075457726513533, 20348164578499591, 21272005413340537, 21298815455915191, 21957614580110323, 22002326449879871, 22289355750289709, 22461958654496939, 24683607508070207, 24941575765636483, 25886721072438157, 26420666041924031, 26797363791560203]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item12528473283177889 (
  cons item13148136164313103 (
  cons item13729828384369021 (
  cons item14674757720239523 (
  cons item15731033218136923 (
  cons item16803937795706273 (
  cons item18194037886835273 (
  cons item19105446687208121 (
  cons item19484568732180883 (
  cons item20075457726513533 (
  cons item20348164578499591 (
  cons item21272005413340537 (
  cons item21298815455915191 (
  cons item21957614580110323 (
  cons item22002326449879871 (
  cons item22289355750289709 (
  cons item22461958654496939 (
  cons item24683607508070207 (
  cons item24941575765636483 (
  cons item25886721072438157 (
  cons item26420666041924031 (
  cons item26797363791560203 (nil))))))))))))))))))))))
end Sieve.Rem14b1
