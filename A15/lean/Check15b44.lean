import Extra
namespace Sieve.Check15b44
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr16673 : Nat.Prime 16673 := 
  lucas 3 [2, 2, 2, 2, 2, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33347 : Nat.Prime 33347 := 
  lucas 2 [2, 16673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr32941 : Nat.Prime 32941 := 
  lucas 2 [2, 2, 3, 3, 3, 5, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr1777103 : Nat.Prime 1777103 := 
  lucas 5 [2, 317, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr317, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292817755692342151 : Nat.Prime 292817755692342151 := 
  lucas 6 [2, 3, 5, 5, 32941, 33347, 1777103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr32941, pr33347, pr1777103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item878453267077030549 : Extra.Classified 878453267077030549 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 292817755692342151] ⟨pr3, pr292817755692342151, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr142030367 : Nat.Prime 142030367 := 
  lucas 5 [2, 137, 569, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr569, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr2078472390679 : Nat.Prime 2078472390679 := 
  lucas 3 [2, 3, 3, 3, 271, 142030367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr271, pr142030367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9249202138521551 : Nat.Prime 9249202138521551 := 
  lucas 13 [2, 5, 5, 89, 2078472390679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr89, pr2078472390679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item878674203159563729 : Extra.Classified 878674203159563729 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 19, 9249202138521551] ⟨pr5, pr19, pr9249202138521551, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr7901 : Nat.Prime 7901 := by norm_num
theorem pr442457 : Nat.Prime 442457 := 
  lucas 3 [2, 2, 2, 7, 7901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr185831941 : Nat.Prime 185831941 := 
  lucas 6 [2, 2, 3, 5, 7, 442457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr442457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2886907 : Nat.Prime 2886907 := 
  lucas 3 [2, 3, 11, 17, 31, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr31, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1576251223 : Nat.Prime 1576251223 := 
  lucas 3 [2, 3, 7, 13, 2886907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr2886907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item878753472821142041 : Extra.Classified 878753472821142041 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 185831941, 1576251223] ⟨pr3, pr185831941, pr1576251223, trivial⟩ (by decide +kernel)⟩
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr18979 : Nat.Prime 18979 := 
  lucas 2 [2, 3, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48396451 : Nat.Prime 48396451 := 
  lucas 2 [2, 3, 5, 5, 17, 18979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr17, pr18979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11518355339 : Nat.Prime 11518355339 := 
  lucas 2 [2, 7, 17, 48396451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr48396451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr133037004165451 : Nat.Prime 133037004165451 := 
  lucas 2 [2, 3, 5, 5, 7, 11, 11518355339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr11, pr11518355339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item879241560529465723 : Extra.Classified 879241560529465723 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 2203, 133037004165451] ⟨pr3, pr2203, pr133037004165451, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr25997 : Nat.Prime 25997 := 
  lucas 2 [2, 2, 67, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr75269 : Nat.Prime 75269 := 
  lucas 2 [2, 2, 31, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr602153 : Nat.Prime 602153 := 
  lucas 3 [2, 2, 2, 75269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr75269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90322951 : Nat.Prime 90322951 := 
  lucas 3 [2, 3, 5, 5, 602153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr602153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item879427102943969977 : Extra.Classified 879427102943969977 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 127, 983, 25997, 90322951] ⟨pr3, pr127, pr983, pr25997, pr90322951, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr14948519 : Nat.Prime 14948519 := 
  lucas 11 [2, 13, 37, 41, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr41, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr40039 : Nat.Prime 40039 := 
  lucas 6 [2, 3, 6673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr293200027557803153 : Nat.Prime 293200027557803153 := 
  lucas 3 [2, 2, 2, 2, 17, 1801, 40039, 14948519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr1801, pr40039, pr14948519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item879600082673409491 : Extra.Classified 879600082673409491 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 293200027557803153] ⟨pr3, pr293200027557803153, trivial⟩ (by decide +kernel)⟩
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr7379689 : Nat.Prime 7379689 := 
  lucas 13 [2, 2, 2, 3, 23, 29, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr29, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr112428031 : Nat.Prime 112428031 := 
  lucas 15 [2, 3, 5, 11, 13, 73, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr13, pr73, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item880294621785763027 : Extra.Classified 880294621785763027 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1061, 7379689, 112428031] ⟨pr1061, pr7379689, pr112428031, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr3919 : Nat.Prime 3919 := by norm_num
theorem pr203789 : Nat.Prime 203789 := 
  lucas 2 [2, 2, 13, 3919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr3919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr407579 : Nat.Prime 407579 := 
  lucas 2 [2, 203789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr203789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr40283 : Nat.Prime 40283 := 
  lucas 2 [2, 11, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3383773 : Nat.Prime 3383773 := 
  lucas 6 [2, 2, 3, 7, 40283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr40283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item880588970584715981 : Extra.Classified 880588970584715981 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 331, 643, 407579, 3383773] ⟨pr3, pr331, pr643, pr407579, pr3383773, trivial⟩ (by decide +kernel)⟩
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr4493 : Nat.Prime 4493 := by norm_num
theorem pr22017299509 : Nat.Prime 22017299509 := 
  lucas 2 [2, 2, 3, 3, 31, 4391, 4493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr31, pr4391, pr4493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr28441903471127183 : Nat.Prime 28441903471127183 := 
  lucas 5 [2, 709, 911, 22017299509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr709, pr911, pr22017299509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item881699007604944721 : Extra.Classified 881699007604944721 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 28441903471127183] ⟨pr31, pr28441903471127183, trivial⟩ (by decide +kernel)⟩
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr10937 : Nat.Prime 10937 := 
  lucas 3 [2, 2, 2, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6373 : Nat.Prime 6373 := by norm_num
theorem pr38239 : Nat.Prime 38239 := 
  lucas 13 [2, 3, 6373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr20983 : Nat.Prime 20983 := 
  lucas 3 [2, 3, 13, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125899 : Nat.Prime 125899 := 
  lucas 2 [2, 3, 20983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr20983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100467403 : Nat.Prime 100467403 := 
  lucas 3 [2, 3, 7, 19, 125899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr125899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item882366902676379633 : Extra.Classified 882366902676379633 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 10937, 38239, 100467403] ⟨pr3, pr7, pr10937, pr38239, pr100467403, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr18477463 : Nat.Prime 18477463 := 
  lucas 5 [2, 3, 19, 109, 1487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr109, pr1487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr308115263 : Nat.Prime 308115263 := 
  lucas 5 [2, 7, 13, 31, 97, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr31, pr97, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item882444197631770579 : Extra.Classified 882444197631770579 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 31, 18477463, 308115263] ⟨pr5, pr31, pr18477463, pr308115263, trivial⟩ (by decide +kernel)⟩
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr36217 : Nat.Prime 36217 := 
  lucas 19 [2, 2, 2, 3, 3, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr10747733 : Nat.Prime 10747733 := 
  lucas 2 [2, 2, 701, 3833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr701, pr3833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item883060632914984021 : Extra.Classified 883060632914984021 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 109, 1601, 36217, 10747733] ⟨pr13, pr109, pr1601, pr36217, pr10747733, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr36901 : Nat.Prime 36901 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr302974770061 : Nat.Prime 302974770061 := 
  lucas 7 [2, 2, 3, 3, 3, 3, 5, 167, 439, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr167, pr439, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item883225687211655923 : Extra.Classified 883225687211655923 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [79, 36901, 302974770061] ⟨pr79, pr36901, pr302974770061, trivial⟩ (by decide +kernel)⟩
theorem pr3877 : Nat.Prime 3877 := by norm_num
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr141307 : Nat.Prime 141307 := 
  lucas 3 [2, 3, 11, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42957329 : Nat.Prime 42957329 := 
  lucas 6 [2, 2, 2, 2, 19, 141307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr141307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr793851439921 : Nat.Prime 793851439921 := 
  lucas 13 [2, 2, 2, 2, 3, 5, 7, 11, 42957329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr11, pr42957329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item883317703348656787 : Extra.Classified 883317703348656787 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 41, 3877, 793851439921] ⟨pr7, pr41, pr3877, pr793851439921, trivial⟩ (by decide +kernel)⟩
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr6299 : Nat.Prime 6299 := by norm_num
theorem pr52659641 : Nat.Prime 52659641 := 
  lucas 3 [2, 2, 2, 5, 11, 19, 6299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr19, pr6299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr315957847 : Nat.Prime 315957847 := 
  lucas 5 [2, 3, 52659641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr52659641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item883388520111721387 : Extra.Classified 883388520111721387 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 89, 839, 1783, 315957847] ⟨pr3, pr7, pr89, pr839, pr1783, pr315957847, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr8059 : Nat.Prime 8059 := by norm_num
theorem pr32237 : Nat.Prime 32237 := 
  lucas 2 [2, 2, 8059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr48526229 : Nat.Prime 48526229 := 
  lucas 2 [2, 2, 17, 19, 23, 23, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr19, pr23, pr23, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156434004427301 : Nat.Prime 156434004427301 := 
  lucas 2 [2, 2, 5, 5, 32237, 48526229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr32237, pr48526229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176770425002850131 : Nat.Prime 176770425002850131 := 
  lucas 2 [2, 5, 113, 156434004427301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr113, pr156434004427301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item883852125014267039 : Extra.Classified 883852125014267039 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 176770425002850131] ⟨pr5, pr176770425002850131, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr12143 : Nat.Prime 12143 := 
  lucas 10 [2, 13, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4102561 : Nat.Prime 4102561 := 
  lucas 39 [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12329 : Nat.Prime 12329 := 
  lucas 3 [2, 2, 2, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2958961 : Nat.Prime 2958961 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17753767 : Nat.Prime 17753767 := 
  lucas 3 [2, 3, 2958961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2958961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item884446480597356553 : Extra.Classified 884446480597356553 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [12143, 4102561, 17753767] ⟨pr12143, pr4102561, pr17753767, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr100999 : Nat.Prime 100999 := 
  lucas 3 [2, 3, 3, 31, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5251949 : Nat.Prime 5251949 := 
  lucas 2 [2, 2, 13, 100999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr100999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr20858969 : Nat.Prime 20858969 := 
  lucas 3 [2, 2, 2, 13, 167, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr167, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr15310483247 : Nat.Prime 15310483247 := 
  lucas 5 [2, 367, 20858969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr367, pr20858969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item884508648964582441 : Extra.Classified 884508648964582441 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [11, 5251949, 15310483247] ⟨pr11, pr5251949, pr15310483247, trivial⟩ (by decide +kernel)⟩
theorem pr6037 : Nat.Prime 6037 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr964219 : Nat.Prime 964219 := 
  lucas 7 [2, 3, 271, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr271, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr7241189 : Nat.Prime 7241189 := 
  lucas 2 [2, 2, 59, 61, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr61, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item885168679562001839 : Extra.Classified 885168679562001839 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 6037, 964219, 7241189] ⟨pr3, pr7, pr6037, pr964219, pr7241189, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1342753 : Nat.Prime 1342753 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 71, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr71, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr589892101 : Nat.Prime 589892101 := 
  lucas 6 [2, 2, 3, 5, 5, 7, 257, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr7, pr257, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item886336835501049403 : Extra.Classified 886336835501049403 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 373, 1342753, 589892101] ⟨pr3, pr373, pr1342753, pr589892101, trivial⟩ (by decide +kernel)⟩
theorem pr62311 : Nat.Prime 62311 := 
  lucas 6 [2, 3, 5, 31, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr11981 : Nat.Prime 11981 := 
  lucas 2 [2, 2, 5, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214292167 : Nat.Prime 214292167 := 
  lucas 3 [2, 3, 11, 271, 11981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr271, pr11981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item886369509645877021 : Extra.Classified 886369509645877021 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 29, 109, 62311, 214292167] ⟨pr3, pr7, pr29, pr109, pr62311, pr214292167, trivial⟩ (by decide +kernel)⟩
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr35747 : Nat.Prime 35747 := 
  lucas 2 [2, 61, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr47829487 : Nat.Prime 47829487 := 
  lucas 5 [2, 3, 223, 35747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr223, pr35747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1147907689 : Nat.Prime 1147907689 := 
  lucas 7 [2, 2, 2, 3, 47829487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47829487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93832270314239 : Nat.Prime 93832270314239 := 
  lucas 7 [2, 23, 1777, 1147907689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1777, pr1147907689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42224521641407551 : Nat.Prime 42224521641407551 := 
  lucas 3 [2, 3, 3, 5, 5, 93832270314239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr93832270314239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item886714954469558579 : Extra.Classified 886714954469558579 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 42224521641407551] ⟨pr3, pr7, pr42224521641407551, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr4031681 : Nat.Prime 4031681 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 43, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr43, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8093 : Nat.Prime 8093 := by norm_num
theorem pr32377 : Nat.Prime 32377 := 
  lucas 5 [2, 2, 2, 3, 19, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr906557 : Nat.Prime 906557 := 
  lucas 2 [2, 2, 7, 32377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr32377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr220102974031 : Nat.Prime 220102974031 := 
  lucas 13 [2, 3, 5, 8093, 906557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr8093, pr906557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item887384978444276239 : Extra.Classified 887384978444276239 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [4031681, 220102974031] ⟨pr4031681, pr220102974031, trivial⟩ (by decide +kernel)⟩
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr30881 : Nat.Prime 30881 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr337079770825249 : Nat.Prime 337079770825249 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 3, 11, 809, 4259, 30881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr809, pr4259, pr30881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1348319083300997 : Nat.Prime 1348319083300997 := 
  lucas 2 [2, 2, 337079770825249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr337079770825249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item888542275895357087 : Extra.Classified 888542275895357087 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [659, 1348319083300997] ⟨pr659, pr1348319083300997, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [878453267077030549, 878674203159563729, 878753472821142041, 879241560529465723, 879427102943969977, 879600082673409491, 880294621785763027, 880588970584715981, 881699007604944721, 882366902676379633, 882444197631770579, 883060632914984021, 883225687211655923, 883317703348656787, 883388520111721387, 883852125014267039, 884446480597356553, 884508648964582441, 885168679562001839, 886336835501049403, 886369509645877021, 886714954469558579, 887384978444276239, 888542275895357087]
theorem checked : Safe Extra.Classified entries :=
  cons item878453267077030549 (
  cons item878674203159563729 (
  cons item878753472821142041 (
  cons item879241560529465723 (
  cons item879427102943969977 (
  cons item879600082673409491 (
  cons item880294621785763027 (
  cons item880588970584715981 (
  cons item881699007604944721 (
  cons item882366902676379633 (
  cons item882444197631770579 (
  cons item883060632914984021 (
  cons item883225687211655923 (
  cons item883317703348656787 (
  cons item883388520111721387 (
  cons item883852125014267039 (
  cons item884446480597356553 (
  cons item884508648964582441 (
  cons item885168679562001839 (
  cons item886336835501049403 (
  cons item886369509645877021 (
  cons item886714954469558579 (
  cons item887384978444276239 (
  cons item888542275895357087 (nil))))))))))))))))))))))))
end Sieve.Check15b44
