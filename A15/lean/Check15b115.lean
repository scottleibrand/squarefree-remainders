import Extra
namespace Sieve.Check15b115
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1914499 : Nat.Prime 1914499 := 
  lucas 2 [2, 3, 3, 31, 47, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr47, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7657997 : Nat.Prime 7657997 := 
  lucas 2 [2, 2, 1914499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1914499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr42178121 : Nat.Prime 42178121 := 
  lucas 3 [2, 2, 2, 5, 617, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr617, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1890518555661527873 : Extra.Classified 1890518555661527873 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 1951, 7657997, 42178121] ⟨pr3, pr1951, pr7657997, pr42178121, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr282299 : Nat.Prime 282299 := 
  lucas 2 [2, 191, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr191, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6775177 : Nat.Prime 6775177 := 
  lucas 5 [2, 2, 2, 3, 282299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr282299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1206230141445547 : Nat.Prime 1206230141445547 := 
  lucas 7 [2, 3, 7, 7, 23, 113, 233, 6775177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr23, pr113, pr233, pr6775177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1892575091928063307 : Extra.Classified 1892575091928063307 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 523, 1206230141445547] ⟨pr3, pr523, pr1206230141445547, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr16349 : Nat.Prime 16349 := 
  lucas 2 [2, 2, 61, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523169 : Nat.Prime 523169 := 
  lucas 3 [2, 2, 2, 2, 2, 16349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr16349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr153811687 : Nat.Prime 153811687 := 
  lucas 3 [2, 3, 7, 7, 523169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr523169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr631145982147919661 : Nat.Prime 631145982147919661 := 
  lucas 2 [2, 2, 5, 271, 397, 1907, 153811687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr271, pr397, pr1907, pr153811687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1893437946443758999 : Extra.Classified 1893437946443758999 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 631145982147919661] ⟨pr3, pr631145982147919661, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5005201 : Nat.Prime 5005201 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 43, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr43, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr6833 : Nat.Prime 6833 := by norm_num
theorem pr1802149087 : Nat.Prime 1802149087 := 
  lucas 3 [2, 3, 113, 389, 6833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr113, pr389, pr6833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18021490871 : Nat.Prime 18021490871 := 
  lucas 13 [2, 5, 1802149087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1802149087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1894224866709423539 : Extra.Classified 1894224866709423539 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 5005201, 18021490871] ⟨pr3, pr7, pr5005201, pr18021490871, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr69481 : Nat.Prime 69481 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr6702183767 : Nat.Prime 6702183767 := 
  lucas 5 [2, 19, 19, 83, 97, 1153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr83, pr97, pr1153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9088161188053 : Nat.Prime 9088161188053 := 
  lucas 2 [2, 2, 3, 113, 6702183767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr113, pr6702183767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1894363582521331487 : Extra.Classified 1894363582521331487 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 69481, 9088161188053] ⟨pr3, pr69481, pr9088161188053, trivial⟩ (by decide +kernel)⟩
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr5869 : Nat.Prime 5869 := by norm_num
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr50494364069 : Nat.Prime 50494364069 := 
  lucas 2 [2, 2, 769, 2797, 5869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr769, pr2797, pr5869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr605932368829 : Nat.Prime 605932368829 := 
  lucas 2 [2, 2, 3, 50494364069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr50494364069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1708729280097781 : Nat.Prime 1708729280097781 := 
  lucas 2 [2, 2, 3, 5, 47, 605932368829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr47, pr605932368829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1894980771628441177 : Extra.Classified 1894980771628441177 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1109, 1708729280097781] ⟨pr1109, pr1708729280097781, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr35111 : Nat.Prime 35111 := 
  lucas 13 [2, 5, 3511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr14051 : Nat.Prime 14051 := 
  lucas 2 [2, 5, 5, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84307 : Nat.Prime 84307 := 
  lucas 3 [2, 3, 14051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2023369 : Nat.Prime 2023369 := 
  lucas 11 [2, 2, 2, 3, 84307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr84307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24280429 : Nat.Prime 24280429 := 
  lucas 2 [2, 2, 3, 2023369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2023369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1897134298387334273 : Extra.Classified 1897134298387334273 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [17, 79, 1657, 35111, 24280429] ⟨pr17, pr79, pr1657, pr35111, pr24280429, trivial⟩ (by decide +kernel)⟩
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr119551 : Nat.Prime 119551 := 
  lucas 3 [2, 3, 5, 5, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70295989 : Nat.Prime 70295989 := 
  lucas 2 [2, 2, 3, 7, 7, 119551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr119551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr385611319 : Nat.Prime 385611319 := 
  lucas 6 [2, 3, 3, 29, 607, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr607, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26992792331 : Nat.Prime 26992792331 := 
  lucas 2 [2, 5, 7, 385611319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr385611319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1897485032779260871 : Extra.Classified 1897485032779260871 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [70295989, 26992792331] ⟨pr70295989, pr26992792331, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr70687 : Nat.Prime 70687 := 
  lucas 5 [2, 3, 3, 3, 7, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5513587 : Nat.Prime 5513587 := 
  lucas 3 [2, 3, 13, 70687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr70687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr253625003 : Nat.Prime 253625003 := 
  lucas 2 [2, 23, 5513587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr5513587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr731961758659 : Nat.Prime 731961758659 := 
  lucas 2 [2, 3, 13, 37, 253625003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr37, pr253625003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8585911429070071 : Nat.Prime 8585911429070071 := 
  lucas 15 [2, 3, 5, 17, 23, 731961758659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr23, pr731961758659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1897486425824493883 : Extra.Classified 1897486425824493883 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 17, 8585911429070071] ⟨pr13, pr17, pr8585911429070071, trivial⟩ (by decide +kernel)⟩
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr22811 : Nat.Prime 22811 := 
  lucas 6 [2, 5, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr958063 : Nat.Prime 958063 := 
  lucas 3 [2, 3, 7, 22811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr22811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28741891 : Nat.Prime 28741891 := 
  lucas 3 [2, 3, 5, 958063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr958063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4177 : Nat.Prime 4177 := by norm_num
theorem pr2160987816727 : Nat.Prime 2160987816727 := 
  lucas 3 [2, 3, 3, 4177, 28741891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr4177, pr28741891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1898447245885024139 : Extra.Classified 1898447245885024139 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 31, 1667, 2160987816727] ⟨pr17, pr31, pr1667, pr2160987816727, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr12157 : Nat.Prime 12157 := 
  lucas 2 [2, 2, 3, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr88023941303159 : Nat.Prime 88023941303159 := 
  lucas 7 [2, 7, 23, 41, 491, 1117, 12157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr41, pr491, pr1117, pr12157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1899820725146088889 : Extra.Classified 1899820725146088889 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [113, 191, 88023941303159] ⟨pr113, pr191, pr88023941303159, trivial⟩ (by decide +kernel)⟩
theorem pr2633 : Nat.Prime 2633 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr360187 : Nat.Prime 360187 := 
  lucas 2 [2, 3, 173, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr173, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77990570737 : Nat.Prime 77990570737 := 
  lucas 11 [2, 2, 2, 2, 3, 13, 347, 360187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr347, pr360187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr271471606376188763 : Nat.Prime 271471606376188763 := 
  lucas 2 [2, 661, 2633, 77990570737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr661, pr2633, pr77990570737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1900301244633321853 : Extra.Classified 1900301244633321853 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 271471606376188763] ⟨pr7, pr271471606376188763, trivial⟩ (by decide +kernel)⟩
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr154643 : Nat.Prime 154643 := 
  lucas 2 [2, 167, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr2221399 : Nat.Prime 2221399 := 
  lucas 6 [2, 3, 3, 3, 31, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr31, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr380105655610764931 : Nat.Prime 380105655610764931 := 
  lucas 2 [2, 3, 5, 7, 11, 479, 154643, 2221399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr479, pr154643, pr2221399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1900528278053824687 : Extra.Classified 1900528278053824687 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 380105655610764931] ⟨pr5, pr380105655610764931, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr83431 : Nat.Prime 83431 := 
  lucas 12 [2, 3, 3, 3, 3, 5, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr58031 : Nat.Prime 58031 := 
  lucas 7 [2, 5, 7, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5570977 : Nat.Prime 5570977 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 58031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr58031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1901205927672496589 : Extra.Classified 1901205927672496589 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 109, 1787, 83431, 5570977] ⟨pr3, pr7, pr109, pr1787, pr83431, pr5570977, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr26399 : Nat.Prime 26399 := 
  lucas 7 [2, 67, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211193 : Nat.Prime 211193 := 
  lucas 3 [2, 2, 2, 26399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr26399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr76958729201 : Nat.Prime 76958729201 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 911, 211193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr911, pr211193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2462679334433 : Nat.Prime 2462679334433 := 
  lucas 3 [2, 2, 2, 2, 2, 76958729201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr76958729201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1901245087806968983 : Extra.Classified 1901245087806968983 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 97, 379, 2462679334433] ⟨pr3, pr7, pr97, pr379, pr2462679334433, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr23293 : Nat.Prime 23293 := 
  lucas 5 [2, 2, 3, 3, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7097906177203 : Nat.Prime 7097906177203 := 
  lucas 2 [2, 3, 47, 47, 83, 277, 23293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr47, pr83, pr277, pr23293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28391624708813 : Nat.Prime 28391624708813 := 
  lucas 2 [2, 2, 7097906177203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7097906177203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1901415498373931807 : Extra.Classified 1901415498373931807 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [193, 347, 28391624708813] ⟨pr193, pr347, pr28391624708813, trivial⟩ (by decide +kernel)⟩
theorem pr17981 : Nat.Prime 17981 := 
  lucas 2 [2, 2, 5, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35963 : Nat.Prime 35963 := 
  lucas 2 [2, 17981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr564127 : Nat.Prime 564127 := 
  lucas 3 [2, 3, 167, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr167, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8235125947 : Nat.Prime 8235125947 := 
  lucas 2 [2, 3, 3, 811, 564127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr811, pr564127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr148232267047 : Nat.Prime 148232267047 := 
  lucas 3 [2, 3, 3, 8235125947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr8235125947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1903123096072624273 : Extra.Classified 1903123096072624273 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 17, 35963, 148232267047] ⟨pr3, pr7, pr17, pr35963, pr148232267047, trivial⟩ (by decide +kernel)⟩
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr85607 : Nat.Prime 85607 := 
  lucas 5 [2, 23, 1861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6334919 : Nat.Prime 6334919 := 
  lucas 13 [2, 37, 85607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr85607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr1077763 : Nat.Prime 1077763 := 
  lucas 2 [2, 3, 7, 67, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr67, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4356318047 : Nat.Prime 4356318047 := 
  lucas 5 [2, 43, 47, 1077763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr47, pr1077763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1904187615652840333 : Extra.Classified 1904187615652840333 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 23, 6334919, 4356318047] ⟨pr3, pr23, pr6334919, pr4356318047, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr23166721 : Nat.Prime 23166721 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 2011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr2011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4397 : Nat.Prime 4397 := by norm_num
theorem pr7559 : Nat.Prime 7559 := by norm_num
theorem pr199421539 : Nat.Prime 199421539 := 
  lucas 3 [2, 3, 4397, 7559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4397, pr7559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1908036523181702839 : Extra.Classified 1908036523181702839 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 59, 23166721, 199421539] ⟨pr7, pr59, pr23166721, pr199421539, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr15017 : Nat.Prime 15017 := 
  lucas 3 [2, 2, 2, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr540613 : Nat.Prime 540613 := 
  lucas 2 [2, 2, 3, 3, 15017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr15017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr548181583 : Nat.Prime 548181583 := 
  lucas 5 [2, 3, 13, 13, 540613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr13, pr540613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7067156968037 : Nat.Prime 7067156968037 := 
  lucas 2 [2, 2, 11, 293, 548181583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr293, pr548181583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90911907236827969 : Nat.Prime 90911907236827969 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 67, 7067156968037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr67, pr7067156968037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1909150051973387357 : Extra.Classified 1909150051973387357 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 90911907236827969] ⟨pr3, pr7, pr90911907236827969, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr28619 : Nat.Prime 28619 := 
  lucas 2 [2, 41, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr140696269897 : Nat.Prime 140696269897 := 
  lucas 5 [2, 2, 2, 3, 7, 13, 2251, 28619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr13, pr2251, pr28619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1909435086452445367 : Extra.Classified 1909435086452445367 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 11, 337, 523, 140696269897] ⟨pr7, pr11, pr337, pr523, pr140696269897, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr50329 : Nat.Prime 50329 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr603949 : Nat.Prime 603949 := 
  lucas 2 [2, 2, 3, 50329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr50329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13687 : Nat.Prime 13687 := 
  lucas 3 [2, 3, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71304672180839 : Nat.Prime 71304672180839 := 
  lucas 11 [2, 19, 227, 13687, 603949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr227, pr13687, pr603949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1909610425675049323 : Extra.Classified 1909610425675049323 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 79, 113, 71304672180839] ⟨pr3, pr79, pr113, pr71304672180839, trivial⟩ (by decide +kernel)⟩
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr6131 : Nat.Prime 6131 := by norm_num
theorem pr12263 : Nat.Prime 12263 := 
  lucas 5 [2, 6131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24527 : Nat.Prime 24527 := 
  lucas 5 [2, 12263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7427334423169 : Nat.Prime 7427334423169 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 23, 1039, 24527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr23, pr1039, pr24527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr8719690612800407 : Nat.Prime 8719690612800407 := 
  lucas 5 [2, 587, 7427334423169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr587, pr7427334423169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1909612244203291181 : Extra.Classified 1909612244203291181 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 73, 8719690612800407] ⟨pr3, pr73, pr8719690612800407, trivial⟩ (by decide +kernel)⟩
theorem pr7324799 : Nat.Prime 7324799 := 
  lucas 11 [2, 13, 13, 13, 1667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr13, pr1667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1054771057 : Nat.Prime 1054771057 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 7324799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7324799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr636623009043021271 : Nat.Prime 636623009043021271 := 
  lucas 6 [2, 3, 3, 5, 17, 29, 61, 223, 1054771057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr29, pr61, pr223, pr1054771057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1909869027129063877 : Extra.Classified 1909869027129063877 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 636623009043021271] ⟨pr3, pr636623009043021271, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1890518555661527873, 1892575091928063307, 1893437946443758999, 1894224866709423539, 1894363582521331487, 1894980771628441177, 1897134298387334273, 1897485032779260871, 1897486425824493883, 1898447245885024139, 1899820725146088889, 1900301244633321853, 1900528278053824687, 1901205927672496589, 1901245087806968983, 1901415498373931807, 1903123096072624273, 1904187615652840333, 1908036523181702839, 1909150051973387357, 1909435086452445367, 1909610425675049323, 1909612244203291181, 1909869027129063877]
theorem checked : Safe Extra.Classified entries :=
  cons item1890518555661527873 (
  cons item1892575091928063307 (
  cons item1893437946443758999 (
  cons item1894224866709423539 (
  cons item1894363582521331487 (
  cons item1894980771628441177 (
  cons item1897134298387334273 (
  cons item1897485032779260871 (
  cons item1897486425824493883 (
  cons item1898447245885024139 (
  cons item1899820725146088889 (
  cons item1900301244633321853 (
  cons item1900528278053824687 (
  cons item1901205927672496589 (
  cons item1901245087806968983 (
  cons item1901415498373931807 (
  cons item1903123096072624273 (
  cons item1904187615652840333 (
  cons item1908036523181702839 (
  cons item1909150051973387357 (
  cons item1909435086452445367 (
  cons item1909610425675049323 (
  cons item1909612244203291181 (
  cons item1909869027129063877 (nil))))))))))))))))))))))))
end Sieve.Check15b115
