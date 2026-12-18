import Extra
namespace Sieve.Check15b30
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr193301 : Nat.Prime 193301 := 
  lucas 2 [2, 2, 5, 5, 1933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr1933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr3923 : Nat.Prime 3923 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr33311456207 : Nat.Prime 33311456207 := 
  lucas 5 [2, 7, 61, 61, 163, 3923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr61, pr61, pr163, pr3923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item650352917423208199 : Extra.Classified 650352917423208199 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [101, 193301, 33311456207] ⟨pr101, pr193301, pr33311456207, trivial⟩ (by decide +kernel)⟩
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr279187 : Nat.Prime 279187 := 
  lucas 2 [2, 3, 19, 31, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr31, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4466993 : Nat.Prime 4466993 := 
  lucas 3 [2, 2, 2, 2, 279187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr279187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr172643 : Nat.Prime 172643 := 
  lucas 2 [2, 37, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr29146281833 : Nat.Prime 29146281833 := 
  lucas 3 [2, 2, 2, 47, 449, 172643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr449, pr172643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item650981184620190853 : Extra.Classified 650981184620190853 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 4466993, 29146281833] ⟨pr5, pr4466993, pr29146281833, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr3677 : Nat.Prime 3677 := by norm_num
theorem pr22063 : Nat.Prime 22063 := 
  lucas 5 [2, 3, 3677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr87911 : Nat.Prime 87911 := 
  lucas 29 [2, 5, 59, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr59, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2806294943 : Nat.Prime 2806294943 := 
  lucas 5 [2, 11, 1451, 87911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1451, pr87911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item651534547500341291 : Extra.Classified 651534547500341291 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [17, 619, 22063, 2806294943] ⟨pr17, pr619, pr22063, pr2806294943, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr99689 : Nat.Prime 99689 := 
  lucas 3 [2, 2, 2, 17, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199379 : Nat.Prime 199379 := 
  lucas 2 [2, 99689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr99689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr62929 : Nat.Prime 62929 := 
  lucas 14 [2, 2, 2, 2, 3, 3, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2024929363 : Nat.Prime 2024929363 := 
  lucas 2 [2, 3, 31, 173, 62929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr173, pr62929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item652021352216907367 : Extra.Classified 652021352216907367 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 17, 19, 199379, 2024929363] ⟨pr5, pr17, pr19, pr199379, pr2024929363, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr171851 : Nat.Prime 171851 := 
  lucas 2 [2, 5, 5, 7, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr155317 : Nat.Prime 155317 := 
  lucas 5 [2, 2, 3, 7, 43, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr43, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97330640587 : Nat.Prime 97330640587 := 
  lucas 2 [2, 3, 19, 23, 239, 155317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr23, pr239, pr155317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item652328348705145967 : Extra.Classified 652328348705145967 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 13, 171851, 97330640587] ⟨pr3, pr13, pr171851, pr97330640587, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr13313 : Nat.Prime 13313 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr346139 : Nat.Prime 346139 := 
  lucas 2 [2, 13, 13313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr6689 : Nat.Prime 6689 := by norm_num
theorem pr235720361 : Nat.Prime 235720361 := 
  lucas 3 [2, 2, 2, 5, 881, 6689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr881, pr6689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7071610831 : Nat.Prime 7071610831 := 
  lucas 3 [2, 3, 5, 235720361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr235720361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item653552000482216999 : Extra.Classified 653552000482216999 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 89, 346139, 7071610831] ⟨pr3, pr89, pr346139, pr7071610831, trivial⟩ (by decide +kernel)⟩
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr40289 : Nat.Prime 40289 := 
  lucas 3 [2, 2, 2, 2, 2, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr147397 : Nat.Prime 147397 := 
  lucas 2 [2, 2, 3, 71, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr71, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item653946444730672627 : Extra.Classified 653946444730672627 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 31, 829, 857, 40289, 147397] ⟨pr5, pr31, pr829, pr857, pr40289, pr147397, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr830801 : Nat.Prime 830801 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 31, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr31, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr722611 : Nat.Prime 722611 := 
  lucas 3 [2, 3, 3, 5, 7, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6619116761 : Nat.Prime 6619116761 := 
  lucas 3 [2, 2, 2, 5, 229, 722611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr229, pr722611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item654401090074512271 : Extra.Classified 654401090074512271 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 17, 830801, 6619116761] ⟨pr7, pr17, pr830801, pr6619116761, trivial⟩ (by decide +kernel)⟩
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr423469 : Nat.Prime 423469 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr28007503 : Nat.Prime 28007503 := 
  lucas 3 [2, 3, 101, 113, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr101, pr113, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item656290214446337941 : Extra.Classified 656290214446337941 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 7, 17, 31, 423469, 28007503] ⟨pr3, pr5, pr7, pr17, pr31, pr423469, pr28007503, trivial⟩ (by decide +kernel)⟩
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr91781 : Nat.Prime 91781 := 
  lucas 2 [2, 2, 5, 13, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr651361 : Nat.Prime 651361 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 5, 23, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr23, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39081661 : Nat.Prime 39081661 := 
  lucas 2 [2, 2, 3, 5, 651361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr651361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr390816611 : Nat.Prime 390816611 := 
  lucas 2 [2, 5, 39081661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr39081661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item657739743504540383 : Extra.Classified 657739743504540383 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 1667, 91781, 390816611] ⟨pr11, pr1667, pr91781, pr390816611, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr6257 : Nat.Prime 6257 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr175747143390017 : Nat.Prime 175747143390017 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 11, 11, 23, 179, 881, 6257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr11, pr23, pr179, pr881, pr6257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item658173051995613673 : Extra.Classified 658173051995613673 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 107, 175747143390017] ⟨pr5, pr7, pr107, pr175747143390017, trivial⟩ (by decide +kernel)⟩
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr98738723 : Nat.Prime 98738723 := 
  lucas 2 [2, 113, 433, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr433, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr23081 : Nat.Prime 23081 := 
  lucas 3 [2, 2, 2, 5, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr184649 : Nat.Prime 184649 := 
  lucas 3 [2, 2, 2, 23081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1333165781 : Nat.Prime 1333165781 := 
  lucas 2 [2, 2, 5, 19, 19, 184649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr19, pr184649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item658175433816188317 : Extra.Classified 658175433816188317 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 98738723, 1333165781] ⟨pr5, pr98738723, pr1333165781, trivial⟩ (by decide +kernel)⟩
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr7559 : Nat.Prime 7559 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr3449 : Nat.Prime 3449 := by norm_num
theorem pr259209837319843 : Nat.Prime 259209837319843 := 
  lucas 2 [2, 3, 3, 463, 1193, 3449, 7559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr463, pr1193, pr3449, pr7559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item659170616304360757 : Extra.Classified 659170616304360757 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [2543, 259209837319843] ⟨pr2543, pr259209837319843, trivial⟩ (by decide +kernel)⟩
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr7190749 : Nat.Prime 7190749 := 
  lucas 2 [2, 2, 3, 3, 3, 139, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr139, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr9793800139 : Nat.Prime 9793800139 := 
  lucas 2 [2, 3, 227, 7190749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr227, pr7190749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31394359334769227 : Nat.Prime 31394359334769227 := 
  lucas 2 [2, 797, 2011, 9793800139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr797, pr2011, pr9793800139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item659281546030153799 : Extra.Classified 659281546030153799 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 31394359334769227] ⟨pr3, pr7, pr31394359334769227, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr13049 : Nat.Prime 13049 := 
  lucas 3 [2, 2, 2, 7, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26099 : Nat.Prime 26099 := 
  lucas 2 [2, 13049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2003 : Nat.Prime 2003 := by norm_num
theorem pr689033 : Nat.Prime 689033 := 
  lucas 3 [2, 2, 2, 43, 2003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43, pr2003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr8543 : Nat.Prime 8543 := by norm_num
theorem pr990989 : Nat.Prime 990989 := 
  lucas 2 [2, 2, 29, 8543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr8543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item659377991703684523 : Extra.Classified 659377991703684523 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [37, 26099, 689033, 990989] ⟨pr37, pr26099, pr689033, pr990989, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr119569 : Nat.Prime 119569 := 
  lucas 11 [2, 2, 2, 2, 3, 47, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr47, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr463513 : Nat.Prime 463513 := 
  lucas 5 [2, 2, 2, 3, 7, 31, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr31, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4635131 : Nat.Prime 4635131 := 
  lucas 2 [2, 5, 463513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr463513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35189914553 : Nat.Prime 35189914553 := 
  lucas 3 [2, 2, 2, 13, 73, 4635131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr73, pr4635131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item660596794230470341 : Extra.Classified 660596794230470341 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [157, 119569, 35189914553] ⟨pr157, pr119569, pr35189914553, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr98021219 : Nat.Prime 98021219 := 
  lucas 2 [2, 17, 29, 89, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr29, pr89, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6569 : Nat.Prime 6569 := by norm_num
theorem pr4163466372292727 : Nat.Prime 4163466372292727 := 
  lucas 5 [2, 53, 61, 6569, 98021219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr61, pr6569, pr98021219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item661991153194547689 : Extra.Classified 661991153194547689 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 53, 4163466372292727] ⟨pr3, pr53, pr4163466372292727, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr110017 : Nat.Prime 110017 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr742113527 : Nat.Prime 742113527 := 
  lucas 10 [2, 7, 7, 11, 31, 53, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr11, pr31, pr53, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1505006232757 : Nat.Prime 1505006232757 := 
  lucas 2 [2, 2, 3, 13, 13, 742113527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr13, pr742113527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6020024931029 : Nat.Prime 6020024931029 := 
  lucas 2 [2, 2, 1505006232757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1505006232757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item662305082837017621 : Extra.Classified 662305082837017621 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [110017, 6020024931029] ⟨pr110017, pr6020024931029, trivial⟩ (by decide +kernel)⟩
theorem pr18401 : Nat.Prime 18401 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr2393 : Nat.Prime 2393 := by norm_num
theorem pr62219 : Nat.Prime 62219 := 
  lucas 2 [2, 13, 2393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr2393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1689370289 : Nat.Prime 1689370289 := 
  lucas 3 [2, 2, 2, 2, 1697, 62219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1697, pr62219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1895473464259 : Nat.Prime 1895473464259 := 
  lucas 2 [2, 3, 11, 17, 1689370289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr1689370289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item662693537100767323 : Extra.Classified 662693537100767323 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [19, 18401, 1895473464259] ⟨pr19, pr18401, pr1895473464259, trivial⟩ (by decide +kernel)⟩
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr386333 : Nat.Prime 386333 := 
  lucas 2 [2, 2, 59, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr34759 : Nat.Prime 34759 := 
  lucas 6 [2, 3, 3, 1931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27792879293 : Nat.Prime 27792879293 := 
  lucas 2 [2, 2, 29, 61, 113, 34759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr61, pr113, pr34759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55585758587 : Nat.Prime 55585758587 := 
  lucas 2 [2, 27792879293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27792879293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item665712999037935857 : Extra.Classified 665712999037935857 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 386333, 55585758587] ⟨pr31, pr386333, pr55585758587, trivial⟩ (by decide +kernel)⟩
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr471481 : Nat.Prime 471481 := 
  lucas 7 [2, 2, 2, 3, 5, 3929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr3929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10271 : Nat.Prime 10271 := 
  lucas 7 [2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20543 : Nat.Prime 20543 := 
  lucas 5 [2, 10271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123259 : Nat.Prime 123259 := 
  lucas 2 [2, 3, 20543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr20543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1479109 : Nat.Prime 1479109 := 
  lucas 2 [2, 2, 3, 123259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr123259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19526410132013 : Nat.Prime 19526410132013 := 
  lucas 2 [2, 2, 7, 471481, 1479109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr471481, pr1479109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr95171722983431363 : Nat.Prime 95171722983431363 := 
  lucas 2 [2, 2437, 19526410132013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2437, pr19526410132013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item666202060884019549 : Extra.Classified 666202060884019549 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 95171722983431363] ⟨pr7, pr95171722983431363, trivial⟩ (by decide +kernel)⟩
theorem pr3463 : Nat.Prime 3463 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr23027 : Nat.Prime 23027 := 
  lucas 2 [2, 29, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4891883466347 : Nat.Prime 4891883466347 := 
  lucas 2 [2, 37, 829, 3463, 23027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr829, pr3463, pr23027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95196052255112621 : Nat.Prime 95196052255112621 := 
  lucas 2 [2, 2, 5, 7, 139, 4891883466347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr139, pr4891883466347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item666372365785788349 : Extra.Classified 666372365785788349 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 95196052255112621] ⟨pr7, pr95196052255112621, trivial⟩ (by decide +kernel)⟩
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr2297 : Nat.Prime 2297 := by norm_num
theorem pr1901917 : Nat.Prime 1901917 := 
  lucas 2 [2, 2, 3, 3, 23, 2297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23, pr2297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr26097809 : Nat.Prime 26097809 := 
  lucas 3 [2, 2, 2, 2, 11, 79, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr79, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item667751313367824457 : Extra.Classified 667751313367824457 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 1223, 1901917, 26097809] ⟨pr11, pr1223, pr1901917, pr26097809, trivial⟩ (by decide +kernel)⟩
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr26261 : Nat.Prime 26261 := 
  lucas 2 [2, 2, 5, 13, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2195145225073 : Nat.Prime 2195145225073 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 199, 2917, 26261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr199, pr2917, pr26261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item669512708211589789 : Extra.Classified 669512708211589789 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 11, 17, 233, 2195145225073] ⟨pr7, pr11, pr17, pr233, pr2195145225073, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [650352917423208199, 650981184620190853, 651534547500341291, 652021352216907367, 652328348705145967, 653552000482216999, 653946444730672627, 654401090074512271, 656290214446337941, 657739743504540383, 658173051995613673, 658175433816188317, 659170616304360757, 659281546030153799, 659377991703684523, 660596794230470341, 661991153194547689, 662305082837017621, 662693537100767323, 665712999037935857, 666202060884019549, 666372365785788349, 667751313367824457, 669512708211589789]
theorem checked : Safe Extra.Classified entries :=
  cons item650352917423208199 (
  cons item650981184620190853 (
  cons item651534547500341291 (
  cons item652021352216907367 (
  cons item652328348705145967 (
  cons item653552000482216999 (
  cons item653946444730672627 (
  cons item654401090074512271 (
  cons item656290214446337941 (
  cons item657739743504540383 (
  cons item658173051995613673 (
  cons item658175433816188317 (
  cons item659170616304360757 (
  cons item659281546030153799 (
  cons item659377991703684523 (
  cons item660596794230470341 (
  cons item661991153194547689 (
  cons item662305082837017621 (
  cons item662693537100767323 (
  cons item665712999037935857 (
  cons item666202060884019549 (
  cons item666372365785788349 (
  cons item667751313367824457 (
  cons item669512708211589789 (nil))))))))))))))))))))))))
end Sieve.Check15b30
