import Basic
namespace Sieve.Rem7b5
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item15903095386573627 : PrimeCert.Good 11 15903095386573627 :=
  composite 1759 (by decide +kernel)
theorem item15957684049970923 : PrimeCert.Good 11 15957684049970923 :=
  composite 13 (by decide +kernel)
theorem item16058250791432431 : PrimeCert.Good 11 16058250791432431 :=
  composite 116041 (by decide +kernel)
theorem item16083754042677379 : PrimeCert.Good 11 16083754042677379 :=
  composite 839 (by decide +kernel)
theorem item16125488218903939 : PrimeCert.Good 11 16125488218903939 :=
  composite 898921 (by decide +kernel)
theorem item16144915430061007 : PrimeCert.Good 11 16144915430061007 :=
  composite 83 (by decide +kernel)
theorem item16198768616982379 : PrimeCert.Good 11 16198768616982379 :=
  composite 47 (by decide +kernel)
theorem item16243100124528607 : PrimeCert.Good 11 16243100124528607 :=
  composite 11 (by decide +kernel)
theorem item16265943588278707 : PrimeCert.Good 11 16265943588278707 :=
  composite 149 (by decide +kernel)
theorem item16293095431663831 : PrimeCert.Good 11 16293095431663831 :=
  composite 11 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr351829 : Nat.Prime 351829 := 
  lucas 2 [2, 2, 3, 3, 29, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr14805347 : Nat.Prime 14805347 := 
  lucas 2 [2, 41, 71, 2543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr71, pr2543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item16298805894415783 : PrimeCert.Good 11 16298805894415783 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 149, 351829, 14805347] ⟨pr3, pr7, pr149, pr351829, pr14805347, trivial⟩ (by decide +kernel)⟩
theorem item16307753301873079 : PrimeCert.Good 11 16307753301873079 :=
  composite 19 (by decide +kernel)
theorem item16311969533922451 : PrimeCert.Good 11 16311969533922451 :=
  composite 3257 (by decide +kernel)
theorem item16339264542132487 : PrimeCert.Good 11 16339264542132487 :=
  composite 163 (by decide +kernel)
theorem item16433417000791627 : PrimeCert.Good 11 16433417000791627 :=
  composite 146417 (by decide +kernel)
theorem item16531812266464483 : PrimeCert.Good 11 16531812266464483 :=
  composite 23 (by decide +kernel)
theorem item16659689074734679 : PrimeCert.Good 11 16659689074734679 :=
  composite 59 (by decide +kernel)
theorem item16674097719472351 : PrimeCert.Good 11 16674097719472351 :=
  composite 14316199 (by decide +kernel)
theorem item16696850413721587 : PrimeCert.Good 11 16696850413721587 :=
  composite 659 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr6271 : Nat.Prime 6271 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr9545816537 : Nat.Prime 9545816537 := 
  lucas 3 [2, 2, 2, 179, 1063, 6271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr179, pr1063, pr6271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item16719411752207179 : PrimeCert.Good 11 16719411752207179 :=
  fun _ => ⟨9, by decide, by decide, success [7, 53, 4721, 9545816537] ⟨pr7, pr53, pr4721, pr9545816537, trivial⟩ (by decide +kernel)⟩
theorem item16735816247407027 : PrimeCert.Good 11 16735816247407027 :=
  composite 47 (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr31609231 : Nat.Prime 31609231 := 
  lucas 3 [2, 3, 5, 599, 1759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr599, pr1759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr402575166017 : Nat.Prime 402575166017 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 199, 31609231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr199, pr31609231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item16794630775897207 : PrimeCert.Good 11 16794630775897207 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 17, 409, 402575166017] ⟨pr2, pr3, pr17, pr409, pr402575166017, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr7097197 : Nat.Prime 7097197 := 
  lucas 2 [2, 2, 3, 211, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr211, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr1254839 : Nat.Prime 1254839 := 
  lucas 11 [2, 13, 17, 17, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr17, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr793058249 : Nat.Prime 793058249 := 
  lucas 3 [2, 2, 2, 79, 1254839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr79, pr1254839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item16885471876884223 : PrimeCert.Good 11 16885471876884223 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7097197, 793058249] ⟨pr3, pr7097197, pr793058249, trivial⟩ (by decide +kernel)⟩
theorem item16955361117807631 : PrimeCert.Good 11 16955361117807631 :=
  composite 47 (by decide +kernel)
theorem item16998348689470339 : PrimeCert.Good 11 16998348689470339 :=
  composite 1231 (by decide +kernel)
theorem item17026198052432479 : PrimeCert.Good 11 17026198052432479 :=
  composite 137 (by decide +kernel)
theorem item17114631658587583 : PrimeCert.Good 11 17114631658587583 :=
  composite 37 (by decide +kernel)
theorem item17248762620715579 : PrimeCert.Good 11 17248762620715579 :=
  composite 113 (by decide +kernel)
theorem item17333943031256083 : PrimeCert.Good 11 17333943031256083 :=
  composite 12401 (by decide +kernel)
theorem item17363969365958107 : PrimeCert.Good 11 17363969365958107 :=
  composite 29 (by decide +kernel)
theorem item17388358466796727 : PrimeCert.Good 11 17388358466796727 :=
  composite 43 (by decide +kernel)
theorem item17403240616020331 : PrimeCert.Good 11 17403240616020331 :=
  composite 31 (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr21521 : Nat.Prime 21521 := 
  lucas 3 [2, 2, 2, 2, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr36877 : Nat.Prime 36877 := 
  lucas 2 [2, 2, 3, 7, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr590033 : Nat.Prime 590033 := 
  lucas 3 [2, 2, 2, 2, 36877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr36877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12251 : Nat.Prime 12251 := 
  lucas 2 [2, 5, 5, 5, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98009 : Nat.Prime 98009 := 
  lucas 3 [2, 2, 2, 12251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr12251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17423393425420319 : Nat.Prime 17423393425420319 := 
  lucas 7 [2, 7, 21521, 98009, 590033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr21521, pr98009, pr590033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item17423393425420831 : PrimeCert.Good 11 17423393425420831 :=
  fun _ => ⟨9, by decide, by decide, success [17423393425420319] ⟨pr17423393425420319, trivial⟩ (by decide +kernel)⟩
theorem item17430241443726283 : PrimeCert.Good 11 17430241443726283 :=
  composite 43 (by decide +kernel)
theorem item17434520799154531 : PrimeCert.Good 11 17434520799154531 :=
  composite 29 (by decide +kernel)
theorem item17460001763717083 : PrimeCert.Good 11 17460001763717083 :=
  composite 4200199 (by decide +kernel)
theorem item17473006636550539 : PrimeCert.Good 11 17473006636550539 :=
  composite 1607 (by decide +kernel)
theorem item17479977519236227 : PrimeCert.Good 11 17479977519236227 :=
  composite 283 (by decide +kernel)
theorem item17547701019408151 : PrimeCert.Good 11 17547701019408151 :=
  composite 8106611 (by decide +kernel)
theorem item17552883603160879 : PrimeCert.Good 11 17552883603160879 :=
  composite 3593 (by decide +kernel)
theorem item17569483816903531 : PrimeCert.Good 11 17569483816903531 :=
  composite 61 (by decide +kernel)
theorem item17626205667599323 : PrimeCert.Good 11 17626205667599323 :=
  composite 53 (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr9337 : Nat.Prime 9337 := by norm_num
theorem pr5927 : Nat.Prime 5927 := by norm_num
theorem pr177811 : Nat.Prime 177811 := 
  lucas 10 [2, 3, 5, 5927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5334331 : Nat.Prime 5334331 := 
  lucas 2 [2, 3, 5, 177811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr177811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item17652771217919023 : PrimeCert.Good 11 17652771217919023 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 19, 3109, 9337, 5334331] ⟨pr2, pr3, pr19, pr3109, pr9337, pr5334331, trivial⟩ (by decide +kernel)⟩
theorem item17682057925092079 : PrimeCert.Good 11 17682057925092079 :=
  composite 7575619 (by decide +kernel)
theorem item17738513902729663 : PrimeCert.Good 11 17738513902729663 :=
  composite 127 (by decide +kernel)
theorem item17836534970606923 : PrimeCert.Good 11 17836534970606923 :=
  composite 101 (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr27851 : Nat.Prime 27851 := 
  lucas 2 [2, 5, 5, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr19813 : Nat.Prime 19813 := 
  lucas 2 [2, 2, 3, 13, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr96489311 : Nat.Prime 96489311 := 
  lucas 7 [2, 5, 487, 19813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr487, pr19813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr687954892969217 : Nat.Prime 687954892969217 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 27851, 96489311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr27851, pr96489311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17886827217199643 : Nat.Prime 17886827217199643 := 
  lucas 2 [2, 13, 687954892969217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr687954892969217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item17886827217199651 : PrimeCert.Good 11 17886827217199651 :=
  fun _ => ⟨3, by decide, by decide, success [17886827217199643] ⟨pr17886827217199643, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr9587 : Nat.Prime 9587 := by norm_num
theorem pr3677 : Nat.Prime 3677 := by norm_num
theorem pr1242827 : Nat.Prime 1242827 := 
  lucas 2 [2, 13, 13, 3677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr3677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7456963 : Nat.Prime 7456963 := 
  lucas 2 [2, 3, 1242827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1242827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142979808563 : Nat.Prime 142979808563 := 
  lucas 2 [2, 9587, 7456963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9587, pr7456963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item17931526731311551 : PrimeCert.Good 11 17931526731311551 :=
  fun _ => ⟨5, by decide, by decide, success [83, 1511, 142979808563] ⟨pr83, pr1511, pr142979808563, trivial⟩ (by decide +kernel)⟩
theorem item17979499591572103 : PrimeCert.Good 11 17979499591572103 :=
  composite 13 (by decide +kernel)
theorem item18013157095917787 : PrimeCert.Good 11 18013157095917787 :=
  composite 51758293 (by decide +kernel)
theorem item18082358348744923 : PrimeCert.Good 11 18082358348744923 :=
  composite 2644277 (by decide +kernel)
theorem item18105090536633839 : PrimeCert.Good 11 18105090536633839 :=
  composite 1153 (by decide +kernel)
theorem item18249221139702379 : PrimeCert.Good 11 18249221139702379 :=
  composite 9511 (by decide +kernel)
theorem item18266747051415283 : PrimeCert.Good 11 18266747051415283 :=
  composite 43207 (by decide +kernel)
theorem item18386170146473551 : PrimeCert.Good 11 18386170146473551 :=
  composite 107 (by decide +kernel)
theorem item18437680488589639 : PrimeCert.Good 11 18437680488589639 :=
  composite 23 (by decide +kernel)
theorem item18497716745963407 : PrimeCert.Good 11 18497716745963407 :=
  composite 17 (by decide +kernel)
theorem item18551991921024139 : PrimeCert.Good 11 18551991921024139 :=
  composite 325693 (by decide +kernel)
theorem item18593640255618331 : PrimeCert.Good 11 18593640255618331 :=
  composite 1723 (by decide +kernel)
theorem item18607634080831303 : PrimeCert.Good 11 18607634080831303 :=
  composite 79 (by decide +kernel)
theorem item18717547974875107 : PrimeCert.Good 11 18717547974875107 :=
  composite 137 (by decide +kernel)
theorem item18722330271072079 : PrimeCert.Good 11 18722330271072079 :=
  composite 329347 (by decide +kernel)
theorem item18736387556759503 : PrimeCert.Good 11 18736387556759503 :=
  composite 408433 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr3221 : Nat.Prime 3221 := by norm_num
theorem pr135283 : Nat.Prime 135283 := 
  lucas 7 [2, 3, 7, 3221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr3221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541133 : Nat.Prime 541133 := 
  lucas 2 [2, 2, 135283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr135283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr7283 : Nat.Prime 7283 := by norm_num
theorem pr51432547 : Nat.Prime 51432547 := 
  lucas 2 [2, 3, 11, 107, 7283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr107, pr7283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item18869993252999179 : PrimeCert.Good 11 18869993252999179 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 113, 541133, 51432547] ⟨pr2, pr3, pr113, pr541133, pr51432547, trivial⟩ (by decide +kernel)⟩
theorem item18900954982121479 : PrimeCert.Good 11 18900954982121479 :=
  composite 2347 (by decide +kernel)
theorem item18908171769222079 : PrimeCert.Good 11 18908171769222079 :=
  composite 42899 (by decide +kernel)
theorem item18916414110434887 : PrimeCert.Good 11 18916414110434887 :=
  composite 101 (by decide +kernel)
theorem item18936388067308279 : PrimeCert.Good 11 18936388067308279 :=
  composite 19 (by decide +kernel)
theorem item19105363412621179 : PrimeCert.Good 11 19105363412621179 :=
  composite 47 (by decide +kernel)
theorem item19108404588412231 : PrimeCert.Good 11 19108404588412231 :=
  composite 157 (by decide +kernel)
theorem item19125895539482827 : PrimeCert.Good 11 19125895539482827 :=
  composite 7057 (by decide +kernel)
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr102829 : Nat.Prime 102829 := 
  lucas 2 [2, 2, 3, 11, 19, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr19, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1122892681 : Nat.Prime 1122892681 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 13, 102829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr13, pr102829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19163671646135587 : PrimeCert.Good 11 19163671646135587 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 409, 1987, 1122892681] ⟨pr3, pr7, pr409, pr1987, pr1122892681, trivial⟩ (by decide +kernel)⟩
theorem item19244344506168751 : PrimeCert.Good 11 19244344506168751 :=
  composite 1607169943 (by decide +kernel)
theorem item19248621363341323 : PrimeCert.Good 11 19248621363341323 :=
  composite 173 (by decide +kernel)
theorem item19271644032271003 : PrimeCert.Good 11 19271644032271003 :=
  composite 569 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr24421 : Nat.Prime 24421 := 
  lucas 7 [2, 2, 3, 5, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr183487 : Nat.Prime 183487 := 
  lucas 3 [2, 3, 53, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263303845001 : Nat.Prime 263303845001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 5, 7, 41, 183487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr5, pr7, pr41, pr183487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19290429596308327 : PrimeCert.Good 11 19290429596308327 :=
  fun _ => ⟨6, by decide, by decide, success [3, 24421, 263303845001] ⟨pr3, pr24421, pr263303845001, trivial⟩ (by decide +kernel)⟩
theorem item19401765941289859 : PrimeCert.Good 11 19401765941289859 :=
  composite 19 (by decide +kernel)
theorem item19435504315797907 : PrimeCert.Good 11 19435504315797907 :=
  composite 641 (by decide +kernel)
theorem pr5023 : Nat.Prime 5023 := by norm_num
theorem pr210967 : Nat.Prime 210967 := 
  lucas 3 [2, 3, 7, 5023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr412411 : Nat.Prime 412411 := 
  lucas 3 [2, 3, 5, 59, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17321263 : Nat.Prime 17321263 := 
  lucas 10 [2, 3, 7, 412411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr412411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr623565469 : Nat.Prime 623565469 := 
  lucas 6 [2, 2, 3, 3, 17321263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17321263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92287689413 : Nat.Prime 92287689413 := 
  lucas 2 [2, 2, 37, 623565469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr623565469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19469656972392883 : PrimeCert.Good 11 19469656972392883 :=
  fun _ => ⟨9, by decide, by decide, success [210967, 92287689413] ⟨pr210967, pr92287689413, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [15903095386573627, 15957684049970923, 16058250791432431, 16083754042677379, 16125488218903939, 16144915430061007, 16198768616982379, 16243100124528607, 16265943588278707, 16293095431663831, 16298805894415783, 16307753301873079, 16311969533922451, 16339264542132487, 16433417000791627, 16531812266464483, 16659689074734679, 16674097719472351, 16696850413721587, 16719411752207179, 16735816247407027, 16794630775897207, 16885471876884223, 16955361117807631, 16998348689470339, 17026198052432479, 17114631658587583, 17248762620715579, 17333943031256083, 17363969365958107, 17388358466796727, 17403240616020331, 17423393425420831, 17430241443726283, 17434520799154531, 17460001763717083, 17473006636550539, 17479977519236227, 17547701019408151, 17552883603160879, 17569483816903531, 17626205667599323, 17652771217919023, 17682057925092079, 17738513902729663, 17836534970606923, 17886827217199651, 17931526731311551, 17979499591572103, 18013157095917787, 18082358348744923, 18105090536633839, 18249221139702379, 18266747051415283, 18386170146473551, 18437680488589639, 18497716745963407, 18551991921024139, 18593640255618331, 18607634080831303, 18717547974875107, 18722330271072079, 18736387556759503, 18869993252999179, 18900954982121479, 18908171769222079, 18916414110434887, 18936388067308279, 19105363412621179, 19108404588412231, 19125895539482827, 19163671646135587, 19244344506168751, 19248621363341323, 19271644032271003, 19290429596308327, 19401765941289859, 19435504315797907, 19469656972392883]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item15903095386573627 (
  cons item15957684049970923 (
  cons item16058250791432431 (
  cons item16083754042677379 (
  cons item16125488218903939 (
  cons item16144915430061007 (
  cons item16198768616982379 (
  cons item16243100124528607 (
  cons item16265943588278707 (
  cons item16293095431663831 (
  cons item16298805894415783 (
  cons item16307753301873079 (
  cons item16311969533922451 (
  cons item16339264542132487 (
  cons item16433417000791627 (
  cons item16531812266464483 (
  cons item16659689074734679 (
  cons item16674097719472351 (
  cons item16696850413721587 (
  cons item16719411752207179 (
  cons item16735816247407027 (
  cons item16794630775897207 (
  cons item16885471876884223 (
  cons item16955361117807631 (
  cons item16998348689470339 (
  cons item17026198052432479 (
  cons item17114631658587583 (
  cons item17248762620715579 (
  cons item17333943031256083 (
  cons item17363969365958107 (
  cons item17388358466796727 (
  cons item17403240616020331 (
  cons item17423393425420831 (
  cons item17430241443726283 (
  cons item17434520799154531 (
  cons item17460001763717083 (
  cons item17473006636550539 (
  cons item17479977519236227 (
  cons item17547701019408151 (
  cons item17552883603160879 (
  cons item17569483816903531 (
  cons item17626205667599323 (
  cons item17652771217919023 (
  cons item17682057925092079 (
  cons item17738513902729663 (
  cons item17836534970606923 (
  cons item17886827217199651 (
  cons item17931526731311551 (
  cons item17979499591572103 (
  cons item18013157095917787 (
  cons item18082358348744923 (
  cons item18105090536633839 (
  cons item18249221139702379 (
  cons item18266747051415283 (
  cons item18386170146473551 (
  cons item18437680488589639 (
  cons item18497716745963407 (
  cons item18551991921024139 (
  cons item18593640255618331 (
  cons item18607634080831303 (
  cons item18717547974875107 (
  cons item18722330271072079 (
  cons item18736387556759503 (
  cons item18869993252999179 (
  cons item18900954982121479 (
  cons item18908171769222079 (
  cons item18916414110434887 (
  cons item18936388067308279 (
  cons item19105363412621179 (
  cons item19108404588412231 (
  cons item19125895539482827 (
  cons item19163671646135587 (
  cons item19244344506168751 (
  cons item19248621363341323 (
  cons item19271644032271003 (
  cons item19290429596308327 (
  cons item19401765941289859 (
  cons item19435504315797907 (
  cons item19469656972392883 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b5
