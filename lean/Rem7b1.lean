import Basic
namespace Sieve.Rem7b1
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item2843961535290031 : PrimeCert.Good 11 2843961535290031 :=
  composite 13 (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr5647 : Nat.Prime 5647 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3957299 : Nat.Prime 3957299 := 
  lucas 2 [2, 37, 53, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr53, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126633569 : Nat.Prime 126633569 := 
  lucas 3 [2, 2, 2, 2, 2, 3957299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3957299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4052274209 : Nat.Prime 4052274209 := 
  lucas 3 [2, 2, 2, 2, 2, 126633569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr126633569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2906165442194323 : PrimeCert.Good 11 2906165442194323 :=
  fun _ => ⟨1, by decide, by decide, success [127, 5647, 4052274209] ⟨pr127, pr5647, pr4052274209, trivial⟩ (by decide +kernel)⟩
theorem item2981871243203731 : PrimeCert.Good 11 2981871243203731 :=
  composite 433 (by decide +kernel)
theorem item2983401586739851 : PrimeCert.Good 11 2983401586739851 :=
  composite 347 (by decide +kernel)
theorem item3004846185232987 : PrimeCert.Good 11 3004846185232987 :=
  composite 37 (by decide +kernel)
theorem item3036054439616623 : PrimeCert.Good 11 3036054439616623 :=
  composite 31 (by decide +kernel)
theorem item3079955296830787 : PrimeCert.Good 11 3079955296830787 :=
  composite 942593 (by decide +kernel)
theorem item3137539377834871 : PrimeCert.Good 11 3137539377834871 :=
  composite 8443 (by decide +kernel)
theorem item3219907292498131 : PrimeCert.Good 11 3219907292498131 :=
  composite 43 (by decide +kernel)
theorem item3227893560436003 : PrimeCert.Good 11 3227893560436003 :=
  composite 2239 (by decide +kernel)
theorem item3241769891628787 : PrimeCert.Good 11 3241769891628787 :=
  composite 22857743 (by decide +kernel)
theorem item3252823683510031 : PrimeCert.Good 11 3252823683510031 :=
  composite 29 (by decide +kernel)
theorem item3270555361295107 : PrimeCert.Good 11 3270555361295107 :=
  composite 37 (by decide +kernel)
theorem item3290187935113027 : PrimeCert.Good 11 3290187935113027 :=
  composite 13 (by decide +kernel)
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr20147 : Nat.Prime 20147 := 
  lucas 6 [2, 7, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr108011 : Nat.Prime 108011 := 
  lucas 7 [2, 5, 7, 1543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr773273 : Nat.Prime 773273 := 
  lucas 3 [2, 2, 2, 163, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr163, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1546547 : Nat.Prime 1546547 := 
  lucas 2 [2, 773273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr773273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item3365437241278627 : PrimeCert.Good 11 3365437241278627 :=
  fun _ => ⟨7, by decide, by decide, success [20147, 108011, 1546547] ⟨pr20147, pr108011, pr1546547, trivial⟩ (by decide +kernel)⟩
theorem item3373880369146207 : PrimeCert.Good 11 3373880369146207 :=
  composite 41 (by decide +kernel)
theorem item3474712815131203 : PrimeCert.Good 11 3474712815131203 :=
  composite 691 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr3947 : Nat.Prime 3947 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr236893 : Nat.Prime 236893 := 
  lucas 2 [2, 2, 3, 19, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42968599913 : Nat.Prime 42968599913 := 
  lucas 3 [2, 2, 2, 7, 41, 79, 236893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr41, pr79, pr236893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item3561538340989087 : PrimeCert.Good 11 3561538340989087 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 3947, 42968599913] ⟨pr3, pr7, pr3947, pr42968599913, trivial⟩ (by decide +kernel)⟩
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr9433 : Nat.Prime 9433 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr110447569 : Nat.Prime 110447569 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 7, 7, 11, 1423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr7, pr11, pr1423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr441790277 : Nat.Prime 441790277 := 
  lucas 2 [2, 2, 110447569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr110447569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item3679820984037031 : PrimeCert.Good 11 3679820984037031 :=
  fun _ => ⟨7, by decide, by decide, success [883, 9433, 441790277] ⟨pr883, pr9433, pr441790277, trivial⟩ (by decide +kernel)⟩
theorem item3694885917112303 : PrimeCert.Good 11 3694885917112303 :=
  composite 997 (by decide +kernel)
theorem item3700137860618803 : PrimeCert.Good 11 3700137860618803 :=
  composite 31 (by decide +kernel)
theorem item3786672527132587 : PrimeCert.Good 11 3786672527132587 :=
  composite 317 (by decide +kernel)
theorem item3850249493272687 : PrimeCert.Good 11 3850249493272687 :=
  composite 71237 (by decide +kernel)
theorem item3883224866889103 : PrimeCert.Good 11 3883224866889103 :=
  composite 193 (by decide +kernel)
theorem item3940217212035427 : PrimeCert.Good 11 3940217212035427 :=
  composite 1302253 (by decide +kernel)
theorem item3942363049463203 : PrimeCert.Good 11 3942363049463203 :=
  composite 137 (by decide +kernel)
theorem item4056698007862207 : PrimeCert.Good 11 4056698007862207 :=
  composite 19319 (by decide +kernel)
theorem item4068538413563779 : PrimeCert.Good 11 4068538413563779 :=
  composite 23 (by decide +kernel)
theorem item4074723108685483 : PrimeCert.Good 11 4074723108685483 :=
  composite 1831 (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr147202151 : Nat.Prime 147202151 := 
  lucas 13 [2, 5, 5, 17, 17, 61, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr17, pr61, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5299277437 : Nat.Prime 5299277437 := 
  lucas 2 [2, 2, 3, 3, 147202151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr147202151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21197109749 : Nat.Prime 21197109749 := 
  lucas 2 [2, 2, 5299277437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5299277437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4101513553773007 : PrimeCert.Good 11 4101513553773007 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 17, 271, 21197109749] ⟨pr2, pr3, pr7, pr17, pr271, pr21197109749, trivial⟩ (by decide +kernel)⟩
theorem item4137677328988303 : PrimeCert.Good 11 4137677328988303 :=
  composite 79 (by decide +kernel)
theorem item4182366857248483 : PrimeCert.Good 11 4182366857248483 :=
  composite 39883 (by decide +kernel)
theorem item4257807670084327 : PrimeCert.Good 11 4257807670084327 :=
  composite 30323 (by decide +kernel)
theorem item4291852853894803 : PrimeCert.Good 11 4291852853894803 :=
  composite 317 (by decide +kernel)
theorem pr3931 : Nat.Prime 3931 := by norm_num
theorem pr6133 : Nat.Prime 6133 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr286759984291201 : Nat.Prime 286759984291201 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 59, 3931, 6133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr59, pr3931, pr6133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4301399764368079 : PrimeCert.Good 11 4301399764368079 :=
  fun _ => ⟨6, by decide, by decide, success [3, 5, 286759984291201] ⟨pr3, pr5, pr286759984291201, trivial⟩ (by decide +kernel)⟩
theorem item4345970211985651 : PrimeCert.Good 11 4345970211985651 :=
  composite 839 (by decide +kernel)
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr322111 : Nat.Prime 322111 := 
  lucas 19 [2, 3, 3, 3, 5, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3221111 : Nat.Prime 3221111 := 
  lucas 22 [2, 5, 322111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr322111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr4351451579487071 : Nat.Prime 4351451579487071 := 
  lucas 13 [2, 5, 61, 1399, 1583, 3221111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr1399, pr1583, pr3221111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4351451579487583 : PrimeCert.Good 11 4351451579487583 :=
  fun _ => ⟨9, by decide, by decide, success [4351451579487071] ⟨pr4351451579487071, trivial⟩ (by decide +kernel)⟩
theorem item4380559621606879 : PrimeCert.Good 11 4380559621606879 :=
  composite 43 (by decide +kernel)
theorem item4578649810173727 : PrimeCert.Good 11 4578649810173727 :=
  composite 850230421 (by decide +kernel)
theorem item4667703043898239 : PrimeCert.Good 11 4667703043898239 :=
  composite 9011 (by decide +kernel)
theorem item4696494283845583 : PrimeCert.Good 11 4696494283845583 :=
  composite 73 (by decide +kernel)
theorem item4699504193818183 : PrimeCert.Good 11 4699504193818183 :=
  composite 661 (by decide +kernel)
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr32801 : Nat.Prime 32801 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr183148647631 : Nat.Prime 183148647631 := 
  lucas 3 [2, 3, 5, 13, 103, 139, 32801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr103, pr139, pr32801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4715345081907727 : PrimeCert.Good 11 4715345081907727 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 613, 183148647631] ⟨pr2, pr3, pr7, pr613, pr183148647631, trivial⟩ (by decide +kernel)⟩
theorem item4897734680747239 : PrimeCert.Good 11 4897734680747239 :=
  composite 1129 (by decide +kernel)
theorem item4927451977986739 : PrimeCert.Good 11 4927451977986739 :=
  composite 5717 (by decide +kernel)
theorem item5065776636475507 : PrimeCert.Good 11 5065776636475507 :=
  composite 149 (by decide +kernel)
theorem item5140062486110203 : PrimeCert.Good 11 5140062486110203 :=
  composite 199 (by decide +kernel)
theorem item5236590757423687 : PrimeCert.Good 11 5236590757423687 :=
  composite 2459 (by decide +kernel)
theorem item5239453685916283 : PrimeCert.Good 11 5239453685916283 :=
  composite 4085035039 (by decide +kernel)
theorem item5290163601062803 : PrimeCert.Good 11 5290163601062803 :=
  composite 29 (by decide +kernel)
theorem item5423143577518951 : PrimeCert.Good 11 5423143577518951 :=
  composite 47 (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr28097 : Nat.Prime 28097 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr461529193 : Nat.Prime 461529193 := 
  lucas 5 [2, 2, 2, 3, 17, 769, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr769, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155611028828653 : Nat.Prime 155611028828653 := 
  lucas 2 [2, 2, 3, 28097, 461529193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr28097, pr461529193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item5446386009004903 : PrimeCert.Good 11 5446386009004903 :=
  fun _ => ⟨11, by decide, by decide, success [5, 7, 155611028828653] ⟨pr5, pr7, pr155611028828653, trivial⟩ (by decide +kernel)⟩
theorem item5479722863613007 : PrimeCert.Good 11 5479722863613007 :=
  composite 15583 (by decide +kernel)
theorem item5480800654383007 : PrimeCert.Good 11 5480800654383007 :=
  composite 5101 (by decide +kernel)
theorem item5527664686865239 : PrimeCert.Good 11 5527664686865239 :=
  composite 293 (by decide +kernel)
theorem item5562295801833103 : PrimeCert.Good 11 5562295801833103 :=
  composite 8941 (by decide +kernel)
theorem item5580115524312739 : PrimeCert.Good 11 5580115524312739 :=
  composite 3623 (by decide +kernel)
theorem item5617857719011903 : PrimeCert.Good 11 5617857719011903 :=
  composite 61 (by decide +kernel)
theorem item5630162149342231 : PrimeCert.Good 11 5630162149342231 :=
  composite 282977 (by decide +kernel)
theorem item5635929183050779 : PrimeCert.Good 11 5635929183050779 :=
  composite 19309 (by decide +kernel)
theorem item5669201957624683 : PrimeCert.Good 11 5669201957624683 :=
  composite 25589 (by decide +kernel)
theorem item5682643738729423 : PrimeCert.Good 11 5682643738729423 :=
  composite 47977 (by decide +kernel)
theorem item5717182910752987 : PrimeCert.Good 11 5717182910752987 :=
  composite 647 (by decide +kernel)
theorem item5735963763771739 : PrimeCert.Good 11 5735963763771739 :=
  composite 1096155113 (by decide +kernel)
theorem item5768430250843339 : PrimeCert.Good 11 5768430250843339 :=
  composite 107747 (by decide +kernel)
theorem item5786124374031451 : PrimeCert.Good 11 5786124374031451 :=
  composite 19 (by decide +kernel)
theorem item5797777670664487 : PrimeCert.Good 11 5797777670664487 :=
  composite 11443 (by decide +kernel)
theorem item5817923254211587 : PrimeCert.Good 11 5817923254211587 :=
  composite 461 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr5099 : Nat.Prime 5099 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr118603 : Nat.Prime 118603 := 
  lucas 2 [2, 3, 3, 11, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr474413 : Nat.Prime 474413 := 
  lucas 2 [2, 2, 118603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr118603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244797109 : Nat.Prime 244797109 := 
  lucas 2 [2, 2, 3, 43, 474413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr474413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item5924054297422087 : PrimeCert.Good 11 5924054297422087 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 113, 5099, 244797109] ⟨pr2, pr3, pr7, pr113, pr5099, pr244797109, trivial⟩ (by decide +kernel)⟩
theorem item5939613532582027 : PrimeCert.Good 11 5939613532582027 :=
  composite 107 (by decide +kernel)
theorem item5992860800349763 : PrimeCert.Good 11 5992860800349763 :=
  composite 179 (by decide +kernel)
theorem item6034760813787703 : PrimeCert.Good 11 6034760813787703 :=
  composite 6299 (by decide +kernel)
theorem item6097004741009779 : PrimeCert.Good 11 6097004741009779 :=
  composite 51899 (by decide +kernel)
theorem item6252656878641427 : PrimeCert.Good 11 6252656878641427 :=
  composite 61 (by decide +kernel)
theorem item6275268352188403 : PrimeCert.Good 11 6275268352188403 :=
  composite 271 (by decide +kernel)
theorem item6296257808088487 : PrimeCert.Good 11 6296257808088487 :=
  composite 4451 (by decide +kernel)
theorem item6317935135120303 : PrimeCert.Good 11 6317935135120303 :=
  composite 19 (by decide +kernel)
theorem item6342401968651051 : PrimeCert.Good 11 6342401968651051 :=
  composite 44351 (by decide +kernel)
theorem item6359752471534639 : PrimeCert.Good 11 6359752471534639 :=
  composite 1789 (by decide +kernel)
theorem item6370480072067227 : PrimeCert.Good 11 6370480072067227 :=
  composite 41 (by decide +kernel)
theorem item6425178553020427 : PrimeCert.Good 11 6425178553020427 :=
  composite 19 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr62603 : Nat.Prime 62603 := 
  lucas 2 [2, 113, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9014833 : Nat.Prime 9014833 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 62603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr62603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21365154211 : Nat.Prime 21365154211 := 
  lucas 3 [2, 3, 5, 79, 9014833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr79, pr9014833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69436751185751 : Nat.Prime 69436751185751 := 
  lucas 11 [2, 5, 5, 5, 13, 21365154211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr13, pr21365154211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item6457617860274907 : PrimeCert.Good 11 6457617860274907 :=
  fun _ => ⟨6, by decide, by decide, success [3, 31, 69436751185751] ⟨pr3, pr31, pr69436751185751, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr9137 : Nat.Prime 9137 := by norm_num
theorem pr1297979 : Nat.Prime 1297979 := 
  lucas 2 [2, 11, 41, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr41, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr685332913 : Nat.Prime 685332913 := 
  lucas 7 [2, 2, 2, 2, 3, 11, 1297979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr1297979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item6499838525472079 : PrimeCert.Good 11 6499838525472079 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 173, 9137, 685332913] ⟨pr2, pr3, pr173, pr9137, pr685332913, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2843961535290031, 2906165442194323, 2981871243203731, 2983401586739851, 3004846185232987, 3036054439616623, 3079955296830787, 3137539377834871, 3219907292498131, 3227893560436003, 3241769891628787, 3252823683510031, 3270555361295107, 3290187935113027, 3365437241278627, 3373880369146207, 3474712815131203, 3561538340989087, 3679820984037031, 3694885917112303, 3700137860618803, 3786672527132587, 3850249493272687, 3883224866889103, 3940217212035427, 3942363049463203, 4056698007862207, 4068538413563779, 4074723108685483, 4101513553773007, 4137677328988303, 4182366857248483, 4257807670084327, 4291852853894803, 4301399764368079, 4345970211985651, 4351451579487583, 4380559621606879, 4578649810173727, 4667703043898239, 4696494283845583, 4699504193818183, 4715345081907727, 4897734680747239, 4927451977986739, 5065776636475507, 5140062486110203, 5236590757423687, 5239453685916283, 5290163601062803, 5423143577518951, 5446386009004903, 5479722863613007, 5480800654383007, 5527664686865239, 5562295801833103, 5580115524312739, 5617857719011903, 5630162149342231, 5635929183050779, 5669201957624683, 5682643738729423, 5717182910752987, 5735963763771739, 5768430250843339, 5786124374031451, 5797777670664487, 5817923254211587, 5924054297422087, 5939613532582027, 5992860800349763, 6034760813787703, 6097004741009779, 6252656878641427, 6275268352188403, 6296257808088487, 6317935135120303, 6342401968651051, 6359752471534639, 6370480072067227, 6425178553020427, 6457617860274907, 6499838525472079]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item2843961535290031 (
  cons item2906165442194323 (
  cons item2981871243203731 (
  cons item2983401586739851 (
  cons item3004846185232987 (
  cons item3036054439616623 (
  cons item3079955296830787 (
  cons item3137539377834871 (
  cons item3219907292498131 (
  cons item3227893560436003 (
  cons item3241769891628787 (
  cons item3252823683510031 (
  cons item3270555361295107 (
  cons item3290187935113027 (
  cons item3365437241278627 (
  cons item3373880369146207 (
  cons item3474712815131203 (
  cons item3561538340989087 (
  cons item3679820984037031 (
  cons item3694885917112303 (
  cons item3700137860618803 (
  cons item3786672527132587 (
  cons item3850249493272687 (
  cons item3883224866889103 (
  cons item3940217212035427 (
  cons item3942363049463203 (
  cons item4056698007862207 (
  cons item4068538413563779 (
  cons item4074723108685483 (
  cons item4101513553773007 (
  cons item4137677328988303 (
  cons item4182366857248483 (
  cons item4257807670084327 (
  cons item4291852853894803 (
  cons item4301399764368079 (
  cons item4345970211985651 (
  cons item4351451579487583 (
  cons item4380559621606879 (
  cons item4578649810173727 (
  cons item4667703043898239 (
  cons item4696494283845583 (
  cons item4699504193818183 (
  cons item4715345081907727 (
  cons item4897734680747239 (
  cons item4927451977986739 (
  cons item5065776636475507 (
  cons item5140062486110203 (
  cons item5236590757423687 (
  cons item5239453685916283 (
  cons item5290163601062803 (
  cons item5423143577518951 (
  cons item5446386009004903 (
  cons item5479722863613007 (
  cons item5480800654383007 (
  cons item5527664686865239 (
  cons item5562295801833103 (
  cons item5580115524312739 (
  cons item5617857719011903 (
  cons item5630162149342231 (
  cons item5635929183050779 (
  cons item5669201957624683 (
  cons item5682643738729423 (
  cons item5717182910752987 (
  cons item5735963763771739 (
  cons item5768430250843339 (
  cons item5786124374031451 (
  cons item5797777670664487 (
  cons item5817923254211587 (
  cons item5924054297422087 (
  cons item5939613532582027 (
  cons item5992860800349763 (
  cons item6034760813787703 (
  cons item6097004741009779 (
  cons item6252656878641427 (
  cons item6275268352188403 (
  cons item6296257808088487 (
  cons item6317935135120303 (
  cons item6342401968651051 (
  cons item6359752471534639 (
  cons item6370480072067227 (
  cons item6425178553020427 (
  cons item6457617860274907 (
  cons item6499838525472079 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b1
