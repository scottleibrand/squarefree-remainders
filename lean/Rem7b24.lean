import Basic
namespace Sieve.Rem7b24
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item74406626920449331 : PrimeCert.Good 11 74406626920449331 :=
  composite 733 (by decide +kernel)
theorem item74451223426455403 : PrimeCert.Good 11 74451223426455403 :=
  composite 11 (by decide +kernel)
theorem item74581033272952831 : PrimeCert.Good 11 74581033272952831 :=
  composite 17 (by decide +kernel)
theorem item74628935444556403 : PrimeCert.Good 11 74628935444556403 :=
  composite 92726351 (by decide +kernel)
theorem item74683175548229179 : PrimeCert.Good 11 74683175548229179 :=
  composite 601 (by decide +kernel)
theorem item74762649129594031 : PrimeCert.Good 11 74762649129594031 :=
  composite 11273 (by decide +kernel)
theorem item74852855380897927 : PrimeCert.Good 11 74852855380897927 :=
  composite 293 (by decide +kernel)
theorem item75096635418022723 : PrimeCert.Good 11 75096635418022723 :=
  composite 1223 (by decide +kernel)
theorem item75131150067462787 : PrimeCert.Good 11 75131150067462787 :=
  composite 1543 (by decide +kernel)
theorem item75182971836345379 : PrimeCert.Good 11 75182971836345379 :=
  composite 1151 (by decide +kernel)
theorem item75228481245606487 : PrimeCert.Good 11 75228481245606487 :=
  composite 31 (by decide +kernel)
theorem item75275874753860887 : PrimeCert.Good 11 75275874753860887 :=
  composite 3209 (by decide +kernel)
theorem item75447428956298431 : PrimeCert.Good 11 75447428956298431 :=
  composite 401 (by decide +kernel)
theorem item75464461462676479 : PrimeCert.Good 11 75464461462676479 :=
  composite 85402589 (by decide +kernel)
theorem item75630476828263507 : PrimeCert.Good 11 75630476828263507 :=
  composite 1901 (by decide +kernel)
theorem item75646726044192439 : PrimeCert.Good 11 75646726044192439 :=
  composite 131 (by decide +kernel)
theorem item75658861424366179 : PrimeCert.Good 11 75658861424366179 :=
  composite 6436879 (by decide +kernel)
theorem item75663874394182951 : PrimeCert.Good 11 75663874394182951 :=
  composite 578881 (by decide +kernel)
theorem item75721851804631579 : PrimeCert.Good 11 75721851804631579 :=
  composite 164147 (by decide +kernel)
theorem item75749047086129883 : PrimeCert.Good 11 75749047086129883 :=
  composite 45122873 (by decide +kernel)
theorem item75776881639326487 : PrimeCert.Good 11 75776881639326487 :=
  composite 1611753961 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr5641 : Nat.Prime 5641 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr291337 : Nat.Prime 291337 := 
  lucas 5 [2, 2, 2, 3, 61, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr61, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr253569819343 : Nat.Prime 253569819343 := 
  lucas 3 [2, 3, 7, 17, 23, 53, 291337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr23, pr53, pr291337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item75810529598435251 : PrimeCert.Good 11 75810529598435251 :=
  fun _ => ⟨9, by decide, by decide, success [53, 5641, 253569819343] ⟨pr53, pr5641, pr253569819343, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr85336579 : Nat.Prime 85336579 := 
  lucas 2 [2, 3, 3, 3, 3, 23, 37, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr23, pr37, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6833 : Nat.Prime 6833 := by norm_num
theorem pr83967097580209 : Nat.Prime 83967097580209 := 
  lucas 19 [2, 2, 2, 2, 3, 3, 6833, 85336579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr6833, pr85336579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item75822289114928731 : PrimeCert.Good 11 75822289114928731 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 43, 83967097580209] ⟨pr3, pr7, pr43, pr83967097580209, trivial⟩ (by decide +kernel)⟩
theorem item75847309782077887 : PrimeCert.Good 11 75847309782077887 :=
  composite 53 (by decide +kernel)
theorem item75869711077782427 : PrimeCert.Good 11 75869711077782427 :=
  composite 13 (by decide +kernel)
theorem item75878815898681503 : PrimeCert.Good 11 75878815898681503 :=
  composite 113 (by decide +kernel)
theorem item75921261904667887 : PrimeCert.Good 11 75921261904667887 :=
  composite 1079087 (by decide +kernel)
theorem item75959118269884123 : PrimeCert.Good 11 75959118269884123 :=
  composite 20983 (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr27743 : Nat.Prime 27743 := 
  lucas 5 [2, 11, 13, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55487 : Nat.Prime 55487 := 
  lucas 5 [2, 27743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8819 : Nat.Prime 8819 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr4621157 : Nat.Prime 4621157 := 
  lucas 2 [2, 2, 131, 8819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr131, pr8819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr4519491547 : Nat.Prime 4519491547 := 
  lucas 2 [2, 3, 163, 4621157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr163, pr4621157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item75984227322922123 : PrimeCert.Good 11 75984227322922123 :=
  fun _ => ⟨8, by decide, by decide, success [3, 101, 55487, 4519491547] ⟨pr3, pr101, pr55487, pr4519491547, trivial⟩ (by decide +kernel)⟩
theorem item76000155511770151 : PrimeCert.Good 11 76000155511770151 :=
  composite 17 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr5783 : Nat.Prime 5783 := by norm_num
theorem pr92157889 : Nat.Prime 92157889 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 83, 5783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr83, pr5783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3821 : Nat.Prime 3821 := by norm_num
theorem pr45853 : Nat.Prime 45853 := 
  lucas 5 [2, 2, 3, 3821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr458531 : Nat.Prime 458531 := 
  lucas 2 [2, 5, 45853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr45853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2751187 : Nat.Prime 2751187 := 
  lucas 2 [2, 3, 458531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr458531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27511871 : Nat.Prime 27511871 := 
  lucas 14 [2, 5, 2751187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2751187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr165071227 : Nat.Prime 165071227 := 
  lucas 2 [2, 3, 27511871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr27511871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item76063079074799023 : PrimeCert.Good 11 76063079074799023 :=
  fun _ => ⟨3, by decide, by decide, success [5, 92157889, 165071227] ⟨pr5, pr92157889, pr165071227, trivial⟩ (by decide +kernel)⟩
theorem item76135338447050527 : PrimeCert.Good 11 76135338447050527 :=
  composite 78977 (by decide +kernel)
theorem item76159883472130879 : PrimeCert.Good 11 76159883472130879 :=
  composite 157 (by decide +kernel)
theorem item76190339539774231 : PrimeCert.Good 11 76190339539774231 :=
  composite 315949 (by decide +kernel)
theorem item76190869191712507 : PrimeCert.Good 11 76190869191712507 :=
  composite 251 (by decide +kernel)
theorem item76265631095018803 : PrimeCert.Good 11 76265631095018803 :=
  composite 31 (by decide +kernel)
theorem item76274116286116939 : PrimeCert.Good 11 76274116286116939 :=
  composite 43 (by decide +kernel)
theorem item76378619394791107 : PrimeCert.Good 11 76378619394791107 :=
  composite 19 (by decide +kernel)
theorem item76442162445431683 : PrimeCert.Good 11 76442162445431683 :=
  composite 919 (by decide +kernel)
theorem item76573260469802923 : PrimeCert.Good 11 76573260469802923 :=
  composite 1321379 (by decide +kernel)
theorem item76654101112338103 : PrimeCert.Good 11 76654101112338103 :=
  composite 43 (by decide +kernel)
theorem item76682440506804631 : PrimeCert.Good 11 76682440506804631 :=
  composite 29 (by decide +kernel)
theorem item76694412023485603 : PrimeCert.Good 11 76694412023485603 :=
  composite 33845299 (by decide +kernel)
theorem item76708443517767079 : PrimeCert.Good 11 76708443517767079 :=
  composite 37 (by decide +kernel)
theorem item76754841245624203 : PrimeCert.Good 11 76754841245624203 :=
  composite 167 (by decide +kernel)
theorem item76778103775284979 : PrimeCert.Good 11 76778103775284979 :=
  composite 12269 (by decide +kernel)
theorem item76793911198053739 : PrimeCert.Good 11 76793911198053739 :=
  composite 409 (by decide +kernel)
theorem item76874343857285083 : PrimeCert.Good 11 76874343857285083 :=
  composite 1222829 (by decide +kernel)
theorem item76942197288833839 : PrimeCert.Good 11 76942197288833839 :=
  composite 521 (by decide +kernel)
theorem item76980735394277623 : PrimeCert.Good 11 76980735394277623 :=
  composite 1074701 (by decide +kernel)
theorem item77013209454805807 : PrimeCert.Good 11 77013209454805807 :=
  composite 29 (by decide +kernel)
theorem item77015462592960007 : PrimeCert.Good 11 77015462592960007 :=
  composite 293 (by decide +kernel)
theorem item77023077360698239 : PrimeCert.Good 11 77023077360698239 :=
  composite 292037 (by decide +kernel)
theorem item77072443533071539 : PrimeCert.Good 11 77072443533071539 :=
  composite 7 (by decide +kernel)
theorem item77091199351391023 : PrimeCert.Good 11 77091199351391023 :=
  composite 1789 (by decide +kernel)
theorem item77102672749055683 : PrimeCert.Good 11 77102672749055683 :=
  composite 4003 (by decide +kernel)
theorem item77143570073632231 : PrimeCert.Good 11 77143570073632231 :=
  composite 13 (by decide +kernel)
theorem item77156926116748279 : PrimeCert.Good 11 77156926116748279 :=
  composite 263 (by decide +kernel)
theorem item77427705548526523 : PrimeCert.Good 11 77427705548526523 :=
  composite 8467 (by decide +kernel)
theorem item77545235297924431 : PrimeCert.Good 11 77545235297924431 :=
  composite 575905793 (by decide +kernel)
theorem item77550105727033531 : PrimeCert.Good 11 77550105727033531 :=
  composite 103 (by decide +kernel)
theorem item77632712434668931 : PrimeCert.Good 11 77632712434668931 :=
  composite 73 (by decide +kernel)
theorem item77646062257834039 : PrimeCert.Good 11 77646062257834039 :=
  composite 563 (by decide +kernel)
theorem item77658302199257287 : PrimeCert.Good 11 77658302199257287 :=
  composite 200605903 (by decide +kernel)
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr12101 : Nat.Prime 12101 := 
  lucas 3 [2, 2, 5, 5, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24203 : Nat.Prime 24203 := 
  lucas 2 [2, 12101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1064933 : Nat.Prime 1064933 := 
  lucas 2 [2, 2, 11, 24203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr24203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr861062226481 : Nat.Prime 861062226481 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 1123, 1064933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr1123, pr1064933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr77659202206321391 : Nat.Prime 77659202206321391 := 
  lucas 13 [2, 5, 29, 311, 861062226481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr311, pr861062226481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item77659202206321423 : PrimeCert.Good 11 77659202206321423 :=
  fun _ => ⟨5, by decide, by decide, success [77659202206321391] ⟨pr77659202206321391, trivial⟩ (by decide +kernel)⟩
theorem item77679229296547951 : PrimeCert.Good 11 77679229296547951 :=
  composite 17 (by decide +kernel)
theorem item77726219606150407 : PrimeCert.Good 11 77726219606150407 :=
  composite 17 (by decide +kernel)
theorem item77739107681063887 : PrimeCert.Good 11 77739107681063887 :=
  composite 869293 (by decide +kernel)
theorem item77756870464185103 : PrimeCert.Good 11 77756870464185103 :=
  composite 16319 (by decide +kernel)
theorem item77785144225770139 : PrimeCert.Good 11 77785144225770139 :=
  composite 433 (by decide +kernel)
theorem item77877610566390727 : PrimeCert.Good 11 77877610566390727 :=
  composite 599 (by decide +kernel)
theorem item77953811435032579 : PrimeCert.Good 11 77953811435032579 :=
  composite 13532359 (by decide +kernel)
theorem item78023216160130831 : PrimeCert.Good 11 78023216160130831 :=
  composite 509 (by decide +kernel)
theorem item78027732796627303 : PrimeCert.Good 11 78027732796627303 :=
  composite 797 (by decide +kernel)
theorem item78084561291984727 : PrimeCert.Good 11 78084561291984727 :=
  composite 10831 (by decide +kernel)
theorem item78112287655741231 : PrimeCert.Good 11 78112287655741231 :=
  composite 112327 (by decide +kernel)
theorem item78157890907455283 : PrimeCert.Good 11 78157890907455283 :=
  composite 83 (by decide +kernel)
theorem item78242768170905031 : PrimeCert.Good 11 78242768170905031 :=
  composite 8000053 (by decide +kernel)
theorem item78275409829575379 : PrimeCert.Good 11 78275409829575379 :=
  composite 6778153 (by decide +kernel)
theorem item78337917490818283 : PrimeCert.Good 11 78337917490818283 :=
  composite 37 (by decide +kernel)
theorem item78408257554029103 : PrimeCert.Good 11 78408257554029103 :=
  composite 166592737 (by decide +kernel)
theorem item78431121961803727 : PrimeCert.Good 11 78431121961803727 :=
  composite 163 (by decide +kernel)
theorem item78445916179515151 : PrimeCert.Good 11 78445916179515151 :=
  composite 61 (by decide +kernel)
theorem item78466962842312083 : PrimeCert.Good 11 78466962842312083 :=
  composite 13 (by decide +kernel)
theorem item78523382330584783 : PrimeCert.Good 11 78523382330584783 :=
  composite 17 (by decide +kernel)
theorem item78628286065390531 : PrimeCert.Good 11 78628286065390531 :=
  composite 271 (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr5498411 : Nat.Prime 5498411 := 
  lucas 2 [2, 5, 19, 43, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr43, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr435403 : Nat.Prime 435403 := 
  lucas 2 [2, 3, 3, 3, 11, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr660750801918709 : Nat.Prime 660750801918709 := 
  lucas 10 [2, 2, 3, 23, 435403, 5498411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr435403, pr5498411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item78629345428326379 : PrimeCert.Good 11 78629345428326379 :=
  fun _ => ⟨3, by decide, by decide, success [7, 17, 660750801918709] ⟨pr7, pr17, pr660750801918709, trivial⟩ (by decide +kernel)⟩
theorem item78672064965281251 : PrimeCert.Good 11 78672064965281251 :=
  composite 149 (by decide +kernel)
theorem item78689067661244779 : PrimeCert.Good 11 78689067661244779 :=
  composite 133319 (by decide +kernel)
theorem item78712359403909183 : PrimeCert.Good 11 78712359403909183 :=
  composite 1100921 (by decide +kernel)
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr34679 : Nat.Prime 34679 := 
  lucas 7 [2, 7, 2477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr832297 : Nat.Prime 832297 := 
  lucas 10 [2, 2, 2, 3, 34679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr34679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr5346073 : Nat.Prime 5346073 := 
  lucas 7 [2, 2, 2, 3, 3, 41, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr41, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32076439 : Nat.Prime 32076439 := 
  lucas 6 [2, 3, 5346073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5346073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94625495051 : Nat.Prime 94625495051 := 
  lucas 2 [2, 5, 5, 59, 32076439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr59, pr32076439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item78756515654462179 : PrimeCert.Good 11 78756515654462179 :=
  fun _ => ⟨5, by decide, by decide, success [832297, 94625495051] ⟨pr832297, pr94625495051, trivial⟩ (by decide +kernel)⟩
theorem item78763953286708351 : PrimeCert.Good 11 78763953286708351 :=
  composite 19 (by decide +kernel)
theorem item78767980473342679 : PrimeCert.Good 11 78767980473342679 :=
  composite 991 (by decide +kernel)
theorem item79000850787237583 : PrimeCert.Good 11 79000850787237583 :=
  composite 31 (by decide +kernel)
theorem item79125145559156131 : PrimeCert.Good 11 79125145559156131 :=
  composite 277 (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr2377 : Nat.Prime 2377 := by norm_num
theorem pr7109 : Nat.Prime 7109 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1675459 : Nat.Prime 1675459 := 
  lucas 2 [2, 3, 3, 3, 19, 23, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr23, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6701837 : Nat.Prime 6701837 := 
  lucas 2 [2, 2, 1675459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1675459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item79160537162891923 : PrimeCert.Good 11 79160537162891923 :=
  fun _ => ⟨6, by decide, by decide, success [3, 233, 2377, 7109, 6701837] ⟨pr3, pr233, pr2377, pr7109, pr6701837, trivial⟩ (by decide +kernel)⟩
theorem item79182618766972603 : PrimeCert.Good 11 79182618766972603 :=
  composite 29 (by decide +kernel)
theorem item79251116312363479 : PrimeCert.Good 11 79251116312363479 :=
  composite 11 (by decide +kernel)
theorem item79397787243496327 : PrimeCert.Good 11 79397787243496327 :=
  composite 53 (by decide +kernel)
theorem item79470435255710083 : PrimeCert.Good 11 79470435255710083 :=
  composite 13 (by decide +kernel)
theorem item79478601412810651 : PrimeCert.Good 11 79478601412810651 :=
  composite 1103 (by decide +kernel)
theorem item79509158143198207 : PrimeCert.Good 11 79509158143198207 :=
  composite 17 (by decide +kernel)
def entries : List ℕ := [74406626920449331, 74451223426455403, 74581033272952831, 74628935444556403, 74683175548229179, 74762649129594031, 74852855380897927, 75096635418022723, 75131150067462787, 75182971836345379, 75228481245606487, 75275874753860887, 75447428956298431, 75464461462676479, 75630476828263507, 75646726044192439, 75658861424366179, 75663874394182951, 75721851804631579, 75749047086129883, 75776881639326487, 75810529598435251, 75822289114928731, 75847309782077887, 75869711077782427, 75878815898681503, 75921261904667887, 75959118269884123, 75984227322922123, 76000155511770151, 76063079074799023, 76135338447050527, 76159883472130879, 76190339539774231, 76190869191712507, 76265631095018803, 76274116286116939, 76378619394791107, 76442162445431683, 76573260469802923, 76654101112338103, 76682440506804631, 76694412023485603, 76708443517767079, 76754841245624203, 76778103775284979, 76793911198053739, 76874343857285083, 76942197288833839, 76980735394277623, 77013209454805807, 77015462592960007, 77023077360698239, 77072443533071539, 77091199351391023, 77102672749055683, 77143570073632231, 77156926116748279, 77427705548526523, 77545235297924431, 77550105727033531, 77632712434668931, 77646062257834039, 77658302199257287, 77659202206321423, 77679229296547951, 77726219606150407, 77739107681063887, 77756870464185103, 77785144225770139, 77877610566390727, 77953811435032579, 78023216160130831, 78027732796627303, 78084561291984727, 78112287655741231, 78157890907455283, 78242768170905031, 78275409829575379, 78337917490818283, 78408257554029103, 78431121961803727, 78445916179515151, 78466962842312083, 78523382330584783, 78628286065390531, 78629345428326379, 78672064965281251, 78689067661244779, 78712359403909183, 78756515654462179, 78763953286708351, 78767980473342679, 79000850787237583, 79125145559156131, 79160537162891923, 79182618766972603, 79251116312363479, 79397787243496327, 79470435255710083, 79478601412810651, 79509158143198207]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item74406626920449331 (
  cons item74451223426455403 (
  cons item74581033272952831 (
  cons item74628935444556403 (
  cons item74683175548229179 (
  cons item74762649129594031 (
  cons item74852855380897927 (
  cons item75096635418022723 (
  cons item75131150067462787 (
  cons item75182971836345379 (
  cons item75228481245606487 (
  cons item75275874753860887 (
  cons item75447428956298431 (
  cons item75464461462676479 (
  cons item75630476828263507 (
  cons item75646726044192439 (
  cons item75658861424366179 (
  cons item75663874394182951 (
  cons item75721851804631579 (
  cons item75749047086129883 (
  cons item75776881639326487 (
  cons item75810529598435251 (
  cons item75822289114928731 (
  cons item75847309782077887 (
  cons item75869711077782427 (
  cons item75878815898681503 (
  cons item75921261904667887 (
  cons item75959118269884123 (
  cons item75984227322922123 (
  cons item76000155511770151 (
  cons item76063079074799023 (
  cons item76135338447050527 (
  cons item76159883472130879 (
  cons item76190339539774231 (
  cons item76190869191712507 (
  cons item76265631095018803 (
  cons item76274116286116939 (
  cons item76378619394791107 (
  cons item76442162445431683 (
  cons item76573260469802923 (
  cons item76654101112338103 (
  cons item76682440506804631 (
  cons item76694412023485603 (
  cons item76708443517767079 (
  cons item76754841245624203 (
  cons item76778103775284979 (
  cons item76793911198053739 (
  cons item76874343857285083 (
  cons item76942197288833839 (
  cons item76980735394277623 (
  cons item77013209454805807 (
  cons item77015462592960007 (
  cons item77023077360698239 (
  cons item77072443533071539 (
  cons item77091199351391023 (
  cons item77102672749055683 (
  cons item77143570073632231 (
  cons item77156926116748279 (
  cons item77427705548526523 (
  cons item77545235297924431 (
  cons item77550105727033531 (
  cons item77632712434668931 (
  cons item77646062257834039 (
  cons item77658302199257287 (
  cons item77659202206321423 (
  cons item77679229296547951 (
  cons item77726219606150407 (
  cons item77739107681063887 (
  cons item77756870464185103 (
  cons item77785144225770139 (
  cons item77877610566390727 (
  cons item77953811435032579 (
  cons item78023216160130831 (
  cons item78027732796627303 (
  cons item78084561291984727 (
  cons item78112287655741231 (
  cons item78157890907455283 (
  cons item78242768170905031 (
  cons item78275409829575379 (
  cons item78337917490818283 (
  cons item78408257554029103 (
  cons item78431121961803727 (
  cons item78445916179515151 (
  cons item78466962842312083 (
  cons item78523382330584783 (
  cons item78628286065390531 (
  cons item78629345428326379 (
  cons item78672064965281251 (
  cons item78689067661244779 (
  cons item78712359403909183 (
  cons item78756515654462179 (
  cons item78763953286708351 (
  cons item78767980473342679 (
  cons item79000850787237583 (
  cons item79125145559156131 (
  cons item79160537162891923 (
  cons item79182618766972603 (
  cons item79251116312363479 (
  cons item79397787243496327 (
  cons item79470435255710083 (
  cons item79478601412810651 (
  cons item79509158143198207 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b24
