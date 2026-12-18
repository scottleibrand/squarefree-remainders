import Basic
namespace Sieve.Rem7b28
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item89967407761773007 : PrimeCert.Good 11 89967407761773007 :=
  composite 73 (by decide +kernel)
theorem item90039121996727131 : PrimeCert.Good 11 90039121996727131 :=
  composite 919 (by decide +kernel)
theorem item90111157288568431 : PrimeCert.Good 11 90111157288568431 :=
  composite 22901 (by decide +kernel)
theorem item90124513722177127 : PrimeCert.Good 11 90124513722177127 :=
  composite 3767 (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr77471 : Nat.Prime 77471 := 
  lucas 7 [2, 5, 61, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4297 : Nat.Prime 4297 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr25034323 : Nat.Prime 25034323 := 
  lucas 2 [2, 3, 971, 4297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr971, pr4297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item90150712348053751 : PrimeCert.Good 11 90150712348053751 :=
  fun _ => ⟨9, by decide, by decide, success [23, 43, 47, 77471, 25034323] ⟨pr23, pr43, pr47, pr77471, pr25034323, trivial⟩ (by decide +kernel)⟩
theorem item90155972103347383 : PrimeCert.Good 11 90155972103347383 :=
  composite 31337 (by decide +kernel)
theorem item90172842293803039 : PrimeCert.Good 11 90172842293803039 :=
  composite 137 (by decide +kernel)
theorem item90178211117869351 : PrimeCert.Good 11 90178211117869351 :=
  composite 79 (by decide +kernel)
theorem item90233686318498279 : PrimeCert.Good 11 90233686318498279 :=
  composite 251 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr7877 : Nat.Prime 7877 := by norm_num
theorem pr2268577 : Nat.Prime 2268577 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 7877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9074309 : Nat.Prime 9074309 := 
  lucas 2 [2, 2, 2268577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2268577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18148619 : Nat.Prime 18148619 := 
  lucas 2 [2, 9074309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9074309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr34337 : Nat.Prime 34337 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr236787953 : Nat.Prime 236787953 := 
  lucas 3 [2, 2, 2, 2, 431, 34337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr431, pr34337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item90244861198525051 : PrimeCert.Good 11 90244861198525051 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 18148619, 236787953] ⟨pr3, pr7, pr18148619, pr236787953, trivial⟩ (by decide +kernel)⟩
theorem item90338788027835827 : PrimeCert.Good 11 90338788027835827 :=
  composite 2687 (by decide +kernel)
theorem item90346175242812007 : PrimeCert.Good 11 90346175242812007 :=
  composite 59 (by decide +kernel)
theorem item90399051185867827 : PrimeCert.Good 11 90399051185867827 :=
  composite 13 (by decide +kernel)
theorem item90478810977332803 : PrimeCert.Good 11 90478810977332803 :=
  composite 463 (by decide +kernel)
theorem item90496138180311403 : PrimeCert.Good 11 90496138180311403 :=
  composite 31 (by decide +kernel)
theorem item90505600157364739 : PrimeCert.Good 11 90505600157364739 :=
  composite 26879 (by decide +kernel)
theorem item90534523644087307 : PrimeCert.Good 11 90534523644087307 :=
  composite 29 (by decide +kernel)
theorem item90539106332384851 : PrimeCert.Good 11 90539106332384851 :=
  composite 443 (by decide +kernel)
theorem item90611342756866807 : PrimeCert.Good 11 90611342756866807 :=
  composite 5662967 (by decide +kernel)
theorem item90638664495412723 : PrimeCert.Good 11 90638664495412723 :=
  composite 73 (by decide +kernel)
theorem item90646937905167331 : PrimeCert.Good 11 90646937905167331 :=
  composite 89 (by decide +kernel)
theorem item90668366169822151 : PrimeCert.Good 11 90668366169822151 :=
  composite 71 (by decide +kernel)
theorem item90670613521145407 : PrimeCert.Good 11 90670613521145407 :=
  composite 113100769 (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr14683 : Nat.Prime 14683 := 
  lucas 3 [2, 3, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr935071 : Nat.Prime 935071 := 
  lucas 11 [2, 3, 5, 71, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr71, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2418093607 : Nat.Prime 2418093607 := 
  lucas 3 [2, 3, 431, 935071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr431, pr935071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item90714938842691503 : PrimeCert.Good 11 90714938842691503 :=
  fun _ => ⟨11, by decide, by decide, success [5, 7, 73, 14683, 2418093607] ⟨pr5, pr7, pr73, pr14683, pr2418093607, trivial⟩ (by decide +kernel)⟩
theorem item90716724513704815 : PrimeCert.Good 11 90716724513704815 :=
  composite 5 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr187123 : Nat.Prime 187123 := 
  lucas 2 [2, 3, 13, 2399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr2399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12689 : Nat.Prime 12689 := 
  lucas 3 [2, 2, 2, 2, 13, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr786719 : Nat.Prime 786719 := 
  lucas 13 [2, 31, 12689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr12689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6293753 : Nat.Prime 6293753 := 
  lucas 3 [2, 2, 2, 786719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr786719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4531502161 : Nat.Prime 4531502161 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 5, 6293753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr6293753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item90730465839389923 : PrimeCert.Good 11 90730465839389923 :=
  fun _ => ⟨1, by decide, by decide, success [107, 187123, 4531502161] ⟨pr107, pr187123, pr4531502161, trivial⟩ (by decide +kernel)⟩
theorem item90772894888841923 : PrimeCert.Good 11 90772894888841923 :=
  composite 17 (by decide +kernel)
theorem item90779044942972339 : PrimeCert.Good 11 90779044942972339 :=
  composite 47 (by decide +kernel)
theorem item90780309292396651 : PrimeCert.Good 11 90780309292396651 :=
  composite 23 (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr1195189 : Nat.Prime 1195189 := 
  lucas 11 [2, 2, 3, 137, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr137, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3416736992239 : Nat.Prime 3416736992239 := 
  lucas 3 [2, 3, 3, 241, 659, 1195189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr241, pr659, pr1195189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item90796368831759187 : PrimeCert.Good 11 90796368831759187 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 43, 103, 3416736992239] ⟨pr2, pr3, pr43, pr103, pr3416736992239, trivial⟩ (by decide +kernel)⟩
theorem item90810264076903051 : PrimeCert.Good 11 90810264076903051 :=
  composite 557 (by decide +kernel)
theorem item90875766293510083 : PrimeCert.Good 11 90875766293510083 :=
  composite 2749 (by decide +kernel)
theorem item90895765444242487 : PrimeCert.Good 11 90895765444242487 :=
  composite 37 (by decide +kernel)
theorem item90946079675040787 : PrimeCert.Good 11 90946079675040787 :=
  composite 31 (by decide +kernel)
theorem item91016190762525079 : PrimeCert.Good 11 91016190762525079 :=
  composite 1439 (by decide +kernel)
theorem item91031205753816127 : PrimeCert.Good 11 91031205753816127 :=
  composite 31 (by decide +kernel)
theorem item91145323112279083 : PrimeCert.Good 11 91145323112279083 :=
  composite 21023 (by decide +kernel)
theorem item91162615423113403 : PrimeCert.Good 11 91162615423113403 :=
  composite 13 (by decide +kernel)
theorem pr2999 : Nat.Prime 2999 := by norm_num
theorem pr23993 : Nat.Prime 23993 := 
  lucas 3 [2, 2, 2, 2999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12284417 : Nat.Prime 12284417 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 23993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr23993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr75991 : Nat.Prime 75991 := 
  lucas 11 [2, 3, 5, 17, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6687209 : Nat.Prime 6687209 := 
  lucas 3 [2, 2, 2, 11, 75991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr75991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr200616271 : Nat.Prime 200616271 := 
  lucas 6 [2, 3, 5, 6687209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr6687209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item91184795408113387 : PrimeCert.Good 11 91184795408113387 :=
  fun _ => ⟨7, by decide, by decide, success [37, 12284417, 200616271] ⟨pr37, pr12284417, pr200616271, trivial⟩ (by decide +kernel)⟩
theorem item91191453376677487 : PrimeCert.Good 11 91191453376677487 :=
  composite 331 (by decide +kernel)
theorem item91222376891114851 : PrimeCert.Good 11 91222376891114851 :=
  composite 31 (by decide +kernel)
theorem item91228992578839231 : PrimeCert.Good 11 91228992578839231 :=
  composite 6067 (by decide +kernel)
theorem item91242741047766631 : PrimeCert.Good 11 91242741047766631 :=
  composite 107351 (by decide +kernel)
theorem item91258197818134579 : PrimeCert.Good 11 91258197818134579 :=
  composite 2281 (by decide +kernel)
theorem item91272844796134327 : PrimeCert.Good 11 91272844796134327 :=
  composite 73 (by decide +kernel)
theorem item91310960520188683 : PrimeCert.Good 11 91310960520188683 :=
  composite 9479 (by decide +kernel)
theorem item91341355971219127 : PrimeCert.Good 11 91341355971219127 :=
  composite 61 (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr555677 : Nat.Prime 555677 := 
  lucas 2 [2, 2, 11, 73, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr73, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr91399721993670023 : Nat.Prime 91399721993670023 := 
  lucas 5 [2, 17, 1039, 1949, 2389, 555677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1039, pr1949, pr2389, pr555677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item91399721993670031 : PrimeCert.Good 11 91399721993670031 :=
  fun _ => ⟨3, by decide, by decide, success [91399721993670023] ⟨pr91399721993670023, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr469153 : Nat.Prime 469153 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1456703 : Nat.Prime 1456703 := 
  lucas 5 [2, 13, 179, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr179, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3977484510493381 : Nat.Prime 3977484510493381 := 
  lucas 6 [2, 2, 3, 5, 97, 469153, 1456703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr97, pr469153, pr1456703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item91482143741349811 : PrimeCert.Good 11 91482143741349811 :=
  fun _ => ⟨11, by decide, by decide, success [23, 3977484510493381] ⟨pr23, pr3977484510493381, trivial⟩ (by decide +kernel)⟩
theorem item91484282030248951 : PrimeCert.Good 11 91484282030248951 :=
  composite 11279 (by decide +kernel)
theorem item91501313616327031 : PrimeCert.Good 11 91501313616327031 :=
  composite 373 (by decide +kernel)
theorem item91522095540496027 : PrimeCert.Good 11 91522095540496027 :=
  composite 11 (by decide +kernel)
theorem item91600958924478403 : PrimeCert.Good 11 91600958924478403 :=
  composite 19 (by decide +kernel)
theorem item91640924057964787 : PrimeCert.Good 11 91640924057964787 :=
  composite 11 (by decide +kernel)
theorem item91731474015413731 : PrimeCert.Good 11 91731474015413731 :=
  composite 3833 (by decide +kernel)
theorem item91736526364050607 : PrimeCert.Good 11 91736526364050607 :=
  composite 13 (by decide +kernel)
theorem item91737315230439607 : PrimeCert.Good 11 91737315230439607 :=
  composite 21893 (by decide +kernel)
theorem item91743532043542423 : PrimeCert.Good 11 91743532043542423 :=
  composite 11 (by decide +kernel)
theorem item91764137780065087 : PrimeCert.Good 11 91764137780065087 :=
  composite 37 (by decide +kernel)
theorem item91879274072747023 : PrimeCert.Good 11 91879274072747023 :=
  composite 149 (by decide +kernel)
theorem item91898937707862427 : PrimeCert.Good 11 91898937707862427 :=
  composite 37 (by decide +kernel)
theorem item91916594691885979 : PrimeCert.Good 11 91916594691885979 :=
  composite 1346249 (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr40483 : Nat.Prime 40483 := 
  lucas 2 [2, 3, 3, 13, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58700351 : Nat.Prime 58700351 := 
  lucas 13 [2, 5, 5, 29, 40483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr29, pr40483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3383605632343 : Nat.Prime 3383605632343 := 
  lucas 5 [2, 3, 13, 739, 58700351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr739, pr58700351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr115042591499663 : Nat.Prime 115042591499663 := 
  lucas 5 [2, 17, 3383605632343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr3383605632343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item91919030608230739 : PrimeCert.Good 11 91919030608230739 :=
  fun _ => ⟨1, by decide, by decide, success [17, 47, 115042591499663] ⟨pr17, pr47, pr115042591499663, trivial⟩ (by decide +kernel)⟩
theorem item92035324146200551 : PrimeCert.Good 11 92035324146200551 :=
  composite 74489587 (by decide +kernel)
theorem item92053874818896883 : PrimeCert.Good 11 92053874818896883 :=
  composite 163 (by decide +kernel)
theorem item92081032017267679 : PrimeCert.Good 11 92081032017267679 :=
  composite 2969489 (by decide +kernel)
theorem item92114328321623203 : PrimeCert.Good 11 92114328321623203 :=
  composite 31 (by decide +kernel)
theorem item92139892643127751 : PrimeCert.Good 11 92139892643127751 :=
  composite 19 (by decide +kernel)
theorem item92158313349286087 : PrimeCert.Good 11 92158313349286087 :=
  composite 151 (by decide +kernel)
theorem item92182570936795879 : PrimeCert.Good 11 92182570936795879 :=
  composite 239 (by decide +kernel)
theorem item92227248130718383 : PrimeCert.Good 11 92227248130718383 :=
  composite 640151 (by decide +kernel)
theorem item92350635146319607 : PrimeCert.Good 11 92350635146319607 :=
  composite 359 (by decide +kernel)
theorem item92404590378867223 : PrimeCert.Good 11 92404590378867223 :=
  composite 90019 (by decide +kernel)
theorem item92425921010687023 : PrimeCert.Good 11 92425921010687023 :=
  composite 1327 (by decide +kernel)
theorem item92454422771928823 : PrimeCert.Good 11 92454422771928823 :=
  composite 257 (by decide +kernel)
theorem item92512443406862023 : PrimeCert.Good 11 92512443406862023 :=
  composite 139 (by decide +kernel)
theorem item92550766620180103 : PrimeCert.Good 11 92550766620180103 :=
  composite 89 (by decide +kernel)
theorem item92605592986853839 : PrimeCert.Good 11 92605592986853839 :=
  composite 16002737 (by decide +kernel)
theorem item92628811653372583 : PrimeCert.Good 11 92628811653372583 :=
  composite 39157 (by decide +kernel)
theorem item92644319582234179 : PrimeCert.Good 11 92644319582234179 :=
  composite 167 (by decide +kernel)
theorem item92652905917071007 : PrimeCert.Good 11 92652905917071007 :=
  composite 89 (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43051 : Nat.Prime 43051 := 
  lucas 2 [2, 3, 5, 5, 7, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr37747 : Nat.Prime 37747 := 
  lucas 3 [2, 3, 3, 3, 3, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr377471 : Nat.Prime 377471 := 
  lucas 17 [2, 5, 37747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4529653 : Nat.Prime 4529653 := 
  lucas 5 [2, 2, 3, 377471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr377471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19749287081 : Nat.Prime 19749287081 := 
  lucas 6 [2, 2, 2, 5, 109, 4529653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr109, pr4529653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item92674694835530287 : PrimeCert.Good 11 92674694835530287 :=
  fun _ => ⟨3, by decide, by decide, success [109, 43051, 19749287081] ⟨pr109, pr43051, pr19749287081, trivial⟩ (by decide +kernel)⟩
theorem item92706508967875639 : PrimeCert.Good 11 92706508967875639 :=
  composite 197 (by decide +kernel)
theorem item92716759600086283 : PrimeCert.Good 11 92716759600086283 :=
  composite 109 (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr35023 : Nat.Prime 35023 := 
  lucas 5 [2, 3, 13, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr210139 : Nat.Prime 210139 := 
  lucas 10 [2, 3, 35023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr35023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9857 : Nat.Prime 9857 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr249579241 : Nat.Prime 249579241 := 
  lucas 11 [2, 2, 2, 3, 5, 211, 9857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr211, pr9857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item92777561528240779 : PrimeCert.Good 11 92777561528240779 :=
  fun _ => ⟨11, by decide, by decide, success [29, 61, 210139, 249579241] ⟨pr29, pr61, pr210139, pr249579241, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [89967407761773007, 90039121996727131, 90111157288568431, 90124513722177127, 90150712348053751, 90155972103347383, 90172842293803039, 90178211117869351, 90233686318498279, 90244861198525051, 90338788027835827, 90346175242812007, 90399051185867827, 90478810977332803, 90496138180311403, 90505600157364739, 90534523644087307, 90539106332384851, 90611342756866807, 90638664495412723, 90646937905167331, 90668366169822151, 90670613521145407, 90714938842691503, 90716724513704815, 90730465839389923, 90772894888841923, 90779044942972339, 90780309292396651, 90796368831759187, 90810264076903051, 90875766293510083, 90895765444242487, 90946079675040787, 91016190762525079, 91031205753816127, 91145323112279083, 91162615423113403, 91184795408113387, 91191453376677487, 91222376891114851, 91228992578839231, 91242741047766631, 91258197818134579, 91272844796134327, 91310960520188683, 91341355971219127, 91399721993670031, 91482143741349811, 91484282030248951, 91501313616327031, 91522095540496027, 91600958924478403, 91640924057964787, 91731474015413731, 91736526364050607, 91737315230439607, 91743532043542423, 91764137780065087, 91879274072747023, 91898937707862427, 91916594691885979, 91919030608230739, 92035324146200551, 92053874818896883, 92081032017267679, 92114328321623203, 92139892643127751, 92158313349286087, 92182570936795879, 92227248130718383, 92350635146319607, 92404590378867223, 92425921010687023, 92454422771928823, 92512443406862023, 92550766620180103, 92605592986853839, 92628811653372583, 92644319582234179, 92652905917071007, 92674694835530287, 92706508967875639, 92716759600086283, 92777561528240779]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item89967407761773007 (
  cons item90039121996727131 (
  cons item90111157288568431 (
  cons item90124513722177127 (
  cons item90150712348053751 (
  cons item90155972103347383 (
  cons item90172842293803039 (
  cons item90178211117869351 (
  cons item90233686318498279 (
  cons item90244861198525051 (
  cons item90338788027835827 (
  cons item90346175242812007 (
  cons item90399051185867827 (
  cons item90478810977332803 (
  cons item90496138180311403 (
  cons item90505600157364739 (
  cons item90534523644087307 (
  cons item90539106332384851 (
  cons item90611342756866807 (
  cons item90638664495412723 (
  cons item90646937905167331 (
  cons item90668366169822151 (
  cons item90670613521145407 (
  cons item90714938842691503 (
  cons item90716724513704815 (
  cons item90730465839389923 (
  cons item90772894888841923 (
  cons item90779044942972339 (
  cons item90780309292396651 (
  cons item90796368831759187 (
  cons item90810264076903051 (
  cons item90875766293510083 (
  cons item90895765444242487 (
  cons item90946079675040787 (
  cons item91016190762525079 (
  cons item91031205753816127 (
  cons item91145323112279083 (
  cons item91162615423113403 (
  cons item91184795408113387 (
  cons item91191453376677487 (
  cons item91222376891114851 (
  cons item91228992578839231 (
  cons item91242741047766631 (
  cons item91258197818134579 (
  cons item91272844796134327 (
  cons item91310960520188683 (
  cons item91341355971219127 (
  cons item91399721993670031 (
  cons item91482143741349811 (
  cons item91484282030248951 (
  cons item91501313616327031 (
  cons item91522095540496027 (
  cons item91600958924478403 (
  cons item91640924057964787 (
  cons item91731474015413731 (
  cons item91736526364050607 (
  cons item91737315230439607 (
  cons item91743532043542423 (
  cons item91764137780065087 (
  cons item91879274072747023 (
  cons item91898937707862427 (
  cons item91916594691885979 (
  cons item91919030608230739 (
  cons item92035324146200551 (
  cons item92053874818896883 (
  cons item92081032017267679 (
  cons item92114328321623203 (
  cons item92139892643127751 (
  cons item92158313349286087 (
  cons item92182570936795879 (
  cons item92227248130718383 (
  cons item92350635146319607 (
  cons item92404590378867223 (
  cons item92425921010687023 (
  cons item92454422771928823 (
  cons item92512443406862023 (
  cons item92550766620180103 (
  cons item92605592986853839 (
  cons item92628811653372583 (
  cons item92644319582234179 (
  cons item92652905917071007 (
  cons item92674694835530287 (
  cons item92706508967875639 (
  cons item92716759600086283 (
  cons item92777561528240779 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b28
