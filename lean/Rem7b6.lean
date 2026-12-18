import Basic
namespace Sieve.Rem7b6
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr172147 : Nat.Prime 172147 := 
  lucas 2 [2, 3, 13, 2207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr2207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr41651 : Nat.Prime 41651 := 
  lucas 2 [2, 5, 5, 7, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94047959 : Nat.Prime 94047959 := 
  lucas 11 [2, 1129, 41651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1129, pr41651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19541419315553923 : PrimeCert.Good 11 19541419315553923 :=
  fun _ => ⟨9, by decide, by decide, success [17, 71, 172147, 94047959] ⟨pr17, pr71, pr172147, pr94047959, trivial⟩ (by decide +kernel)⟩
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr7699231 : Nat.Prime 7699231 := 
  lucas 3 [2, 3, 3, 5, 7, 11, 11, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr11, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5312469391 : Nat.Prime 5312469391 := 
  lucas 23 [2, 3, 5, 23, 7699231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr7699231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item19604334857668423 : PrimeCert.Good 11 19604334857668423 :=
  fun _ => ⟨6, by decide, by decide, success [3, 683, 1801, 5312469391] ⟨pr3, pr683, pr1801, pr5312469391, trivial⟩ (by decide +kernel)⟩
theorem item19687818333881419 : PrimeCert.Good 11 19687818333881419 :=
  composite 314953 (by decide +kernel)
theorem item19714036879656583 : PrimeCert.Good 11 19714036879656583 :=
  composite 397 (by decide +kernel)
theorem item19720846124549431 : PrimeCert.Good 11 19720846124549431 :=
  composite 2029 (by decide +kernel)
theorem item19761775953955351 : PrimeCert.Good 11 19761775953955351 :=
  composite 2336671 (by decide +kernel)
theorem item19807296337875103 : PrimeCert.Good 11 19807296337875103 :=
  composite 157 (by decide +kernel)
theorem item19827039807566107 : PrimeCert.Good 11 19827039807566107 :=
  composite 349 (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17623 : Nat.Prime 17623 := 
  lucas 3 [2, 3, 3, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr8461 : Nat.Prime 8461 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr54085994869 : Nat.Prime 54085994869 := 
  lucas 2 [2, 2, 3, 191, 2789, 8461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr191, pr2789, pr8461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item20016307239104383 : PrimeCert.Good 11 20016307239104383 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 17623, 54085994869] ⟨pr3, pr7, pr17623, pr54085994869, trivial⟩ (by decide +kernel)⟩
theorem item20048504842334203 : PrimeCert.Good 11 20048504842334203 :=
  composite 101 (by decide +kernel)
theorem item20083802496568423 : PrimeCert.Good 11 20083802496568423 :=
  composite 191 (by decide +kernel)
theorem item20115215244526903 : PrimeCert.Good 11 20115215244526903 :=
  composite 1901 (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr3449 : Nat.Prime 3449 := by norm_num
theorem pr26731 : Nat.Prime 26731 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr737561753 : Nat.Prime 737561753 := 
  lucas 3 [2, 2, 2, 3449, 26731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3449, pr26731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr20173044130685471 : Nat.Prime 20173044130685471 := 
  lucas 7 [2, 5, 31, 83, 1063, 737561753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr83, pr1063, pr737561753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item20173044130685503 : PrimeCert.Good 11 20173044130685503 :=
  fun _ => ⟨5, by decide, by decide, success [20173044130685471] ⟨pr20173044130685471, trivial⟩ (by decide +kernel)⟩
theorem item20236886737481779 : PrimeCert.Good 11 20236886737481779 :=
  composite 71 (by decide +kernel)
theorem item20336000402212783 : PrimeCert.Good 11 20336000402212783 :=
  composite 211 (by decide +kernel)
theorem item20339954505308131 : PrimeCert.Good 11 20339954505308131 :=
  composite 37 (by decide +kernel)
theorem item20369236677752131 : PrimeCert.Good 11 20369236677752131 :=
  composite 13 (by decide +kernel)
theorem item20409511748307523 : PrimeCert.Good 11 20409511748307523 :=
  composite 6563 (by decide +kernel)
theorem item20551835921158627 : PrimeCert.Good 11 20551835921158627 :=
  composite 1871 (by decide +kernel)
theorem item20564127261220579 : PrimeCert.Good 11 20564127261220579 :=
  composite 467 (by decide +kernel)
theorem item20590420054952707 : PrimeCert.Good 11 20590420054952707 :=
  composite 38651 (by decide +kernel)
theorem item20596577629545583 : PrimeCert.Good 11 20596577629545583 :=
  composite 73 (by decide +kernel)
theorem item20597584636273327 : PrimeCert.Good 11 20597584636273327 :=
  composite 4951 (by decide +kernel)
theorem item20714601432666283 : PrimeCert.Good 11 20714601432666283 :=
  composite 107 (by decide +kernel)
theorem item20748804354036151 : PrimeCert.Good 11 20748804354036151 :=
  composite 10337 (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr16493 : Nat.Prime 16493 := 
  lucas 2 [2, 2, 7, 19, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32987 : Nat.Prime 32987 := 
  lucas 2 [2, 16493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3628571 : Nat.Prime 3628571 := 
  lucas 6 [2, 5, 11, 32987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr32987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr718457059 : Nat.Prime 718457059 := 
  lucas 3 [2, 3, 3, 11, 3628571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr3628571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24045320850613 : Nat.Prime 24045320850613 := 
  lucas 2 [2, 2, 3, 2789, 718457059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2789, pr718457059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item20751111894079051 : PrimeCert.Good 11 20751111894079051 :=
  fun _ => ⟨5, by decide, by decide, success [863, 24045320850613] ⟨pr863, pr24045320850613, trivial⟩ (by decide +kernel)⟩
theorem item20765818489132231 : PrimeCert.Good 11 20765818489132231 :=
  composite 317 (by decide +kernel)
theorem item20789285904140839 : PrimeCert.Good 11 20789285904140839 :=
  composite 109 (by decide +kernel)
theorem item20810842944698923 : PrimeCert.Good 11 20810842944698923 :=
  composite 173 (by decide +kernel)
theorem item20921513010180883 : PrimeCert.Good 11 20921513010180883 :=
  composite 41 (by decide +kernel)
theorem item20935857083970427 : PrimeCert.Good 11 20935857083970427 :=
  composite 3253 (by decide +kernel)
theorem item21016613651689735 : PrimeCert.Good 11 21016613651689735 :=
  composite 5 (by decide +kernel)
theorem item21119646605297803 : PrimeCert.Good 11 21119646605297803 :=
  composite 60127 (by decide +kernel)
theorem item21182564087362123 : PrimeCert.Good 11 21182564087362123 :=
  composite 79 (by decide +kernel)
theorem item21271607668552327 : PrimeCert.Good 11 21271607668552327 :=
  composite 47 (by decide +kernel)
theorem item21358893485690503 : PrimeCert.Good 11 21358893485690503 :=
  composite 109 (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr411113 : Nat.Prime 411113 := 
  lucas 3 [2, 2, 2, 13, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39466849 : Nat.Prime 39466849 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 411113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr411113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr610939244884993 : Nat.Prime 610939244884993 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5039, 39466849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5039, pr39466849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21382873570974787 : PrimeCert.Good 11 21382873570974787 :=
  fun _ => ⟨5, by decide, by decide, success [5, 7, 610939244884993] ⟨pr5, pr7, pr610939244884993, trivial⟩ (by decide +kernel)⟩
theorem item21487436354645179 : PrimeCert.Good 11 21487436354645179 :=
  composite 42209 (by decide +kernel)
theorem item21527526264939979 : PrimeCert.Good 11 21527526264939979 :=
  composite 37 (by decide +kernel)
theorem item21530360894365303 : PrimeCert.Good 11 21530360894365303 :=
  composite 43 (by decide +kernel)
theorem item21534862157251207 : PrimeCert.Good 11 21534862157251207 :=
  composite 271 (by decide +kernel)
theorem item21627566372313007 : PrimeCert.Good 11 21627566372313007 :=
  composite 733 (by decide +kernel)
theorem item21727207152894751 : PrimeCert.Good 11 21727207152894751 :=
  composite 7529 (by decide +kernel)
theorem item21744660104662903 : PrimeCert.Good 11 21744660104662903 :=
  composite 23 (by decide +kernel)
theorem item21745960602516187 : PrimeCert.Good 11 21745960602516187 :=
  composite 121810849 (by decide +kernel)
theorem item21865766922529639 : PrimeCert.Good 11 21865766922529639 :=
  composite 2633 (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr41357 : Nat.Prime 41357 := 
  lucas 2 [2, 2, 7, 7, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr578999 : Nat.Prime 578999 := 
  lucas 7 [2, 7, 41357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr4567 : Nat.Prime 4567 := by norm_num
theorem pr7559298401 : Nat.Prime 7559298401 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 2069, 4567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr2069, pr4567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21884131074403123 : PrimeCert.Good 11 21884131074403123 :=
  fun _ => ⟨7, by decide, by decide, success [5, 578999, 7559298401] ⟨pr5, pr578999, pr7559298401, trivial⟩ (by decide +kernel)⟩
theorem item21909884503769431 : PrimeCert.Good 11 21909884503769431 :=
  composite 13 (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr16333 : Nat.Prime 16333 := 
  lucas 2 [2, 2, 3, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr1029139 : Nat.Prime 1029139 := 
  lucas 2 [2, 3, 11, 31, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr31, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18524503 : Nat.Prime 18524503 := 
  lucas 3 [2, 3, 3, 1029139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1029139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21938374340045503 : PrimeCert.Good 11 21938374340045503 :=
  fun _ => ⟨9, by decide, by decide, success [31, 2339, 16333, 18524503] ⟨pr31, pr2339, pr16333, pr18524503, trivial⟩ (by decide +kernel)⟩
theorem item21952650310561951 : PrimeCert.Good 11 21952650310561951 :=
  composite 257 (by decide +kernel)
theorem item21963664720153087 : PrimeCert.Good 11 21963664720153087 :=
  composite 349 (by decide +kernel)
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1249559 : Nat.Prime 1249559 := 
  lucas 11 [2, 163, 3833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr3833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr180097 : Nat.Prime 180097 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr92569859 : Nat.Prime 92569859 := 
  lucas 2 [2, 257, 180097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr257, pr180097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3517654643 : Nat.Prime 3517654643 := 
  lucas 2 [2, 19, 92569859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr92569859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item21977585090262187 : PrimeCert.Good 11 21977585090262187 :=
  fun _ => ⟨1, by decide, by decide, success [5, 1249559, 3517654643] ⟨pr5, pr1249559, pr3517654643, trivial⟩ (by decide +kernel)⟩
theorem item21997046286958723 : PrimeCert.Good 11 21997046286958723 :=
  composite 167 (by decide +kernel)
theorem item22007544218721079 : PrimeCert.Good 11 22007544218721079 :=
  composite 37 (by decide +kernel)
theorem item22048030030231339 : PrimeCert.Good 11 22048030030231339 :=
  composite 139 (by decide +kernel)
theorem item22162086640014379 : PrimeCert.Good 11 22162086640014379 :=
  composite 2237 (by decide +kernel)
theorem item22219079413013827 : PrimeCert.Good 11 22219079413013827 :=
  composite 18181259 (by decide +kernel)
theorem item22250102002107487 : PrimeCert.Good 11 22250102002107487 :=
  composite 40857463 (by decide +kernel)
theorem item22307633774954287 : PrimeCert.Good 11 22307633774954287 :=
  composite 37006051 (by decide +kernel)
theorem item22318564650951895 : PrimeCert.Good 11 22318564650951895 :=
  composite 5 (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr7292149 : Nat.Prime 7292149 := 
  lucas 2 [2, 2, 3, 227, 2677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr227, pr2677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item22318822703293603 : PrimeCert.Good 11 22318822703293603 :=
  fun _ => ⟨3, by decide, by decide, success [5, 547, 661, 1693, 7292149] ⟨pr5, pr547, pr661, pr1693, pr7292149, trivial⟩ (by decide +kernel)⟩
theorem item22472751693556627 : PrimeCert.Good 11 22472751693556627 :=
  composite 19 (by decide +kernel)
theorem item22487685902876923 : PrimeCert.Good 11 22487685902876923 :=
  composite 2011 (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr42017 : Nat.Prime 42017 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr10891 : Nat.Prime 10891 := 
  lucas 2 [2, 3, 3, 5, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130693 : Nat.Prime 130693 := 
  lucas 2 [2, 2, 3, 10891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr10891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr781805527 : Nat.Prime 781805527 := 
  lucas 5 [2, 3, 997, 130693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr997, pr130693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item22501649137151923 : PrimeCert.Good 11 22501649137151923 :=
  fun _ => ⟨3, by decide, by decide, success [5, 137, 42017, 781805527] ⟨pr5, pr137, pr42017, pr781805527, trivial⟩ (by decide +kernel)⟩
theorem item22517910305581507 : PrimeCert.Good 11 22517910305581507 :=
  composite 1399 (by decide +kernel)
theorem item22529027882585023 : PrimeCert.Good 11 22529027882585023 :=
  composite 67 (by decide +kernel)
theorem item22654971994000579 : PrimeCert.Good 11 22654971994000579 :=
  composite 937 (by decide +kernel)
theorem item22665614962469767 : PrimeCert.Good 11 22665614962469767 :=
  composite 19183 (by decide +kernel)
theorem item22765935913847683 : PrimeCert.Good 11 22765935913847683 :=
  composite 43 (by decide +kernel)
theorem item22825622463842347 : PrimeCert.Good 11 22825622463842347 :=
  composite 563 (by decide +kernel)
theorem item22841569529854639 : PrimeCert.Good 11 22841569529854639 :=
  composite 47 (by decide +kernel)
theorem item22903635454229707 : PrimeCert.Good 11 22903635454229707 :=
  composite 73 (by decide +kernel)
theorem item22953605172272251 : PrimeCert.Good 11 22953605172272251 :=
  composite 10937 (by decide +kernel)
theorem item23055996534929107 : PrimeCert.Good 11 23055996534929107 :=
  composite 859 (by decide +kernel)
theorem item23155200004027687 : PrimeCert.Good 11 23155200004027687 :=
  composite 73 (by decide +kernel)
theorem item23156656749904939 : PrimeCert.Good 11 23156656749904939 :=
  composite 2045371 (by decide +kernel)
theorem item23274689300904427 : PrimeCert.Good 11 23274689300904427 :=
  composite 41 (by decide +kernel)
theorem item23281917082313803 : PrimeCert.Good 11 23281917082313803 :=
  composite 404249 (by decide +kernel)
theorem item23311140171162631 : PrimeCert.Good 11 23311140171162631 :=
  composite 197 (by decide +kernel)
theorem item23343765508991923 : PrimeCert.Good 11 23343765508991923 :=
  composite 67 (by decide +kernel)
theorem item23378744698666603 : PrimeCert.Good 11 23378744698666603 :=
  composite 10247 (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr16193 : Nat.Prime 16193 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr16974182707 : Nat.Prime 16974182707 := 
  lucas 2 [2, 3, 13, 89, 151, 16193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr89, pr151, pr16193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr7807105594257581 : Nat.Prime 7807105594257581 := 
  lucas 2 [2, 2, 5, 13, 29, 61, 16974182707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr29, pr61, pr16974182707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item23421316782772807 : PrimeCert.Good 11 23421316782772807 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7807105594257581] ⟨pr3, pr7807105594257581, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [19541419315553923, 19604334857668423, 19687818333881419, 19714036879656583, 19720846124549431, 19761775953955351, 19807296337875103, 19827039807566107, 20016307239104383, 20048504842334203, 20083802496568423, 20115215244526903, 20173044130685503, 20236886737481779, 20336000402212783, 20339954505308131, 20369236677752131, 20409511748307523, 20551835921158627, 20564127261220579, 20590420054952707, 20596577629545583, 20597584636273327, 20714601432666283, 20748804354036151, 20751111894079051, 20765818489132231, 20789285904140839, 20810842944698923, 20921513010180883, 20935857083970427, 21016613651689735, 21119646605297803, 21182564087362123, 21271607668552327, 21358893485690503, 21382873570974787, 21487436354645179, 21527526264939979, 21530360894365303, 21534862157251207, 21627566372313007, 21727207152894751, 21744660104662903, 21745960602516187, 21865766922529639, 21884131074403123, 21909884503769431, 21938374340045503, 21952650310561951, 21963664720153087, 21977585090262187, 21997046286958723, 22007544218721079, 22048030030231339, 22162086640014379, 22219079413013827, 22250102002107487, 22307633774954287, 22318564650951895, 22318822703293603, 22472751693556627, 22487685902876923, 22501649137151923, 22517910305581507, 22529027882585023, 22654971994000579, 22665614962469767, 22765935913847683, 22825622463842347, 22841569529854639, 22903635454229707, 22953605172272251, 23055996534929107, 23155200004027687, 23156656749904939, 23274689300904427, 23281917082313803, 23311140171162631, 23343765508991923, 23378744698666603, 23421316782772807]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item19541419315553923 (
  cons item19604334857668423 (
  cons item19687818333881419 (
  cons item19714036879656583 (
  cons item19720846124549431 (
  cons item19761775953955351 (
  cons item19807296337875103 (
  cons item19827039807566107 (
  cons item20016307239104383 (
  cons item20048504842334203 (
  cons item20083802496568423 (
  cons item20115215244526903 (
  cons item20173044130685503 (
  cons item20236886737481779 (
  cons item20336000402212783 (
  cons item20339954505308131 (
  cons item20369236677752131 (
  cons item20409511748307523 (
  cons item20551835921158627 (
  cons item20564127261220579 (
  cons item20590420054952707 (
  cons item20596577629545583 (
  cons item20597584636273327 (
  cons item20714601432666283 (
  cons item20748804354036151 (
  cons item20751111894079051 (
  cons item20765818489132231 (
  cons item20789285904140839 (
  cons item20810842944698923 (
  cons item20921513010180883 (
  cons item20935857083970427 (
  cons item21016613651689735 (
  cons item21119646605297803 (
  cons item21182564087362123 (
  cons item21271607668552327 (
  cons item21358893485690503 (
  cons item21382873570974787 (
  cons item21487436354645179 (
  cons item21527526264939979 (
  cons item21530360894365303 (
  cons item21534862157251207 (
  cons item21627566372313007 (
  cons item21727207152894751 (
  cons item21744660104662903 (
  cons item21745960602516187 (
  cons item21865766922529639 (
  cons item21884131074403123 (
  cons item21909884503769431 (
  cons item21938374340045503 (
  cons item21952650310561951 (
  cons item21963664720153087 (
  cons item21977585090262187 (
  cons item21997046286958723 (
  cons item22007544218721079 (
  cons item22048030030231339 (
  cons item22162086640014379 (
  cons item22219079413013827 (
  cons item22250102002107487 (
  cons item22307633774954287 (
  cons item22318564650951895 (
  cons item22318822703293603 (
  cons item22472751693556627 (
  cons item22487685902876923 (
  cons item22501649137151923 (
  cons item22517910305581507 (
  cons item22529027882585023 (
  cons item22654971994000579 (
  cons item22665614962469767 (
  cons item22765935913847683 (
  cons item22825622463842347 (
  cons item22841569529854639 (
  cons item22903635454229707 (
  cons item22953605172272251 (
  cons item23055996534929107 (
  cons item23155200004027687 (
  cons item23156656749904939 (
  cons item23274689300904427 (
  cons item23281917082313803 (
  cons item23311140171162631 (
  cons item23343765508991923 (
  cons item23378744698666603 (
  cons item23421316782772807 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b6
