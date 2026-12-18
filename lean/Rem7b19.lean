import Basic
namespace Sieve.Rem7b19
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item58836782661588331 : PrimeCert.Good 11 58836782661588331 :=
  composite 37 (by decide +kernel)
theorem item58928947804408039 : PrimeCert.Good 11 58928947804408039 :=
  composite 103 (by decide +kernel)
theorem item58976993932867627 : PrimeCert.Good 11 58976993932867627 :=
  composite 263 (by decide +kernel)
theorem item58985660332353031 : PrimeCert.Good 11 58985660332353031 :=
  composite 14957 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr20063 : Nat.Prime 20063 := 
  lucas 5 [2, 7, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr5581 : Nat.Prime 5581 := by norm_num
theorem pr12880949 : Nat.Prime 12880949 := 
  lucas 2 [2, 2, 577, 5581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr577, pr5581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item59008206741205327 : PrimeCert.Good 11 59008206741205327 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 83, 131, 20063, 12880949] ⟨pr3, pr7, pr83, pr131, pr20063, pr12880949, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr16183 : Nat.Prime 16183 := 
  lucas 3 [2, 3, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr532291237 : Nat.Prime 532291237 := 
  lucas 5 [2, 2, 3, 2741, 16183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2741, pr16183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr221906893792931 : Nat.Prime 221906893792931 := 
  lucas 2 [2, 5, 47, 887, 532291237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr887, pr532291237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr443813787585863 : Nat.Prime 443813787585863 := 
  lucas 5 [2, 221906893792931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr221906893792931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item59027233748921827 : PrimeCert.Good 11 59027233748921827 :=
  fun _ => ⟨11, by decide, by decide, success [7, 19, 443813787585863] ⟨pr7, pr19, pr443813787585863, trivial⟩ (by decide +kernel)⟩
theorem item59046331076122651 : PrimeCert.Good 11 59046331076122651 :=
  composite 101 (by decide +kernel)
theorem item59062143748045579 : PrimeCert.Good 11 59062143748045579 :=
  composite 443 (by decide +kernel)
theorem item59107215807061423 : PrimeCert.Good 11 59107215807061423 :=
  composite 1086373 (by decide +kernel)
theorem item59125807895241823 : PrimeCert.Good 11 59125807895241823 :=
  composite 41 (by decide +kernel)
theorem item59151837968537983 : PrimeCert.Good 11 59151837968537983 :=
  composite 773 (by decide +kernel)
theorem item59181144494067187 : PrimeCert.Good 11 59181144494067187 :=
  composite 499139 (by decide +kernel)
theorem item59200836529715323 : PrimeCert.Good 11 59200836529715323 :=
  composite 560459 (by decide +kernel)
theorem pr4567 : Nat.Prime 4567 := by norm_num
theorem pr18269 : Nat.Prime 18269 := 
  lucas 2 [2, 2, 4567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr3989 : Nat.Prime 3989 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr12829 : Nat.Prime 12829 := 
  lucas 2 [2, 2, 3, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1330546907 : Nat.Prime 1330546907 := 
  lucas 5 [2, 13, 3989, 12829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr3989, pr12829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr291693137327797 : Nat.Prime 291693137327797 := 
  lucas 5 [2, 2, 3, 18269, 1330546907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr18269, pr1330546907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item59213706877544839 : PrimeCert.Good 11 59213706877544839 :=
  fun _ => ⟨11, by decide, by decide, success [7, 29, 291693137327797] ⟨pr7, pr29, pr291693137327797, trivial⟩ (by decide +kernel)⟩
theorem item59228390406191983 : PrimeCert.Good 11 59228390406191983 :=
  composite 37 (by decide +kernel)
theorem item59245802195281027 : PrimeCert.Good 11 59245802195281027 :=
  composite 8699 (by decide +kernel)
theorem item59266792669056487 : PrimeCert.Good 11 59266792669056487 :=
  composite 49807 (by decide +kernel)
theorem item59305601730823603 : PrimeCert.Good 11 59305601730823603 :=
  composite 127 (by decide +kernel)
theorem item59321950744460083 : PrimeCert.Good 11 59321950744460083 :=
  composite 3539 (by decide +kernel)
theorem item59353873320461407 : PrimeCert.Good 11 59353873320461407 :=
  composite 503303839 (by decide +kernel)
theorem item59412002915077927 : PrimeCert.Good 11 59412002915077927 :=
  composite 79 (by decide +kernel)
theorem item59414730593996131 : PrimeCert.Good 11 59414730593996131 :=
  composite 37 (by decide +kernel)
theorem item59465719119240583 : PrimeCert.Good 11 59465719119240583 :=
  composite 48799 (by decide +kernel)
theorem item59485231523720923 : PrimeCert.Good 11 59485231523720923 :=
  composite 73 (by decide +kernel)
theorem item59503810282485703 : PrimeCert.Good 11 59503810282485703 :=
  composite 107 (by decide +kernel)
theorem item59551264733698879 : PrimeCert.Good 11 59551264733698879 :=
  composite 229 (by decide +kernel)
theorem item59675353122439303 : PrimeCert.Good 11 59675353122439303 :=
  composite 4057 (by decide +kernel)
theorem item59707584954760723 : PrimeCert.Good 11 59707584954760723 :=
  composite 3865229 (by decide +kernel)
theorem item59739451006208983 : PrimeCert.Good 11 59739451006208983 :=
  composite 73 (by decide +kernel)
theorem item59815308662679607 : PrimeCert.Good 11 59815308662679607 :=
  composite 1723 (by decide +kernel)
theorem item59883373128607387 : PrimeCert.Good 11 59883373128607387 :=
  composite 211 (by decide +kernel)
theorem item60047790420105223 : PrimeCert.Good 11 60047790420105223 :=
  composite 179 (by decide +kernel)
theorem item60174178156746403 : PrimeCert.Good 11 60174178156746403 :=
  composite 59 (by decide +kernel)
theorem item60229674042430687 : PrimeCert.Good 11 60229674042430687 :=
  composite 769 (by decide +kernel)
theorem item60321640040341387 : PrimeCert.Good 11 60321640040341387 :=
  composite 1783 (by decide +kernel)
theorem item60359329153695823 : PrimeCert.Good 11 60359329153695823 :=
  composite 4967 (by decide +kernel)
theorem item60386786819015731 : PrimeCert.Good 11 60386786819015731 :=
  composite 241 (by decide +kernel)
theorem item60515075825461483 : PrimeCert.Good 11 60515075825461483 :=
  composite 24206789 (by decide +kernel)
theorem item60594523328601907 : PrimeCert.Good 11 60594523328601907 :=
  composite 23 (by decide +kernel)
theorem item60620642196267931 : PrimeCert.Good 11 60620642196267931 :=
  composite 19 (by decide +kernel)
theorem item60629833040317207 : PrimeCert.Good 11 60629833040317207 :=
  composite 2467 (by decide +kernel)
theorem item60662463606742687 : PrimeCert.Good 11 60662463606742687 :=
  composite 7879 (by decide +kernel)
theorem item60727451994200923 : PrimeCert.Good 11 60727451994200923 :=
  composite 1945007 (by decide +kernel)
theorem item60732021709129723 : PrimeCert.Good 11 60732021709129723 :=
  composite 2437 (by decide +kernel)
theorem item60798449969803879 : PrimeCert.Good 11 60798449969803879 :=
  composite 89 (by decide +kernel)
theorem item60840552974753851 : PrimeCert.Good 11 60840552974753851 :=
  composite 13 (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr28619 : Nat.Prime 28619 := 
  lucas 2 [2, 41, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1946093 : Nat.Prime 1946093 := 
  lucas 2 [2, 2, 17, 28619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr28619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr388301 : Nat.Prime 388301 := 
  lucas 3 [2, 2, 5, 5, 11, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2897238235545163 : Nat.Prime 2897238235545163 := 
  lucas 2 [2, 3, 3, 3, 71, 388301, 1946093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr71, pr388301, pr1946093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item60842002946448679 : PrimeCert.Good 11 60842002946448679 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 2897238235545163] ⟨pr3, pr7, pr2897238235545163, trivial⟩ (by decide +kernel)⟩
theorem item60866556777337039 : PrimeCert.Good 11 60866556777337039 :=
  composite 31 (by decide +kernel)
theorem item60908243049435751 : PrimeCert.Good 11 60908243049435751 :=
  composite 73 (by decide +kernel)
theorem item60929852781345451 : PrimeCert.Good 11 60929852781345451 :=
  composite 1209053 (by decide +kernel)
theorem pr9161 : Nat.Prime 9161 := by norm_num
theorem pr12917011 : Nat.Prime 12917011 := 
  lucas 3 [2, 3, 5, 47, 9161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47, pr9161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr32621 : Nat.Prime 32621 := 
  lucas 3 [2, 2, 5, 7, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr429618571 : Nat.Prime 429618571 := 
  lucas 3 [2, 3, 5, 439, 32621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr439, pr32621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61043265881524123 : PrimeCert.Good 11 61043265881524123 :=
  fun _ => ⟨5, by decide, by decide, success [11, 12917011, 429618571] ⟨pr11, pr12917011, pr429618571, trivial⟩ (by decide +kernel)⟩
theorem item61043510155003279 : PrimeCert.Good 11 61043510155003279 :=
  composite 19 (by decide +kernel)
theorem item61081640264172427 : PrimeCert.Good 11 61081640264172427 :=
  composite 76873 (by decide +kernel)
theorem item61089955292286187 : PrimeCert.Good 11 61089955292286187 :=
  composite 179 (by decide +kernel)
theorem item61121123298919951 : PrimeCert.Good 11 61121123298919951 :=
  composite 373 (by decide +kernel)
theorem item61125086421975283 : PrimeCert.Good 11 61125086421975283 :=
  composite 67 (by decide +kernel)
theorem item61135400342329639 : PrimeCert.Good 11 61135400342329639 :=
  composite 16831 (by decide +kernel)
theorem item61195830903658231 : PrimeCert.Good 11 61195830903658231 :=
  composite 11 (by decide +kernel)
theorem item61307472729843727 : PrimeCert.Good 11 61307472729843727 :=
  composite 127 (by decide +kernel)
theorem item61346964054606379 : PrimeCert.Good 11 61346964054606379 :=
  composite 6917 (by decide +kernel)
theorem pr2971 : Nat.Prime 2971 := by norm_num
theorem pr5023 : Nat.Prime 5023 := by norm_num
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr11516051 : Nat.Prime 11516051 := 
  lucas 2 [2, 5, 5, 7, 13, 2531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr13, pr2531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61353257418720187 : PrimeCert.Good 11 61353257418720187 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 17, 2971, 5023, 11516051] ⟨pr3, pr7, pr17, pr2971, pr5023, pr11516051, trivial⟩ (by decide +kernel)⟩
theorem pr2377 : Nat.Prime 2377 := by norm_num
theorem pr137867 : Nat.Prime 137867 := 
  lucas 5 [2, 29, 2377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr2377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72251 : Nat.Prime 72251 := 
  lucas 7 [2, 5, 5, 5, 17, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr17, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95371321 : Nat.Prime 95371321 := 
  lucas 7 [2, 2, 2, 3, 5, 11, 72251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr72251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr445193326429 : Nat.Prime 445193326429 := 
  lucas 2 [2, 2, 3, 389, 95371321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr389, pr95371321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61377468334786951 : PrimeCert.Good 11 61377468334786951 :=
  fun _ => ⟨3, by decide, by decide, success [137867, 445193326429] ⟨pr137867, pr445193326429, trivial⟩ (by decide +kernel)⟩
theorem item61399929173405803 : PrimeCert.Good 11 61399929173405803 :=
  composite 19 (by decide +kernel)
theorem item61406493373333231 : PrimeCert.Good 11 61406493373333231 :=
  composite 4073 (by decide +kernel)
theorem item61419705578789587 : PrimeCert.Good 11 61419705578789587 :=
  composite 46457161 (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr5442893 : Nat.Prime 5442893 := 
  lucas 2 [2, 2, 7, 13, 19, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr19, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr97301 : Nat.Prime 97301 := 
  lucas 2 [2, 2, 5, 5, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr330469733438833 : Nat.Prime 330469733438833 := 
  lucas 10 [2, 2, 2, 2, 3, 13, 97301, 5442893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr97301, pr5442893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61467370419622939 : PrimeCert.Good 11 61467370419622939 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 31, 330469733438833] ⟨pr2, pr3, pr31, pr330469733438833, trivial⟩ (by decide +kernel)⟩
theorem item61479107998951003 : PrimeCert.Good 11 61479107998951003 :=
  composite 3023 (by decide +kernel)
theorem item61490665871805031 : PrimeCert.Good 11 61490665871805031 :=
  composite 37 (by decide +kernel)
theorem item61493979957770203 : PrimeCert.Good 11 61493979957770203 :=
  composite 2459 (by decide +kernel)
theorem item61496316729896479 : PrimeCert.Good 11 61496316729896479 :=
  composite 22229 (by decide +kernel)
theorem item61562347082566423 : PrimeCert.Good 11 61562347082566423 :=
  composite 991 (by decide +kernel)
theorem item61605084190696279 : PrimeCert.Good 11 61605084190696279 :=
  composite 211 (by decide +kernel)
theorem item61686722192769979 : PrimeCert.Good 11 61686722192769979 :=
  composite 89 (by decide +kernel)
theorem item61691104924531387 : PrimeCert.Good 11 61691104924531387 :=
  composite 12473 (by decide +kernel)
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr9059 : Nat.Prime 9059 := by norm_num
theorem pr18119 : Nat.Prime 18119 := 
  lucas 17 [2, 9059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6173 : Nat.Prime 6173 := by norm_num
theorem pr37039 : Nat.Prime 37039 := 
  lucas 3 [2, 3, 6173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr148157 : Nat.Prime 148157 := 
  lucas 2 [2, 2, 37039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr123485007419 : Nat.Prime 123485007419 := 
  lucas 2 [2, 23, 18119, 148157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr18119, pr148157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61693727131569751 : PrimeCert.Good 11 61693727131569751 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 19, 1753, 123485007419] ⟨pr3, pr5, pr19, pr1753, pr123485007419, trivial⟩ (by decide +kernel)⟩
theorem item61740681729621379 : PrimeCert.Good 11 61740681729621379 :=
  composite 17 (by decide +kernel)
theorem item61750994216929207 : PrimeCert.Good 11 61750994216929207 :=
  composite 67 (by decide +kernel)
theorem item61804916194030027 : PrimeCert.Good 11 61804916194030027 :=
  composite 55875427 (by decide +kernel)
theorem item61871710849232731 : PrimeCert.Good 11 61871710849232731 :=
  composite 17 (by decide +kernel)
theorem item61967102288900551 : PrimeCert.Good 11 61967102288900551 :=
  composite 31 (by decide +kernel)
theorem item61980070401663451 : PrimeCert.Good 11 61980070401663451 :=
  composite 263 (by decide +kernel)
theorem item61989095766907339 : PrimeCert.Good 11 61989095766907339 :=
  composite 61 (by decide +kernel)
theorem item62022481455189679 : PrimeCert.Good 11 62022481455189679 :=
  composite 24848189 (by decide +kernel)
theorem item62053433892702799 : PrimeCert.Good 11 62053433892702799 :=
  composite 607 (by decide +kernel)
theorem item62080721723929903 : PrimeCert.Good 11 62080721723929903 :=
  composite 37227413 (by decide +kernel)
theorem item62101927995996823 : PrimeCert.Good 11 62101927995996823 :=
  composite 11 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr4111 : Nat.Prime 4111 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr2951699 : Nat.Prime 2951699 := 
  lucas 2 [2, 359, 4111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr359, pr4111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr47630239 : Nat.Prime 47630239 := 
  lucas 3 [2, 3, 29, 331, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr331, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571562869 : Nat.Prime 571562869 := 
  lucas 2 [2, 2, 3, 47630239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47630239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item62422017307983979 : PrimeCert.Good 11 62422017307983979 :=
  fun _ => ⟨5, by decide, by decide, success [37, 2951699, 571562869] ⟨pr37, pr2951699, pr571562869, trivial⟩ (by decide +kernel)⟩
theorem item62520223586657803 : PrimeCert.Good 11 62520223586657803 :=
  composite 139 (by decide +kernel)
theorem item62566867017027079 : PrimeCert.Good 11 62566867017027079 :=
  composite 7 (by decide +kernel)
theorem item62568738157892551 : PrimeCert.Good 11 62568738157892551 :=
  composite 13 (by decide +kernel)
def entries : List ℕ := [58836782661588331, 58928947804408039, 58976993932867627, 58985660332353031, 59008206741205327, 59027233748921827, 59046331076122651, 59062143748045579, 59107215807061423, 59125807895241823, 59151837968537983, 59181144494067187, 59200836529715323, 59213706877544839, 59228390406191983, 59245802195281027, 59266792669056487, 59305601730823603, 59321950744460083, 59353873320461407, 59412002915077927, 59414730593996131, 59465719119240583, 59485231523720923, 59503810282485703, 59551264733698879, 59675353122439303, 59707584954760723, 59739451006208983, 59815308662679607, 59883373128607387, 60047790420105223, 60174178156746403, 60229674042430687, 60321640040341387, 60359329153695823, 60386786819015731, 60515075825461483, 60594523328601907, 60620642196267931, 60629833040317207, 60662463606742687, 60727451994200923, 60732021709129723, 60798449969803879, 60840552974753851, 60842002946448679, 60866556777337039, 60908243049435751, 60929852781345451, 61043265881524123, 61043510155003279, 61081640264172427, 61089955292286187, 61121123298919951, 61125086421975283, 61135400342329639, 61195830903658231, 61307472729843727, 61346964054606379, 61353257418720187, 61377468334786951, 61399929173405803, 61406493373333231, 61419705578789587, 61467370419622939, 61479107998951003, 61490665871805031, 61493979957770203, 61496316729896479, 61562347082566423, 61605084190696279, 61686722192769979, 61691104924531387, 61693727131569751, 61740681729621379, 61750994216929207, 61804916194030027, 61871710849232731, 61967102288900551, 61980070401663451, 61989095766907339, 62022481455189679, 62053433892702799, 62080721723929903, 62101927995996823, 62422017307983979, 62520223586657803, 62566867017027079, 62568738157892551]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item58836782661588331 (
  cons item58928947804408039 (
  cons item58976993932867627 (
  cons item58985660332353031 (
  cons item59008206741205327 (
  cons item59027233748921827 (
  cons item59046331076122651 (
  cons item59062143748045579 (
  cons item59107215807061423 (
  cons item59125807895241823 (
  cons item59151837968537983 (
  cons item59181144494067187 (
  cons item59200836529715323 (
  cons item59213706877544839 (
  cons item59228390406191983 (
  cons item59245802195281027 (
  cons item59266792669056487 (
  cons item59305601730823603 (
  cons item59321950744460083 (
  cons item59353873320461407 (
  cons item59412002915077927 (
  cons item59414730593996131 (
  cons item59465719119240583 (
  cons item59485231523720923 (
  cons item59503810282485703 (
  cons item59551264733698879 (
  cons item59675353122439303 (
  cons item59707584954760723 (
  cons item59739451006208983 (
  cons item59815308662679607 (
  cons item59883373128607387 (
  cons item60047790420105223 (
  cons item60174178156746403 (
  cons item60229674042430687 (
  cons item60321640040341387 (
  cons item60359329153695823 (
  cons item60386786819015731 (
  cons item60515075825461483 (
  cons item60594523328601907 (
  cons item60620642196267931 (
  cons item60629833040317207 (
  cons item60662463606742687 (
  cons item60727451994200923 (
  cons item60732021709129723 (
  cons item60798449969803879 (
  cons item60840552974753851 (
  cons item60842002946448679 (
  cons item60866556777337039 (
  cons item60908243049435751 (
  cons item60929852781345451 (
  cons item61043265881524123 (
  cons item61043510155003279 (
  cons item61081640264172427 (
  cons item61089955292286187 (
  cons item61121123298919951 (
  cons item61125086421975283 (
  cons item61135400342329639 (
  cons item61195830903658231 (
  cons item61307472729843727 (
  cons item61346964054606379 (
  cons item61353257418720187 (
  cons item61377468334786951 (
  cons item61399929173405803 (
  cons item61406493373333231 (
  cons item61419705578789587 (
  cons item61467370419622939 (
  cons item61479107998951003 (
  cons item61490665871805031 (
  cons item61493979957770203 (
  cons item61496316729896479 (
  cons item61562347082566423 (
  cons item61605084190696279 (
  cons item61686722192769979 (
  cons item61691104924531387 (
  cons item61693727131569751 (
  cons item61740681729621379 (
  cons item61750994216929207 (
  cons item61804916194030027 (
  cons item61871710849232731 (
  cons item61967102288900551 (
  cons item61980070401663451 (
  cons item61989095766907339 (
  cons item62022481455189679 (
  cons item62053433892702799 (
  cons item62080721723929903 (
  cons item62101927995996823 (
  cons item62422017307983979 (
  cons item62520223586657803 (
  cons item62566867017027079 (
  cons item62568738157892551 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b19
