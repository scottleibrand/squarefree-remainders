import Basic
namespace Sieve.Rem7b34
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr141041 : Nat.Prime 141041 := 
  lucas 3 [2, 2, 2, 2, 5, 41, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr41, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7541 : Nat.Prime 7541 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr11069 : Nat.Prime 11069 := 
  lucas 2 [2, 2, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36260469517546121 : Nat.Prime 36260469517546121 := 
  lucas 15 [2, 2, 2, 5, 7, 11, 7541, 11069, 141041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr7541, pr11069, pr141041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108781408552638427 : PrimeCert.Good 11 108781408552638427 :=
  fun _ => ⟨6, by decide, by decide, success [3, 36260469517546121] ⟨pr3, pr36260469517546121, trivial⟩ (by decide +kernel)⟩
theorem item108785435490729187 : PrimeCert.Good 11 108785435490729187 :=
  composite 43 (by decide +kernel)
theorem item108788184532769407 : PrimeCert.Good 11 108788184532769407 :=
  composite 14771 (by decide +kernel)
theorem item108875069690617339 : PrimeCert.Good 11 108875069690617339 :=
  composite 167 (by decide +kernel)
theorem item108903859674125083 : PrimeCert.Good 11 108903859674125083 :=
  composite 4673 (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr13306411 : Nat.Prime 13306411 := 
  lucas 2 [2, 3, 3, 3, 5, 13, 17, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr13, pr17, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr15443 : Nat.Prime 15443 := 
  lucas 2 [2, 7, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18494181456571 : Nat.Prime 18494181456571 := 
  lucas 3 [2, 3, 3, 5, 15443, 13306411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr15443, pr13306411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108912234597746623 : PrimeCert.Good 11 108912234597746623 :=
  fun _ => ⟨2, by decide, by decide, success [3, 13, 151, 18494181456571] ⟨pr3, pr13, pr151, pr18494181456571, trivial⟩ (by decide +kernel)⟩
theorem item108957142444453783 : PrimeCert.Good 11 108957142444453783 :=
  composite 6095039 (by decide +kernel)
theorem item108966217272996427 : PrimeCert.Good 11 108966217272996427 :=
  composite 41 (by decide +kernel)
theorem item109001984401107331 : PrimeCert.Good 11 109001984401107331 :=
  composite 643 (by decide +kernel)
theorem item109065330599367139 : PrimeCert.Good 11 109065330599367139 :=
  composite 149 (by decide +kernel)
theorem item109160344044711187 : PrimeCert.Good 11 109160344044711187 :=
  composite 53 (by decide +kernel)
theorem item109182413086758223 : PrimeCert.Good 11 109182413086758223 :=
  composite 1039 (by decide +kernel)
theorem item109191277694292631 : PrimeCert.Good 11 109191277694292631 :=
  composite 877 (by decide +kernel)
theorem item109217585885312527 : PrimeCert.Good 11 109217585885312527 :=
  composite 7 (by decide +kernel)
theorem item109313228780707183 : PrimeCert.Good 11 109313228780707183 :=
  composite 2754883 (by decide +kernel)
theorem item109321724942780407 : PrimeCert.Good 11 109321724942780407 :=
  composite 435437 (by decide +kernel)
theorem item109340512914414751 : PrimeCert.Good 11 109340512914414751 :=
  composite 443 (by decide +kernel)
theorem item109450847375297107 : PrimeCert.Good 11 109450847375297107 :=
  composite 1088839 (by decide +kernel)
theorem item109615231808250127 : PrimeCert.Good 11 109615231808250127 :=
  composite 103 (by decide +kernel)
theorem item109695561479848051 : PrimeCert.Good 11 109695561479848051 :=
  composite 19 (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2964547 : Nat.Prime 2964547 := 
  lucas 3 [2, 3, 3, 3, 13, 41, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr41, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17787283 : Nat.Prime 17787283 := 
  lucas 2 [2, 3, 2964547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2964547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41302071127 : Nat.Prime 41302071127 := 
  lucas 3 [2, 3, 3, 3, 43, 17787283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr43, pr17787283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item109773925005545539 : PrimeCert.Good 11 109773925005545539 :=
  fun _ => ⟨1, by decide, by decide, success [11, 17, 61, 233, 41302071127] ⟨pr11, pr17, pr61, pr233, pr41302071127, trivial⟩ (by decide +kernel)⟩
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr670511 : Nat.Prime 670511 := 
  lucas 14 [2, 5, 19, 3529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr3529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1341023 : Nat.Prime 1341023 := 
  lucas 5 [2, 670511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr670511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr6088937 : Nat.Prime 6088937 := 
  lucas 5 [2, 2, 2, 7, 7, 7, 7, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr7, pr7, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item109783864343498227 : PrimeCert.Good 11 109783864343498227 :=
  fun _ => ⟨5, by decide, by decide, success [5, 2689, 1341023, 6088937] ⟨pr5, pr2689, pr1341023, pr6088937, trivial⟩ (by decide +kernel)⟩
theorem item109848132095084287 : PrimeCert.Good 11 109848132095084287 :=
  composite 863363 (by decide +kernel)
theorem item109852529102011627 : PrimeCert.Good 11 109852529102011627 :=
  composite 3391 (by decide +kernel)
theorem item109864933642760479 : PrimeCert.Good 11 109864933642760479 :=
  composite 19 (by decide +kernel)
theorem item109873034656929583 : PrimeCert.Good 11 109873034656929583 :=
  composite 13 (by decide +kernel)
theorem item109974954989933323 : PrimeCert.Good 11 109974954989933323 :=
  composite 34039 (by decide +kernel)
theorem item109981369103266483 : PrimeCert.Good 11 109981369103266483 :=
  composite 11369 (by decide +kernel)
theorem item110001324982879807 : PrimeCert.Good 11 110001324982879807 :=
  composite 29 (by decide +kernel)
theorem item110002763831480683 : PrimeCert.Good 11 110002763831480683 :=
  composite 67 (by decide +kernel)
theorem item110018103865298539 : PrimeCert.Good 11 110018103865298539 :=
  composite 53117549 (by decide +kernel)
theorem item110034868715086039 : PrimeCert.Good 11 110034868715086039 :=
  composite 419 (by decide +kernel)
theorem item110078862329354587 : PrimeCert.Good 11 110078862329354587 :=
  composite 263 (by decide +kernel)
theorem item110112582743670103 : PrimeCert.Good 11 110112582743670103 :=
  composite 11218069 (by decide +kernel)
theorem item110122953587766583 : PrimeCert.Good 11 110122953587766583 :=
  composite 173 (by decide +kernel)
theorem item110138333977172239 : PrimeCert.Good 11 110138333977172239 :=
  composite 23 (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr133981 : Nat.Prime 133981 := 
  lucas 6 [2, 2, 3, 5, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr3224386747 : Nat.Prime 3224386747 := 
  lucas 5 [2, 3, 3, 7, 191, 133981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr191, pr133981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58038961447 : Nat.Prime 58038961447 := 
  lucas 3 [2, 3, 3, 3224386747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3224386747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110152551202991431 : PrimeCert.Good 11 110152551202991431 :=
  fun _ => ⟨1, by decide, by decide, success [11, 47, 3671, 58038961447] ⟨pr11, pr47, pr3671, pr58038961447, trivial⟩ (by decide +kernel)⟩
theorem pr2633 : Nat.Prime 2633 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr101681 : Nat.Prime 101681 := 
  lucas 6 [2, 2, 2, 2, 5, 31, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr31, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr2461438536899 : Nat.Prime 2461438536899 := 
  lucas 2 [2, 11, 577, 1907, 101681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr577, pr1907, pr101681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110176450350138187 : PrimeCert.Good 11 110176450350138187 :=
  fun _ => ⟨11, by decide, by decide, success [17, 2633, 2461438536899] ⟨pr17, pr2633, pr2461438536899, trivial⟩ (by decide +kernel)⟩
theorem item110203495006257979 : PrimeCert.Good 11 110203495006257979 :=
  composite 211 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr68053 : Nat.Prime 68053 := 
  lucas 5 [2, 2, 3, 53, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr53, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr28085200889 : Nat.Prime 28085200889 := 
  lucas 3 [2, 2, 2, 79, 653, 68053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr79, pr653, pr68053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr55103164144219 : Nat.Prime 55103164144219 := 
  lucas 10 [2, 3, 3, 109, 28085200889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr109, pr28085200889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55103164144219001 : Nat.Prime 55103164144219001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 55103164144219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr55103164144219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110206328288438003 : Nat.Prime 110206328288438003 := 
  lucas 2 [2, 55103164144219001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr55103164144219001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110206328288438131 : PrimeCert.Good 11 110206328288438131 :=
  fun _ => ⟨7, by decide, by decide, success [110206328288438003] ⟨pr110206328288438003, trivial⟩ (by decide +kernel)⟩
theorem item110210203615187239 : PrimeCert.Good 11 110210203615187239 :=
  composite 61 (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr349081 : Nat.Prime 349081 := 
  lucas 7 [2, 2, 2, 3, 5, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr217370603 : Nat.Prime 217370603 := 
  lucas 2 [2, 17, 19, 29, 41, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr29, pr41, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110253563667871927 : PrimeCert.Good 11 110253563667871927 :=
  fun _ => ⟨11, by decide, by decide, success [1453, 349081, 217370603] ⟨pr1453, pr349081, pr217370603, trivial⟩ (by decide +kernel)⟩
theorem item110336141075077051 : PrimeCert.Good 11 110336141075077051 :=
  composite 176797 (by decide +kernel)
theorem item110347187746779979 : PrimeCert.Good 11 110347187746779979 :=
  composite 8719 (by decide +kernel)
theorem item110348304278219107 : PrimeCert.Good 11 110348304278219107 :=
  composite 180161 (by decide +kernel)
theorem item110375701560070783 : PrimeCert.Good 11 110375701560070783 :=
  composite 108959 (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr4999 : Nat.Prime 4999 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr13913 : Nat.Prime 13913 := 
  lucas 3 [2, 2, 2, 37, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr523987 : Nat.Prime 523987 := 
  lucas 2 [2, 3, 23, 3797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr3797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110461356099748987 : PrimeCert.Good 11 110461356099748987 :=
  fun _ => ⟨11, by decide, by decide, success [7, 433, 4999, 13913, 523987] ⟨pr7, pr433, pr4999, pr13913, pr523987, trivial⟩ (by decide +kernel)⟩
theorem pr8929 : Nat.Prime 8929 := by norm_num
theorem pr839327 : Nat.Prime 839327 := 
  lucas 5 [2, 47, 8929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr8929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67146161 : Nat.Prime 67146161 := 
  lucas 3 [2, 2, 2, 2, 5, 839327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr839327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr1342063 : Nat.Prime 1342063 := 
  lucas 3 [2, 3, 3, 3, 29, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr29, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110480227759195319 : Nat.Prime 110480227759195319 := 
  lucas 7 [2, 613, 1342063, 67146161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr613, pr1342063, pr67146161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110480227759195351 : PrimeCert.Good 11 110480227759195351 :=
  fun _ => ⟨5, by decide, by decide, success [110480227759195319] ⟨pr110480227759195319, trivial⟩ (by decide +kernel)⟩
theorem item110496532098731227 : PrimeCert.Good 11 110496532098731227 :=
  composite 10723 (by decide +kernel)
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr3780151 : Nat.Prime 3780151 := 
  lucas 11 [2, 3, 5, 5, 11, 29, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr29, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4493 : Nat.Prime 4493 := by norm_num
theorem pr32643667847447 : Nat.Prime 32643667847447 := 
  lucas 5 [2, 31, 31, 4493, 3780151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr31, pr4493, pr3780151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110531459331455543 : Nat.Prime 110531459331455543 := 
  lucas 5 [2, 1693, 32643667847447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1693, pr32643667847447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110531459331455551 : PrimeCert.Good 11 110531459331455551 :=
  fun _ => ⟨3, by decide, by decide, success [110531459331455543] ⟨pr110531459331455543, trivial⟩ (by decide +kernel)⟩
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr4127 : Nat.Prime 4127 := by norm_num
theorem pr7591 : Nat.Prime 7591 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr14369 : Nat.Prime 14369 := 
  lucas 3 [2, 2, 2, 2, 2, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110555289449449639 : PrimeCert.Good 11 110555289449449639 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5, 7, 2339, 4127, 7591, 14369] ⟨pr3, pr5, pr7, pr2339, pr4127, pr7591, pr14369, trivial⟩ (by decide +kernel)⟩
theorem item110610559405487527 : PrimeCert.Good 11 110610559405487527 :=
  composite 757 (by decide +kernel)
theorem item110617055285814151 : PrimeCert.Good 11 110617055285814151 :=
  composite 619 (by decide +kernel)
theorem item110651837102339479 : PrimeCert.Good 11 110651837102339479 :=
  composite 397 (by decide +kernel)
theorem item110667907861237267 : PrimeCert.Good 11 110667907861237267 :=
  composite 647 (by decide +kernel)
theorem item110771253341356687 : PrimeCert.Good 11 110771253341356687 :=
  composite 9479 (by decide +kernel)
theorem item110855586750297307 : PrimeCert.Good 11 110855586750297307 :=
  composite 757 (by decide +kernel)
theorem item110875068478092679 : PrimeCert.Good 11 110875068478092679 :=
  composite 16431973 (by decide +kernel)
theorem item110895911294544511 : PrimeCert.Good 11 110895911294544511 :=
  composite 43 (by decide +kernel)
theorem item110911029810856783 : PrimeCert.Good 11 110911029810856783 :=
  composite 79 (by decide +kernel)
theorem item111020664938210827 : PrimeCert.Good 11 111020664938210827 :=
  composite 61 (by decide +kernel)
theorem item111045135225030379 : PrimeCert.Good 11 111045135225030379 :=
  composite 37 (by decide +kernel)
theorem item111058572766633279 : PrimeCert.Good 11 111058572766633279 :=
  composite 23 (by decide +kernel)
theorem item111101525033118307 : PrimeCert.Good 11 111101525033118307 :=
  composite 53 (by decide +kernel)
theorem item111208182749959507 : PrimeCert.Good 11 111208182749959507 :=
  composite 31879241 (by decide +kernel)
theorem item111256576533632779 : PrimeCert.Good 11 111256576533632779 :=
  composite 776495809 (by decide +kernel)
theorem item111260460751744651 : PrimeCert.Good 11 111260460751744651 :=
  composite 31 (by decide +kernel)
theorem pr5581 : Nat.Prime 5581 := by norm_num
theorem pr27919 : Nat.Prime 27919 := 
  lucas 3 [2, 3, 3, 3, 11, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr86927 : Nat.Prime 86927 := 
  lucas 5 [2, 7, 7, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item111268988643456403 : PrimeCert.Good 11 111268988643456403 :=
  fun _ => ⟨3, by decide, by decide, success [5, 31, 53, 5581, 27919, 86927] ⟨pr5, pr31, pr53, pr5581, pr27919, pr86927, trivial⟩ (by decide +kernel)⟩
theorem item111280960653411427 : PrimeCert.Good 11 111280960653411427 :=
  composite 1847 (by decide +kernel)
theorem item111289548261134779 : PrimeCert.Good 11 111289548261134779 :=
  composite 541 (by decide +kernel)
theorem item111304955684027851 : PrimeCert.Good 11 111304955684027851 :=
  composite 1307 (by decide +kernel)
theorem item111314264293453183 : PrimeCert.Good 11 111314264293453183 :=
  composite 43 (by decide +kernel)
def entries : List ℕ := [108781408552638427, 108785435490729187, 108788184532769407, 108875069690617339, 108903859674125083, 108912234597746623, 108957142444453783, 108966217272996427, 109001984401107331, 109065330599367139, 109160344044711187, 109182413086758223, 109191277694292631, 109217585885312527, 109313228780707183, 109321724942780407, 109340512914414751, 109450847375297107, 109615231808250127, 109695561479848051, 109773925005545539, 109783864343498227, 109848132095084287, 109852529102011627, 109864933642760479, 109873034656929583, 109974954989933323, 109981369103266483, 110001324982879807, 110002763831480683, 110018103865298539, 110034868715086039, 110078862329354587, 110112582743670103, 110122953587766583, 110138333977172239, 110152551202991431, 110176450350138187, 110203495006257979, 110206328288438131, 110210203615187239, 110253563667871927, 110336141075077051, 110347187746779979, 110348304278219107, 110375701560070783, 110461356099748987, 110480227759195351, 110496532098731227, 110531459331455551, 110555289449449639, 110610559405487527, 110617055285814151, 110651837102339479, 110667907861237267, 110771253341356687, 110855586750297307, 110875068478092679, 110895911294544511, 110911029810856783, 111020664938210827, 111045135225030379, 111058572766633279, 111101525033118307, 111208182749959507, 111256576533632779, 111260460751744651, 111268988643456403, 111280960653411427, 111289548261134779, 111304955684027851, 111314264293453183]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item108781408552638427 (
  cons item108785435490729187 (
  cons item108788184532769407 (
  cons item108875069690617339 (
  cons item108903859674125083 (
  cons item108912234597746623 (
  cons item108957142444453783 (
  cons item108966217272996427 (
  cons item109001984401107331 (
  cons item109065330599367139 (
  cons item109160344044711187 (
  cons item109182413086758223 (
  cons item109191277694292631 (
  cons item109217585885312527 (
  cons item109313228780707183 (
  cons item109321724942780407 (
  cons item109340512914414751 (
  cons item109450847375297107 (
  cons item109615231808250127 (
  cons item109695561479848051 (
  cons item109773925005545539 (
  cons item109783864343498227 (
  cons item109848132095084287 (
  cons item109852529102011627 (
  cons item109864933642760479 (
  cons item109873034656929583 (
  cons item109974954989933323 (
  cons item109981369103266483 (
  cons item110001324982879807 (
  cons item110002763831480683 (
  cons item110018103865298539 (
  cons item110034868715086039 (
  cons item110078862329354587 (
  cons item110112582743670103 (
  cons item110122953587766583 (
  cons item110138333977172239 (
  cons item110152551202991431 (
  cons item110176450350138187 (
  cons item110203495006257979 (
  cons item110206328288438131 (
  cons item110210203615187239 (
  cons item110253563667871927 (
  cons item110336141075077051 (
  cons item110347187746779979 (
  cons item110348304278219107 (
  cons item110375701560070783 (
  cons item110461356099748987 (
  cons item110480227759195351 (
  cons item110496532098731227 (
  cons item110531459331455551 (
  cons item110555289449449639 (
  cons item110610559405487527 (
  cons item110617055285814151 (
  cons item110651837102339479 (
  cons item110667907861237267 (
  cons item110771253341356687 (
  cons item110855586750297307 (
  cons item110875068478092679 (
  cons item110895911294544511 (
  cons item110911029810856783 (
  cons item111020664938210827 (
  cons item111045135225030379 (
  cons item111058572766633279 (
  cons item111101525033118307 (
  cons item111208182749959507 (
  cons item111256576533632779 (
  cons item111260460751744651 (
  cons item111268988643456403 (
  cons item111280960653411427 (
  cons item111289548261134779 (
  cons item111304955684027851 (
  cons item111314264293453183 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b34
