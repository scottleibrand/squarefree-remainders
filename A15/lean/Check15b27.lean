import Extra
namespace Sieve.Check15b27
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr33479 : Nat.Prime 33479 := 
  lucas 17 [2, 19, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr53705565975907 : Nat.Prime 53705565975907 := 
  lucas 5 [2, 3, 3, 13, 19, 31, 103, 113, 33479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr19, pr31, pr103, pr113, pr33479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item601878277891989877 : Extra.Classified 601878277891989877 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 1601, 53705565975907] ⟨pr7, pr1601, pr53705565975907, trivial⟩ (by decide +kernel)⟩
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2887 : Nat.Prime 2887 := by norm_num
theorem pr28871 : Nat.Prime 28871 := 
  lucas 13 [2, 5, 2887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr362630087 : Nat.Prime 362630087 := 
  lucas 5 [2, 7, 7, 13, 19, 71, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr13, pr19, pr71, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item602634500489925929 : Extra.Classified 602634500489925929 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 2741, 28871, 362630087] ⟨pr3, pr7, pr2741, pr28871, pr362630087, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr156707 : Nat.Prime 156707 := 
  lucas 2 [2, 11, 17, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1254672161 : Nat.Prime 1254672161 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 7, 41, 89, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr41, pr89, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2509344323 : Nat.Prime 2509344323 := 
  lucas 2 [2, 1254672161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1254672161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item602824381323745421 : Extra.Classified 602824381323745421 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 73, 156707, 2509344323] ⟨pr3, pr7, pr73, pr156707, pr2509344323, trivial⟩ (by decide +kernel)⟩
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr9851 : Nat.Prime 9851 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr12743389 : Nat.Prime 12743389 := 
  lucas 2 [2, 2, 3, 3, 7, 61, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr61, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item602870512162918799 : Extra.Classified 602870512162918799 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 769, 1249, 9851, 12743389] ⟨pr5, pr769, pr1249, pr9851, pr12743389, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr113093 : Nat.Prime 113093 := 
  lucas 2 [2, 2, 7, 7, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr168944569 : Nat.Prime 168944569 := 
  lucas 7 [2, 2, 2, 3, 13, 13, 23, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr13, pr23, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr355459373177 : Nat.Prime 355459373177 := 
  lucas 3 [2, 2, 2, 263, 168944569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr263, pr168944569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item602999503360597939 : Extra.Classified 602999503360597939 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 113093, 355459373177] ⟨pr3, pr5, pr113093, pr355459373177, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr132331 : Nat.Prime 132331 := 
  lucas 11 [2, 3, 5, 11, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1311664873 : Nat.Prime 1311664873 := 
  lucas 10 [2, 2, 2, 3, 7, 59, 132331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr59, pr132331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr21193 : Nat.Prime 21193 := 
  lucas 11 [2, 2, 2, 3, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211931 : Nat.Prime 211931 := 
  lucas 2 [2, 5, 21193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr21193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr555964896399527 : Nat.Prime 555964896399527 := 
  lucas 5 [2, 211931, 1311664873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr211931, pr1311664873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item603221912593490891 : Extra.Classified 603221912593490891 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 31, 555964896399527] ⟨pr5, pr7, pr31, pr555964896399527, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr4799 : Nat.Prime 4799 := by norm_num
theorem pr4719048661 : Nat.Prime 4719048661 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 5, 607, 4799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr607, pr4799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item604181022301433207 : Extra.Classified 604181022301433207 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 23, 139, 1907, 4719048661] ⟨pr3, pr7, pr23, pr139, pr1907, pr4719048661, trivial⟩ (by decide +kernel)⟩
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr23593 : Nat.Prime 23593 := 
  lucas 5 [2, 2, 2, 3, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr849349 : Nat.Prime 849349 := 
  lucas 2 [2, 2, 3, 3, 23593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr545641 : Nat.Prime 545641 := 
  lucas 13 [2, 2, 2, 3, 5, 4547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr4547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr144593166965209 : Nat.Prime 144593166965209 := 
  lucas 19 [2, 2, 2, 3, 13, 545641, 849349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr545641, pr849349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr578372667860837 : Nat.Prime 578372667860837 := 
  lucas 2 [2, 2, 144593166965209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr144593166965209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item604399437914574667 : Extra.Classified 604399437914574667 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 11, 19, 578372667860837] ⟨pr5, pr11, pr19, pr578372667860837, trivial⟩ (by decide +kernel)⟩
theorem pr4289 : Nat.Prime 4289 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr3746269 : Nat.Prime 3746269 := 
  lucas 2 [2, 2, 3, 3, 19, 5477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr5477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141598268855737 : Nat.Prime 141598268855737 := 
  lucas 5 [2, 2, 2, 3, 7, 11, 113, 181, 3746269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr113, pr181, pr3746269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item607314975122258041 : Extra.Classified 607314975122258041 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [4289, 141598268855737] ⟨pr4289, pr141598268855737, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr16183 : Nat.Prime 16183 := 
  lucas 3 [2, 3, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647321 : Nat.Prime 647321 := 
  lucas 3 [2, 2, 2, 5, 16183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr16183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12946421 : Nat.Prime 12946421 := 
  lucas 2 [2, 2, 5, 647321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr647321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32779 : Nat.Prime 32779 := 
  lucas 3 [2, 3, 3, 3, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr786697 : Nat.Prime 786697 := 
  lucas 5 [2, 2, 2, 3, 32779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr32779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70802731 : Nat.Prime 70802731 := 
  lucas 26 [2, 3, 3, 5, 786697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr786697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item609566905711374671 : Extra.Classified 609566905711374671 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 19, 12946421, 70802731] ⟨pr5, pr7, pr19, pr12946421, pr70802731, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr2267 : Nat.Prime 2267 := by norm_num
theorem pr85230133 : Nat.Prime 85230133 := 
  lucas 5 [2, 2, 3, 13, 241, 2267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr241, pr2267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr47692283 : Nat.Prime 47692283 := 
  lucas 2 [2, 11, 509, 4259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr509, pr4259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1430768491 : Nat.Prime 1430768491 := 
  lucas 2 [2, 3, 5, 47692283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47692283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item609722943900704707 : Extra.Classified 609722943900704707 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 85230133, 1430768491] ⟨pr5, pr85230133, pr1430768491, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr55373 : Nat.Prime 55373 := 
  lucas 2 [2, 2, 109, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr109, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr652741 : Nat.Prime 652741 := 
  lucas 6 [2, 2, 3, 5, 11, 23, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr23, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25169 : Nat.Prime 25169 := 
  lucas 3 [2, 2, 2, 2, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr604057 : Nat.Prime 604057 := 
  lucas 5 [2, 2, 2, 3, 25169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr25169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2416229 : Nat.Prime 2416229 := 
  lucas 2 [2, 2, 604057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr604057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item611329112866926983 : Extra.Classified 611329112866926983 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 55373, 652741, 2416229] ⟨pr7, pr55373, pr652741, pr2416229, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr11149 : Nat.Prime 11149 := 
  lucas 10 [2, 2, 3, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr25031 : Nat.Prime 25031 := 
  lucas 13 [2, 5, 2503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr761671 : Nat.Prime 761671 := 
  lucas 3 [2, 3, 3, 3, 5, 7, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr7, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item611535112647392081 : Extra.Classified 611535112647392081 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 137, 11149, 25031, 761671] ⟨pr3, pr7, pr137, pr11149, pr25031, pr761671, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr43711 : Nat.Prime 43711 := 
  lucas 13 [2, 3, 5, 31, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37504039 : Nat.Prime 37504039 := 
  lucas 3 [2, 3, 11, 13, 43711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr43711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80569926983701 : Nat.Prime 80569926983701 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 7, 11, 31, 37504039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr11, pr31, pr37504039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36095327288698049 : Nat.Prime 36095327288698049 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 80569926983701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr80569926983701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item613620563907870929 : Extra.Classified 613620563907870929 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 36095327288698049] ⟨pr17, pr36095327288698049, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr49663 : Nat.Prime 49663 := 
  lucas 3 [2, 3, 3, 31, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item615226657295516429 : Extra.Classified 615226657295516429 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 199, 859, 2371, 6113, 49663] ⟨pr5, pr199, pr859, pr2371, pr6113, pr49663, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr98101 : Nat.Prime 98101 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr55359649 : Nat.Prime 55359649 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 3, 211, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr211, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item615384424658047349 : Extra.Classified 615384424658047349 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 107, 353, 98101, 55359649] ⟨pr3, pr107, pr353, pr98101, pr55359649, trivial⟩ (by decide +kernel)⟩
theorem pr9473 : Nat.Prime 9473 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2103007 : Nat.Prime 2103007 := 
  lucas 3 [2, 3, 37, 9473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr9473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7529 : Nat.Prime 7529 := by norm_num
theorem pr225871 : Nat.Prime 225871 := 
  lucas 6 [2, 3, 5, 7529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97677913951 : Nat.Prime 97677913951 := 
  lucas 6 [2, 3, 3, 5, 5, 31, 31, 225871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr31, pr31, pr225871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item616252010353051979 : Extra.Classified 616252010353051979 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 2103007, 97677913951] ⟨pr3, pr2103007, pr97677913951, trivial⟩ (by decide +kernel)⟩
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr16613227 : Nat.Prime 16613227 := 
  lucas 2 [2, 3, 3, 7, 79, 1669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr79, pr1669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66452909 : Nat.Prime 66452909 := 
  lucas 2 [2, 2, 16613227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr16613227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr29789 : Nat.Prime 29789 := 
  lucas 2 [2, 2, 11, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr616361537414155763 : Nat.Prime 616361537414155763 := 
  lucas 2 [2, 151, 1031, 29789, 66452909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr1031, pr29789, pr66452909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item616361537414155891 : Extra.Classified 616361537414155891 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [616361537414155763] ⟨pr616361537414155763, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr218425897 : Nat.Prime 218425897 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 13, 43, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr13, pr43, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3467 : Nat.Prime 3467 := by norm_num
theorem pr547787 : Nat.Prime 547787 := 
  lucas 2 [2, 79, 3467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr3467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14358104020792681 : Nat.Prime 14358104020792681 := 
  lucas 13 [2, 2, 2, 3, 5, 547787, 218425897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr547787, pr218425897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item617398472894085299 : Extra.Classified 617398472894085299 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [43, 14358104020792681] ⟨pr43, pr14358104020792681, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr23209 : Nat.Prime 23209 := 
  lucas 31 [2, 2, 2, 3, 967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1893473 : Nat.Prime 1893473 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 79, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr79, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item618898970096284117 : Extra.Classified 618898970096284117 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 103, 383, 23209, 1893473] ⟨pr3, pr7, pr17, pr103, pr383, pr23209, pr1893473, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr52313 : Nat.Prime 52313 := 
  lucas 3 [2, 2, 2, 13, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4937 : Nat.Prime 4937 := by norm_num
theorem pr483827 : Nat.Prime 483827 := 
  lucas 2 [2, 7, 7, 4937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr4937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item619084422468603407 : Extra.Classified 619084422468603407 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 281, 829, 52313, 483827] ⟨pr3, pr5, pr7, pr281, pr829, pr52313, pr483827, trivial⟩ (by decide +kernel)⟩
theorem pr130147 : Nat.Prime 130147 := 
  lucas 14 [2, 3, 109, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr2668231 : Nat.Prime 2668231 := 
  lucas 3 [2, 3, 3, 5, 23, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr23, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16009387 : Nat.Prime 16009387 := 
  lucas 11 [2, 3, 2668231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2668231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr113602610153 : Nat.Prime 113602610153 := 
  lucas 3 [2, 2, 2, 887, 16009387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr887, pr16009387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4771309626427 : Nat.Prime 4771309626427 := 
  lucas 2 [2, 3, 7, 113602610153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr113602610153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item620971633950594833 : Extra.Classified 620971633950594833 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [130147, 4771309626427] ⟨pr130147, pr4771309626427, trivial⟩ (by decide +kernel)⟩
theorem pr5323 : Nat.Prime 5323 := by norm_num
theorem pr2586979 : Nat.Prime 2586979 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 5323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr232828111 : Nat.Prime 232828111 := 
  lucas 6 [2, 3, 3, 5, 2586979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr2586979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5861 : Nat.Prime 5861 := by norm_num
theorem pr2039629 : Nat.Prime 2039629 := 
  lucas 2 [2, 2, 3, 29, 5861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr5861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2667834733 : Nat.Prime 2667834733 := 
  lucas 2 [2, 2, 3, 109, 2039629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr109, pr2039629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item621146921344579379 : Extra.Classified 621146921344579379 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [232828111, 2667834733] ⟨pr232828111, pr2667834733, trivial⟩ (by decide +kernel)⟩
theorem pr2699 : Nat.Prime 2699 := by norm_num
theorem pr35153 : Nat.Prime 35153 := 
  lucas 3 [2, 2, 2, 2, 13, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7369 : Nat.Prime 7369 := by norm_num
theorem pr3610811 : Nat.Prime 3610811 := 
  lucas 2 [2, 5, 7, 7, 7369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr7369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item622479370122692273 : Extra.Classified 622479370122692273 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [23, 79, 2699, 35153, 3610811] ⟨pr23, pr79, pr2699, pr35153, pr3610811, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [601878277891989877, 602634500489925929, 602824381323745421, 602870512162918799, 602999503360597939, 603221912593490891, 604181022301433207, 604399437914574667, 607314975122258041, 609566905711374671, 609722943900704707, 611329112866926983, 611535112647392081, 613620563907870929, 615226657295516429, 615384424658047349, 616252010353051979, 616361537414155891, 617398472894085299, 618898970096284117, 619084422468603407, 620971633950594833, 621146921344579379, 622479370122692273]
theorem checked : Safe Extra.Classified entries :=
  cons item601878277891989877 (
  cons item602634500489925929 (
  cons item602824381323745421 (
  cons item602870512162918799 (
  cons item602999503360597939 (
  cons item603221912593490891 (
  cons item604181022301433207 (
  cons item604399437914574667 (
  cons item607314975122258041 (
  cons item609566905711374671 (
  cons item609722943900704707 (
  cons item611329112866926983 (
  cons item611535112647392081 (
  cons item613620563907870929 (
  cons item615226657295516429 (
  cons item615384424658047349 (
  cons item616252010353051979 (
  cons item616361537414155891 (
  cons item617398472894085299 (
  cons item618898970096284117 (
  cons item619084422468603407 (
  cons item620971633950594833 (
  cons item621146921344579379 (
  cons item622479370122692273 (nil))))))))))))))))))))))))
end Sieve.Check15b27
