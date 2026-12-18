import Extra
namespace Sieve.Check15b89
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr27647 : Nat.Prime 27647 := 
  lucas 5 [2, 23, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr20731 : Nat.Prime 20731 := 
  lucas 2 [2, 3, 5, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54903257841727 : Nat.Prime 54903257841727 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 3, 3, 7, 67, 1291, 20731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr3, pr7, pr67, pr1291, pr20731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1517910369550228417 : Extra.Classified 1517910369550228417 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [27647, 54903257841727] ⟨pr27647, pr54903257841727, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr518123 : Nat.Prime 518123 := 
  lucas 2 [2, 11, 11, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr482890637 : Nat.Prime 482890637 := 
  lucas 2 [2, 2, 233, 518123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr233, pr518123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7643 : Nat.Prime 7643 := by norm_num
theorem pr15287 : Nat.Prime 15287 := 
  lucas 5 [2, 7643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48971850779311247 : Nat.Prime 48971850779311247 := 
  lucas 5 [2, 31, 107, 15287, 482890637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr107, pr15287, pr482890637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1518127374158648689 : Extra.Classified 1518127374158648689 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [31, 48971850779311247] ⟨pr31, pr48971850779311247, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr25073 : Nat.Prime 25073 := 
  lucas 3 [2, 2, 2, 2, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50147 : Nat.Prime 50147 := 
  lucas 2 [2, 25073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr60703 : Nat.Prime 60703 := 
  lucas 3 [2, 3, 67, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr242813 : Nat.Prime 242813 := 
  lucas 2 [2, 2, 60703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr60703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr10223 : Nat.Prime 10223 := 
  lucas 5 [2, 19, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr674719 : Nat.Prime 674719 := 
  lucas 3 [2, 3, 11, 10223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr10223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1519887908718713857 : Extra.Classified 1519887908718713857 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 37, 50147, 242813, 674719] ⟨pr5, pr37, pr50147, pr242813, pr674719, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr7309 : Nat.Prime 7309 := by norm_num
theorem pr10027949 : Nat.Prime 10027949 := 
  lucas 2 [2, 2, 7, 7, 7, 7309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr7, pr7309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1022850799 : Nat.Prime 1022850799 := 
  lucas 6 [2, 3, 17, 10027949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr10027949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2197083516253 : Nat.Prime 2197083516253 := 
  lucas 2 [2, 2, 3, 179, 1022850799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr179, pr1022850799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1520528997842664959 : Extra.Classified 1520528997842664959 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 349, 661, 2197083516253] ⟨pr3, pr349, pr661, pr2197083516253, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr26399 : Nat.Prime 26399 := 
  lucas 7 [2, 67, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11984301233 : Nat.Prime 11984301233 := 
  lucas 3 [2, 2, 2, 2, 17, 1669, 26399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr1669, pr26399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1520762274138713383 : Extra.Classified 1520762274138713383 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 29, 37, 79, 499, 11984301233] ⟨pr3, pr29, pr37, pr79, pr499, pr11984301233, trivial⟩ (by decide +kernel)⟩
theorem pr5741 : Nat.Prime 5741 := by norm_num
theorem pr11483 : Nat.Prime 11483 := 
  lucas 2 [2, 5741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr90469 : Nat.Prime 90469 := 
  lucas 2 [2, 2, 3, 3, 7, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr2609 : Nat.Prime 2609 := by norm_num
theorem pr132494168677657 : Nat.Prime 132494168677657 := 
  lucas 5 [2, 2, 2, 3, 19, 1231, 2609, 90469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr1231, pr2609, pr90469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1521430538925535333 : Extra.Classified 1521430538925535333 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11483, 132494168677657] ⟨pr11483, pr132494168677657, trivial⟩ (by decide +kernel)⟩
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr17509 : Nat.Prime 17509 := 
  lucas 2 [2, 2, 3, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr118061 : Nat.Prime 118061 := 
  lucas 2 [2, 2, 5, 5903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2361221 : Nat.Prime 2361221 := 
  lucas 2 [2, 2, 5, 118061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr118061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr14621 : Nat.Prime 14621 := 
  lucas 2 [2, 2, 5, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr507755156939241961 : Nat.Prime 507755156939241961 := 
  lucas 23 [2, 2, 2, 3, 5, 7, 14621, 17509, 2361221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr14621, pr17509, pr2361221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1523265470817725891 : Extra.Classified 1523265470817725891 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 507755156939241961] ⟨pr3, pr507755156939241961, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr23227 : Nat.Prime 23227 := 
  lucas 3 [2, 3, 7, 7, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1749533 : Nat.Prime 1749533 := 
  lucas 2 [2, 2, 277, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr277, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76979453 : Nat.Prime 76979453 := 
  lucas 2 [2, 2, 11, 1749533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1749533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1523901379630177487 : Extra.Classified 1523901379630177487 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 53, 1237, 23227, 76979453] ⟨pr13, pr53, pr1237, pr23227, pr76979453, trivial⟩ (by decide +kernel)⟩
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr20431 : Nat.Prime 20431 := 
  lucas 3 [2, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr858103 : Nat.Prime 858103 := 
  lucas 3 [2, 3, 7, 20431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr20431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136457255267 : Nat.Prime 136457255267 := 
  lucas 2 [2, 23, 3457, 858103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr3457, pr858103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1524601570669077359 : Extra.Classified 1524601570669077359 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 19, 31, 6323, 136457255267] ⟨pr3, pr19, pr31, pr6323, pr136457255267, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr56377 : Nat.Prime 56377 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 3, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr10427 : Nat.Prime 10427 := 
  lucas 2 [2, 13, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1761891899 : Nat.Prime 1761891899 := 
  lucas 2 [2, 13, 67, 97, 10427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr67, pr97, pr10427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1525214907603268177 : Extra.Classified 1525214907603268177 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 37, 83, 56377, 1761891899] ⟨pr5, pr37, pr83, pr56377, pr1761891899, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr11069 : Nat.Prime 11069 := 
  lucas 2 [2, 2, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4929379909 : Nat.Prime 4929379909 := 
  lucas 2 [2, 2, 3, 17, 37, 59, 11069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr37, pr59, pr11069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1525348260552522683 : Extra.Classified 1525348260552522683 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [59, 1567, 3347, 4929379909] ⟨pr59, pr1567, pr3347, pr4929379909, trivial⟩ (by decide +kernel)⟩
theorem pr6971 : Nat.Prime 6971 := by norm_num
theorem pr4029239 : Nat.Prime 4029239 := 
  lucas 7 [2, 17, 17, 6971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr6971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr24851 : Nat.Prime 24851 := 
  lucas 2 [2, 5, 5, 7, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1043743 : Nat.Prime 1043743 := 
  lucas 3 [2, 3, 7, 24851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr24851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr126226103449 : Nat.Prime 126226103449 := 
  lucas 7 [2, 2, 2, 3, 5039, 1043743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5039, pr1043743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1525785416504237981 : Extra.Classified 1525785416504237981 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 4029239, 126226103449] ⟨pr3, pr4029239, pr126226103449, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr365969 : Nat.Prime 365969 := 
  lucas 3 [2, 2, 2, 2, 89, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr89, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr158830547 : Nat.Prime 158830547 := 
  lucas 5 [2, 7, 31, 365969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31, pr365969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3617 : Nat.Prime 3617 := by norm_num
theorem pr195319 : Nat.Prime 195319 := 
  lucas 3 [2, 3, 3, 3, 3617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1922720237 : Nat.Prime 1922720237 := 
  lucas 2 [2, 2, 23, 107, 195319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr107, pr195319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1526933534853398323 : Extra.Classified 1526933534853398323 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 158830547, 1922720237] ⟨pr5, pr158830547, pr1922720237, trivial⟩ (by decide +kernel)⟩
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr15263 : Nat.Prime 15263 := 
  lucas 5 [2, 13, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr946307 : Nat.Prime 946307 := 
  lucas 2 [2, 31, 15263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr15263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7233570709 : Nat.Prime 7233570709 := 
  lucas 6 [2, 2, 3, 7, 7, 13, 946307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr13, pr946307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr29952104103321973 : Nat.Prime 29952104103321973 := 
  lucas 17 [2, 2, 3, 11, 13, 19, 127, 7233570709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr19, pr127, pr7233570709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1527557309269422671 : Extra.Classified 1527557309269422671 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 29952104103321973] ⟨pr3, pr17, pr29952104103321973, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr68473 : Nat.Prime 68473 := 
  lucas 10 [2, 2, 2, 3, 3, 3, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15042833371 : Nat.Prime 15042833371 := 
  lucas 2 [2, 3, 3, 5, 2441, 68473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr2441, pr68473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74191254185773 : Nat.Prime 74191254185773 := 
  lucas 2 [2, 2, 3, 3, 137, 15042833371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr137, pr15042833371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr445147525114639 : Nat.Prime 445147525114639 := 
  lucas 3 [2, 3, 74191254185773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr74191254185773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1529081748768785989 : Extra.Classified 1529081748768785989 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 229, 445147525114639] ⟨pr3, pr5, pr229, pr445147525114639, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr1172491 : Nat.Prime 1172491 := 
  lucas 2 [2, 3, 5, 11, 11, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr11, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3613 : Nat.Prime 3613 := by norm_num
theorem pr30348208318213 : Nat.Prime 30348208318213 := 
  lucas 5 [2, 2, 3, 3, 199, 3613, 1172491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr199, pr3613, pr1172491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7283569996371121 : Nat.Prime 7283569996371121 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 30348208318213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr30348208318213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43701419978226727 : Nat.Prime 43701419978226727 := 
  lucas 5 [2, 3, 7283569996371121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7283569996371121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1529549699237943637 : Extra.Classified 1529549699237943637 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 43701419978226727] ⟨pr5, pr7, pr43701419978226727, trivial⟩ (by decide +kernel)⟩
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr47797 : Nat.Prime 47797 := 
  lucas 5 [2, 2, 3, 7, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42719 : Nat.Prime 42719 := 
  lucas 19 [2, 13, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9569057 : Nat.Prime 9569057 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 42719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr42719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1524293365759 : Nat.Prime 1524293365759 := 
  lucas 3 [2, 3, 139, 191, 9569057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr191, pr9569057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1529989650066841391 : Extra.Classified 1529989650066841391 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 47797, 1524293365759] ⟨pr3, pr7, pr47797, pr1524293365759, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr25087 : Nat.Prime 25087 := 
  lucas 3 [2, 3, 37, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr67931 : Nat.Prime 67931 := 
  lucas 6 [2, 5, 6793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4639 : Nat.Prime 4639 := by norm_num
theorem pr374376707893 : Nat.Prime 374376707893 := 
  lucas 2 [2, 2, 3, 3, 3, 11, 4639, 67931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr11, pr4639, pr67931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1530894120758606657 : Extra.Classified 1530894120758606657 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [163, 25087, 374376707893] ⟨pr163, pr25087, pr374376707893, trivial⟩ (by decide +kernel)⟩
theorem pr12007 : Nat.Prime 12007 := 
  lucas 13 [2, 3, 3, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr840491 : Nat.Prime 840491 := 
  lucas 2 [2, 5, 7, 12007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr12007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1322359 : Nat.Prime 1322359 := 
  lucas 3 [2, 3, 61, 3613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr3613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1377923 : Nat.Prime 1377923 := 
  lucas 6 [2, 7, 13, 67, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr67, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1531466114960139383 : Extra.Classified 1531466114960139383 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [840491, 1322359, 1377923] ⟨pr840491, pr1322359, pr1377923, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr2903 : Nat.Prime 2903 := by norm_num
theorem pr58061 : Nat.Prime 58061 := 
  lucas 3 [2, 2, 5, 2903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113761 : Nat.Prime 113761 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16836629 : Nat.Prime 16836629 := 
  lucas 2 [2, 2, 37, 113761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr113761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1535267140142391499 : Extra.Classified 1535267140142391499 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [541, 2903, 58061, 16836629] ⟨pr541, pr2903, pr58061, pr16836629, trivial⟩ (by decide +kernel)⟩
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr91019 : Nat.Prime 91019 := 
  lucas 2 [2, 17, 2677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr2677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr234791 : Nat.Prime 234791 := 
  lucas 13 [2, 5, 53, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr469583 : Nat.Prime 469583 := 
  lucas 5 [2, 234791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr234791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr939167 : Nat.Prime 939167 := 
  lucas 5 [2, 469583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr469583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6908512453 : Nat.Prime 6908512453 := 
  lucas 2 [2, 2, 3, 613, 939167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr613, pr939167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1536172801386319903 : Extra.Classified 1536172801386319903 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 349, 91019, 6908512453] ⟨pr7, pr349, pr91019, pr6908512453, trivial⟩ (by decide +kernel)⟩
theorem pr6977 : Nat.Prime 6977 := by norm_num
theorem pr25382327 : Nat.Prime 25382327 := 
  lucas 5 [2, 17, 107, 6977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr107, pr6977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr7349 : Nat.Prime 7349 := by norm_num
theorem pr59232941 : Nat.Prime 59232941 := 
  lucas 2 [2, 2, 5, 13, 31, 7349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr31, pr7349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8648009387 : Nat.Prime 8648009387 := 
  lucas 2 [2, 73, 59232941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr59232941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1536546215119324907 : Extra.Classified 1536546215119324907 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 25382327, 8648009387] ⟨pr7, pr25382327, pr8648009387, trivial⟩ (by decide +kernel)⟩
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr17209 : Nat.Prime 17209 := 
  lucas 14 [2, 2, 2, 3, 3, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr8231 : Nat.Prime 8231 := by norm_num
theorem pr267688583 : Nat.Prime 267688583 := 
  lucas 5 [2, 7, 23, 101, 8231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr101, pr8231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3747640163 : Nat.Prime 3747640163 := 
  lucas 2 [2, 7, 267688583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr267688583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7495280327 : Nat.Prime 7495280327 := 
  lucas 5 [2, 3747640163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3747640163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1537129488598886533 : Extra.Classified 1537129488598886533 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [17, 701, 17209, 7495280327] ⟨pr17, pr701, pr17209, pr7495280327, trivial⟩ (by decide +kernel)⟩
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr25931 : Nat.Prime 25931 := 
  lucas 2 [2, 5, 2593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr148806989 : Nat.Prime 148806989 := 
  lucas 2 [2, 2, 11, 113, 173, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr113, pr173, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr307477768906684157 : Nat.Prime 307477768906684157 := 
  lucas 2 [2, 2, 11, 1811, 25931, 148806989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1811, pr25931, pr148806989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1537388844533421041 : Extra.Classified 1537388844533421041 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 307477768906684157] ⟨pr5, pr307477768906684157, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1517910369550228417, 1518127374158648689, 1519887908718713857, 1520528997842664959, 1520762274138713383, 1521430538925535333, 1523265470817725891, 1523901379630177487, 1524601570669077359, 1525214907603268177, 1525348260552522683, 1525785416504237981, 1526933534853398323, 1527557309269422671, 1529081748768785989, 1529549699237943637, 1529989650066841391, 1530894120758606657, 1531466114960139383, 1535267140142391499, 1536172801386319903, 1536546215119324907, 1537129488598886533, 1537388844533421041]
theorem checked : Safe Extra.Classified entries :=
  cons item1517910369550228417 (
  cons item1518127374158648689 (
  cons item1519887908718713857 (
  cons item1520528997842664959 (
  cons item1520762274138713383 (
  cons item1521430538925535333 (
  cons item1523265470817725891 (
  cons item1523901379630177487 (
  cons item1524601570669077359 (
  cons item1525214907603268177 (
  cons item1525348260552522683 (
  cons item1525785416504237981 (
  cons item1526933534853398323 (
  cons item1527557309269422671 (
  cons item1529081748768785989 (
  cons item1529549699237943637 (
  cons item1529989650066841391 (
  cons item1530894120758606657 (
  cons item1531466114960139383 (
  cons item1535267140142391499 (
  cons item1536172801386319903 (
  cons item1536546215119324907 (
  cons item1537129488598886533 (
  cons item1537388844533421041 (nil))))))))))))))))))))))))
end Sieve.Check15b89
