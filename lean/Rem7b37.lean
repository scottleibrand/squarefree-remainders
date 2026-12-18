import Basic
namespace Sieve.Rem7b37
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item117984190587446383 : PrimeCert.Good 11 117984190587446383 :=
  composite 67 (by decide +kernel)
theorem item117990850924341007 : PrimeCert.Good 11 117990850924341007 :=
  composite 115613 (by decide +kernel)
theorem item117996047233462087 : PrimeCert.Good 11 117996047233462087 :=
  composite 19 (by decide +kernel)
theorem item117998426154900103 : PrimeCert.Good 11 117998426154900103 :=
  composite 151 (by decide +kernel)
theorem item118051045642057831 : PrimeCert.Good 11 118051045642057831 :=
  composite 241 (by decide +kernel)
def entries : List ℕ := [117984190587446383, 117990850924341007, 117996047233462087, 117998426154900103, 118051045642057831]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item117984190587446383 (
  cons item117990850924341007 (
  cons item117996047233462087 (
  cons item117998426154900103 (
  cons item118051045642057831 (nil)))))
end Sieve.Rem7b37
