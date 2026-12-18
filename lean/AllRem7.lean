import Rem7b0
import Rem7b1
import Rem7b2
import Rem7b3
import Rem7b4
import Rem7b5
import Rem7b6
import Rem7b7
import Rem7b8
import Rem7b9
import Rem7b10
import Rem7b11
import Rem7b12
import Rem7b13
import Rem7b14
import Rem7b15
import Rem7b16
import Rem7b17
import Rem7b18
import Rem7b19
import Rem7b20
import Rem7b21
import Rem7b22
import Rem7b23
import Rem7b24
import Rem7b25
import Rem7b26
import Rem7b27
import Rem7b28
import Rem7b29
import Rem7b30
import Rem7b31
import Rem7b32
import Rem7b33
import Rem7b34
import Rem7b35
import Rem7b36
import Rem7b37
namespace Sieve.Residual7
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def entries : List ℕ := Rem7b0.entries ++ Rem7b1.entries ++ Rem7b2.entries ++ Rem7b3.entries ++ Rem7b4.entries ++ Rem7b5.entries ++ Rem7b6.entries ++ Rem7b7.entries ++ Rem7b8.entries ++ Rem7b9.entries ++ Rem7b10.entries ++ Rem7b11.entries ++ Rem7b12.entries ++ Rem7b13.entries ++ Rem7b14.entries ++ Rem7b15.entries ++ Rem7b16.entries ++ Rem7b17.entries ++ Rem7b18.entries ++ Rem7b19.entries ++ Rem7b20.entries ++ Rem7b21.entries ++ Rem7b22.entries ++ Rem7b23.entries ++ Rem7b24.entries ++ Rem7b25.entries ++ Rem7b26.entries ++ Rem7b27.entries ++ Rem7b28.entries ++ Rem7b29.entries ++ Rem7b30.entries ++ Rem7b31.entries ++ Rem7b32.entries ++ Rem7b33.entries ++ Rem7b34.entries ++ Rem7b35.entries ++ Rem7b36.entries ++ Rem7b37.entries
theorem checked : Safe (PrimeCert.Good 11) entries :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Rem7b0.checked) Rem7b1.checked) Rem7b2.checked) Rem7b3.checked) Rem7b4.checked) Rem7b5.checked) Rem7b6.checked) Rem7b7.checked) Rem7b8.checked) Rem7b9.checked) Rem7b10.checked) Rem7b11.checked) Rem7b12.checked) Rem7b13.checked) Rem7b14.checked) Rem7b15.checked) Rem7b16.checked) Rem7b17.checked) Rem7b18.checked) Rem7b19.checked) Rem7b20.checked) Rem7b21.checked) Rem7b22.checked) Rem7b23.checked) Rem7b24.checked) Rem7b25.checked) Rem7b26.checked) Rem7b27.checked) Rem7b28.checked) Rem7b29.checked) Rem7b30.checked) Rem7b31.checked) Rem7b32.checked) Rem7b33.checked) Rem7b34.checked) Rem7b35.checked) Rem7b36.checked) Rem7b37.checked
end Sieve.Residual7
#print axioms Sieve.Residual7.checked
