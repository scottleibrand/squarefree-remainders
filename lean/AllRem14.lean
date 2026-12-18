import Rem14b0
import Rem14b1
import Rem14b2
import Rem14b3
import Rem14b4
import Rem14b5
import Rem14b6
import Rem14b7
import Rem14b8
import Rem14b9
import Rem14b10
import Rem14b11
import Rem14b12
import Rem14b13
import Rem14b14
import Rem14b15
import Rem14b16
import Rem14b17
namespace Sieve.Residual14
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def entries : List ℕ := Rem14b0.entries ++ Rem14b1.entries ++ Rem14b2.entries ++ Rem14b3.entries ++ Rem14b4.entries ++ Rem14b5.entries ++ Rem14b6.entries ++ Rem14b7.entries ++ Rem14b8.entries ++ Rem14b9.entries ++ Rem14b10.entries ++ Rem14b11.entries ++ Rem14b12.entries ++ Rem14b13.entries ++ Rem14b14.entries ++ Rem14b15.entries ++ Rem14b16.entries ++ Rem14b17.entries
theorem checked : Safe (Certify.Good 14) entries :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Rem14b0.checked) Rem14b1.checked) Rem14b2.checked) Rem14b3.checked) Rem14b4.checked) Rem14b5.checked) Rem14b6.checked) Rem14b7.checked) Rem14b8.checked) Rem14b9.checked) Rem14b10.checked) Rem14b11.checked) Rem14b12.checked) Rem14b13.checked) Rem14b14.checked) Rem14b15.checked) Rem14b16.checked) Rem14b17.checked
end Sieve.Residual14
#print axioms Sieve.Residual14.checked
