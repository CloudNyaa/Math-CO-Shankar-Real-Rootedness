import ShankarWords

/-!
# Optional finite enumeration diagnostics

This module is not imported by the proof of the conjecture or its
strengthenings. Native computation is used only for the finite table check.
-/

namespace Shankar

def smallTable : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1,2,1]
  | 3 => [1,6,10,4]
  | 4 => [1,12,43,50,15]
  | 5 => [1,20,125,288,238,56]
  | _ => []

-- Finite enumerator check; no claim of an all-k formula.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem smallTables :
    ∀ k : Fin 6, ∀ d : Fin 16, 0 < k.val →
      descCount k.val d.val = ((smallTable k.val)[d.val]?).getD 0 := by
  native_decide

#print axioms Shankar.smallTables

end Shankar
