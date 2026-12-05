import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_171276

def cL_meta_171276 : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [3] }, { op := GateOp.and, inputs := [2, 6] }, { op := GateOp.or, inputs := [7, 1] }, { op := GateOp.and, inputs := [8, 4] }, { op := GateOp.and, inputs := [9, 0] }],
    output := 10 }

theorem cL_meta_171276_fan : FanInTwo cL_meta_171276 := by
  intro g hg
  simp only [cL_meta_171276, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem cL_meta_171276_rep : ∀ x : Fin 6 → Bool,
    cL_meta_171276.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (9847120587538300928 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_171276

theorem PEqualNP.Outside.L_meta_171276 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847120587538300928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_171276.cL_meta_171276, PEqualNP.Outside.L_meta_171276.cL_meta_171276_fan, ?_,
    PEqualNP.Outside.L_meta_171276.cL_meta_171276_rep⟩
  decide
