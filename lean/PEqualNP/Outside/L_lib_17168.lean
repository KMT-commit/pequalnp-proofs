import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17168

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17168

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_lib_17168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872295447290989578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_17168.witness, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_lib_17168.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
