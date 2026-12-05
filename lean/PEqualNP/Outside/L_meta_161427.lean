import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161427

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_161427

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_161427 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (869138652133838079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_161427.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_161427.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
