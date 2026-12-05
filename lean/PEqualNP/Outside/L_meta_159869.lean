import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159869

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_159869

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_159869 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919338167972134911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_159869.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_159869.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
