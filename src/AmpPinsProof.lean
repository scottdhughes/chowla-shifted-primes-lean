import AmpDefs

namespace Amp

theorem defsPins_proof : DefsPins := by
  unfold DefsPins
  refine ⟨?_, ?_, ?_⟩
  · norm_num [PrimeBands, tiny, Fin.forall_fin_succ]
  · unfold DisjointBands
    decide
  · unfold NoSelectedSquare
    decide +kernel

end Amp
