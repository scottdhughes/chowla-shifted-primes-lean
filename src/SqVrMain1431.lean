import SqVrAsymptotic1431

namespace SqVrMain1431

theorem main : SqPlan.VrClosed := by
  refine ⟨SqVrExact1431.vr_i, SqVrExact1431.gr_factor, ?_, SqVrExact1431.gr_pins⟩
  intro hPB B ν _hν
  obtain ⟨C, hC1, hC⟩ := SqVrTail1431.cz_log hPB
  obtain ⟨x0, hx0⟩ := SqVrAsymptotic1431.analytic_bound C B hC1
  refine ⟨x0, ?_⟩
  intro x hx y hylo hyhi w hw3 hwhi r N hr1 hrhi
  obtain ⟨hy1, hbound⟩ := hx0 x hx y hylo hyhi w hw3 hwhi r hr1 hrhi
  exact (SqVrError1431.pre_error C y hy1 ν w (by linarith) (hC w hw3) r N hr1).trans hbound

end SqVrMain1431
