import OmegaSDMeanFull
import OmegaSDPlan

namespace OmegaSDMean3PlanAdapter

theorem convRegroup : OmegaSDPlan.ConvRegroup := by
  intro f b X
  exact OmegaSDMean3.regroup_comm f b X

theorem logPowDiff : OmegaSDPlan.LogPowDiff := by
  intro R hR
  obtain ⟨C, hC, h⟩ := OmegaSDMean3.log_cpow_diff R hR.le
  exact ⟨C, h⟩

theorem meanValue : OmegaSDPlan.MeanValue := by
  intro hMV R hR σ M hσ
  exact OmegaSDMean3.mean_value hMV R hR σ M hσ

end OmegaSDMean3PlanAdapter
