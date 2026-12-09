import OmegaSDPlan
import Remainder1582
namespace OmegaSDPf_Taylor2

theorem main : OmegaSDPlan.Taylor2 := by
  intro R R1 S2 hR hRR G hG hB z r hz hr
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 R1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (by simpa using hw) hRR
  have hG' := hG.deriv Metric.isOpen_ball
  exact OmegaSDExtract1582.second_order_remainder G (Metric.closedBall 0 R)
    (convex_closedBall 0 R)
    (fun w hw => hG.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hw)))
    (fun w hw => hG'.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hw))) S2
    (fun w hw => hB w (by simpa using hw)) r z
    (by simpa using hr) (by simpa using hz)
end OmegaSDPf_Taylor2
