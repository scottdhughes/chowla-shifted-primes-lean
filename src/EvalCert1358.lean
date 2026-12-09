import Mathlib

namespace EvalCert1358

theorem tail_scale (X K A B w : Real) :
    X * (K * A / w * B) = K * (X * B * A / w) := by
  ring

theorem collect (km kt a b : Real) (ha : 0 <= a) (hb : 0 <= b) :
    km * b + kt * a <= max km kt * (a + b) := by
  have h1 := mul_nonneg (sub_nonneg.mpr (le_max_left km kt)) hb
  have h2 := mul_nonneg (sub_nonneg.mpr (le_max_right km kt)) ha
  have hcert : max km kt * (a + b) - (km * b + kt * a) =
      (max km kt - km) * b + (max km kt - kt) * a := by ring
  linarith

end EvalCert1358
