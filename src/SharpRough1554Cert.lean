import Mathlib

namespace SharpRough1554Cert

theorem budget_identity (a m e r : Real) :
    r-a/4 = (m-a)/2 + (a/4-e) + (r-m/2+e) := by
  ring

theorem budget (a m e r : Real) (hm : a <= m) (he : e <= a/4)
    (hr : m/2-e <= r) : a/4 <= r := by
  have h1 : 0 <= m-a := sub_nonneg.mpr hm
  have h2 : 0 <= a/4-e := sub_nonneg.mpr he
  have h3 : 0 <= r-m/2+e := by linarith
  have hid := budget_identity a m e r
  linarith

end SharpRough1554Cert
