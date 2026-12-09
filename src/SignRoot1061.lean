import TwoPlan

namespace SignRoot1061

/-- The root assumes exactly the four indicated frozen graph statements. -/
theorem main (hpair : Two.Lam) (hpnt : TwoPlan.LamPNT)
    (hshift : TwoPlan.LamShift) (hsign : TwoPlan.SignLamOfSums) : Two.SignLam := by
  intro hchow hmu
  exact hsign (hpair hchow) (hshift (hpnt hmu))

end SignRoot1061
