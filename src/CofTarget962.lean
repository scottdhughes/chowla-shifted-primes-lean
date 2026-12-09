import CofPlan

namespace CofTarget962

theorem main_of (hRoot : CofPlan.Root)
    (hReduce : CofPlan.Reduce) (hSplit : CofPlan.Split)
    (hTypeI : CofPlan.TypeITerm) (hTypeII : CofPlan.TypeIITerm) : Cof.Main :=
  hRoot hReduce hSplit hTypeI hTypeII

end CofTarget962
