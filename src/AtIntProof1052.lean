import TwoPins

namespace PinsAtInt1052

theorem main : TwoPins.AtIntPin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h m hm
    simp [Mob.atInt, not_lt.mpr hm]
  · intro h m hm
    simp [Mob.atInt, hm]
  · intro h n hn
    have hp : (0 : ℤ) < (n : ℤ) := by omega
    rw [Mob.atInt, if_pos hp]
    simp
  · intro h
    norm_num [Mob.atInt]

end PinsAtInt1052
