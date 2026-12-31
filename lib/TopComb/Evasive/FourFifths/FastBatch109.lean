module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22874 : validBlock fastDb fastHints 38048 22874 5 = true := by rfl
theorem verify22879 : validBlock fastDb fastHints 38048 22879 5 = true := by rfl
theorem verify22884 : validBlock fastDb fastHints 38048 22884 4 = true := by rfl
theorem verify22888 : validBlock fastDb fastHints 38048 22888 7 = true := by rfl
theorem verify22895 : validBlock fastDb fastHints 38048 22895 4 = true := by rfl
theorem verify22899 : validBlock fastDb fastHints 38048 22899 10 = true := by rfl
theorem verify22909 : validBlock fastDb fastHints 38048 22909 9 = true := by rfl
theorem verify22918 : validBlock fastDb fastHints 38048 22918 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
