module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22831 : validBlock fastDb fastHints 38048 22831 4 = true := by rfl
theorem verify22835 : validBlock fastDb fastHints 38048 22835 5 = true := by rfl
theorem verify22840 : validBlock fastDb fastHints 38048 22840 5 = true := by rfl
theorem verify22845 : validBlock fastDb fastHints 38048 22845 8 = true := by rfl
theorem verify22853 : validBlock fastDb fastHints 38048 22853 9 = true := by rfl
theorem verify22862 : validBlock fastDb fastHints 38048 22862 3 = true := by rfl
theorem verify22865 : validBlock fastDb fastHints 38048 22865 3 = true := by rfl
theorem verify22868 : validBlock fastDb fastHints 38048 22868 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
