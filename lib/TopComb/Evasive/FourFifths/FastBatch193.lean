module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify35835 : validBlock fastDb fastHints 38048 35835 11 = true := by rfl
theorem verify35846 : validBlock fastDb fastHints 38048 35846 7 = true := by rfl
theorem verify35853 : validBlock fastDb fastHints 38048 35853 11 = true := by rfl
theorem verify35864 : validBlock fastDb fastHints 38048 35864 128 = true := by rfl
theorem verify35992 : validBlock fastDb fastHints 38048 35992 100 = true := by rfl
theorem verify36092 : validBlock fastDb fastHints 38048 36092 15 = true := by rfl
theorem verify36107 : validBlock fastDb fastHints 38048 36107 17 = true := by rfl
theorem verify36124 : validBlock fastDb fastHints 38048 36124 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
