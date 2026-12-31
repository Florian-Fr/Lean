module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify35711 : validBlock fastDb fastHints 38048 35711 20 = true := by rfl
theorem verify35731 : validBlock fastDb fastHints 38048 35731 17 = true := by rfl
theorem verify35748 : validBlock fastDb fastHints 38048 35748 37 = true := by rfl
theorem verify35785 : validBlock fastDb fastHints 38048 35785 10 = true := by rfl
theorem verify35795 : validBlock fastDb fastHints 38048 35795 9 = true := by rfl
theorem verify35804 : validBlock fastDb fastHints 38048 35804 12 = true := by rfl
theorem verify35816 : validBlock fastDb fastHints 38048 35816 11 = true := by rfl
theorem verify35827 : validBlock fastDb fastHints 38048 35827 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
