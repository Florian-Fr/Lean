module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify34993 : validBlock fastDb fastHints 38048 34993 128 = true := by rfl
theorem verify35121 : validBlock fastDb fastHints 38048 35121 14 = true := by rfl
theorem verify35135 : validBlock fastDb fastHints 38048 35135 21 = true := by rfl
theorem verify35156 : validBlock fastDb fastHints 38048 35156 12 = true := by rfl
theorem verify35168 : validBlock fastDb fastHints 38048 35168 12 = true := by rfl
theorem verify35180 : validBlock fastDb fastHints 38048 35180 10 = true := by rfl
theorem verify35190 : validBlock fastDb fastHints 38048 35190 17 = true := by rfl
theorem verify35207 : validBlock fastDb fastHints 38048 35207 20 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
