module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22076 : validBlock fastDb fastHints 38048 22076 10 = true := by rfl
theorem verify22086 : validBlock fastDb fastHints 38048 22086 15 = true := by rfl
theorem verify22101 : validBlock fastDb fastHints 38048 22101 10 = true := by rfl
theorem verify22111 : validBlock fastDb fastHints 38048 22111 24 = true := by rfl
theorem verify22135 : validBlock fastDb fastHints 38048 22135 17 = true := by rfl
theorem verify22152 : validBlock fastDb fastHints 38048 22152 11 = true := by rfl
theorem verify22163 : validBlock fastDb fastHints 38048 22163 23 = true := by rfl
theorem verify22186 : validBlock fastDb fastHints 38048 22186 19 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
