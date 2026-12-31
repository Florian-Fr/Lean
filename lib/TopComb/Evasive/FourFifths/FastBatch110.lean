module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22925 : validBlock fastDb fastHints 38048 22925 9 = true := by rfl
theorem verify22934 : validBlock fastDb fastHints 38048 22934 11 = true := by rfl
theorem verify22945 : validBlock fastDb fastHints 38048 22945 10 = true := by rfl
theorem verify22955 : validBlock fastDb fastHints 38048 22955 6 = true := by rfl
theorem verify22961 : validBlock fastDb fastHints 38048 22961 9 = true := by rfl
theorem verify22970 : validBlock fastDb fastHints 38048 22970 10 = true := by rfl
theorem verify22980 : validBlock fastDb fastHints 38048 22980 8 = true := by rfl
theorem verify22988 : validBlock fastDb fastHints 38048 22988 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
