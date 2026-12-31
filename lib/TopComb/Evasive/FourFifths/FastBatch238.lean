module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42968 : validBlock fastDb fastHints 38048 42968 21 = true := by rfl
theorem verify42989 : validBlock fastDb fastHints 38048 42989 23 = true := by rfl
theorem verify43012 : validBlock fastDb fastHints 38048 43012 19 = true := by rfl
theorem verify43031 : validBlock fastDb fastHints 38048 43031 17 = true := by rfl
theorem verify43048 : validBlock fastDb fastHints 38048 43048 12 = true := by rfl
theorem verify43060 : validBlock fastDb fastHints 38048 43060 12 = true := by rfl
theorem verify43072 : validBlock fastDb fastHints 38048 43072 7 = true := by rfl
theorem verify43079 : validBlock fastDb fastHints 38048 43079 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
