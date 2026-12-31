module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42147 : validBlock fastDb fastHints 38048 42147 54 = true := by rfl
theorem verify42201 : validBlock fastDb fastHints 38048 42201 26 = true := by rfl
theorem verify42227 : validBlock fastDb fastHints 38048 42227 33 = true := by rfl
theorem verify42260 : validBlock fastDb fastHints 38048 42260 30 = true := by rfl
theorem verify42290 : validBlock fastDb fastHints 38048 42290 23 = true := by rfl
theorem verify42313 : validBlock fastDb fastHints 38048 42313 17 = true := by rfl
theorem verify42330 : validBlock fastDb fastHints 38048 42330 27 = true := by rfl
theorem verify42357 : validBlock fastDb fastHints 38048 42357 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
