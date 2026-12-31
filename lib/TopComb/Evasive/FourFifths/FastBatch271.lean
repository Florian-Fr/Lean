module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify47387 : validBlock fastDb fastHints 38048 47387 15 = true := by rfl
theorem verify47402 : validBlock fastDb fastHints 38048 47402 9 = true := by rfl
theorem verify47411 : validBlock fastDb fastHints 38048 47411 12 = true := by rfl
theorem verify47423 : validBlock fastDb fastHints 38048 47423 11 = true := by rfl
theorem verify47434 : validBlock fastDb fastHints 38048 47434 13 = true := by rfl
theorem verify47447 : validBlock fastDb fastHints 38048 47447 10 = true := by rfl
theorem verify47457 : validBlock fastDb fastHints 38048 47457 16 = true := by rfl
theorem verify47473 : validBlock fastDb fastHints 38048 47473 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
