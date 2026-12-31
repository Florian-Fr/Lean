module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40368 : validBlock fastDb fastHints 38048 40368 22 = true := by rfl
theorem verify40390 : validBlock fastDb fastHints 38048 40390 11 = true := by rfl
theorem verify40401 : validBlock fastDb fastHints 38048 40401 10 = true := by rfl
theorem verify40411 : validBlock fastDb fastHints 38048 40411 6 = true := by rfl
theorem verify40417 : validBlock fastDb fastHints 38048 40417 7 = true := by rfl
theorem verify40424 : validBlock fastDb fastHints 38048 40424 11 = true := by rfl
theorem verify40435 : validBlock fastDb fastHints 38048 40435 9 = true := by rfl
theorem verify40444 : validBlock fastDb fastHints 38048 40444 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
