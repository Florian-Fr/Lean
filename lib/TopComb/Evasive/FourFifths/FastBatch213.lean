module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify39415 : validBlock fastDb fastHints 38048 39415 15 = true := by rfl
theorem verify39430 : validBlock fastDb fastHints 38048 39430 19 = true := by rfl
theorem verify39449 : validBlock fastDb fastHints 38048 39449 23 = true := by rfl
theorem verify39472 : validBlock fastDb fastHints 38048 39472 18 = true := by rfl
theorem verify39490 : validBlock fastDb fastHints 38048 39490 17 = true := by rfl
theorem verify39507 : validBlock fastDb fastHints 38048 39507 17 = true := by rfl
theorem verify39524 : validBlock fastDb fastHints 38048 39524 18 = true := by rfl
theorem verify39542 : validBlock fastDb fastHints 38048 39542 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
