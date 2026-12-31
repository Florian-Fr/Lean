module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify20497 : validBlock fastDb fastHints 38048 20497 22 = true := by rfl
theorem verify20519 : validBlock fastDb fastHints 38048 20519 14 = true := by rfl
theorem verify20533 : validBlock fastDb fastHints 38048 20533 13 = true := by rfl
theorem verify20546 : validBlock fastDb fastHints 38048 20546 13 = true := by rfl
theorem verify20559 : validBlock fastDb fastHints 38048 20559 20 = true := by rfl
theorem verify20579 : validBlock fastDb fastHints 38048 20579 12 = true := by rfl
theorem verify20591 : validBlock fastDb fastHints 38048 20591 10 = true := by rfl
theorem verify20601 : validBlock fastDb fastHints 38048 20601 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
