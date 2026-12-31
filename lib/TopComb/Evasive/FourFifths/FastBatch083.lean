module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify20140 : validBlock fastDb fastHints 38048 20140 7 = true := by rfl
theorem verify20147 : validBlock fastDb fastHints 38048 20147 19 = true := by rfl
theorem verify20166 : validBlock fastDb fastHints 38048 20166 14 = true := by rfl
theorem verify20180 : validBlock fastDb fastHints 38048 20180 8 = true := by rfl
theorem verify20188 : validBlock fastDb fastHints 38048 20188 13 = true := by rfl
theorem verify20201 : validBlock fastDb fastHints 38048 20201 8 = true := by rfl
theorem verify20209 : validBlock fastDb fastHints 38048 20209 7 = true := by rfl
theorem verify20216 : validBlock fastDb fastHints 38048 20216 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
