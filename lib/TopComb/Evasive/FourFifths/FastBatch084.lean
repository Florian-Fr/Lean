module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify20229 : validBlock fastDb fastHints 38048 20229 15 = true := by rfl
theorem verify20244 : validBlock fastDb fastHints 38048 20244 12 = true := by rfl
theorem verify20256 : validBlock fastDb fastHints 38048 20256 14 = true := by rfl
theorem verify20270 : validBlock fastDb fastHints 38048 20270 9 = true := by rfl
theorem verify20279 : validBlock fastDb fastHints 38048 20279 9 = true := by rfl
theorem verify20288 : validBlock fastDb fastHints 38048 20288 6 = true := by rfl
theorem verify20294 : validBlock fastDb fastHints 38048 20294 8 = true := by rfl
theorem verify20302 : validBlock fastDb fastHints 38048 20302 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
