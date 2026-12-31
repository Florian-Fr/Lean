module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify20611 : validBlock fastDb fastHints 38048 20611 19 = true := by rfl
theorem verify20630 : validBlock fastDb fastHints 38048 20630 15 = true := by rfl
theorem verify20645 : validBlock fastDb fastHints 38048 20645 128 = true := by rfl
theorem verify20773 : validBlock fastDb fastHints 38048 20773 128 = true := by rfl
theorem verify20901 : validBlock fastDb fastHints 38048 20901 128 = true := by rfl
theorem verify21029 : validBlock fastDb fastHints 38048 21029 128 = true := by rfl
theorem verify21157 : validBlock fastDb fastHints 38048 21157 58 = true := by rfl
theorem verify21215 : validBlock fastDb fastHints 38048 21215 40 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
