module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46926 : validBlock fastDb fastHints 38048 46926 17 = true := by rfl
theorem verify46943 : validBlock fastDb fastHints 38048 46943 19 = true := by rfl
theorem verify46962 : validBlock fastDb fastHints 38048 46962 17 = true := by rfl
theorem verify46979 : validBlock fastDb fastHints 38048 46979 12 = true := by rfl
theorem verify46991 : validBlock fastDb fastHints 38048 46991 15 = true := by rfl
theorem verify47006 : validBlock fastDb fastHints 38048 47006 17 = true := by rfl
theorem verify47023 : validBlock fastDb fastHints 38048 47023 12 = true := by rfl
theorem verify47035 : validBlock fastDb fastHints 38048 47035 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
