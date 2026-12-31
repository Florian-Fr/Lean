module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify13534 : validBlock fastDb fastHints 38048 13534 128 = true := by rfl
theorem verify13662 : validBlock fastDb fastHints 38048 13662 128 = true := by rfl
theorem verify13790 : validBlock fastDb fastHints 38048 13790 128 = true := by rfl
theorem verify13918 : validBlock fastDb fastHints 38048 13918 128 = true := by rfl
theorem verify14046 : validBlock fastDb fastHints 38048 14046 128 = true := by rfl
theorem verify14174 : validBlock fastDb fastHints 38048 14174 128 = true := by rfl
theorem verify14302 : validBlock fastDb fastHints 38048 14302 128 = true := by rfl
theorem verify14430 : validBlock fastDb fastHints 38048 14430 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
