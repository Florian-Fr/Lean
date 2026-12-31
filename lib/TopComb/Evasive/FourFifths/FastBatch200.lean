module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify37019 : validBlock fastDb fastHints 38048 37019 16 = true := by rfl
theorem verify37035 : validBlock fastDb fastHints 38048 37035 13 = true := by rfl
theorem verify37048 : validBlock fastDb fastHints 38048 37048 11 = true := by rfl
theorem verify37059 : validBlock fastDb fastHints 38048 37059 25 = true := by rfl
theorem verify37084 : validBlock fastDb fastHints 38048 37084 34 = true := by rfl
theorem verify37118 : validBlock fastDb fastHints 38048 37118 21 = true := by rfl
theorem verify37139 : validBlock fastDb fastHints 38048 37139 36 = true := by rfl
theorem verify37175 : validBlock fastDb fastHints 38048 37175 23 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
