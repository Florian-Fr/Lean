module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23111 : validBlock fastDb fastHints 38048 23111 8 = true := by rfl
theorem verify23119 : validBlock fastDb fastHints 38048 23119 6 = true := by rfl
theorem verify23125 : validBlock fastDb fastHints 38048 23125 8 = true := by rfl
theorem verify23133 : validBlock fastDb fastHints 38048 23133 6 = true := by rfl
theorem verify23139 : validBlock fastDb fastHints 38048 23139 7 = true := by rfl
theorem verify23146 : validBlock fastDb fastHints 38048 23146 8 = true := by rfl
theorem verify23154 : validBlock fastDb fastHints 38048 23154 6 = true := by rfl
theorem verify23160 : validBlock fastDb fastHints 38048 23160 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
