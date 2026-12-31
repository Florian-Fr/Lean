module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify19728 : validBlock fastDb fastHints 38048 19728 128 = true := by rfl
theorem verify19856 : validBlock fastDb fastHints 38048 19856 53 = true := by rfl
theorem verify19909 : validBlock fastDb fastHints 38048 19909 105 = true := by rfl
theorem verify20014 : validBlock fastDb fastHints 38048 20014 78 = true := by rfl
theorem verify20092 : validBlock fastDb fastHints 38048 20092 20 = true := by rfl
theorem verify20112 : validBlock fastDb fastHints 38048 20112 12 = true := by rfl
theorem verify20124 : validBlock fastDb fastHints 38048 20124 10 = true := by rfl
theorem verify20134 : validBlock fastDb fastHints 38048 20134 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
