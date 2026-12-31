module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22783 : validBlock fastDb fastHints 38048 22783 5 = true := by rfl
theorem verify22788 : validBlock fastDb fastHints 38048 22788 9 = true := by rfl
theorem verify22797 : validBlock fastDb fastHints 38048 22797 6 = true := by rfl
theorem verify22803 : validBlock fastDb fastHints 38048 22803 5 = true := by rfl
theorem verify22808 : validBlock fastDb fastHints 38048 22808 6 = true := by rfl
theorem verify22814 : validBlock fastDb fastHints 38048 22814 4 = true := by rfl
theorem verify22818 : validBlock fastDb fastHints 38048 22818 9 = true := by rfl
theorem verify22827 : validBlock fastDb fastHints 38048 22827 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
