module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22739 : validBlock fastDb fastHints 38048 22739 7 = true := by rfl
theorem verify22746 : validBlock fastDb fastHints 38048 22746 9 = true := by rfl
theorem verify22755 : validBlock fastDb fastHints 38048 22755 5 = true := by rfl
theorem verify22760 : validBlock fastDb fastHints 38048 22760 4 = true := by rfl
theorem verify22764 : validBlock fastDb fastHints 38048 22764 4 = true := by rfl
theorem verify22768 : validBlock fastDb fastHints 38048 22768 5 = true := by rfl
theorem verify22773 : validBlock fastDb fastHints 38048 22773 5 = true := by rfl
theorem verify22778 : validBlock fastDb fastHints 38048 22778 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
