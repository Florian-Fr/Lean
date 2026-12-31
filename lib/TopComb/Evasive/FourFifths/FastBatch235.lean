module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42514 : validBlock fastDb fastHints 38048 42514 19 = true := by rfl
theorem verify42533 : validBlock fastDb fastHints 38048 42533 8 = true := by rfl
theorem verify42541 : validBlock fastDb fastHints 38048 42541 12 = true := by rfl
theorem verify42553 : validBlock fastDb fastHints 38048 42553 22 = true := by rfl
theorem verify42575 : validBlock fastDb fastHints 38048 42575 29 = true := by rfl
theorem verify42604 : validBlock fastDb fastHints 38048 42604 41 = true := by rfl
theorem verify42645 : validBlock fastDb fastHints 38048 42645 15 = true := by rfl
theorem verify42660 : validBlock fastDb fastHints 38048 42660 27 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
