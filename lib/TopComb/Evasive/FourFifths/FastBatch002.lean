module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify558 : validBlock fastDb fastHints 38048 558 9 = true := by rfl
theorem verify567 : validBlock fastDb fastHints 38048 567 3 = true := by rfl
theorem verify570 : validBlock fastDb fastHints 38048 570 8 = true := by rfl
theorem verify578 : validBlock fastDb fastHints 38048 578 8 = true := by rfl
theorem verify586 : validBlock fastDb fastHints 38048 586 9 = true := by rfl
theorem verify595 : validBlock fastDb fastHints 38048 595 5 = true := by rfl
theorem verify600 : validBlock fastDb fastHints 38048 600 5 = true := by rfl
theorem verify605 : validBlock fastDb fastHints 38048 605 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
