module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify15423 : validBlock fastDb fastHints 38048 15423 48 = true := by rfl
theorem verify15471 : validBlock fastDb fastHints 38048 15471 38 = true := by rfl
theorem verify15509 : validBlock fastDb fastHints 38048 15509 28 = true := by rfl
theorem verify15537 : validBlock fastDb fastHints 38048 15537 70 = true := by rfl
theorem verify15607 : validBlock fastDb fastHints 38048 15607 128 = true := by rfl
theorem verify15735 : validBlock fastDb fastHints 38048 15735 94 = true := by rfl
theorem verify15829 : validBlock fastDb fastHints 38048 15829 61 = true := by rfl
theorem verify15890 : validBlock fastDb fastHints 38048 15890 46 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
