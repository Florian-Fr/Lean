module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify14558 : validBlock fastDb fastHints 38048 14558 128 = true := by rfl
theorem verify14686 : validBlock fastDb fastHints 38048 14686 128 = true := by rfl
theorem verify14814 : validBlock fastDb fastHints 38048 14814 128 = true := by rfl
theorem verify14942 : validBlock fastDb fastHints 38048 14942 128 = true := by rfl
theorem verify15070 : validBlock fastDb fastHints 38048 15070 128 = true := by rfl
theorem verify15198 : validBlock fastDb fastHints 38048 15198 128 = true := by rfl
theorem verify15326 : validBlock fastDb fastHints 38048 15326 59 = true := by rfl
theorem verify15385 : validBlock fastDb fastHints 38048 15385 38 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
