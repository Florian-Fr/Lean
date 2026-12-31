module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25889 : validBlock fastDb fastHints 38048 25889 7 = true := by rfl
theorem verify25896 : validBlock fastDb fastHints 38048 25896 6 = true := by rfl
theorem verify25902 : validBlock fastDb fastHints 38048 25902 8 = true := by rfl
theorem verify25910 : validBlock fastDb fastHints 38048 25910 8 = true := by rfl
theorem verify25918 : validBlock fastDb fastHints 38048 25918 9 = true := by rfl
theorem verify25927 : validBlock fastDb fastHints 38048 25927 5 = true := by rfl
theorem verify25932 : validBlock fastDb fastHints 38048 25932 15 = true := by rfl
theorem verify25947 : validBlock fastDb fastHints 38048 25947 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
