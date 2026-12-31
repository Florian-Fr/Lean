module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify45947 : validBlock fastDb fastHints 38048 45947 14 = true := by rfl
theorem verify45961 : validBlock fastDb fastHints 38048 45961 13 = true := by rfl
theorem verify45974 : validBlock fastDb fastHints 38048 45974 20 = true := by rfl
theorem verify45994 : validBlock fastDb fastHints 38048 45994 17 = true := by rfl
theorem verify46011 : validBlock fastDb fastHints 38048 46011 11 = true := by rfl
theorem verify46022 : validBlock fastDb fastHints 38048 46022 14 = true := by rfl
theorem verify46036 : validBlock fastDb fastHints 38048 46036 6 = true := by rfl
theorem verify46042 : validBlock fastDb fastHints 38048 46042 15 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
