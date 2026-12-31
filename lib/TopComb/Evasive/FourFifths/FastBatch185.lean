module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify32930 : validBlock fastDb fastHints 38048 32930 21 = true := by rfl
theorem verify32951 : validBlock fastDb fastHints 38048 32951 10 = true := by rfl
theorem verify32961 : validBlock fastDb fastHints 38048 32961 9 = true := by rfl
theorem verify32970 : validBlock fastDb fastHints 38048 32970 11 = true := by rfl
theorem verify32981 : validBlock fastDb fastHints 38048 32981 12 = true := by rfl
theorem verify32993 : validBlock fastDb fastHints 38048 32993 11 = true := by rfl
theorem verify33004 : validBlock fastDb fastHints 38048 33004 20 = true := by rfl
theorem verify33024 : validBlock fastDb fastHints 38048 33024 20 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
