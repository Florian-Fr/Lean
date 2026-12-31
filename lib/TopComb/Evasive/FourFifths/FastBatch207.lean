module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify37884 : validBlock fastDb fastHints 38048 37884 11 = true := by rfl
theorem verify37895 : validBlock fastDb fastHints 38048 37895 30 = true := by rfl
theorem verify37925 : validBlock fastDb fastHints 38048 37925 10 = true := by rfl
theorem verify37935 : validBlock fastDb fastHints 38048 37935 10 = true := by rfl
theorem verify37945 : validBlock fastDb fastHints 38048 37945 15 = true := by rfl
theorem verify37960 : validBlock fastDb fastHints 38048 37960 22 = true := by rfl
theorem verify37982 : validBlock fastDb fastHints 38048 37982 42 = true := by rfl
theorem verify38024 : validBlock fastDb fastHints 38048 38024 35 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
