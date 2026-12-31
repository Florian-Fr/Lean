module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40735 : validBlock fastDb fastHints 38048 40735 8 = true := by rfl
theorem verify40743 : validBlock fastDb fastHints 38048 40743 16 = true := by rfl
theorem verify40759 : validBlock fastDb fastHints 38048 40759 8 = true := by rfl
theorem verify40767 : validBlock fastDb fastHints 38048 40767 7 = true := by rfl
theorem verify40774 : validBlock fastDb fastHints 38048 40774 10 = true := by rfl
theorem verify40784 : validBlock fastDb fastHints 38048 40784 9 = true := by rfl
theorem verify40793 : validBlock fastDb fastHints 38048 40793 9 = true := by rfl
theorem verify40802 : validBlock fastDb fastHints 38048 40802 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
