module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1803 : validBlock fastDb fastHints 38048 1803 6 = true := by rfl
theorem verify1809 : validBlock fastDb fastHints 38048 1809 3 = true := by rfl
theorem verify1812 : validBlock fastDb fastHints 38048 1812 3 = true := by rfl
theorem verify1815 : validBlock fastDb fastHints 38048 1815 2 = true := by rfl
theorem verify1817 : validBlock fastDb fastHints 38048 1817 2 = true := by rfl
theorem verify1819 : validBlock fastDb fastHints 38048 1819 2 = true := by rfl
theorem verify1821 : validBlock fastDb fastHints 38048 1821 4 = true := by rfl
theorem verify1825 : validBlock fastDb fastHints 38048 1825 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
