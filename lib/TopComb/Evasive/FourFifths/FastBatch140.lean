module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25820 : validBlock fastDb fastHints 38048 25820 8 = true := by rfl
theorem verify25828 : validBlock fastDb fastHints 38048 25828 11 = true := by rfl
theorem verify25839 : validBlock fastDb fastHints 38048 25839 8 = true := by rfl
theorem verify25847 : validBlock fastDb fastHints 38048 25847 10 = true := by rfl
theorem verify25857 : validBlock fastDb fastHints 38048 25857 9 = true := by rfl
theorem verify25866 : validBlock fastDb fastHints 38048 25866 7 = true := by rfl
theorem verify25873 : validBlock fastDb fastHints 38048 25873 9 = true := by rfl
theorem verify25882 : validBlock fastDb fastHints 38048 25882 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
