module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify36806 : validBlock fastDb fastHints 38048 36806 20 = true := by rfl
theorem verify36826 : validBlock fastDb fastHints 38048 36826 28 = true := by rfl
theorem verify36854 : validBlock fastDb fastHints 38048 36854 11 = true := by rfl
theorem verify36865 : validBlock fastDb fastHints 38048 36865 9 = true := by rfl
theorem verify36874 : validBlock fastDb fastHints 38048 36874 10 = true := by rfl
theorem verify36884 : validBlock fastDb fastHints 38048 36884 6 = true := by rfl
theorem verify36890 : validBlock fastDb fastHints 38048 36890 9 = true := by rfl
theorem verify36899 : validBlock fastDb fastHints 38048 36899 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
