module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24876 : validBlock fastDb fastHints 38048 24876 22 = true := by rfl
theorem verify24898 : validBlock fastDb fastHints 38048 24898 12 = true := by rfl
theorem verify24910 : validBlock fastDb fastHints 38048 24910 14 = true := by rfl
theorem verify24924 : validBlock fastDb fastHints 38048 24924 18 = true := by rfl
theorem verify24942 : validBlock fastDb fastHints 38048 24942 17 = true := by rfl
theorem verify24959 : validBlock fastDb fastHints 38048 24959 19 = true := by rfl
theorem verify24978 : validBlock fastDb fastHints 38048 24978 36 = true := by rfl
theorem verify25014 : validBlock fastDb fastHints 38048 25014 31 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
