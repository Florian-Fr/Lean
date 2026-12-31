module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25045 : validBlock fastDb fastHints 38048 25045 24 = true := by rfl
theorem verify25069 : validBlock fastDb fastHints 38048 25069 18 = true := by rfl
theorem verify25087 : validBlock fastDb fastHints 38048 25087 31 = true := by rfl
theorem verify25118 : validBlock fastDb fastHints 38048 25118 15 = true := by rfl
theorem verify25133 : validBlock fastDb fastHints 38048 25133 25 = true := by rfl
theorem verify25158 : validBlock fastDb fastHints 38048 25158 26 = true := by rfl
theorem verify25184 : validBlock fastDb fastHints 38048 25184 18 = true := by rfl
theorem verify25202 : validBlock fastDb fastHints 38048 25202 20 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
