module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25565 : validBlock fastDb fastHints 38048 25565 10 = true := by rfl
theorem verify25575 : validBlock fastDb fastHints 38048 25575 5 = true := by rfl
theorem verify25580 : validBlock fastDb fastHints 38048 25580 11 = true := by rfl
theorem verify25591 : validBlock fastDb fastHints 38048 25591 13 = true := by rfl
theorem verify25604 : validBlock fastDb fastHints 38048 25604 4 = true := by rfl
theorem verify25608 : validBlock fastDb fastHints 38048 25608 6 = true := by rfl
theorem verify25614 : validBlock fastDb fastHints 38048 25614 3 = true := by rfl
theorem verify25617 : validBlock fastDb fastHints 38048 25617 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
