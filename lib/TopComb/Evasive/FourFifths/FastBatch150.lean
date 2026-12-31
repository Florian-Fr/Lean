module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26691 : validBlock fastDb fastHints 38048 26691 9 = true := by rfl
theorem verify26700 : validBlock fastDb fastHints 38048 26700 4 = true := by rfl
theorem verify26704 : validBlock fastDb fastHints 38048 26704 7 = true := by rfl
theorem verify26711 : validBlock fastDb fastHints 38048 26711 13 = true := by rfl
theorem verify26724 : validBlock fastDb fastHints 38048 26724 5 = true := by rfl
theorem verify26729 : validBlock fastDb fastHints 38048 26729 4 = true := by rfl
theorem verify26733 : validBlock fastDb fastHints 38048 26733 9 = true := by rfl
theorem verify26742 : validBlock fastDb fastHints 38048 26742 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
