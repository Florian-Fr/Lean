module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22466 : validBlock fastDb fastHints 38048 22466 8 = true := by rfl
theorem verify22474 : validBlock fastDb fastHints 38048 22474 6 = true := by rfl
theorem verify22480 : validBlock fastDb fastHints 38048 22480 15 = true := by rfl
theorem verify22495 : validBlock fastDb fastHints 38048 22495 11 = true := by rfl
theorem verify22506 : validBlock fastDb fastHints 38048 22506 9 = true := by rfl
theorem verify22515 : validBlock fastDb fastHints 38048 22515 7 = true := by rfl
theorem verify22522 : validBlock fastDb fastHints 38048 22522 8 = true := by rfl
theorem verify22530 : validBlock fastDb fastHints 38048 22530 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
