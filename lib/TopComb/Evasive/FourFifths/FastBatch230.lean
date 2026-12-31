module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify41761 : validBlock fastDb fastHints 38048 41761 15 = true := by rfl
theorem verify41776 : validBlock fastDb fastHints 38048 41776 7 = true := by rfl
theorem verify41783 : validBlock fastDb fastHints 38048 41783 12 = true := by rfl
theorem verify41795 : validBlock fastDb fastHints 38048 41795 15 = true := by rfl
theorem verify41810 : validBlock fastDb fastHints 38048 41810 9 = true := by rfl
theorem verify41819 : validBlock fastDb fastHints 38048 41819 13 = true := by rfl
theorem verify41832 : validBlock fastDb fastHints 38048 41832 11 = true := by rfl
theorem verify41843 : validBlock fastDb fastHints 38048 41843 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
