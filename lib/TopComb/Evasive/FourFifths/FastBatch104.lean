module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22593 : validBlock fastDb fastHints 38048 22593 8 = true := by rfl
theorem verify22601 : validBlock fastDb fastHints 38048 22601 11 = true := by rfl
theorem verify22612 : validBlock fastDb fastHints 38048 22612 6 = true := by rfl
theorem verify22618 : validBlock fastDb fastHints 38048 22618 6 = true := by rfl
theorem verify22624 : validBlock fastDb fastHints 38048 22624 7 = true := by rfl
theorem verify22631 : validBlock fastDb fastHints 38048 22631 6 = true := by rfl
theorem verify22637 : validBlock fastDb fastHints 38048 22637 12 = true := by rfl
theorem verify22649 : validBlock fastDb fastHints 38048 22649 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
