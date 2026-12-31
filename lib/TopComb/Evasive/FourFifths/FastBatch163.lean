module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27945 : validBlock fastDb fastHints 38048 27945 8 = true := by rfl
theorem verify27953 : validBlock fastDb fastHints 38048 27953 13 = true := by rfl
theorem verify27966 : validBlock fastDb fastHints 38048 27966 10 = true := by rfl
theorem verify27976 : validBlock fastDb fastHints 38048 27976 12 = true := by rfl
theorem verify27988 : validBlock fastDb fastHints 38048 27988 14 = true := by rfl
theorem verify28002 : validBlock fastDb fastHints 38048 28002 7 = true := by rfl
theorem verify28009 : validBlock fastDb fastHints 38048 28009 9 = true := by rfl
theorem verify28018 : validBlock fastDb fastHints 38048 28018 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
