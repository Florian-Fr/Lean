module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1934 : validBlock fastDb fastHints 38048 1934 2 = true := by rfl
theorem verify1936 : validBlock fastDb fastHints 38048 1936 2 = true := by rfl
theorem verify1938 : validBlock fastDb fastHints 38048 1938 2 = true := by rfl
theorem verify1940 : validBlock fastDb fastHints 38048 1940 3 = true := by rfl
theorem verify1943 : validBlock fastDb fastHints 38048 1943 7 = true := by rfl
theorem verify1950 : validBlock fastDb fastHints 38048 1950 5 = true := by rfl
theorem verify1955 : validBlock fastDb fastHints 38048 1955 3 = true := by rfl
theorem verify1958 : validBlock fastDb fastHints 38048 1958 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
