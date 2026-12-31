module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify45811 : validBlock fastDb fastHints 38048 45811 37 = true := by rfl
theorem verify45848 : validBlock fastDb fastHints 38048 45848 16 = true := by rfl
theorem verify45864 : validBlock fastDb fastHints 38048 45864 13 = true := by rfl
theorem verify45877 : validBlock fastDb fastHints 38048 45877 15 = true := by rfl
theorem verify45892 : validBlock fastDb fastHints 38048 45892 17 = true := by rfl
theorem verify45909 : validBlock fastDb fastHints 38048 45909 8 = true := by rfl
theorem verify45917 : validBlock fastDb fastHints 38048 45917 19 = true := by rfl
theorem verify45936 : validBlock fastDb fastHints 38048 45936 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
