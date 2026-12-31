module

public import TopComb.Evasive.FourFifths.MarkedWitnessCoreFast

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def witness4 : WitnessCert := ⟨⟨3,2,[-265,521,-769,776],[642,644,648,770,772,776],[265,521,769,776],[643,645,649,658,660,664,674,676,680,706,708,712,771,773,777,786,788,792,802,804,808,834,836,840]⟩,
[91,134,46],[228,154,164,160,234,56],
[⟨265,3,91,33⟩,⟨521,3,91,35⟩,⟨769,3,134,33⟩,⟨776,3,46,45⟩],
[⟨643,3,228,38⟩,⟨645,3,154,32⟩,⟨649,3,228,40⟩,⟨658,3,164,90⟩,⟨660,3,160,86⟩,⟨664,3,234,91⟩,⟨674,3,160,62⟩,⟨676,3,56,32⟩,⟨680,3,160,64⟩,⟨706,3,234,93⟩,⟨708,3,160,88⟩,⟨712,3,164,95⟩,⟨771,3,228,39⟩,⟨773,3,228,41⟩,⟨777,3,154,33⟩,⟨786,3,164,91⟩,⟨788,3,234,90⟩,⟨792,3,160,87⟩,⟨802,3,234,92⟩,⟨804,3,164,94⟩,⟨808,3,160,89⟩,⟨834,3,160,63⟩,⟨836,3,160,65⟩,⟨840,3,56,33⟩ ]⟩
theorem witness4_valid : WitnessCertValid witness4 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,by decide,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · exact ofListCheck (by decide)
  · exact fastBoundary witness4.w.z [(264,-1),(257,1),(9,-1),(520,1),(513,-1),(9,1),(768,-1),(513,1),(257,-1),(768,1),(520,-1),(264,1)] [(257,1),(520,1),(9,1),(513,1),(768,1),(264,1)] (by decide) (by decide)
  · exact ofListCheck (by decide)
  · exact ofFinsetCheck (by decide)
end TopComb.Evasive.FiveBlocks
