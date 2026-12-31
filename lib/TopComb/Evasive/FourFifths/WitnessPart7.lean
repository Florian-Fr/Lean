module

public import TopComb.Evasive.FourFifths.MarkedWitnessCoreFast

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def witness7 : WitnessCert := ⟨⟨15,3,[53,-149,-177,549,564,-645,-660,673,-688],[688],[53,149,177,549,564,645,660,673,688],[689,690,692,696,752,944]⟩,
[117,195,123,163],[253,183,376,216],
[⟨53,15,117,26⟩,⟨149,15,195,6⟩,⟨177,15,117,72⟩,⟨549,15,123,34⟩,⟨564,15,163,80⟩,⟨645,15,163,32⟩,⟨660,15,163,86⟩,⟨673,15,163,56⟩,⟨688,15,123,104⟩],
[⟨689,15,253,80⟩,⟨690,15,253,86⟩,⟨692,15,183,80⟩,⟨696,15,376,113⟩,⟨752,15,216,98⟩,⟨944,15,216,108⟩ ]⟩
theorem witness7_valid : WitnessCertValid witness7 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,by decide,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · exact ofListCheck (by decide)
  · exact fastBoundary witness7.w.z [(52,1),(49,-1),(37,1),(21,-1),(148,-1),(145,1),(133,-1),(21,1),(176,-1),(161,1),(145,-1),(49,1),(548,1),(545,-1),(517,1),(37,-1),(560,1),(548,-1),(532,1),(52,-1),(644,-1),(641,1),(517,-1),(133,1),(656,-1),(644,1),(532,-1),(148,1),(672,1),(641,-1),(545,1),(161,-1),(672,-1),(656,1),(560,-1),(176,1)] [(52,1),(37,1),(145,1),(21,1),(161,1),(49,1),(548,1),(517,1),(560,1),(532,1),(641,1),(133,1),(644,1),(148,1),(672,1),(545,1),(656,1),(176,1)] (by decide) (by decide)
  · exact ofListCheck (by decide)
  · exact ofFinsetCheck (by decide)
end TopComb.Evasive.FiveBlocks
