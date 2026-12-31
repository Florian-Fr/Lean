module

public import TopComb.Evasive.FourFifths.MarkedWitnessCoreFast

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def witness14 : WitnessCert := ⟨⟨7,2,[49,-529,545,-560],[560,592,-672,-704,-800,-832],[49,529,545,560],[561,562,564,568,593,594,596,600,673,674,676,680,705,706,708,712,801,802,804,808,833,834,836,840]⟩,
[41,143,101],[165,232,162,235,58,168],
[⟨49,7,41,24⟩,⟨529,7,143,76⟩,⟨545,7,101,58⟩,⟨560,7,101,104⟩],
[⟨561,7,165,76⟩,⟨562,7,232,86⟩,⟨564,7,162,80⟩,⟨568,7,235,77⟩,⟨593,7,165,77⟩,⟨594,7,232,87⟩,⟨596,7,235,76⟩,⟨600,7,162,81⟩,⟨673,7,162,56⟩,⟨674,7,162,62⟩,⟨676,7,58,32⟩,⟨680,7,168,64⟩,⟨705,7,235,100⟩,⟨706,7,235,115⟩,⟨708,7,168,88⟩,⟨712,7,168,95⟩,⟨801,7,235,101⟩,⟨802,7,235,114⟩,⟨804,7,168,94⟩,⟨808,7,168,89⟩,⟨833,7,162,57⟩,⟨834,7,162,63⟩,⟨836,7,168,65⟩,⟨840,7,58,33⟩ ]⟩
theorem witness14_valid : WitnessCertValid witness14 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,by decide,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · exact ofListCheck (by decide)
  · exact fastBoundary witness14.w.z [(48,1),(33,-1),(17,1),(528,-1),(513,1),(17,-1),(544,1),(513,-1),(33,1),(544,-1),(528,1),(48,-1)] [(48,1),(17,1),(513,1),(544,1),(33,1),(528,1)] (by decide) (by decide)
  · exact ofListCheck (by decide)
  · exact ofFinsetCheck (by decide)
end TopComb.Evasive.FiveBlocks
