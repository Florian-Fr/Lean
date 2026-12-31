module

public import TopComb.Evasive.FourFifths.MarkedWitnessCoreFast

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def witness10 : WitnessCert := ⟨⟨7,3,[51,-53,54,-83,85,-86,99,-101,102],[102,226],[51,53,54,83,85,86,99,101,102],[103,110,118,227,234,242,358,482,614,738]⟩,
[111,115,194,159,225,155,121,229],[249,275,267,434,371],
[⟨51,7,111,24⟩,⟨53,7,115,26⟩,⟨54,7,194,0⟩,⟨83,7,111,25⟩,⟨85,7,159,26⟩,⟨86,7,225,1⟩,⟨99,7,155,24⟩,⟨101,7,121,28⟩,⟨102,7,229,26⟩],
[⟨103,7,249,26⟩,⟨110,7,275,4⟩,⟨118,7,267,24⟩,⟨227,7,267,48⟩,⟨234,7,434,24⟩,⟨242,7,249,72⟩,⟨358,7,434,25⟩,⟨482,7,275,102⟩,⟨614,7,371,10⟩,⟨738,7,371,108⟩ ]⟩
theorem witness10_valid : WitnessCertValid witness10 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,by decide,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · exact ofListCheck (by decide)
  · exact fastBoundary witness10.w.z [(50,1),(49,-1),(35,1),(19,-1),(52,-1),(49,1),(37,-1),(21,1),(52,1),(50,-1),(38,1),(22,-1),(82,-1),(81,1),(67,-1),(19,1),(84,1),(81,-1),(69,1),(21,-1),(84,-1),(82,1),(70,-1),(22,1),(98,1),(97,-1),(67,1),(35,-1),(100,-1),(97,1),(69,-1),(37,1),(100,1),(98,-1),(70,1),(38,-1)] [(50,1),(35,1),(49,1),(21,1),(52,1),(38,1),(81,1),(19,1),(84,1),(69,1),(82,1),(22,1),(98,1),(67,1),(97,1),(37,1),(100,1),(70,1)] (by decide) (by decide)
  · exact ofListCheck (by decide)
  · exact ofFinsetCheck (by decide)
end TopComb.Evasive.FiveBlocks
