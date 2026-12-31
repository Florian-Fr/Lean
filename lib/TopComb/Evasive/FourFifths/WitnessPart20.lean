module

public import TopComb.Evasive.FourFifths.MarkedWitnessCoreFast

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def witness20 : WitnessCert := ⟨⟨1,4,[157,-285,397,-405,409,-412],[412,428,460,-796,-812,-844],[157,285,397,405,409,412],[413,414,429,430,461,462,797,798,813,814,845,846]⟩,
[261,262],[309,286,439,380],
[⟨157,1,261,6⟩,⟨285,1,261,7⟩,⟨397,1,261,18⟩,⟨405,1,262,30⟩,⟨409,1,262,31⟩,⟨412,1,262,42⟩],
[⟨413,1,309,6⟩,⟨414,1,286,42⟩,⟨429,1,439,20⟩,⟨430,1,380,44⟩,⟨461,1,439,21⟩,⟨462,1,380,45⟩,⟨797,1,439,15⟩,⟨798,1,380,43⟩,⟨813,1,380,41⟩,⟨814,1,380,46⟩,⟨845,1,286,35⟩,⟨846,1,286,45⟩ ]⟩
theorem witness20_valid : WitnessCertValid witness20 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,by decide,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · exact ofListCheck (by decide)
  · exact fastBoundary witness20.w.z [(156,1),(153,-1),(149,1),(141,-1),(29,1),(284,-1),(281,1),(277,-1),(269,1),(29,-1),(396,1),(393,-1),(389,1),(269,-1),(141,1),(404,-1),(401,1),(389,-1),(277,1),(149,-1),(408,1),(401,-1),(393,1),(281,-1),(153,1),(408,-1),(404,1),(396,-1),(284,1),(156,-1)] [(156,1),(149,1),(29,1),(281,1),(269,1),(396,1),(389,1),(141,1),(401,1),(277,1),(408,1),(393,1),(153,1),(404,1),(284,1)] (by decide) (by decide)
  · exact ofListCheck (by decide)
  · exact ofFinsetCheck (by decide)
end TopComb.Evasive.FiveBlocks
