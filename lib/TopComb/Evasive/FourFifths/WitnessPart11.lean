module

public import TopComb.Evasive.FourFifths.MarkedWitnessCoreFast

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def witness11 : WitnessCert := ⟨⟨7,3,[-163,291,-387,417,-418],[294,-418],[163,291,387,417,418],[295,302,310,358,419,426,434,482,806,930]⟩,
[194,225,155,229,161],[361,372,269,434,267,181,275,278,255],
[⟨163,7,194,48⟩,⟨291,7,225,49⟩,⟨387,7,155,30⟩,⟨417,7,229,78⟩,⟨418,7,161,84⟩],
[⟨295,7,361,30⟩,⟨302,7,372,44⟩,⟨310,7,269,60⟩,⟨358,7,434,25⟩,⟨419,7,267,54⟩,⟨426,7,372,68⟩,⟨434,7,181,78⟩,⟨482,7,275,102⟩,⟨806,7,278,68⟩,⟨930,7,255,114⟩ ]⟩
theorem witness11_valid : WitnessCertValid witness11 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,by decide,?_,?_⟩,by decide,by decide,by decide,by decide⟩
  · exact ofListCheck (by decide)
  · exact fastBoundary witness11.w.z [(162,-1),(161,1),(131,-1),(35,1),(290,1),(289,-1),(259,1),(35,-1),(386,-1),(385,1),(259,-1),(131,1),(416,1),(385,-1),(289,1),(161,-1),(416,-1),(386,1),(290,-1),(162,1)] [(161,1),(35,1),(290,1),(259,1),(385,1),(131,1),(416,1),(289,1),(386,1),(162,1)] (by decide) (by decide)
  · exact ofListCheck (by decide)
  · exact ofFinsetCheck (by decide)
end TopComb.Evasive.FiveBlocks
