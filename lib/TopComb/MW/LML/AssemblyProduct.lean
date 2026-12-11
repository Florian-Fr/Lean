module

public import TopComb.MW.LML.AssemblyData
public import TopComb.Unknot.BallLocal

@[expose] public section

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

/-- The product of two PL homeomorphisms with its pointwise formula. -/
theorem exists_product_map {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : Set E} {Y : Set F} {S : Set G} {T : Set H} (e : PLEquiv X Y) (b : PLEquiv S T) :
    ∃ m : PLEquiv (X ×ˢ S) (Y ×ˢ T), ∀ z : X ×ˢ S,
      (m.toHomeomorph z : F × H) = ((e.toHomeomorph ⟨z.val.1, z.2.1⟩ : F),
        (b.toHomeomorph ⟨z.val.2, z.2.2⟩ : H)) := by
  obtain ⟨f,g,hf,hg,hm,hm',hl,hr,he,_⟩ := UKCollar.exists_maps' e
  obtain ⟨l,v,hp,hv,hlm,hvm,hvl,hlv,hle,_⟩ := UKCollar.exists_maps' b
  refine ⟨PLEquiv.ofInverse (Prod.map f l) (Prod.map g v) (hf.prodMap hp) (hg.prodMap hv)
    (hm.prodMap hlm) (hm'.prodMap hvm) (fun x hx => Prod.ext (hl _ hx.1) (hvl _ hx.2))
    (fun y hy => Prod.ext (hr _ hy.1) (hlv _ hy.2)), fun z => ?_⟩
  exact Prod.ext (he _ z.2.1) (hle _ z.2.2)

end TopComb.MW.LinearFrame.LML
