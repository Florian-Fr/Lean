module

public import TopComb.MW.Main.LMLDiskProduct
public import TopComb.MW.LML.TubeLocalPair
public import TopComb.MW.LML.FixedNeighborhood

@[expose] public section

/-!
# An actual-rank PL normal product around a collapsible part of the annulus

One neighborhood function on the ambient slice restricts to the same
function on the continued annulus. The sublevel-ball theorem on both
manifolds identifies a proper ball pair at the same positive level.
Unknotting the pair gives the exact product while keeping every base point.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- A product on a relatively open neighborhood of the compact footprint `X`.
Its whole ambient ball intersects the continued annulus exactly in the base. -/
structure NormalBallPatch {s : ℕ} (k p : ℕ) (X L M : Set (V s)) where
  ambient : Set (V s)
  base : Set (V s)
  ambient_sub : ambient ⊆ M
  base_eq : ambient ∩ L = base
  proper : IsProperBallPair (k+1+p) (k+1) ambient base
  chart : PLEquiv (base ×ˢ Cube p) ambient
  zero : ∀ x : base, (chart.toHomeomorph ⟨(x.val,0),x.2,mem_closedBall_self zero_le_one⟩ : V s) = x
  around : ∀ x ∈ X, ambient ∈ 𝓝[M] x ∧ base ∈ 𝓝[L] x

/-- The center condition in the normal chart is also the exact preimage
condition for the entire continued annulus, at every point of the product. -/
theorem NormalBallPatch.trace {s k p : ℕ} {X L M : Set (V s)} (P : NormalBallPatch k p X L M)
    (z : P.base ×ˢ Cube p) : (P.chart.toHomeomorph z : V s) ∈ L ↔ z.val.2 = 0 := by
  constructor
  · intro hz
    let y := P.chart.toHomeomorph z
    have hb : y.val ∈ P.base := P.base_eq.le ⟨y.2,hz⟩
    have h := P.chart.toHomeomorph.injective (Subtype.ext (P.zero ⟨y.val,hb⟩))
    exact (congrArg (fun u : P.base ×ˢ Cube p => u.val.2) h).symm
  · intro hz
    have eq : z = ⟨(z.val.1,0),z.2.1,mem_closedBall_self zero_le_one⟩ := Subtype.ext (Prod.ext rfl hz)
    rw [eq,P.zero ⟨z.val.1,z.2.1⟩]
    exact (P.base_eq.ge z.2.1).2

private theorem sublevel_ball_boundary {s n : ℕ} {M : Set (V s)} {f : V s → ℝ} {t : ℝ}
    (h : IsSublevelBall n M f t) :
    IsPLBallE n {x ∈ M | f x ≤ t} ∧
      ∀ x ∈ {x ∈ M | f x ≤ t}, x ∈ plBoundary n {x ∈ M | f x ≤ t} ↔ f x = t := by
  obtain ⟨g,hg,hi,him,hlev⟩ := h
  let e := PLEquiv.ofInjOn' (isCell_closedBall n).isCompactPolyhedron hg.isPLOn hi him
  have ev (x : Cube n) : (e.toHomeomorph x : V s) = g x := PLEquiv.ofInjOn'_apply _ _ _ _ _
  refine ⟨(isPLBall_closedBall n).of_plEquiv e,fun x hx => ?_⟩
  obtain ⟨z,hz,rfl⟩ := him.ge hx
  rw [← ev ⟨z,hz⟩,e.image_plBoundary (isPLBall_closedBall n),plBoundary_closedBall,ev]
  exact (hlev z hz).symm

/-- A collapsible footprint interior to both manifolds has a neighborhood
that trivializes the normal product in its original codimension. -/
theorem exists_normalBallPatch {k p s : ℕ} {X L M O : Set (V s)} (hp : 3 ≤ p)
    (hM : IsPLManifold (k+1+p) M) (hL : IsPLManifold (k+1) L) (hLM : L ⊆ M)
    (hc : ∃ a ∈ X, Collapses X {a}) (hXL : X ⊆ L)
    (hm : ∀ x ∈ X, IsPLInteriorPoint (k+1+p) M x) (hl : ∀ x ∈ X, IsPLInteriorPoint (k+1) L x)
    (hO : IsOpen O) (hXO : X ⊆ O) : Nonempty (NormalBallPatch k p X L (M ∩ O)) := by
  obtain ⟨a,ha,hc'⟩ := hc
  obtain ⟨f,hf⟩ := exists_isNbhdFn hM.1 (isCompactPolyhedron_of_collapses_point hc') (hXL.trans hLM)
  have fm := hf.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hM.1.isCompact
  have fl := (hf.1.mono hLM).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hL.1.isCompact
  have mb := collapsibleSublevelBall supportedC2Stmt hM ⟨a,ha,hc'⟩ (hXL.trans hLM) hm fm hf.2.1 hf.2.2
  have lb := collapsibleSublevelBall supportedC2Stmt hL ⟨a,ha,hc'⟩ hXL hl fl
    (fun x hx => hf.2.1 x (hLM hx)) (fun x hx => hf.2.2 x (hLM hx))
  have small := eventually_sublevel_subset hM.1.isCompact hf.1.continuousOn hf.2.1 hO
    fun x hx he => hXO ((hf.2.2 x hx).1 he)
  obtain ⟨t,⟨⟨mt,lt⟩,sm⟩,ht⟩ := (((mb.and lb).and small).and self_mem_nhdsWithin).exists
  let N := {x ∈ M | f x ≤ t}
  let D := {x ∈ L | f x ≤ t}
  have heq : N ∩ L = D := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hLM h.1,h.2⟩,h.1⟩⟩
  obtain ⟨mball,mbd⟩ := sublevel_ball_boundary mt
  obtain ⟨dball,dbd⟩ := sublevel_ball_boundary lt
  have sub : D ⊆ N := heq.ge.trans inter_subset_left
  have pair : IsProperBallPair (k+1+p) (k+1) N D := by
    refine ⟨⟨mball,dball,sub⟩,?_⟩
    ext x
    by_cases hx : x ∈ D
    · rw [mem_inter_iff,and_iff_right hx,mbd x (sub hx),dbd x hx]
    · exact iff_of_false (fun h => hx h.1) (fun h => hx (plBoundary_subset _ _ h))
  let g := (isPLBall_closedBall (k+1)).some.symm.trans dball.some
  obtain ⟨G,_,G0⟩ := exists_diskProduct_of_proper hp pair g
  obtain ⟨v,hv⟩ := exists_product_map g.symm (PLEquiv.refl (Cube p))
  refine ⟨⟨N,D,fun _ hz => ⟨hz.1,sm hz⟩,heq,pair,v.trans G,fun x => ?_,fun x hx => ?_⟩⟩
  · let u : D ×ˢ Cube p := ⟨(x.val,0),x.2,mem_closedBall_self zero_le_one⟩
    have vu : v.toHomeomorph u = ⟨((g.toHomeomorph.symm x).val,0),(g.toHomeomorph.symm x).2,
      mem_closedBall_self zero_le_one⟩ := Subtype.ext (hv u)
    change (G.toHomeomorph (v.toHomeomorph u) : V s) = x.val
    rw [vu,G0,g.toHomeomorph.apply_symm_apply x]
  · have xm := hLM (hXL hx)
    have fx : f x < t := lt_of_eq_of_lt ((hf.2.2 x xm).2 hx) ht
    have nb : N ∈ 𝓝[M] x :=
      Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (hf.1.continuousOn x xm (Iio_mem_nhds fx)))
        (fun _ h => ⟨h.1,le_of_lt h.2⟩)
    have nd : D ∈ 𝓝[L] x :=
      Filter.mem_of_superset (inter_mem self_mem_nhdsWithin ((hf.1.mono hLM).continuousOn x (hXL hx) (Iio_mem_nhds fx)))
        (fun _ h => ⟨h.1,le_of_lt h.2⟩)
    exact ⟨nhdsWithin_mono x inter_subset_left nb,nd⟩

end TopComb.MW.LinearFrame.LML
