module

public import TopComb.MW.Main.Unknotting
public import TopComb.MW.LML.SliceChart
public import TopComb.MW.LML.TubeContinuation
public import TopComb.MW.LML.TubeInterior
public import TopComb.PLMfd.BallLink
public import TopComb.Unknot.ConeTrick

@[expose] public section

/-!
# Local flatness of the continued annulus

At interior times the embedded annulus and the slice have sphere links.
Unknotting this sphere pair and coning its parametrization gives an ambient
chart taking the entire local annulus to a coordinate plane. The construction
uses the unstabilized slice.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Filter Topology Metric TauCeti Module

private theorem crossPrism_cell (k : ℕ) : IsConvexCell (crossBall k ×ˢ Icc (0:ℝ) 2) :=
  UKCollar.isCell_prod (isCell_crossBall _) ⟨isConvexPolyhedron_Icc_real _ _,isCompact_Icc⟩

private theorem crossPrism_interior (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    ((0 : Fin k → ℝ), t) ∈ interior (crossBall k ×ˢ Icc (0:ℝ) 2) := by
  rw [interior_prod_eq, interior_Icc]
  exact ⟨zero_mem_interior_crossBall _,ht⟩

private theorem crossPrism_ball (k : ℕ) : IsPLBallE (k+1) (crossBall k ×ˢ Icc (0:ℝ) 2) := by
  have hcell := crossPrism_cell k
  have hint := crossPrism_interior k (t:=1) (by constructor <;> norm_num)
  have hspan := hcell.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hint⟩
  have hB := isPLBall_of_isCell hcell ⟨_,interior_subset hint⟩
  rwa [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top,
    finrank_prod, finrank_fin_fun, finrank_self] at hB

/-- The whole continued cylinder is a compact PL manifold with boundary. -/
theorem isPLManifold_continuedBase (k : ℕ) : IsPLManifold (k+1) (continuedBase k) := by
  refine ⟨continuedBase_poly k, ?_⟩
  rintro ⟨x,t⟩ ⟨hx,_⟩
  obtain ⟨B,hBS,hB,hBn⟩ := (isPLSphere_sphere k).isPLManifold.2 x hx
  let e := (isPLBall_crossBall k).some.symm.trans hB.some
  let p := (nonempty_prodEquiv e (PLEquiv.refl (Icc (0:ℝ) 2))).some
  refine ⟨B ×ˢ Icc 0 2,Set.prod_mono_left hBS,(crossPrism_ball k).of_plEquiv p,?_⟩
  rw [continuedBase, nhdsWithin_prod_eq]
  exact prod_mem_prod hBn self_mem_nhdsWithin

/-- An embedded copy of the continued cylinder is intrinsically interior at all open times. -/
theorem isPLInteriorPoint_continuedImage {k s : ℕ}
    {J : (Fin (k+1) → ℝ) × ℝ → Fin s → ℝ}
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    {x : Fin (k+1) → ℝ} (hx : x ∈ CubeBd (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    IsPLInteriorPoint (k+1) (J '' continuedBase k) (J (x,t)) := by
  obtain ⟨f,hf,hfi,hfm,hf0⟩ := exists_sphere_patch k x hx
  let C := crossBall k ×ˢ Icc (0:ℝ) 2
  let g : ((Fin k → ℝ) × ℝ) → ((Fin (k+1) → ℝ) × ℝ) := Prod.map f id
  have hg : TauCeti.IsPLOn g C := hf.prodMap (isPLOn_continuousAffineMap
    (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap (Icc (0:ℝ) 2))
  have hgm : MapsTo g C (continuedBase k) := fun _ hp => ⟨hfm hp.1,hp.2⟩
  have hgi : InjOn g C := by
    rintro ⟨p,t⟩ hp ⟨v,u⟩ hv h
    obtain ⟨hv',hu⟩ := Prod.mk.inj h
    exact Prod.ext (hfi hp.1 hv.1 hv') hu
  let e := PLEquiv.ofInjOn (crossPrism_cell k).isCompactPolyhedron (hJ.isPLOn.comp hg hgm)
    (hi.comp hgi hgm)
  have hL := (isPLManifold_continuedBase k).of_plEquiv
    (PLEquiv.ofInjOn (continuedBase_poly k) hJ.isPLOn hi)
  let B := (J ∘ g) '' C
  have hsub : B ⊆ J '' continuedBase k := fun _ ⟨p,hp,he⟩ => ⟨g p,hgm hp,he⟩
  have hb : IsPLBallE (k+1) B := (crossPrism_ball k).of_plEquiv e
  have hint := crossPrism_interior k ht
  let z : C := ⟨(0,t),interior_subset hint⟩
  have hz : (e.toHomeomorph z : Fin s → ℝ) = J (x,t) := by
    change J (f 0,t) = _
    rw [hf0]
  have hn : (e.toHomeomorph z : Fin s → ℝ) ∉ plBoundary (k+1) B := by
    rw [e.image_plBoundary (crossPrism_ball k), plBoundary_eq_frontier_of_finrank
      (by simp [finrank_prod]) (crossPrism_ball k) (crossPrism_cell k).2.isClosed]
    exact fun h => h.2 hint
  have hnear := UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hL hb hsub (e.toHomeomorph z).2 hn
  rw [hz] at hn hnear
  exact ⟨B,hsub,hb,hnear,hn⟩

/-- A centered ambient chart straightens an interior submanifold of codimension at least
three. Its coordinate plane is precisely the trace of the submanifold throughout the chart. -/
theorem exists_interiorPairChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q k : ℕ} (hcodim : k+3 ≤ q) {M L : Set E}
    (hM : IsPLManifold (q+1) M) (hL : IsPLManifold (k+1) L) (hLM : L ⊆ M)
    {x : E} (hx : x ∈ L) (hxM : IsPLInteriorPoint (q+1) M x)
    (hxL : IsPLInteriorPoint (k+1) L x) :
    ∃ (U : Set E) (e : PLEquiv (crossBall (q+1)) U), U ⊆ M ∧
      e.MapsPair (coordSub (q+1) (k+1)) L ∧
      (e.toHomeomorph ⟨0,zero_mem_crossBall _⟩ : E) = x ∧ U ∈ 𝓝[M] x := by
  obtain ⟨K,hN,hcone,hNL,-⟩ := exists_linkPair hM hL hLM hx
  have hp : IsSpherePair q k K (K ∩ L) := ⟨hxM.isPLSphere_of_isConeNbhd (hLM hx) hN,
    hxL.isPLSphere_of_isConeNbhd hx hNL,inter_subset_left⟩
  obtain ⟨-, -, φ, hφ⟩ := unknotSphereStmt_of_succ (unknotBallStmt_all' (k+1)) q hcodim E K (K∩L) hp
  obtain ⟨e,he,-,he0⟩ := exists_coneExtension_model (Nat.succ_pos k) (by omega)
    inter_subset_left φ hφ hN.2.2.1
  refine ⟨_,e,hN.2.2.2.1,fun u => ?_,he0,hN.2.2.2.2⟩
  rw [← he u, ← hcone]
  exact ⟨fun h => ⟨(e.toHomeomorph u).2,h⟩, fun h => h.2⟩

/-- Every interior point of a positive-dimensional LML annulus has an unstabilized
pair chart in the original slice. -/
theorem exists_continuedPairChart {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    {J : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (hm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1)) (hk : 0 < k)
    (hd : 2*k+3 ≤ ni+nr-d) {x : Fin (k+1) → ℝ} (hx : x ∈ CubeBd (k+1))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 2) :
    ∃ (U : Set (Fin nr → ℝ)) (e : PLEquiv (crossBall (ni+nr-d)) U),
      U ⊆ D.M ∧ e.MapsPair (coordSub (ni+nr-d) (k+1)) (J '' continuedBase k) ∧
      (e.toHomeomorph ⟨0,zero_mem_crossBall _⟩ : Fin nr → ℝ) = J (x,t) ∧ U ∈ 𝓝[D.M] (J (x,t)) := by
  let m := ni+nr-d-1
  have hdim : ni+nr-d = m+1 := by dsimp [m]; omega
  have hsub : J '' continuedBase k ⊆ D.M := fun _ ⟨p,hp,he⟩ => he ▸ (hm hp).1
  have hmem : (x,t) ∈ continuedBase k := ⟨hx,ht.1.le,ht.2.le⟩
  have hL := (isPLManifold_continuedBase k).of_plEquiv
    (PLEquiv.ofInjOn (continuedBase_poly k) hJ.isPLOn hi)
  have hM := D.M_mfd
  have hInt := D.isPLInteriorPoint_of_mem_openSlice (hm hmem)
  rw [hdim] at hM hInt ⊢
  exact exists_interiorPairChart (by dsimp [m]; omega) hM hL hsub ⟨_,hmem,rfl⟩ hInt
    (isPLInteriorPoint_continuedImage hJ hi hx ht)

end TopComb.MW.LinearFrame.LML
