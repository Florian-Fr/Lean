module

public import TopComb.MW.LML.TubeStable
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
public import TauCeti.Topology.PL.Compact
public import TopComb.Unknot.GaugeChart

@[expose] public section

/-!
# A stable normal product of the embedded double

Given a PL embedding of the doubled base in the open slice, construct an actual
product of the correct stabilized dimension in the stabilized slice. A shear moves
the zero section to the graph of a standard embedding of the doubled base, and a
second shear straightens that graph. This needs a PL extension from a compact
subpolyhedron and the stable Euclidean charts for the source and the slice.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Geometry

section Extension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend a PL map from a compact subpolyhedron to a surrounding compact
polyhedron. An adapted subdivision makes the original map affine on every simplex
of the subpolyhedron. Interpolation therefore preserves all its values there. -/
theorem exists_plExtension {X K : Set E} (hX : IsCompactPolyhedron X) (hK : IsCompactPolyhedron K)
    (hXK : X ⊆ K) {f : E → F} (hf : IsPiecewiseAffineOn f X) :
    ∃ g : E → F, IsPiecewiseAffineOn g K ∧ EqOn g f X := by
  classical
  obtain ⟨K₀,h₀⟩ := hK
  obtain ⟨S,hSf,hS,hXS⟩ := isCompactPolyhedron_iff_cells.mp hX
  have : Finite S := hSf.to_subtype
  obtain ⟨T,hT,hTf,had,haf⟩ := exists_isSubdivision_adapted h₀.1
    (D:=fun j : S => j.val) (fun j => (hS j j.2).1) (f:=fun _ : Unit => f) (fun _ => hf)
  have hcarrier : T.space = K := hT.space_eq.trans h₀.2
  have : Finite T.faces := hTf.to_subtype
  obtain ⟨g,_,_,hg⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine T (locallyFinite_of_finite _) f
  choose P hPv hP using hg
  refine ⟨g, ?_, ?_⟩
  · refine isPiecewiseAffineOn_of_finite (ι := T.faces)
      (C := fun j => convexHull ℝ ((j.val : Finset E) : Set E))
      (A := fun j => P j.val j.property)
      (fun j => AffineIndependent.isConvexPolyhedron_convexHull (T.indep j.2)) ?_
      (fun j _ hz => hP j.1 j.2 hz.2)
    intro x hx
    obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp (hcarrier ▸ hx)
    exact mem_iUnion.mpr ⟨⟨s,hs⟩, hxs⟩
  · intro x hx
    have hxT : x ∈ T.space := hcarrier ▸ hXK hx
    obtain ⟨t, ⟨ht,hxt⟩, _⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxT
    obtain ⟨s,hs,hxs⟩ := mem_sUnion.mp (hXS ▸ hx)
    have htX : convexHull ℝ (t : Set E) ⊆ X := fun y hy =>
      hXS ▸ mem_sUnion.mpr ⟨s,hs,had t ht ⟨s,hs⟩ ⟨x,hxt,hxs⟩ hy⟩
    obtain ⟨B,hB⟩ := haf t ht htX ()
    have hv : EqOn (P t ht) B (t : Set E) := fun v h =>
      (hPv t ht h).trans (hB (subset_convexHull ℝ _ h))
    have hxt' := intrinsicInterior_subset hxt
    exact (hP t ht hxt').trans ((AffineMap.eqOn_affineSpan (f := (P t ht).toAffineMap)
      (g := B.toAffineMap) hv (convexHull_subset_affineSpan _ hxt')).trans (hB hxt').symm)

end Extension

section Graph

variable {E F H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Stabilize an embedding in an open Euclidean cube by the ambient directions of
another embedding with a product neighborhood. The center agrees pointwise with
the original embedding in the first factor and is zero in the second factor. -/
theorem exists_stableGraphProduct {n : ℕ} {X : Set E} {U : Set H} {V : Set F}
    (hX : IsCompactPolyhedron X) (C : PLEquiv (X ×ˢ U) V) {K : Set H} (hK : IsCompact K)
    (hKU : K ⊆ U) {t₀ : H} (ht₀ : t₀ ∈ K)
    {J : E → Fin n → ℝ} (hJ : IsPiecewiseAffineOn J X) (hJi : InjOn J X)
    {W : Set (Fin n → ℝ)} (hW : IsOpen W) (hWK : W ⊆ ball 0 1) (hJm : MapsTo J X W) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : (E × H) × (Fin n → ℝ) → (Fin n → ℝ) × F,
      IsPiecewiseAffineOn B ((X ×ˢ K) ×ˢ closedBall 0 r) ∧
      InjOn B ((X ×ˢ K) ×ˢ closedBall 0 r) ∧
      MapsTo B ((X ×ˢ K) ×ˢ closedBall 0 r) (W ×ˢ univ) ∧
      ∀ x ∈ X, B ((x,t₀),0) = (J x,0) := by
  obtain ⟨c,ci,hc,hci,hcm,hcim,hcl,hcr,_⟩ := UKCollar.exists_maps' C
  let L := J '' X
  have hL : IsCompactPolyhedron L := hX.image hJ.isPLOn
  have hLW : L ⊆ W := image_subset_iff.mpr hJm
  obtain ⟨r,hr,hnear⟩ := hL.isCompact.exists_cthickening_subset_open hW hLW
  let J' := PLEquiv.ofInjOn' hX hJ.isPLOn hJi (rfl : J '' X = L)
  obtain ⟨j,hj,hjl⟩ := J'.exists_isPLOn_invFun
  have hjm : MapsTo j L X := by
    intro y hy
    rw [hjl ⟨y,hy⟩]
    exact Subtype.coe_prop _
  have hjJ (x : E) (hx : x ∈ X) : j (J x) = x := by
    have hz := hjl (J'.toHomeomorph ⟨x,hx⟩)
    simpa [J', PLEquiv.ofInjOn'_apply] using hz
  let sectionMap : (Fin n → ℝ) → E × H := fun y => (j y,t₀)
  have hsec : IsPiecewiseAffineOn sectionMap L := (hj.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hL.isCompact).prodMk (isPiecewiseAffineOn_vconst t₀ L)
  have hmsec : MapsTo sectionMap L (X ×ˢ K) := fun _ hy => ⟨hjm hy,ht₀⟩
  have hc' := (hc.mono (Set.prod_mono_right hKU)).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    (hX.isCompact.prod hK)
  obtain ⟨l,hl,hagree⟩ := exists_plExtension hL (isCell_closedBall_zero (q:=n) 1).isCompactPolyhedron
    (hLW.trans (hWK.trans ball_subset_closedBall)) (hc'.comp hsec hmsec)
  let P := (X ×ˢ K) ×ˢ (closedBall 0 r : Set (Fin n → ℝ))
  let base : (E × H) × (Fin n → ℝ) → (Fin n → ℝ) := fun p => J p.1.1 + p.2
  have hm : MapsTo base P W := by
    intro p hp
    apply hnear
    apply mem_cthickening_of_dist_le (base p) (J p.1.1) r L ⟨_,hp.1.1,rfl⟩
    simpa only [base, dist_eq_norm, add_sub_cancel_left] using mem_closedBall_zero_iff.mp hp.2
  have hfst := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (E × H) (Fin n → ℝ)).toContinuousAffineMap P
  have hsnd := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (E × H) (Fin n → ℝ)).toContinuousAffineMap P
  have hJp : IsPiecewiseAffineOn (fun p : (E × H) × (Fin n → ℝ) => J p.1.1) P :=
    hJ.comp (hfst.clm_comp (ContinuousLinearMap.fst ℝ E H)) (fun _ hp => hp.1.1)
  have hbase : IsPiecewiseAffineOn base P := hJp.vadd hsnd
  let B : (E × H) × (Fin n → ℝ) → (Fin n → ℝ) × F := fun p => (base p,c p.1 - l (base p))
  have hdiff := ((hc'.comp hfst (fun _ hp => hp.1)).prodMk
    (hl.comp hbase (hm.mono_right (hWK.trans ball_subset_closedBall)))).clm_comp
      (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)
  refine ⟨r,hr,B,hbase.prodMk hdiff, ?_,
    (fun _ hp => ⟨hm hp,mem_univ _⟩), ?_⟩
  · rintro ⟨p,v⟩ hp ⟨q,w⟩ hq h
    obtain ⟨hb,hc'⟩ := Prod.mk.inj h
    change c p - l (base (p,v)) = c q - l (base (q,w)) at hc'
    rw [hb] at hc'
    have h' : c p = c q := sub_left_inj.mp hc'
    have hpq := (hcl _ ⟨hp.1.1,hKU hp.1.2⟩).symm.trans ((congrArg ci h').trans (hcl _ ⟨hq.1.1,hKU hq.1.2⟩))
    subst q
    change J p.1 + v = J p.1 + w at hb
    exact Prod.ext rfl (add_left_cancel hb)
  · intro x hx
    change (J x + 0, c (x,t₀) - l (J x+0)) = (J x,0)
    rw [add_zero, hagree (mem_image_of_mem J hx)]
    simp only [Function.comp_apply, sectionMap, hjJ x hx, sub_self]

end Graph

end TopComb.MW.LinearFrame.LML
