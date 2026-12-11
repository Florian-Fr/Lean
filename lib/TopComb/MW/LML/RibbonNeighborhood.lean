module

public import TopComb.MW.LML.AssemblyProduct
public import TopComb.MW.LML.BlockFraming
public import TopComb.PLMfd.NbhdCompareFix
public import TopComb.Unknot.LinkBoundary
public import TopComb.Unknot.CubeForms
public import TopComb.Unknot.ExpansionInv

@[expose] public section

/-!
# Comparing small normal ribbons on the boundary of the moving disk

An embedded product ribbon in a manifold of the same dimension contains a
neighborhood of every point off its transverse boundary. Its transverse sup norm
therefore extends by one outside the ribbon as a PL neighborhood function.
Two embedded ribbons with the same zero section have ambiently PL-equivalent
small-radius neighborhoods, by relative sublevel comparison.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti TopComb.UKCollar

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M R : Set E}

/-- The closed radius-`t` subribbon with its actual coordinates. -/
def ribbonRadius (r : PLEquiv (diskRim k p) R) (t : ℝ) : Set E :=
  {y | ∃ u : diskRim k p, (r.toHomeomorph u : E) = y ∧ ‖u.val.2‖ ≤ t}

omit [FiniteDimensional ℝ E] in
theorem ribbonRadius_subset (r : PLEquiv (diskRim k p) R) (t : ℝ) : ribbonRadius r t ⊆ R := by
  rintro _ ⟨u,rfl,_⟩
  exact (r.toHomeomorph u).property

private theorem exists_baseBall (x : CubeBd (k+1)) :
    ∃ H ⊆ CubeBd (k+1), IsPLBallE k H ∧ x.val ∈ H ∧ x.val ∉ plBoundary k H := by
  have hs := isPLSphere_sphere k
  obtain ⟨H, hm, hb, hn⟩ := hs.isPLManifold.2 x x.property
  have hx := mem_of_mem_nhdsWithin x.property hn
  refine ⟨H,hm,hb,hx,?_⟩
  cases k with
  | zero => rw [plBoundary_zero]; exact notMem_empty _
  | succ n =>
    rw [← hb.plManifoldBoundary_eq, mem_plManifoldBoundary_iff_of_mem_nhdsWithin hm hx hn,
      hs.plManifoldBoundary_eq_empty]
    exact notMem_empty _

private theorem cubeProd_isBall (n p : ℕ) : IsPLBallE (n+p) (Cube n ×ˢ Cube p) := by
  have he : Cube n ×ˢ Cube p = closedBall (0 : (Fin n → ℝ) × (Fin p → ℝ)) 1 := by
    ext z
    simp only [Cube, mem_prod, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact he.symm ▸ isPLBall_closedBall_prod n p

omit [FiniteDimensional ℝ E] in
/-- Invariance of domain on product-ball charts of the rim. -/
theorem ribbon_mem_nhdsWithin (hp : 0 < p) (hM : IsPLManifold (k+p) M)
    (r : PLEquiv (diskRim k p) R) (hRM : R ⊆ M) (u : diskRim k p) (hy : ‖u.val.2‖ < 1) :
    R ∈ 𝓝[M] (r.toHomeomorph u : E) := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨H,hHs,hH,hxH,hx⟩ := exists_baseBall (⟨u.val.1,u.property.1⟩ : CubeBd (k+1))
    let a := (isPLBall_closedBall k).some.symm.trans hH.some
    obtain ⟨b,hb⟩ := exists_product_map a (PLEquiv.refl (Cube (p+1)))
    let U := H ×ˢ Cube (p+1)
    have hU : U ⊆ diskRim k (p+1) := Set.prod_mono_left hHs
    let V : Set E := {y | ∃ z : diskRim k (p+1), (z : (Fin (k+1) → ℝ) × (Fin (p+1) → ℝ)) ∈ U ∧
        y = (r.toHomeomorph z : E)}
    have hVR : V ⊆ R := r.image_subset U
    let e := r.restrictPair hU hVR (r.mapsPair_image U)
    let c := b.trans e
    have hB := (cubeProd_isBall k (p+1)).of_plEquiv c
    let x := a.toHomeomorph.symm ⟨u.val.1,hxH⟩
    have hax : (a.toHomeomorph x : Fin (k+1) → ℝ) = u.val.1 :=
      congrArg Subtype.val (a.toHomeomorph.apply_symm_apply _)
    have hxn : x.val ∈ ball 0 1 := by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.property) fun h => hx ?_
      have hs : x.val ∈ plBoundary k (Cube k) := (plBoundary_closedBall k).symm ▸ mem_sphere_zero_iff_norm.2 h
      change u.val.1 ∈ plBoundary k H
      rw [← hax]
      exact (a.image_plBoundary (isPLBall_closedBall k) x).2 hs
    let z : Cube k ×ˢ Cube (p+1) := ⟨(x.val,u.val.2),x.property,u.property.2⟩
    have hbz : b.toHomeomorph z = ⟨u.val,hxH,u.property.2⟩ := Subtype.ext ((hb z).trans (Prod.ext hax rfl))
    have hez : (c.toHomeomorph z : E) = r.toHomeomorph u := by
      change (e.toHomeomorph (b.toHomeomorph z) : E) = _
      rw [hbz, PLEquiv.restrictPair_apply]
    have hzn : z.val ∉ plBoundary (k+(p+1)) (Cube k ×ˢ Cube (p+1)) := by
      rw [plBoundary_eq_frontier_of_finrank (by simp [Module.finrank_prod]) (cubeProd_isBall k (p+1))
        ((isClosed_closedBall.prod isClosed_closedBall) : IsClosed (Cube k ×ˢ Cube (p+1)))]
      intro h
      apply h.2
      rw [interior_prod_eq]
      change z.val.1 ∈ interior (closedBall 0 1) ∧ z.val.2 ∈ interior (closedBall 0 1)
      rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
      exact ⟨hxn, mem_ball_zero_iff.2 hy⟩
    rw [← hez]
    exact Filter.mem_of_superset (mem_nhdsWithin_of_not_mem_plBoundary hM hB (hVR.trans hRM)
      (c.toHomeomorph z).property (fun h => hzn ((c.image_plBoundary (cubeProd_isBall k (p+1)) z).1 h))) hVR

/-- The radius gauge of a compact product ribbon on its entire ambient manifold. -/
theorem exists_ribbonGauge (hp : 0 < p) (hM : IsPLManifold (k+p) M)
    (r : PLEquiv (diskRim k p) R) (hRM : R ⊆ M) :
    ∃ ψ : E → ℝ, IsNbhdFn M (ribbonRadius r 0) ψ ∧
      (∀ u : diskRim k p, ψ (r.toHomeomorph u : E) = ‖u.val.2‖) ∧
      ∀ t : ℝ, t < 1 → {y ∈ M | ψ y ≤ t} = ribbonRadius r t := by
  classical
  obtain ⟨_,g,_,hg,_,_,_,_,_,hge⟩ := exists_maps' r
  let B := closure (M \ R)
  have hR := r.isCompactPolyhedron (UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 1).isCompactPolyhedron)
  have hB : IsCompactPolyhedron B := isCompactPolyhedron_closure_sdiff hM.1 hR
  let ψ (y : E) := if y ∈ R then ‖(g y).2‖ else 1
  have hval (u : diskRim k p) : ψ (r.toHomeomorph u) = ‖u.val.2‖ := by
    simp only [ψ, (r.toHomeomorph u).property, ↓reduceIte, hge _ (r.toHomeomorph u).property]
    change ‖((r.toHomeomorph.symm (r.toHomeomorph u)).val).2‖ = _
    rw [Homeomorph.symm_apply_apply]
  have hψ : TauCeti.IsPLOn ψ M := by
    have he : R ∪ B = M := by
      apply Subset.antisymm (union_subset hRM (closure_minimal sdiff_subset hM.1.isClosed))
      intro y hy
      by_cases h : y ∈ R
      · exact Or.inl h
      · exact Or.inr (subset_closure ⟨hy,h⟩)
    rw [← he]
    apply isPLOn_union hR hB
    · have h₂ : TauCeti.IsPLOn (fun y => (g y).2) R := (isPLOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (Fin (k+1) → ℝ) (Fin p → ℝ)).toContinuousAffineMap univ).comp hg (mapsTo_univ _ _)
      exact ((isPLOn_norm univ).comp h₂ (mapsTo_univ _ _)).congr fun y hy => by simp [ψ,hy]
    · refine (isPLOn_const' 1 B).congr fun y hy => ?_
      by_cases h : y ∈ R
      · let u := r.toHomeomorph.symm ⟨y,h⟩
        have he : (r.toHomeomorph u : E) = y := congrArg Subtype.val (r.toHomeomorph.apply_symm_apply _)
        rw [← he, hval]
        exact (lt_or_eq_of_le (mem_closedBall_zero_iff.1 u.property.2)).resolve_left fun hy' => by
          have hn := ribbon_mem_nhdsWithin hp hM r hRM u hy'
          rw [he] at hn
          obtain ⟨U,hUo,hyU,hUM⟩ := mem_nhdsWithin.1 hn
          obtain ⟨w,hw,hwM,hwR⟩ := mem_closure_iff.1 hy U hUo hyU
          exact hwR (hUM ⟨hw,hwM⟩)
      · simp [ψ,h]
  have hnon (y : E) : 0 ≤ ψ y := by
    by_cases h : y ∈ R <;> simp [ψ,h]
  have hlev (t : ℝ) (ht : t < 1) : {y ∈ M | ψ y ≤ t} = ribbonRadius r t := by
    ext y
    constructor
    · rintro ⟨_,hy⟩
      have hyR : y ∈ R := by
        by_contra h
        simp only [ψ,h,↓reduceIte] at hy
        exact ht.not_ge hy
      let u := r.toHomeomorph.symm ⟨y,hyR⟩
      have he : (r.toHomeomorph u : E) = y := congrArg Subtype.val (r.toHomeomorph.apply_symm_apply _)
      exact ⟨u,he,(hval u).symm ▸ he.symm ▸ hy⟩
    · rintro ⟨u,rfl,hu⟩
      exact ⟨hRM (r.toHomeomorph u).property,(hval u).symm ▸ hu⟩
  refine ⟨ψ, ⟨hψ,fun y _ => hnon y,fun y hy => ?_⟩, hval, hlev⟩
  rw [← hlev 0 zero_lt_one]
  exact ⟨fun he => ⟨hy,he.le⟩, fun h => h.2.antisymm (hnon y)⟩

omit [FiniteDimensional ℝ E] in
/-- Agreement of two ribbon charts on the zero section identifies their radius-zero sets. -/
theorem ribbonRadius_zero_eq {R' : Set E} (r : PLEquiv (diskRim k p) R) (s : PLEquiv (diskRim k p) R')
    (same : ∀ x : CubeBd (k+1), (r.toHomeomorph (zeroOfRim x p) : E) = s.toHomeomorph (zeroOfRim x p)) :
    ribbonRadius r 0 = ribbonRadius s 0 := by
  have inc {X Y : Set E} (f : PLEquiv (diskRim k p) X) (g : PLEquiv (diskRim k p) Y)
      (eq : ∀ x : CubeBd (k+1), (f.toHomeomorph (zeroOfRim x p) : E) = g.toHomeomorph (zeroOfRim x p)) :
      ribbonRadius f 0 ⊆ ribbonRadius g 0 := by
    rintro _ ⟨u,rfl,hu⟩
    have he : u = zeroOfRim ⟨u.val.1,u.property.1⟩ p := Subtype.ext (Prod.ext rfl (norm_le_zero_iff.1 hu))
    exact ⟨u,he ▸ (eq _).symm,hu⟩
  exact Subset.antisymm (inc r s same) (inc s r fun x => (same x).symm)

/-- Relative regular-neighborhood comparison on the whole ambient manifold. The map fixes
the zero section pointwise and preserves every member of the specified finite family. -/
theorem eventually_ribbonRadius_equiv {R' : Set E} (hp : 0 < p) (hM : IsPLManifold (k+p) M)
    (r : PLEquiv (diskRim k p) R) (s : PLEquiv (diskRim k p) R') (hrM : R ⊆ M) (hsM : R' ⊆ M)
    (same : ribbonRadius r 0 = ribbonRadius s 0) {ι : Type*} [Finite ι] (V : ι → Set E)
    (hV : ∀ i, IsCompactPolyhedron (V i)) (hVM : ∀ i, V i ⊆ M) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ e : PLEquiv M M, e.MapsPair (ribbonRadius r t) (ribbonRadius s t) ∧
      (∀ x : M, (x : E) ∈ ribbonRadius r 0 → (e.toHomeomorph x : E) = x) ∧ ∀ i, e.MapsPair (V i) (V i) := by
  classical
  obtain ⟨ψ,hψ,_,hψt⟩ := exists_ribbonGauge hp hM r hrM
  obtain ⟨χ,hχ,_,hχt⟩ := exists_ribbonGauge hp hM s hsM
  have hZ (x) (hx : x ∈ M) : ψ x = 0 ↔ χ x = 0 := (hψ.2.2 x hx).trans (same ▸ (hχ.2.2 x hx).symm)
  have hpoly : IsCompactPolyhedron (ribbonRadius r 0) := (hψt 0 zero_lt_one) ▸
    isCompactPolyhedron_sublevel hM.1 hψ.1 hψ.2.1 0
  have h0 : ribbonRadius r 0 ⊆ M := (ribbonRadius_subset r 0).trans hrM
  have heq (x) (hx : x ∈ ribbonRadius r 0) : ψ x = χ x :=
    ((hψ.2.2 x (h0 hx)).2 hx).trans ((hχ.2.2 x (h0 hx)).2 (same ▸ hx)).symm
  have he := eventually_exists_sublevel_equiv_fix_agree hM.1 hψ.1 hχ.1 hψ.2.1 hχ.2.1 hZ hV hVM hpoly h0 heq
  filter_upwards [he,Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨f,g,hf,hg,hm,hm',hl,hr,hlev,hmark,hfix⟩ ht
  refine ⟨PLEquiv.ofInverse f g hf hg hm hm' hl hr, fun x => ?_, fun x hx => (hfix _ hx).1,
    fun i x => hmark i _ x.property⟩
  rw [← hψt _ ht.2, ← hχt _ ht.2]
  exact ⟨fun z => ⟨x.property, ((hlev _ x.property).1).2 z.2⟩,
    fun z => ⟨hm x.property, ((hlev _ x.property).1).1 z.2⟩⟩

end TopComb.MW.LinearFrame.LML
