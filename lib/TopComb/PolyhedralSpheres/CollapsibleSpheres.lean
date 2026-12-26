module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TopComb.Unknot.AmbientStar
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TopComb.HW.FKTLemma5Balls
import TopComb.LocalHomology.VertexStar
import TopComb.MW.LML.GeneralPositionFilling
import TopComb.StellarMoves.PLManifold
import TopComb.Unknot.ConeTrick
import TopComb.Unknot.CornerC2
import TopComb.Unknot.LinkBoundary
import TopComb.Unknot.SublevelBall

/-!
# Closed combinatorial manifolds that are collapsible without a facet

Let `K` be a finite simplicial complex in which the links of the vertices are combinatorial spheres
of dimension `n`, and let `t` be a face of dimension `n + 1`. If the complex that is left after the
removal of `t` is collapsible, then `K` is a combinatorial sphere of dimension `n + 1`.

In the polyhedron of `K` the points for which the least of the barycentric coordinates of `t` is at
most `ε` form a neighbourhood of the polyhedron of the smaller complex. It is a PL ball if `ε` is
small, since the complex is collapsible. The points for which this coordinate is at least `ε` form a
simplex in the interior of `t`. The two balls have the same boundary.

## Main results

* `TopComb.isPLInteriorPoint_realizedCoords`: the points of the polyhedron of a closed
  combinatorial manifold are PL interior points.
* `TopComb.isCombinatorialSphere_of_collapsible_deletion`: **a closed combinatorial manifold that
  is collapsible after the removal of a facet is a combinatorial sphere.**

## References

* J. H. C. Whitehead, *Simplicial spaces, nuclei and m-groups*, Proc. London Math. Soc. 45 (1939),
  243–327.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer, 1972,
  Chapter 3.
-/

@[expose] public section

open Set Metric Topology Filter PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb

section InteriorPoints

open LocalHomology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

private theorem realizedCoords_eq_coordSpace (K : PreAbstractSimplicialComplex ι) :
    realizedCoords K = coordSpace K := by
  ext z
  rw [mem_realizedCoords_iff]
  have : (Finset.univ.filter fun i => z i ≠ 0) = carrier z := by
    ext i
    simp
  rw [this]
  rfl

omit [DecidableEq ι] in
private theorem coordSpace_mono {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    coordSpace K ⊆ coordSpace L := fun _ hx => ⟨hx.1, hx.2.1, h hx.2.2⟩

/-- **Closed combinatorial manifolds have no boundary points.** If the links of the vertices of `K`
are combinatorial spheres of dimension `n`, then every point of the polyhedron of `K` is a PL
interior point of dimension `n + 1`. -/
theorem isPLInteriorPoint_realizedCoords
    (hK : ∀ v, {v} ∈ K → IsCombinatorialSphere (link K {v}) n) {x : ι → ℝ}
    (hx : x ∈ realizedCoords K) : IsPLInteriorPoint (n + 1) (realizedCoords K) x := by
  rw [realizedCoords_eq_coordSpace] at hx ⊢
  obtain ⟨v, hv⟩ := carrier_nonempty ⟨x, hx⟩
  have hxv : 0 < x v := (hx.1 v).lt_of_ne' (mem_carrier.1 hv)
  have hvK : {v} ∈ K := singleton_mem_of_coord_pos (x := ⟨x, hx⟩) hxv
  set p : ι → ℝ := (vertexPoint hvK).1 with hp
  have hpv : p v = 1 := by simp [hp, vertexPoint]
  have hpw : ∀ w, w ≠ v → p w = 0 := fun w hw => by simp [hp, vertexPoint, hw]
  set L := coordSpace (link K {v}) with hL
  have hLv : ∀ y ∈ L, y v = 0 := fun y hy => coord_eq_zero_of_link ⟨y, hy⟩
  have hLs : IsPLSphere n L := by
    rw [hL, ← realizedCoords_eq_coordSpace]
    exact isPLSphere_realizedCoords_of_isCombinatorialSphere (hK v hvK)
  have hinj : IsConeInjective p L := by
    intro y hy y' hy' t _ t' _ h
    have h1 := congrFun h v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLv y hy, hLv y' hy', hpv] at h1
    obtain rfl : t = t' := by linarith
    by_cases ht : t = 0
    · exact .inl ⟨ht, ht⟩
    · exact .inr ⟨rfl, smul_right_injective _ ht (add_right_cancel h)⟩
  have hsub : coneSet p L ⊆ coordSpace K := by
    rintro _ ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    rcases ht0.eq_or_lt with rfl | ht0
    · rw [zero_smul, sub_zero, one_smul, zero_add]
      exact (vertexPoint hvK).2
    rcases ht1.eq_or_lt with rfl | ht1
    · simpa using coordSpace_mono link_le hy
    have h1 : t • y + (1 - t) • p = rayPoint v y ((1 - t) / t) := by
      funext w
      have h2 : 1 + (1 - t) / t = 1 / t := by
        field_simp
        ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rayPoint, h2]
      by_cases hw : w = v
      · rw [hw, hpv, hLv y hy, ite_eq_left rfl]
        field_simp
      · rw [hpw w hw, ite_eq_right hw]
        field_simp
        ring
    rw [h1]
    exact rayPoint_mem ⟨y, hy⟩ (div_pos (by linarith) ht0)
  have hnhds : coneSet p L ∈ 𝓝[coordSpace K] x := by
    have h1 : {y : ι → ℝ | 0 < y v} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_apply v)).mem_nhds hxv
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hyv hy
    have hyv : 0 < y v := hyv
    rcases (coord_le_one ⟨y, hy⟩ v).eq_or_lt with h2 | h2
    · obtain ⟨l, hl⟩ := hLs.nonempty
      refine ⟨l, hl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [zero_smul, sub_zero, one_smul, zero_add]
      exact (eq_one_iff ⟨y, hy⟩ v).1 h2
    · have h2 : y v < 1 := h2
      refine ⟨linkPoint v y, linkPoint_mem (x := ⟨y, hy⟩) hyv h2, 1 - y v,
        ⟨by linarith, by linarith⟩, ?_⟩
      funext w
      have h3 : 1 - y v ≠ 0 := (sub_pos.2 h2).ne'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, linkPoint]
      by_cases hw : w = v
      · rw [hw, hpv, ite_eq_left rfl]
        ring
      · rw [hpw w hw, ite_eq_right hw]
        field_simp
        ring
  refine ⟨coneSet p L, hsub, hLs.isPLBall_coneSet hinj, hnhds, fun h => ?_⟩
  rw [plBoundary_coneSet hLs hinj] at h
  exact hxv.ne' (hLv x h)

end InteriorPoints

section Simplex

variable {s n : ℕ} {K : PreAbstractSimplicialComplex (Fin s)} {t : Finset (Fin s)}

/-- The points of the polyhedron of `K` for which the barycentric coordinates of the vertices of
the facet `t` are at least `ε` form a ball, and its boundary consists of the points for which the
least of these coordinates is `ε`. -/
private theorem isPLBall_innerSimplex (ht : t ∈ K) (htc : t.card = n + 2)
    (hfacet : ∀ σ ∈ K, t ⊆ σ → σ = t) (hne : t.Nonempty) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : (n + 2) * ε < 1) :
    IsPLBallE (n + 1) {y ∈ realizedCoords K | ε ≤ t.inf' hne y} ∧
      plBoundary (n + 1) {y ∈ realizedCoords K | ε ≤ t.inf' hne y} =
        {y ∈ realizedCoords K | t.inf' hne y = ε} := by
  let v : Fin (n + 2) → Fin s := fun j => (t.equivFin.symm (Fin.cast htc.symm j)).1
  have hv : Function.Injective v := fun i j h =>
    Fin.cast_injective _ (t.equivFin.symm.injective (Subtype.ext h))
  have hvt : ∀ i, i ∈ t ↔ ∃ j, v j = i := by
    refine fun i => ⟨fun hi => ⟨Fin.cast htc (t.equivFin ⟨i, hi⟩), by simp [v]⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact (t.equivFin.symm _).2
  let A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) j).smulRight
      (Pi.single (v j) (1 : ℝ) : Fin s → ℝ)
  have hA (p : Fin (n + 2) → ℝ) (i : Fin s) :
      A p i = ∑ j, p j * (Pi.single (v j) (1 : ℝ) : Fin s → ℝ) i := by
    simp [A, Finset.sum_apply]
  have hAv (p : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : A p (v k) = p k := by
    rw [hA, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne (fun h => hj (hv h).symm), mul_zero]
    · simp
  have hAn (p : Fin (n + 2) → ℝ) {i : Fin s} (hi : i ∉ t) : A p i = 0 := by
    rw [hA]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne (fun h => hi ((hvt i).2 ⟨j, h.symm⟩)), mul_zero]
  have hsumt (y : Fin s → ℝ) (hy : ∀ i ∉ t, y i = 0) : ∑ i, y i = ∑ k, y (v k) := by
    rw [← Finset.sum_subset (Finset.subset_univ t) fun i _ hi => hy i hi]
    symm
    refine Finset.sum_bij (fun k _ => v k) (fun k _ => (hvt _).2 ⟨k, rfl⟩)
      (fun _ _ _ _ h => hv h) (fun i hi => ?_) fun _ _ => rfl
    obtain ⟨j, hj⟩ := (hvt i).1 hi
    exact ⟨j, Finset.mem_univ _, hj⟩
  set c : ℝ := 1 - (n + 2) * ε with hc
  have hc0 : 0 < c := by linarith
  let g : (Fin (n + 2) → ℝ) →ᴬ[ℝ] (Fin s → ℝ) :=
    (c • A).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (ε • A 1)
  have hg (p : Fin (n + 2) → ℝ) (i : Fin s) : g p i = c * A p i + ε * A 1 i := by simp [g]
  have hgv (p : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : g p (v k) = c * p k + ε := by
    rw [hg, hAv, hAv, Pi.one_apply, mul_one]
  have hgn (p : Fin (n + 2) → ℝ) {i : Fin s} (hi : i ∉ t) : g p i = 0 := by
    rw [hg, hAn p hi, hAn 1 hi]
    ring
  have hginj : Function.Injective g := fun p q h => by
    funext k
    have := congrFun h (v k)
    rw [hgv, hgv] at this
    exact mul_left_cancel₀ hc0.ne' (add_right_cancel this)
  have hinf (p : Fin (n + 2) → ℝ) (hp : ∀ k, 0 ≤ p k) : ε ≤ t.inf' hne (g p) := by
    refine Finset.le_inf' _ _ fun i hi => ?_
    obtain ⟨k, rfl⟩ := (hvt i).1 hi
    rw [hgv]
    linarith [mul_nonneg hc0.le (hp k)]
  have himage : g '' stdFace (Finset.univ : Finset (Fin (n + 2))) =
      {y ∈ realizedCoords K | ε ≤ t.inf' hne y} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp0, hp1, -⟩ := mem_stdFace_iff.1 hp
      refine ⟨mem_realizedCoords_iff.2 ⟨fun i => ?_, ?_, ?_⟩, hinf p hp0⟩
      · by_cases hi : i ∈ t
        · obtain ⟨k, rfl⟩ := (hvt i).1 hi
          rw [hgv]
          linarith [mul_nonneg hc0.le (hp0 k)]
        · rw [hgn p hi]
      · rw [hsumt _ fun i hi => hgn p hi]
        simp only [hgv, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
        push_cast
        ring
      · convert ht using 1
        ext i
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
        refine ⟨fun h => by_contra fun hi => h (hgn p hi), fun hi => ?_⟩
        obtain ⟨k, rfl⟩ := (hvt i).1 hi
        rw [hgv]
        have := mul_nonneg hc0.le (hp0 k)
        positivity
    · rintro ⟨hy, hyε⟩
      obtain ⟨hy0, hy1, hyK⟩ := mem_realizedCoords_iff.1 hy
      have hyt : ∀ i ∈ t, ε ≤ y i := fun i hi => hyε.trans (Finset.inf'_le _ hi)
      have hcar := hfacet _ hyK fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i, (hε0.trans_le (hyt i hi)).ne'⟩
      have hyn : ∀ i ∉ t, y i = 0 := fun i hi => by
        by_contra h
        exact hi (hcar ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      have hyv : ∀ k, ε ≤ y (v k) := fun k => hyt _ ((hvt _).2 ⟨k, rfl⟩)
      refine ⟨fun k => (y (v k) - ε) / c, mem_stdFace_iff.2 ⟨fun k => ?_, ?_, by simp⟩, ?_⟩
      · exact div_nonneg (sub_nonneg.2 (hyv k)) hc0.le
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hsumt y hyn, hy1, div_eq_one_iff_eq hc0.ne']
        simp [hc]
      · funext i
        by_cases hi : i ∈ t
        · obtain ⟨k, rfl⟩ := (hvt i).1 hi
          rw [hgv, mul_div_cancel₀ _ hc0.ne']
          ring
        · rw [hgn _ hi, hyn i hi]
  have hball := isPLBall_stdFace_univ n
  have hpoly : IsCompactPolyhedron (stdFace (Finset.univ : Finset (Fin (n + 2)))) :=
    (isCell_stdFace _).isCompactPolyhedron
  let e := PLEquiv.ofInjOn' hpoly (TauCeti.isPLOn_continuousAffineMap g _) hginj.injOn himage
  have he (p) : (e.toHomeomorph p : Fin s → ℝ) = g p := PLEquiv.ofInjOn'_apply _ _ _ _ _
  refine ⟨hball.of_plEquiv e, ?_⟩
  rw [e.plBoundary_target hball]
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := (mem_plBoundary_stdFace_iff p.2).1 hp
    have h1 := (e.toHomeomorph p).2
    refine ⟨h1.1, le_antisymm ?_ h1.2⟩
    refine (Finset.inf'_le _ ((hvt _).2 ⟨k, rfl⟩)).trans_eq ?_
    rw [he, hgv, hk]
    ring
  · rintro ⟨hy, hyε⟩
    have h1 : y ∈ g '' stdFace (Finset.univ : Finset (Fin (n + 2))) := by
      rw [himage]
      exact ⟨hy, hyε.ge⟩
    obtain ⟨p, hp, rfl⟩ := h1
    refine ⟨⟨p, hp⟩, (mem_plBoundary_stdFace_iff hp).2 ?_, (he ⟨p, hp⟩).symm⟩
    obtain ⟨i, hi, h2⟩ := Finset.exists_mem_eq_inf' hne (g p)
    obtain ⟨k, rfl⟩ := (hvt i).1 hi
    rw [hyε, hgv] at h2
    exact ⟨k, (mul_eq_zero.1 (by linarith : c * p k = 0)).resolve_left hc0.ne'⟩

private theorem isCombinatorialSphere_of_collapsible_deletion_fin
    (hK : ∀ v, {v} ∈ K → IsCombinatorialSphere (link K {v}) n) (ht : t ∈ K)
    (htc : t.card = n + 2) (hcol : PreAbstractSimplicialComplex.Collapsible (deletion K t)) :
    IsCombinatorialSphere K (n + 1) := by
  have hman : IsCombinatorialManifold K (n + 1) :=
    isCombinatorialManifold_succ_iff.2 fun v hv => .inl (hK v hv)
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  have hfacet : ∀ σ ∈ K, t ⊆ σ → σ = t := fun σ hσ h => by
    have : σ.card - 1 ≤ n + 1 := by
      exact_mod_cast dimension_le_iff.1 hman.dimension_le σ hσ
    exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
  set M := realizedCoords K
  have hM : IsPLManifold (n + 1) M := isPLManifold_realizedCoords hman
  set X := realizedCoords (deletion K t)
  let ψ : (Fin s → ℝ) → ℝ := fun y => t.inf' hne y
  have hX : ∃ x₀ ∈ X, Collapses X {x₀} := by
    refine collapses_of_polyCollapsible ⟨StellarMoves.unitRealization (deletion K t),
      ⟨StellarMoves.finite_faces_map (Set.toFinite _) _, StellarMoves.space_unitRealization _⟩, ?_⟩
    refine hcol.map (fun i : Fin s => (Pi.single i (1 : ℝ) : Fin s → ℝ)) fun i j h => ?_
    by_contra hne
    have := congrFun h i
    simp [hne] at this
  have hXM : X ⊆ M := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := mem_realizedCoords_iff.1 hx
    exact mem_realizedCoords_iff.2 ⟨h1, h2, deletion_le h3⟩
  have hψ : TauCeti.IsPiecewiseAffineOn ψ M :=
    RegNbhd.isPiecewiseAffineOn_inf' t hne (fun i x => x i) fun i =>
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) i).toContinuousAffineMap M
  have hψ0 : ∀ x ∈ M, 0 ≤ ψ x := fun x hx =>
    Finset.le_inf' _ _ fun i _ => (mem_realizedCoords_iff.1 hx).1 i
  have hψX : ∀ x ∈ M, ψ x = 0 ↔ x ∈ X := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_realizedCoords_iff.1 hx
    rw [mem_realizedCoords_iff, mem_deletion, and_iff_right h1, and_iff_right h2, and_iff_right h3]
    constructor
    · intro h h4
      obtain ⟨i, hi, h5⟩ := Finset.exists_mem_eq_inf' hne x
      exact (Finset.mem_filter.1 (h4 hi)).2 (h5.symm.trans h)
    · intro h
      obtain ⟨i, hi, h4⟩ := Finset.not_subset.1 h
      have h5 : x i = 0 := by
        by_contra h5
        exact h4 (Finset.mem_filter.2 ⟨Finset.mem_univ i, h5⟩)
      exact le_antisymm (h5 ▸ Finset.inf'_le _ hi) (hψ0 x hx)
  have hev := collapsibleSublevelBall supportedC2Stmt hM hX hXM
    (fun x hx => isPLInteriorPoint_realizedCoords hK (hXM hx)) hψ hψ0 hψX
  obtain ⟨ε, hε, hε0, hε1⟩ := (hev.and (Ioo_mem_nhdsGT
    (by positivity : (0 : ℝ) < 1 / (n + 2)))).exists
  obtain ⟨hB, hBb⟩ := HW.isPLBallE_of_isSublevelBall hε
  obtain ⟨hP, hPb⟩ := isPLBall_innerSimplex ht htc hfacet hne hε0
    (by rwa [lt_div_iff₀ (by positivity), mul_comm] at hε1)
  have hsphere := MW.LML.isPLSphere_union_disks (R := {y ∈ M | t.inf' hne y = ε}) hB hP
    (by
      ext y
      refine ⟨fun h => ?_, fun h => (hBb y ⟨h.1, h.2.le⟩).2 h.2⟩
      have h1 := plBoundary_subset _ _ h
      exact ⟨h1.1, (hBb y h1).1 h⟩) hPb
    (by
      ext y
      exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
        fun h => ⟨⟨h.1, h.2.le⟩, ⟨h.1, h.2.ge⟩⟩⟩)
  rw [StellarMoves.isCombinatorialSphere_iff_isPLSphere]
  convert hsphere using 1
  ext y
  refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
  exact (le_total (t.inf' hne y) ε).imp (fun h1 => ⟨h, h1⟩) fun h1 => ⟨h, h1⟩

end Simplex

/-- **Closed combinatorial manifolds that are collapsible without a facet.** Let `K` be a simplicial
complex on a finite set in which the links of the vertices are combinatorial spheres of dimension
`n`, and let `t` be a face of dimension `n + 1`. If the subcomplex of the faces other than `t` is
collapsible, then `K` is a combinatorial sphere of dimension `n + 1`. -/
theorem isCombinatorialSphere_of_collapsible_deletion {ι : Type*} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : ∀ v, {v} ∈ K → IsCombinatorialSphere (link K {v}) n) {t : Finset ι} (ht : t ∈ K)
    (htc : t.card = n + 2)
    (hcol : PreAbstractSimplicialComplex.Collapsible (deletion K t)) :
    IsCombinatorialSphere K (n + 1) := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  rw [← isCombinatorialSphere_map_iff e.injective]
  have hdel : deletion (K.map e) (t.image e) = (deletion K t).map e := by
    refine SetLike.ext fun σ => ?_
    rw [mem_deletion, mem_map_iff, mem_map_iff]
    constructor
    · rintro ⟨⟨τ, hτ, rfl⟩, h⟩
      exact ⟨τ, mem_deletion.2 ⟨hτ, fun h' => h (Finset.image_subset_image h')⟩, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨h1, h2⟩ := mem_deletion.1 hτ
      exact ⟨⟨τ, h1, rfl⟩, fun h => h2 ((Finset.image_subset_image_iff e.injective).1 h)⟩
  refine isCombinatorialSphere_of_collapsible_deletion_fin (fun v hv => ?_)
    (mem_map_iff.2 ⟨t, ht, rfl⟩) (by rw [Finset.card_image_of_injective _ e.injective, htc])
    (hdel ▸ hcol.map e e.injective)
  obtain ⟨τ, hτ, h⟩ := mem_map_iff.1 hv
  obtain ⟨w, rfl⟩ := e.surjective v
  obtain rfl : τ = {w} := by
    rw [← Finset.image_singleton] at h
    exact Finset.image_injective e.injective h
  rw [← h, ← map_link e e.injective, isCombinatorialSphere_map_iff e.injective]
  exact hK w hτ

end TopComb
