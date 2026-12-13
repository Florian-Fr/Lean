module

public import TopComb.FairDivision.Interpolation
public import TopComb.Polytope.Pebbles
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The polytopal Sperner lemma of De Loera, Peterson and Su

Let `P` be a polytope with nonempty interior in a real normed space `E` of dimension `d`, with
`n` vertices, and let `T` be a finite geometric triangulation of `P`. A map `c` from the vertices
of `T` to the vertices of `P` is a *Sperner coloring* if `c v` lies in every face of `P`
containing `v`. A facet of `T` on which `c` is injective is a *rainbow facet*.
`polytopal_sperner` (De Loera, Peterson and Su, *A polytopal generalization of Sperner's lemma*,
J. Combin. Theory Ser. A 100 (2002); Theorem 4.1 of arXiv:1701.04955): there are at least
`n - d` rainbow facets.

The proof follows the pebble-set argument of De Loera, Peterson and Su.

* `surjOn_of_le_supporting`: a map `f` continuous on a compact convex set `P` with nonempty
  interior covers `P` if `l x ≤ l (f x)` whenever the linear functional `l` attains its maximum
  over `P` at `x`. Otherwise, for `y ∈ interior P` missed by `f`, push `y` away from `f x` to the
  boundary of `P` with the gauge of `P - y`; a fixed point of this map (Brouwer) is a boundary
  point `x` at which a supporting functional `l` violates the hypothesis. Since the image of `P`
  is closed, it contains the closure of the interior of `P`, which is `P`.
* The piecewise affine map sending each vertex `v` of `T` to `c v` (`vertexInterpolation`) has
  this property, because a point of `P` maximizing `l` is a convex combination of vertices of `T`
  maximizing `l`, and their colors lie on the face of `P` exposed by `l`.
* A pebble family of `n - d` points of `P`, off the affine spans of all non-spanning sets of
  vertices of `P` (`exists_pebbles`), has preimages in faces `σ` of `T`. Each pebble lies in the
  convex hull of `c(σ)`; by genericity and Carathéodory's theorem `c(σ)` is an affinely
  independent set of `d + 1` vertices of `P`, so `σ` is a rainbow facet, and the pebble property
  makes these facets distinct.
-/

@[expose] public section

open Set Filter Topology Geometry TopComb.FairDivision
open scoped BigOperators

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map continuous on a compact convex set `P` with nonempty interior covers `P` if it does not
decrease any linear functional at the points of `P` where that functional attains its maximum
over `P`. -/
theorem surjOn_of_le_supporting {P : Set E} (hPc : IsCompact P) (hconv : Convex ℝ P)
    (hint : (interior P).Nonempty) {f : E → E} (hf : ContinuousOn f P)
    (hface : ∀ (l : StrongDual ℝ E) (x : E), x ∈ P → (∀ z ∈ P, l z ≤ l x) → l x ≤ l (f x)) :
    SurjOn f P P := by
  have hA : interior P ⊆ f '' P := by
    intro y hy
    by_contra hny
    have hne : ∀ x ∈ P, f x - y ≠ 0 := fun x hx h => hny ⟨x, hx, sub_eq_zero.mp h⟩
    set s : Set E := (fun z => y + z) ⁻¹' P with hs
    have htr : Continuous fun z : E => y + z := continuous_const.add continuous_id
    have hs0 : s ∈ 𝓝 (0 : E) :=
      htr.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact mem_interior_iff_mem_nhds.mp hy)
    have hsconv : Convex ℝ s := hconv.translate_preimage_right y
    have hsclosed : IsClosed s := hPc.isClosed.preimage htr
    have hsbdd : Bornology.IsVonNBounded ℝ s := by
      rw [NormedSpace.isVonNBounded_iff]
      obtain ⟨R, hR⟩ := hPc.isBounded.subset_closedBall 0
      refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R + ‖y‖)).subset fun z hz => ?_
      have h1 := hR hz
      rw [mem_closedBall_zero_iff] at h1 ⊢
      calc ‖z‖ = ‖(y + z) - y‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖y + z‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ R + ‖y‖ := by linarith
    have habs : Absorbent ℝ s := absorbent_nhds_zero hs0
    have hgcont : Continuous (gauge s) := continuous_gauge hsconv hs0
    set γ : E → ℝ := fun x => gauge s (-(f x - y)) with hγ
    have hγpos : ∀ x ∈ P, 0 < γ x := fun x hx =>
      (gauge_pos habs hsbdd).mpr (neg_ne_zero.mpr (hne x hx))
    set g : E → E := fun x => y + (γ x)⁻¹ • (-(f x - y)) with hg
    have hgcontOn : ContinuousOn g P := by
      have hu : ContinuousOn (fun x => -(f x - y)) P := (hf.sub continuousOn_const).neg
      have hγc : ContinuousOn γ P := hgcont.comp_continuousOn hu
      exact continuousOn_const.add ((hγc.inv₀ fun x hx => (hγpos x hx).ne').smul hu)
    have hgmap : MapsTo g P P := by
      intro x hx
      have hle : gauge s ((γ x)⁻¹ • (-(f x - y))) ≤ 1 := by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr (hγpos x hx).le), smul_eq_mul,
          inv_mul_cancel₀ (hγpos x hx).ne']
      have hmem := (gauge_le_one_iff_mem_closure hsconv hs0).mp hle
      rw [hsclosed.closure_eq] at hmem
      exact hmem
    obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn hPc hconv
      ⟨y, interior_subset hy⟩ hgcontOn hgmap
    have hfix' : y + (γ x)⁻¹ • (-(f x - y)) = x := hfix
    have hγx := hγpos x hx
    have hxy' : x - y = (γ x)⁻¹ • (-(f x - y)) := by
      calc x - y = (y + (γ x)⁻¹ • -(f x - y)) - y := by rw [hfix']
        _ = (γ x)⁻¹ • -(f x - y) := add_sub_cancel_left _ _
    -- `x` is a boundary point of `P`
    have hxy : gauge s (x - y) = 1 := by
      rw [hxy', gauge_smul_of_nonneg (inv_nonneg.mpr hγx.le),
        smul_eq_mul, inv_mul_cancel₀ hγx.ne']
    have hxint : x ∉ interior P := by
      intro hxi
      have hmem : x - y ∈ interior s := by
        have := (Homeomorph.addLeft y).preimage_interior P
        rw [hs, ← show ((Homeomorph.addLeft y : E → E)) = fun z => y + z from rfl, ← this]
        simpa using hxi
      have := interior_subset_gauge_lt_one s hmem
      rw [mem_ofPred_eq, hxy] at this
      exact lt_irrefl _ this
    obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hxint
    have hlmax : ∀ z ∈ P, l z ≤ l x := by
      have hcl : closure (interior P) ⊆ {z | l z ≤ l x} :=
        closure_minimal (fun z hz => (hl z hz).le) (isClosed_le l.continuous continuous_const)
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint] at hcl
      exact fun z hz => hcl (subset_closure hz)
    have hle := hface l x hx hlmax
    have hly := hl y hy
    have hu : γ x • (x - y) = -(f x - y) := by
      rw [hxy', smul_smul, mul_inv_cancel₀ hγx.ne', one_smul]
    have hlu := congrArg l hu
    simp only [map_smul, map_sub, map_neg, smul_eq_mul] at hlu
    have hpos := mul_pos hγx (sub_pos.mpr hly)
    nlinarith
  intro y hy
  have hclosed : IsClosed (f '' P) := (hPc.image_of_continuousOn hf).isClosed
  have hcl : closure (interior P) ⊆ f '' P := closure_minimal hA hclosed
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint] at hcl
  exact hcl (subset_closure hy)

/-- **The polytopal Sperner lemma** (De Loera, Peterson and Su; Theorem 4.1 of
arXiv:1701.04955). Let `P` be a polytope with nonempty interior and `n` vertices in a space of
dimension `d`, and `T` a finite triangulation of `P`. If `c` sends each vertex `v` of `T` to a
vertex of `P` lying in every face of `P` that contains `v`, then at least `n - d` facets of `T`
are rainbow: `c` is injective on their vertices. -/
theorem polytopal_sperner {P : Set E} (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (T : SimplicialComplex ℝ E) (hfin : T.faces.Finite) (hspace : T.space = P) (c : E → E)
    (hcV : ∀ v ∈ T.vertices, c v ∈ P.extremePoints ℝ)
    (hc : ∀ v ∈ T.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F) :
    (P.extremePoints ℝ).ncard ≤
      {σ ∈ T.facets | Set.InjOn c (σ : Set E)}.ncard + Module.finrank ℝ E := by
  classical
  have hconv : Convex ℝ P := hP.convex
  have hvert : ∀ s ∈ T.faces, ∀ v ∈ s, v ∈ T.vertices := fun s hs v hv =>
    T.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hvP : ∀ v ∈ T.vertices, v ∈ P := fun v hv => hspace ▸ T.vertices_subset_space hv
  set F := vertexInterpolation T hfin c
  -- barycentric description of `F`
  have hFw : ∀ x ∈ P, ∃ s ∈ T.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧
      ∑ v ∈ s, w v • v = x ∧ F x = ∑ v ∈ s, w v • c v := by
    intro x hx
    rw [← hspace] at hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨w, hw0, hw1, hwx⟩ := VertexInterpolation.exists_weights hxs
    exact ⟨s, hs, w, hw0, hw1, hwx, by rw [← hwx]; exact F.combination s hs w hw0 hw1⟩
  have hFcont : ContinuousOn F P := hspace ▸ F.continuousOn
  have hFface : ∀ (l : StrongDual ℝ E) (x : E), x ∈ P → (∀ z ∈ P, l z ≤ l x) →
      l x ≤ l (F x) := by
    intro l x hx hmax
    obtain ⟨s, hs, w, hw0, hw1, hwx, hFx⟩ := hFw x hx
    have hsum : ∑ v ∈ s, w v * (l x - l v) = 0 := by
      have : l x = ∑ v ∈ s, w v * l v := by
        conv_lhs => rw [← hwx]
        simp only [map_sum, map_smul, smul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← this,
        sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
      mul_nonneg (hw0 v hv) (sub_nonneg.mpr (hmax v (hvP v (hvert s hs v hv))))).mp hsum
    have hcol : ∀ v ∈ s, w v * l x ≤ w v * l (c v) := by
      intro v hv
      rcases (hw0 v hv).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · have hlv : l v = l x := by
          have := hterm v hv
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hpos.ne'
          · linarith
        have hvG : v ∈ l.toExposed P :=
          ⟨hvP v (hvert s hs v hv), fun z hz => hlv ▸ hmax z hz⟩
        have hcG := hc v (hvert s hs v hv) (l.toExposed P)
          ContinuousLinearMap.toExposed.isExposed hvG
        exact mul_le_mul_of_nonneg_left (hcG.2 x hx) hpos.le
    calc l x = ∑ v ∈ s, w v * l x := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ v ∈ s, w v * l (c v) := Finset.sum_le_sum hcol
      _ = l (F x) := by rw [hFx]; simp only [map_sum, map_smul, smul_eq_mul]
  have hsurj := surjOn_of_le_supporting hP.isCompact hconv hint hFcont hFface
  -- pebbles
  have htop : affineSpan ℝ P = ⊤ := (hconv.interior_nonempty_iff_affineSpan_eq_top).mp hint
  have hdimP : Convex.affineDim P = Module.finrank ℝ E := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan, htop, AffineSubspace.direction_top,
      finrank_top]
  set V := P.extremePoints ℝ
  set 𝓛 : Set (AffineSubspace ℝ E) :=
    (fun T => affineSpan ℝ T) '' {T | T ⊆ V ∧ affineSpan ℝ T ≠ ⊤} with h𝓛def
  have h𝓛 : 𝓛.Finite := (hP.extremePoints_finite.finite_subsets.subset
    (fun T hT => hT.1 : {T : Set E | T ⊆ V ∧ affineSpan ℝ T ≠ ⊤} ⊆ {T | T ⊆ V})).image _
  have hgen : ∀ L ∈ 𝓛, ¬ affineSpan ℝ P ≤ L := by
    rintro L ⟨T, ⟨-, hT⟩, rfl⟩ hle
    rw [htop] at hle
    exact hT (top_le_iff.mp hle)
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨ι, _, p, hcard, hpP, hpgen, hpeb⟩ :=
    exists_pebbles _ hP ⟨y₀, interior_subset hy₀⟩ rfl h𝓛 hgen
  -- each pebble lies in the image of a rainbow facet
  have hfacet : ∀ i, ∃ σ ∈ T.facets, Set.InjOn c (σ : Set E) ∧
      ((σ.image c : Finset E) : Set E) ⊆ V ∧ AffineIndependent ℝ ((↑) : σ.image c → E) ∧
      p i ∈ convexHull ℝ ((σ.image c : Finset E) : Set E) := by
    intro i
    obtain ⟨x, hx, hFx⟩ := hsurj (hpP i)
    obtain ⟨s, hs, w, hw0, hw1, -, hFxs⟩ := hFw x hx
    have hsV : ((s.image c : Finset E) : Set E) ⊆ V := by
      intro z hz
      rw [Finset.coe_image] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact hcV v (hvert s hs v hv)
    have hpi : p i ∈ convexHull ℝ ((s.image c : Finset E) : Set E) := by
      rw [← hFx, hFxs]
      exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun v hv =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem c hv))
    rw [convexHull_eq_union] at hpi
    simp only [mem_iUnion] at hpi
    obtain ⟨t, hts, htind, hpt⟩ := hpi
    have htspan : affineSpan ℝ (t : Set E) = ⊤ := by
      by_contra hne
      exact hpgen i _ ⟨t, ⟨hts.trans hsV, hne⟩, rfl⟩ (convexHull_subset_affineSpan _ hpt)
    have htne : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.coe_empty, convexHull_empty] at hpt
      exact hpt
    have htcard : t.card = Module.finrank ℝ E + 1 := by
      rw [card_eq_affineDim_add_one htind htne (htspan.trans htop.symm), hdimP]
    have hscard : s.card ≤ Module.finrank ℝ E + 1 := by
      have h := (T.indep hs).card_le_finrank_succ
      rw [Fintype.card_coe] at h
      exact h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have hts' : t ⊆ s.image c := Finset.coe_subset.mp hts
    have hti : t.card ≤ (s.image c).card := Finset.card_le_card hts'
    have himg : (s.image c).card ≤ s.card := Finset.card_image_le
    have heq : t = s.image c := Finset.eq_of_subset_of_card_le hts' (by omega)
    have hinj : Set.InjOn c (s : Set E) := Finset.card_image_iff.mp (by omega)
    have hsfacet : s ∈ T.facets := by
      refine SimplicialComplex.mem_facets.mpr ⟨hs, fun u hu hsu => ?_⟩
      have hucard : u.card ≤ Module.finrank ℝ E + 1 := by
        have h := (T.indep hu).card_le_finrank_succ
        rw [Fintype.card_coe] at h
        exact h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      exact Finset.eq_of_subset_of_card_le hsu (by omega)
    subst heq
    exact ⟨s, hsfacet, hinj, hsV, htind, hpt⟩
  choose σ hσfacet hσinj hσV hσind hσp using hfacet
  have hσinj' : Set.InjOn σ (univ : Set ι) := by
    intro i _ j _ hij
    apply hpeb _ (hσV i) (hσind i) i j (hσp i)
    rw [hij]; exact hσp j
  have hle := Set.ncard_le_ncard_of_injOn (t := {σ ∈ T.facets | Set.InjOn c (σ : Set E)}) σ
    (fun i _ => ⟨hσfacet i, hσinj i⟩) hσinj'
    (hfin.subset fun σ' (hσ' : σ' ∈ {σ ∈ T.facets | Set.InjOn c (σ : Set E)}) =>
      T.facets_subset hσ'.1)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  rw [hdimP] at hcard
  have hV : V.ncard = (P.extremePoints ℝ).ncard := rfl
  omega

end TopComb.Polytope
