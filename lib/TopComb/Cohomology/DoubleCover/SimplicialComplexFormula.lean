module

public import TopComb.Cohomology.DoubleCover.SimplicialFormula
public import TopComb.EquivariantHomotopy.Suspension.Iterated
public import TopComb.Smith.GComplex
public import TopComb.Trisp.OfComplex
public import TopComb.Cohomology.Powers
public import TopComb.Covering.PrincipalCharts

/-!
# The powers of `w₁` for free simplicial involutions

Let the group `ℤ₂ = {1, -1}` act on a simplicial complex `K` such that the action on the realization
`X = |K|` is free. Then no simplex contains two different vertices of an orbit
(`TopComb.conditionA'_of_free_realization`), and there is a partial order of the vertices which is
preserved by the action and total on each simplex (`TopComb.exists_orderedComplex_of_conditionA'`).
For such an order the group acts on the trisp of `K`, and the space of the quotient trisp is the
orbit space `X / ℤ₂`. The simplices of the quotient trisp are the orbits of the simplices of `K`.

Let `A` be a set of vertices which contains exactly one element of each orbit. The power `w₁(X)ᵏ` is
the class of the sum of the cochains dual to the orbits of the multicoloured `k`-simplices, i.e. of
the simplices `v₀ < ⋯ < v_k` such that for each `i < k` exactly one of `vᵢ` and `vᵢ₊₁` is an element
of `A` (`TopComb.exists_class_multicolouredCochain`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology MulAction SSet
open _root_.AbstractSimplicialComplex TauCeti.SetLike
open scoped Simplicial

namespace TopComb

open GluingData

section Action

universe u w

variable {G : Type w} [Group G] {V : Type u} [MulAction G V]

/-- **An invariant order of the vertices.** If a group acts on a simplicial complex such that no
simplex contains two different vertices of an orbit, then there is a partial order of the vertices
which is total on each simplex and which is preserved by the action. -/
theorem exists_orderedComplex_of_conditionA' {K : AbstractSimplicialComplex V}
    (hK : Smith.ConditionA' K G) :
    ∃ _ : PartialOrder V, IsOrderedComplex K ∧ ∀ g : G, StrictMono (g • · : V → V) := by
  let q (v : V) : orbitRel.Quotient G V := Quotient.mk _ v
  have hq (g : G) (v : V) : q (g • v) = q v := Quotient.sound ⟨g, rfl⟩
  let : LinearOrder (orbitRel.Quotient G V) := IsWellOrder.linearOrder WellOrderingRel
  let P : PartialOrder V :=
    { le := fun v w ↦ v = w ∨ q v < q w
      le_refl := fun v ↦ .inl rfl
      le_trans := by
        rintro u v w (rfl | h) (rfl | h')
        exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
      le_antisymm := by
        rintro v w (rfl | h) (h' | h')
        exacts [rfl, rfl, h'.symm, absurd h' h.asymm] }
  refine ⟨P, fun s hs v hv w hw hvw ↦ ?_, fun g v w h ↦ ?_⟩
  · rcases lt_trichotomy (q v) (q w) with h | h | h
    · exact .inl (.inr h)
    · obtain ⟨g, rfl⟩ : v ∈ orbit G w := Quotient.exact h
      exact absurd (hK g hs w hw hv) hvw
    · exact .inr (.inr h)
  · refine lt_of_le_of_ne ?_ fun h' ↦ h.ne (MulAction.injective g h')
    refine h.le.imp (congrArg _) fun h' ↦ ?_
    change q (g • v) < q (g • w)
    rwa [hq, hq]

variable [PartialOrder V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]

/-- The action on the trisp of an ordered simplicial complex which is given by a simplicial action
that preserves the order of the vertices. -/
def orderedAction (hG : ∀ g : G, StrictMono (g • · : V → V)) : G →* End (orderedGluing K) where
  toFun g := End.of
    { app := fun n ↦ ↾fun x : (orderedGluing K).Simplex n.unop.len ↦
        orderedOfVertices (n := n.unop.len) (fun i ↦ g • orderedVertex x i)
          ((hG g).comp (strictMono_orderedVertex x))
          (IsSimplicialAction.smul_mem (K := K) g (orderedVertices_mem x)) fun i ↦
            Finset.mem_map_of_mem (⟨(g • ·), MulAction.injective g⟩ : V ↪ V)
              (Finset.mem_coe.1 ((coe_orderedVertices x).symm ▸ Set.mem_range_self i))
      naturality := fun _ _ _ ↦ rfl }
  map_one' := by
    apply End.ext
    ext n x
    refine orderedVertex_injective (n := n.unop.len) (funext fun i ↦ ?_)
    exact one_smul G _
  map_mul' g h := by
    apply End.ext
    ext n x
    refine orderedVertex_injective (n := n.unop.len) (funext fun i ↦ ?_)
    exact mul_smul g h _

variable {K} (hG : ∀ g : G, StrictMono (g • · : V → V))

/-- The vertices of the translate of a simplex. -/
theorem orderedVertex_orderedAction (g : G) {n : ℕ} (x : (orderedGluing K).Simplex n)
    (i : Fin (n + 1)) :
    orderedVertex ((orderedAction K hG g).asHom.app _ x) i = g • orderedVertex x i := rfl

/-- The map from the space of the trisp to the realization of the complex is equivariant. -/
theorem orderedSpaceMap_smul (g : G) (z : (orderedGluing K).Space) :
    orderedSpaceMap K (letI := spaceMulAction (orderedAction K hG); g • z) =
      (letI := realizationMulAction K G; g • (orderedSpaceMap K z : K.Realization)) := by
  classical
  obtain ⟨n, x, t, -, rfl⟩ := exists_isInterior_point z
  rw [smul_point]
  apply Subtype.ext
  refine (coe_orderedSpaceMap_point _ t).trans (Eq.trans ?_
    (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _).symm)
  rw [coe_orderedSpaceMap_point]
  exact congrArg StdSimplex.weights (StdSimplex.map_comp t (orderedVertex x) (g • ·))

end Action

open Height Height.DoubleCover

section Involution

variable {V : Type} [MulAction ℤˣ V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction ℤˣ]

omit [K.IsSimplicialAction ℤˣ] in
/-- If an involution of a set fixes no element, then there is a subset which contains exactly one
element of each orbit. -/
theorem exists_transversal_of_involution (h : ∀ v : V, (-1 : ℤˣ) • v ≠ v) :
    ∃ A : Set V, ∀ v : V, (-1 : ℤˣ) • v ∈ A ↔ v ∉ A := by
  have hq (v : V) : (Quotient.mk (orbitRel ℤˣ V) ((-1 : ℤˣ) • v)).out = (Quotient.mk _ v).out :=
    congrArg Quotient.out (Quotient.sound ⟨-1, rfl⟩)
  refine ⟨{v | (Quotient.mk (orbitRel ℤˣ V) v).out = v}, fun v ↦ ?_⟩
  change (Quotient.mk _ _).out = _ ↔ (Quotient.mk _ v).out ≠ v
  rw [hq]
  refine ⟨fun h1 h2 ↦ h v (h1.symm.trans h2), fun h1 ↦ ?_⟩
  obtain ⟨g, hg⟩ : (Quotient.mk (orbitRel ℤˣ V) v).out ∈ orbit ℤˣ v :=
    orbitRel_apply.1 (Quotient.mk_out v)
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact absurd (hg.symm.trans (one_smul _ v)) h1
  · exact hg.symm

/-- The orbit map of a simplicial action of a finite group which is free on the realization is a
principal bundle. -/
theorem isQuotientCoveringMap_realization {G : Type*} [Group G] [Finite G] {V : Type*}
    [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (h : letI := realizationMulAction K G
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1) :
    letI := realizationMulAction K G
    IsQuotientCoveringMap (Quotient.mk (orbitRel G K.Realization)) G := by
  classical
  let := realizationMulAction K G
  have : ContinuousConstSMul G K.Realization :=
    ⟨fun g ↦ (K.smulSimplicialMap g).realizationMap.continuous⟩
  have hfree : IsFreeAction G K.Realization := fun g x ↦ h g x
  exact hfree.isQuotientCoveringMap_of_finite

/-- **If a simplicial involution has no fixed point on the realization of a simplicial complex, then
no simplex contains two different vertices of an orbit**: otherwise the barycentre of the edge with
these two vertices is a fixed point. -/
theorem conditionA'_of_free_realization
    (h : letI := realizationMulAction K ℤˣ
      ∀ (g : ℤˣ) (x : K.Realization), g • x = x → g = 1) :
    Smith.ConditionA' K ℤˣ := by
  classical
  intro g s hs v hv hgv
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_smul _ v
  by_contra hne
  have he : ({v, (-1 : ℤˣ) • v} : Finset V) ∈ K :=
    K.isRelLowerSet_faces.mem_of_le hs (by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hv
      · rwa [Finset.mem_singleton.1 hw]) ⟨v, Finset.mem_insert_self _ _⟩
  let m : V →₀ ℝ := Finsupp.single v (1 / 2) + Finsupp.single ((-1 : ℤˣ) • v) (1 / 2)
  have hm : m ∈ convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) ''
      (({v, (-1 : ℤˣ) • v} : Finset V) : Set V)) := by
    have h1 := (convex_convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) ''
      (({v, (-1 : ℤˣ) • v} : Finset V) : Set V)))
        (subset_convexHull ℝ _ ⟨v, by simp, rfl⟩)
        (subset_convexHull ℝ _ ⟨(-1 : ℤˣ) • v, by simp, rfl⟩)
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa [m] using h1
  let x : K.Realization := faceInclusion K ⟨_, he⟩ ⟨m, by rwa [← Finset.coe_image] at hm⟩
  have hx := h (-1) x (Subtype.ext (by
    refine (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _).trans ?_
    refine (congrArg (Finsupp.mapDomain _) (faceInclusion_val K _ _)).trans
      (Eq.trans ?_ (faceInclusion_val K _ _).symm)
    change Finsupp.mapDomain ((-1 : ℤˣ) • ·) m = m
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, smul_smul,
      add_comm]
    simp [m]))
  exact absurd hx (by decide)

variable [PartialOrder V] {hG : ∀ g : ℤˣ, StrictMono (g • · : V → V)} {A : Set V}

/-- The set of vertices of the trisp of an ordered complex given by a set of vertices of the
complex. -/
def orderedVertexSet (K : AbstractSimplicialComplex V) (A : Set V) :
    Set ((orderedGluing K).Simplex 0) :=
  {v | orderedVertex v 0 ∈ A}

omit [MulAction ℤˣ V] [K.IsSimplicialAction ℤˣ] in
/-- A simplex `v₀ < ⋯ < v_n` of an ordered simplicial complex is **multicoloured** if and only if
for each `i < n` exactly one of `vᵢ` and `vᵢ₊₁` is an element of `A`. -/
theorem isMulticoloured_orderedVertexSet_iff {n : ℕ} (x : (orderedGluing K).Simplex n) :
    IsMulticoloured (orderedVertexSet K A) x ↔
      ∀ i : Fin n, orderedVertex x i.succ ∈ A ↔ orderedVertex x i.castSucc ∉ A := by
  have h (i : Fin (n + 1)) : orderedVertex (GluingData.vertex x i) 0 = orderedVertex x i := by
    rw [GluingData.vertex, orderedVertex_face]
    rfl
  refine forall_congr' fun i ↦ ?_
  change (orderedVertex (GluingData.vertex x _) 0 ∈ A ↔
    orderedVertex (GluingData.vertex x _) 0 ∉ A) ↔ _
  rw [h, h]

/-- A set which contains exactly one element of each orbit of vertices of the complex gives such a
set for the trisp. -/
theorem isTransversal_orderedVertexSet (hA : ∀ v : V, (-1 : ℤˣ) • v ∈ A ↔ v ∉ A) :
    IsTransversal (orderedAction K hG) (orderedVertexSet K A) :=
  fun v ↦ hA (orderedVertex v 0)

/-- **The powers of the first Stiefel–Whitney class for a free simplicial involution.** Let `ℤ₂` act
on a simplicial complex `K` whose vertices have a partial order which is total on each simplex and
preserved by the action, let `A` be a set of vertices which contains exactly one element of each
orbit, and let `p : |K| → B` be a principal double cover for the action on the realization. Then `B`
is the space of the quotient trisp `K / ℤ₂`, and `w₁(|K|)ⁿ⁺¹` corresponds to the class of the sum of
the cochains dual to the orbits of the multicoloured `n + 1`-simplices. -/
theorem exists_class_multicolouredCochain (hK : IsOrderedComplex K)
    (hG : ∀ g : ℤˣ, StrictMono (g • · : V → V)) (hA : ∀ v : V, (-1 : ℤˣ) • v ∈ A ↔ v ∉ A)
    {B : Type} [TopologicalSpace B] {p : C(K.Realization, B)}
    (hp : letI := realizationMulAction K ℤˣ; IsQuotientCoveringMap p ℤˣ) (n : ℕ) :
    letI := realizationMulAction K ℤˣ
    ∃ e : (orbitGluing (orderedAction K hG)).Space ≃ₜ B,
      (∀ z, e (GluingData.orbitSpaceMap (orderedAction K hG) z) =
        p (orderedSpaceHomeomorph hK z)) ∧
      ∃ hc : multicolouredCochain (orderedAction K hG) (orderedVertexSet K A) (n + 1) ∈
          (orbitGluing (orderedAction K hG)).cocycles F F (n + 1),
        ((orbitGluing (orderedAction K hG)).cohomologyIsoSingular F F (n + 1)).hom
            (cocycleClass F F ⟨_, hc⟩) =
          TopCat.singularCohomologyMap (TopCat.ofHom ⟨e, e.continuous⟩) (n + 1)
            (power (w₁ hp) n) := by
  let := realizationMulAction K ℤˣ
  let := spaceMulAction (orderedAction K hG)
  have hT := isTransversal_orderedVertexSet (hG := hG) (K := K) hA
  have hq := isQuotientCoveringMap (orderedAction K hG) hT.eq_one
  let f := orderedSpaceHomeomorph hK
  have hf (g : ℤˣ) (z : (orderedGluing K).Space) : f (g • z) = g • f z :=
    orderedSpaceMap_smul hG g z
  have hfib (x y : (orderedGluing K).Space) :
      GluingData.orbitSpaceMap (orderedAction K hG) x =
        GluingData.orbitSpaceMap (orderedAction K hG) y ↔ p (f x) = p (f y) := by
    rw [hq.apply_eq_iff_mem_orbit, hp.apply_eq_iff_mem_orbit]
    refine exists_congr fun g ↦ ?_
    change g • y = x ↔ g • f y = f x
    rw [← hf, f.injective.eq_iff]
  let e := hq.toIsQuotientMap.homeomorphOfFibers (hp.toIsQuotientMap.comp f.isQuotientMap) hfib
  have he : ∀ z, e (GluingData.orbitSpaceMap (orderedAction K hG) z) = p (f z) :=
    hq.toIsQuotientMap.homeomorphOfFibers_apply (hp.toIsQuotientMap.comp f.isQuotientMap) hfib
  refine ⟨e, he, ?_⟩
  obtain ⟨hc, h⟩ := class_multicolouredCochain hT n
  refine ⟨hc, h.trans ?_⟩
  rw [← w₁_natural hq hp ⟨f, f.continuous⟩ ⟨e, e.continuous⟩ (fun z ↦ (he z).symm) (hf (-1))]
  exact (Geometry.height_map (w₁ hp) ⟨e, e.continuous⟩ n).symm

end Involution

end TopComb
