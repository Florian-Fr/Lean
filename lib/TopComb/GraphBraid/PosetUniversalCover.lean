module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TopComb.Arrangement.Deligne.PosetCovering
public import TopComb.Simplicial.EdgePathCocycle

/-!
# The universal covering of the order complex of a poset

Let `P` be a poset whose order complex is path-connected. The universal covering of the realization
`|P|` of its order complex is again the realization of the order complex of a poset: its elements
are the pairs of an element `q` of `P` and a homotopy class of paths in `|P|` from a fixed element
`p` to `q`. The fundamental group of `|P|` acts on this poset.

## Main definitions

* `TopComb.fundamentalFunctor P`: the functor from `P` to the fundamental groupoid of `|P|` that
  maps `p ≤ q` to the class of the straight path from `p` to `q`.
* `TopComb.UniversalPoset p`: the universal covering as a poset, `ArrowPoset (fundamentalFunctor P)`
  at `p`.

## Main results

* `TopComb.isQuotientCoveringMap_universalPoset`: the projection `UniversalPoset p → P` induces a
  covering of the realizations with the group `π₁(|P|, p)`.
* `TopComb.simplyConnectedSpace_universalPoset`: **the realization of `UniversalPoset p` is simply
  connected.**

## References

* E. H. Spanier, *Algebraic topology*, McGraw-Hill, 1966, Section 3.6 (edge paths).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace TopComb

universe u

/-! ### Edge paths and simplicial maps -/

section Naturality

variable {ι κ : Type*} [DecidableEq κ] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex κ}

/-- **Naturality of edge paths.** The realization of a simplicial map sends a path that represents
an edge path to a path that represents the image of the edge path. -/
theorem exists_path_edgePath
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {g : ι → κ} (hg : IsSimplicialVertexMap K L g) (hfg : ∀ a, f a = g a)
    {a b : ι} (p : K.EdgePath a b) :
    ∃ (γ : Path (vertex K a) (vertex K b)) (γ' : Path (vertex L (g a)) (vertex L (g b))),
      Path.Homotopic.Quotient.mk γ = K.edgePathToHomotopicQuotient p ∧
      Path.Homotopic.Quotient.mk γ' = L.edgePathToHomotopicQuotient (hg.edgePath p) ∧
      ∀ t, f.realizationMap (γ t) = γ' t := by
  induction p with
  | @nil a =>
    refine ⟨Path.refl _, Path.refl _, (edgePathToHomotopicQuotient_nil K a).symm,
      (edgePathToHomotopicQuotient_nil L _).symm, fun t => ?_⟩
    exact (SimplicialMap.realizationMap_vertex f a).trans (congrArg _ (hfg a))
  | @cons a b c h p ih =>
    obtain ⟨γ, γ', h1, h2, h3⟩ := ih
    refine ⟨(edgeSegmentPath h).trans γ, (edgeSegmentPath (hg.isEdge h)).trans γ', ?_, ?_, ?_⟩
    · rw [Path.Homotopic.Quotient.mk_trans, h1, edgePathToHomotopicQuotient_cons]
    · rw [Path.Homotopic.Quotient.mk_trans, h2, IsSimplicialVertexMap.edgePath_cons,
        edgePathToHomotopicQuotient_cons]
    · intro t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · refine Subtype.ext ?_
        rw [SimplicialMap.realizationMap_val, edgeSegmentPath_val, edgeSegmentPath_val,
          Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single, hfg, hfg]
      · exact h3 _

/-- Every loop at a vertex is homotopic to an edge path. -/
theorem exists_edgePath_loop (K : AbstractSimplicialComplex ι) {a : ι}
    (x : Path.Homotopic.Quotient (vertex K a) (vertex K a)) :
    ∃ c : K.EdgePath a a, K.edgePathToHomotopicQuotient c = x := by
  obtain ⟨c, hc⟩ := (K.edgePathGroupMulEquivFundamentalGroup a).surjective
    (FundamentalGroup.fromPath x)
  rw [edgePathGroupMulEquivFundamentalGroup_apply] at hc
  have hc' : K.edgePathClassToHomotopicQuotient (EdgePathClass.inv c) = x := congrArg End.asHom hc
  obtain ⟨d, hd⟩ : ∃ d, EdgePathClass.mk d = EdgePathClass.inv c := by
    induction EdgePathClass.inv c using EdgePathClass.ind with
    | hmk d => exact ⟨d, rfl⟩
  exact ⟨d, by rw [← hc', ← hd, edgePathClassToHomotopicQuotient_mk]⟩

end Naturality

/-! ### The functor to the fundamental groupoid -/

section Functor

variable {P : Type u} [PartialOrder P]

theorem isEdge_orderComplex_of_le {p q : P} (h : p ≤ q) : (orderComplex P).IsEdge p q := by
  classical
  exact (isEdge_iff _).2 ⟨{p, q}, (pair_mem_orderComplex_iff p q).2 (Or.inl h), by simp, by simp⟩

theorem isTriangle_orderComplex_of_le {p q r : P} (h : p ≤ q) (h' : q ≤ r) :
    (orderComplex P).IsTriangle p q r := by
  classical
  refine (isTriangle_iff _).2 ⟨{p, q, r}, mem_orderComplex_iff'.2 ⟨by simp, ?_⟩, by simp, by simp,
    by simp⟩
  have := h.trans h'
  intro a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [*]

/-- The class of the straight path along an edge, in the fundamental groupoid. -/
def edgeHom {p q : P} (h : (orderComplex P).IsEdge p q) :
    (⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization) ⟶ ⟨vertex _ q⟩ :=
  (orderComplex P).edgePathClassToHomotopicQuotient (EdgePathClass.ofEdge h)

theorem edgeHom_self (p : P) (h : (orderComplex P).IsEdge p p) : edgeHom h = 𝟙 _ := by
  refine Eq.trans ?_ (edgePathClassToHomotopicQuotient_id (orderComplex P) p)
  rw [← EdgePathClass.ofEdge_self]
  rfl

theorem edgeHom_comp {p q r : P} (h : (orderComplex P).IsEdge p q)
    (h' : (orderComplex P).IsEdge q r) (h'' : (orderComplex P).IsEdge p r)
    (ht : (orderComplex P).IsTriangle p q r) : edgeHom h ≫ edgeHom h' = edgeHom h'' := by
  refine (edgePathClassToHomotopicQuotient_comp (orderComplex P) _ _).symm.trans ?_
  rw [EdgePathClass.ofEdge_comp_ofEdge _ _ h'' ht]
  rfl

theorem edgeHom_comp_symm {p q : P} (h : (orderComplex P).IsEdge p q)
    (h' : (orderComplex P).IsEdge q p) : edgeHom h ≫ edgeHom h' = 𝟙 _ :=
  (edgeHom_comp h h' (isEdge_self p) h.isTriangle_back).trans (edgeHom_self p _)

variable (P) in
/-- **The functor from a poset to the fundamental groupoid** of the realization of its order
complex. It maps `p ≤ q` to the class of the straight path from `p` to `q`. -/
def fundamentalFunctor : P ⥤ FundamentalGroupoid (orderComplex P).Realization where
  obj p := ⟨vertex _ p⟩
  map h := edgeHom (isEdge_orderComplex_of_le (leOfHom h))
  map_id p := edgeHom_self p _
  map_comp h h' := (edgeHom_comp _ _ _
    (isTriangle_orderComplex_of_le (leOfHom h) (leOfHom h'))).symm

/-- **The universal covering of the order complex of a poset**, as a poset: the pairs of an element
`q` and of a homotopy class of paths from `p` to `q` in the realization of the order complex. -/
abbrev UniversalPoset (p : P) : Type u := ArrowPoset (fundamentalFunctor P) ⟨vertex _ p⟩

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-- **The covering of the order complex of a poset** by the order complex of the poset of the
homotopy classes of paths, with the fundamental group. -/
theorem isQuotientCoveringMap_universalPoset [DecidableEq P]
    [PathConnectedSpace (orderComplex P).Realization] (p : P) :
    IsQuotientCoveringMap (orderComplexMap (ArrowPoset.proj (fundamentalFunctor P)
      ⟨vertex _ p⟩)).realizationMap
      ((⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization) ⟶ ⟨vertex _ p⟩) :=
  isQuotientCoveringMap_arrowPoset fun Y => ⟨Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath _ Y.as)⟩

/-- The class of an edge path as a morphism of the fundamental groupoid. -/
def edgePathHom {p q : P} (r : (orderComplex P).EdgePath p q) :
    (⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization) ⟶ ⟨vertex _ q⟩ :=
  (orderComplex P).edgePathToHomotopicQuotient r

theorem edgePathHom_nil (p : P) : edgePathHom (.nil : (orderComplex P).EdgePath p p) = 𝟙 _ :=
  edgePathToHomotopicQuotient_nil (orderComplex P) p

theorem edgePathHom_cons {p q r : P} (h : (orderComplex P).IsEdge p q)
    (c : (orderComplex P).EdgePath q r) : edgePathHom (.cons h c) = edgeHom h ≫ edgePathHom c := by
  refine (edgePathToHomotopicQuotient_cons (orderComplex P) h c).trans ?_
  rw [← edgePathClassToHomotopicQuotient_ofEdge]
  rfl

variable {p : P}

theorem isSimplicialVertexMap_base :
    IsSimplicialVertexMap (orderComplex (UniversalPoset p)) (orderComplex P) ArrowPoset.base := by
  classical
  refine fun σ hσ => ⟨σ.image ArrowPoset.base, ?_, fun _ => Finset.mem_image_of_mem _⟩
  rw [mem_orderComplex_iff'] at hσ ⊢
  refine ⟨hσ.1.image _, fun p₁ h₁ p₂ h₂ => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
  exact (hσ.2 a ha b hb).imp (fun h => h.1) fun h => h.1

theorem UniversalPoset.hom_comp_edgeHom {a b : UniversalPoset p} (h : a ≤ b)
    (h' : (orderComplex P).IsEdge a.base b.base) : a.hom ≫ edgeHom h' = b.hom := h.2

theorem UniversalPoset.mk_le_mk {q r : P} (h : q ≤ r) (h' : (orderComplex P).IsEdge q r)
    (g : (⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization) ⟶ ⟨vertex _ q⟩) :
    (⟨q, g⟩ : UniversalPoset p) ≤ ⟨r, g ≫ edgeHom h'⟩ := ⟨h, rfl⟩

/-- Along an edge path in the universal covering, the second component is composed with the image
of the edge path. -/
theorem hom_comp_edgePathHom {a b : UniversalPoset p}
    (c : (orderComplex (UniversalPoset p)).EdgePath a b) :
    a.hom ≫ edgePathHom (isSimplicialVertexMap_base.edgePath c) = b.hom := by
  induction c with
  | nil =>
    rw [IsSimplicialVertexMap.edgePath_nil, edgePathHom_nil]
    exact Category.comp_id _
  | @cons a b c h c ih =>
    rw [IsSimplicialVertexMap.edgePath_cons, edgePathHom_cons, ← ih]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ edgePathHom _) ?_)
    have h0 := isSimplicialVertexMap_base.isEdge h
    obtain ⟨σ, hσ, ha, hb⟩ := (isEdge_iff _).1 h
    rcases le_or_le_of_mem_orderComplex hσ ha hb with h' | h'
    · exact UniversalPoset.hom_comp_edgeHom h' h0
    · rw [← UniversalPoset.hom_comp_edgeHom h' h0.symm]
      exact (Category.assoc _ _ _).trans
        ((congrArg (b.hom ≫ ·) (edgeHom_comp_symm _ _)).trans (Category.comp_id _))

/-- Lifts of edge paths to the universal covering. -/
theorem nonempty_edgePath_lift {q r : P} (c : (orderComplex P).EdgePath q r) :
    ∀ (g : (⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization) ⟶ ⟨vertex _ q⟩)
      (g' : (⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization) ⟶ ⟨vertex _ r⟩),
      g ≫ edgePathHom c = g' →
      Nonempty ((orderComplex (UniversalPoset p)).EdgePath ⟨q, g⟩ ⟨r, g'⟩) := by
  induction c with
  | @nil q =>
    rintro g _ rfl
    obtain h : g ≫ edgePathHom .nil = g := by rw [edgePathHom_nil, Category.comp_id]
    exact ⟨h.symm ▸ .nil⟩
  | @cons q q' r h c ih =>
    intro g g' hg
    refine (ih (g ≫ edgeHom h) g' (by rw [← hg, edgePathHom_cons, Category.assoc])).map
      fun c' => .cons ?_ c'
    obtain ⟨σ, hσ, ha, hb⟩ := (isEdge_iff _).1 h
    rcases le_or_le_of_mem_orderComplex hσ ha hb with h' | h'
    · exact isEdge_orderComplex_of_le (UniversalPoset.mk_le_mk h' h g)
    · have h1 : (g ≫ edgeHom h) ≫ edgeHom h.symm = g := by
        rw [Category.assoc, edgeHom_comp_symm, Category.comp_id]
      refine (isEdge_orderComplex_of_le ?_).symm
      exact ⟨h', h1⟩

/-- **The universal covering of a poset is simply connected.** -/
theorem simplyConnectedSpace_universalPoset [PathConnectedSpace (orderComplex P).Realization]
    (p : P) : SimplyConnectedSpace (orderComplex (UniversalPoset p)).Realization := by
  classical
  let e : UniversalPoset p := ⟨p, 𝟙 _⟩
  have : PathConnectedSpace (orderComplex (UniversalPoset p)).Realization := by
    refine pathConnectedSpace_realization_of_edgePath _ e fun ⟨q, g⟩ => ?_
    obtain ⟨c⟩ := nonempty_edgePath_of_pathConnectedSpace_realization (orderComplex P) p q
    obtain ⟨d, hd⟩ := exists_edgePath_loop (orderComplex P) (g ≫ Groupoid.inv (edgePathHom c))
    obtain ⟨d'⟩ := nonempty_edgePath_lift (p := p) d (𝟙 _) (edgePathHom d) (Category.id_comp _)
    obtain ⟨c'⟩ := nonempty_edgePath_lift (p := p) c (edgePathHom d) g
      ((congrArg (· ≫ edgePathHom c) hd).trans ((Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) (Groupoid.inv_comp _)).trans (Category.comp_id _))))
    exact ⟨d'.append c'⟩
  let F := orderComplexMap (ArrowPoset.proj (fundamentalFunctor P)
    (⟨vertex _ p⟩ : FundamentalGroupoid (orderComplex P).Realization))
  have hF : ∀ a, F a = a.base := fun a => congrFun (coe_orderComplexMap _) a
  have hcov : IsCoveringMap F.realizationMap :=
    (isQuotientCoveringMap_universalPoset p).isCoveringMap
  have key : ∀ x : Path.Homotopic.Quotient (vertex (orderComplex (UniversalPoset p)) e)
      (vertex _ e), x = Path.Homotopic.Quotient.refl _ := by
    intro x
    obtain ⟨c, rfl⟩ := exists_edgePath_loop _ x
    obtain ⟨γ, γ', h1, h2, h3⟩ := exists_path_edgePath F isSimplicialVertexMap_base hF c
    have h4 : edgePathHom (isSimplicialVertexMap_base.edgePath c) = 𝟙 _ :=
      (Category.id_comp _).symm.trans (hom_comp_edgePathHom c)
    have h5 : γ'.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 (h2.trans h4)
    rw [← h1]
    refine IsCoveringMap.injective_path_homotopic_map hcov _ _ ?_
    change (Path.Homotopic.Quotient.mk γ).map _ = (Path.Homotopic.Quotient.mk (Path.refl _)).map _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have h0 : F.realizationMap (vertex _ e) = vertex _ p :=
      (SimplicialMap.realizationMap_vertex F e).trans (congrArg _ (hF e))
    have h7 : γ.map F.realizationMap.continuous = γ'.cast h0 h0 :=
      Path.ext (funext fun t => h3 t)
    have h8 : (Path.refl (vertex (orderComplex (UniversalPoset p)) e)).map
        F.realizationMap.continuous = (Path.refl (vertex (orderComplex P) p)).cast h0 h0 :=
      Path.ext (funext fun _ => h0)
    refine (congrArg₂ Path.Homotopic h7 h8).mpr ?_
    exact Path.Homotopic.Quotient.eq.1 ((Path.Homotopic.Quotient.mk_cast _ _ _).trans
      ((congrArg (fun z => Path.Homotopic.Quotient.cast z h0 h0)
        (Path.Homotopic.Quotient.eq.2 h5)).trans (Path.Homotopic.Quotient.mk_cast _ _ _).symm))
  have hsub : Subsingleton (FundamentalGroup (orderComplex (UniversalPoset p)).Realization
      (vertex _ e)) := ⟨fun x y => End.ext ((key x.asHom).trans (key y.asHom).symm)⟩
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (vertex _ e)

end Functor

end TopComb
