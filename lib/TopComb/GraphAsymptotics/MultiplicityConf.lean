module

public import TopComb.GraphAsymptotics.ConeTorCount
public import TopComb.GraphAsymptotics.ExplodedComponents
public import TopComb.GraphAsymptotics.InvariantHomology
public import TopComb.GraphAsymptotics.PaddedMultiplicity
public import TopComb.GraphBraid.BraidGroup
public import TopComb.GraphBraid.StarDecomposition

/-!
# Multiplicities in the homology of configuration spaces of graphs

The symmetric group acts on the homology of the space `F_k(Γ)` of `k` ordered points on a graph `Γ`.
For a partition `l` of `n`, the number `multConf F Γ l i k` is the multiplicity of the Specht module
of the padded partition `l[k] = (k - n, l₁, l₂, …)` in the homology in degree `i`. For a multiset
`c` of `k` labels, the number `labelledBetti F Γ i c` is the dimension of the space of the homology
classes that are fixed by the permutations that preserve a labelling of the points with content `c`.
In characteristic zero the second numbers determine the first ones.

Both numbers depend only on the homeomorphism type of the graph. The numbers `labelledBetti F Γ i c`
are the dimensions of the homology of the reduced Świątkowski complex for the content `c`. In degree
`0` they count the tuples of `m` multisets and `n` words with content `c`, where `m` components of
the graph contain a vertex of degree at least three and `n` components are intervals.

## Main definitions

* `TopComb.GraphAsymptotics.homologyRepEquiv`: an equivariant homeomorphism induces an isomorphism
  of the representations in homology.
* `TopComb.Multigraph.multConf`: the multiplicity of the Specht module of `l[k]`.
* `TopComb.Multigraph.labelledBetti`: the dimension of the invariants of a labelling.

## Main results

* `TopComb.Multigraph.multConf_congr`, `TopComb.Multigraph.labelledBetti_congr`: the numbers agree
  for graphs with homeomorphic realizations.
* `TopComb.Multigraph.labelledBetti_eq_letterDim_starSubdivision`: the invariants in terms of the
  iterated cone.
* `TopComb.Multigraph.labelledBetti_explode_zero_eq_partCount`: **the invariants in degree `0` for
  the exploded graph.**
* `TopComb.Multigraph.multConf_zero_eq_finrank_unordered`: **for the empty partition the
  multiplicity is the Betti number of the space of unordered points.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 1 and 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module MulAction Relation TauCeti TopComb.InverseBundle

/-! ### Equivariant homeomorphisms -/

namespace TopComb.GraphAsymptotics

universe u

/-- An equivariant homeomorphism induces an isomorphism of the representations in homology. -/
def homologyRepEquiv {G : Type u} [Group G] (R : Type u) [CommRing R] {Y Z : Type u}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [TopologicalSpace Z]
    [MulAction G Z] [ContinuousConstSMul G Z] (e : Y ≃ₜ Z) (he : ∀ (g : G) y, e (g • y) = g • e y)
    (n : ℕ) : (homologyRep G R Y n).ρ.Equiv (homologyRep G R Z n).ρ :=
  .mk (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
    (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv fun g => by
      have h1 : smulTop G Y g ≫ (TopCat.isoOfHomeo e).hom =
          (TopCat.isoOfHomeo e).hom ≫ smulTop G Z g := TopCat.ext fun y => he g y
      have h2 := congrArg (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).map) h1
      rw [Functor.map_comp, Functor.map_comp] at h2
      exact congrArg ModuleCat.Hom.hom h2

/-- Isomorphic representations have invariants of the same dimension. -/
theorem finrank_labellingInvariants_congr {F X Y I : Type*} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] {k : ℕ} {ρ : Representation F (Equiv.Perm (Fin k)) X}
    {ρ' : Representation F (Equiv.Perm (Fin k)) Y} (e : ρ.Equiv ρ') (f : Fin k → I) :
    finrank F (labellingInvariants ρ f) = finrank F (labellingInvariants ρ' f) := by
  have h1 (σ : Equiv.Perm (Fin k)) (x : X) : e.toLinearEquiv (ρ σ x) = ρ' σ (e.toLinearEquiv x) :=
    congrArg (fun φ => φ x) (e.isIntertwining' σ)
  have h2 : (labellingInvariants ρ f).map (e.toLinearEquiv : X →ₗ[F] Y) =
      labellingInvariants ρ' f := by
    ext y
    rw [Submodule.mem_map_equiv, mem_labellingInvariants, mem_labellingInvariants]
    refine forall₂_congr fun σ _ => ?_
    rw [← e.toLinearEquiv.injective.eq_iff, h1, LinearEquiv.apply_symm_apply]
  exact (e.toLinearEquiv.submoduleMap _).finrank_eq.trans (h2 ▸ rfl)

end TopComb.GraphAsymptotics

namespace TopComb.Multigraph

open GraphAsymptotics GraphAsymptotics.WordsAndSets

variable {V E V' E' : Type} (F : Type) [Field F] {n : ℕ}

/-- The homology of the space of `k` ordered points on a graph, as a representation of the symmetric
group. -/
abbrev confRep (Γ : Multigraph V E) (i k : ℕ) : Rep F (Equiv.Perm (Fin k)) :=
  homologyRep (Equiv.Perm (Fin k)) F (OrderedConfiguration Γ.Realization k) i

/-- **The multiplicity** of the Specht module of the padded partition `l[k] = (k - n, l₁, l₂, …)`,
for a partition `l` of `n`, in the homology in degree `i` of the space of `k` ordered points on a
graph. It is zero if `k` is smaller than the sum of `n` and the largest part of `l`. -/
def multConf (Γ : Multigraph V E) (l : n.Partition) (i k : ℕ) : ℕ :=
  paddedMult l (Γ.confRep F i k).ρ

/-- The dimension of the space of the vectors in the homology in degree `i` of the space of ordered
points on a graph that are fixed by the permutations that preserve a labelling of the points with
the content `c`. -/
def labelledBetti (Γ : Multigraph V E) (i : ℕ) (c : Multiset ℕ) : ℕ :=
  finrank F (labellingInvariants (Γ.confRep F i (Multiset.card c)).ρ
    fun j => c.toList.get (j.cast c.length_toList.symm))

/-! ### Homeomorphic graphs -/

section Congr

variable {Γ : Multigraph V E} {Γ' : Multigraph V' E'}

/-- Homeomorphic graphs have isomorphic representations in the homology of the spaces of ordered
points. -/
def confRepEquiv (f : Γ.Realization ≃ₜ Γ'.Realization) (i k : ℕ) :
    (Γ.confRep F i k).ρ.Equiv (Γ'.confRep F i k).ρ :=
  homologyRepEquiv F (configurationCongr f k) (configurationCongr_smul f) i

/-- The dimensions of the invariants agree for graphs with homeomorphic realizations. -/
theorem labelledBetti_congr (f : Γ.Realization ≃ₜ Γ'.Realization) (i : ℕ) (c : Multiset ℕ) :
    labelledBetti F Γ i c = labelledBetti F Γ' i c :=
  finrank_labellingInvariants_congr (confRepEquiv F f i _) _

/-- The multiplicities agree for graphs with homeomorphic realizations. -/
theorem multConf_congr [CharZero F] [Fintype V] [Fintype E] (hΓ : ∀ v, Γ.degree v ≠ 0)
    (f : Γ.Realization ≃ₜ Γ'.Realization) (l : n.Partition) (i k : ℕ) :
    multConf F Γ l i k = multConf F Γ' l i k :=
  have := finite_homologyRep_orderedConfiguration hΓ F i k
  paddedMult_congr (confRepEquiv F f i k) l

end Congr

/-! ### Invariants and patterns -/

section Patterns

variable [Fintype V] [Fintype E] {Γ : Multigraph V E} (hΓ : ∀ v, Γ.degree v ≠ 0) [CharZero F]
include hΓ

/-- The dimension of the invariants is the dimension of the homology of the poset of patterns of
labelled points with the content `c`. -/
theorem labelledBetti_eq (i : ℕ) (c : Multiset ℕ) :
    labelledBetti F Γ i c = finrank F (orderHomology F i (Γ.contentPart Γ.nonleafEnds c)) := by
  have h1 : (Finset.univ : Finset (Fin (Multiset.card c))).val.map
      (fun j => c.toList.get (j.cast c.length_toList.symm)) = c := by
    rw [Fin.univ_val_map, ← List.ofFn_congr c.length_toList, List.ofFn_get, Multiset.coe_toList]
  refine (finrank_invariants_homologyRep hΓ F i _).trans ?_
  rw [h1]

/-- For every labelling, the dimension of the invariants depends only on the content. -/
theorem finrank_labellingInvariants_confRep (i : ℕ) {k : ℕ} (f : Fin k → ℕ) :
    finrank F (labellingInvariants (Γ.confRep F i k).ρ f) =
      labelledBetti F Γ i (Finset.univ.val.map f) :=
  (finrank_invariants_homologyRep hΓ F i f).trans (labelledBetti_eq F hΓ i _).symm

/-- **Invariants and iterated cones.** The dimension of the invariants for the content `c` is the
dimension of the homology of the iterated cone for the content `c`. -/
theorem labelledBetti_eq_letterDim {l : List (E × Bool)}
    (hl : (l.map fun h => Γ.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.endVertices l ↔ Γ.degree v ≠ 1) (i : ℕ) (c : Multiset ℕ) :
    labelledBetti F Γ i c = letterDim (((iteratedCone (l.map Γ.vertexDatum)).obj
      ((ChainComplex.single₀ _).obj (edgeWordModule E ℕ F))).homology i) ⟨c⟩ := by
  obtain ⟨e⟩ := Γ.nonempty_orderHomologyEquiv_iteratedCone F hl i ⟨c⟩
  have h1 : Γ.nonleafEnds = Γ.endsAt (Γ.endVertices l) := Set.ext fun h => (hl' _).symm
  rw [labelledBetti_eq F hΓ, h1]
  exact e.finrank_eq

/-- The dimensions of the invariants in terms of the iterated cone for the graph in which the
midpoints of the edges are vertices. -/
theorem labelledBetti_eq_letterDim_starSubdivision {l : List ((E × Bool) × Bool)}
    (hl : (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1) (i : ℕ)
    (c : Multiset ℕ) :
    labelledBetti F Γ i c = letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
      ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) ℕ F))).homology i) ⟨c⟩ := by
  rw [← labelledBetti_congr F Γ.starSubdivisionHomeomorph]
  refine labelledBetti_eq_letterDim F ?_ hl hl' i c
  rintro (v | e)
  · rw [degree_starSubdivision_inl]
    exact hΓ v
  · rw [degree_starSubdivision_inr]
    exact two_ne_zero

end Patterns

/-! ### Degree zero -/

section Zero

universe u

/-- **The dimension of the quotient of the space of families of words** by the relations at the
vertices, for all contents: the number of tuples of a multiset for each component with a vertex of
degree at least three and a word for each other component. -/
theorem finrank_quotient_vertexLinear_eq_partCount {V E : Type u} [Fintype V] [Fintype E]
    {Γ : Multigraph V E} {I : Type} (F : Type u) [Field F] {l : List (E × Bool)}
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) (hl' : ∀ v, Γ.degree v ≠ 1 → v ∈ Γ.endVertices l)
    (hc : ∀ x : ConnectedComponents Γ.Realization, ∃ v, Γ.degree v ≠ 2 ∧
      ConnectedComponents.mk (.vertex v) = x) (c : LetterContent (E × Bool) I) :
    finrank F ((edgeWordModule E I F).obj c ⧸
      ⨆ v ∈ l.map Γ.vertexDatum, LinearMap.range (vertexLinear v (edgeWordModule E I F) c)) =
      partCount (Nat.card {x // Γ.IsEssentialComponent x})
        (Nat.card {x // ¬Γ.IsEssentialComponent x}) c.content := by
  have h1 := exact_lmapDomain_sub F (a := relationPos (Γ := Γ) (l := l) (c := c)) (b := relationNeg)
    (q := fun x => Γ.vertexLinks.partClass (Γ.wordsPart x)) partClass_relation
    fun x x' h => (eqvGen_relation hl' ((eqvGen_vertexMove_iff x.1 x'.1).2
      (anyMove_of_partClass_eq h))).2 x x' rfl rfl
  let N : Submodule F (EdgeWords E c.content →₀ F) :=
    ⨆ v ∈ l.map Γ.vertexDatum, LinearMap.range (vertexLinear v (edgeWordModule E I F) c)
  replace h1 : N = _ := (iSup_range_vertexLinear F).trans (LinearMap.exact_iff.1 h1).symm
  have h2 := (Submodule.quotEquivOfEq _ _ h1).trans (LinearMap.quotKerEquivOfSurjective _
    (Finsupp.mapDomain_surjective (surjective_partClass_wordsPart (Γ := Γ) (c := c))))
  cases nonempty_fintype (Γ.vertexLinks.PartClass c.content)
  refine h2.finrank_eq.trans ?_
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    ComponentLinks.card_partClass_eq_partCount (isOpen_vertexLinks hV hc), numSets_vertexLinks hV,
    numWords_vertexLinks hV]

variable [CharZero F]

/-- **The invariants in degree `0` for a graph without components that are points or circles**: if
`m` components contain a vertex of degree at least three and `n` components are intervals, then the
dimension for the content `c` is `partCount m n c`. This is Proposition 3.10 of arXiv:2510.00201 for
the dimensions of the invariants. -/
theorem labelledBetti_zero_eq_partCount [Fintype V] [Fintype E] {Γ : Multigraph V E}
    (hΓ : ∀ v, Γ.degree v ≠ 0) (hc : ∀ x : ConnectedComponents Γ.Realization,
      ∃ v, Γ.degree v ≠ 2 ∧ ConnectedComponents.mk (.vertex v) = x) (c : Multiset ℕ) :
    labelledBetti F Γ 0 c = partCount (Nat.card {x // Γ.IsEssentialComponent x})
      (Nat.card {x // ¬Γ.IsEssentialComponent x}) c := by
  obtain ⟨l, hl, hl'⟩ := Γ.exists_endVertices_eq {v | Γ.degree v ≠ 1} fun v _ => hΓ v
  have hl1 : ∀ v, v ∈ Γ.endVertices l ↔ Γ.degree v ≠ 1 := fun v => by rw [hl']; rfl
  have hd : (l.map Γ.vertexDatum).Pairwise fun v u => Disjoint v.ends u.ends := by
    rw [List.pairwise_map]
    rw [List.Nodup, List.pairwise_map] at hl
    refine hl.imp fun {h h'} hne => Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact (show Γ.ends x.1 x.2 = _ from hx).symm.trans hx'
  exact (labelledBetti_eq_letterDim F hΓ hl hl1 0 c).trans
    ((letterDim_coneTor_zero (edgeWordModule E ℕ F) hd ⟨c⟩).trans
      (finrank_quotient_vertexLinear_eq_partCount F (exists_ends_eq_of_degree_ne_zero hΓ)
        (fun v => (hl1 v).2) hc ⟨c⟩))

variable (Γ : Multigraph V E) [Nonempty E] [ConnectedSpace Γ.Realization]

omit [CharZero F] in
/-- The exploded graph has no isolated vertices. -/
theorem degree_explode_ne_zero [Finite E] (S : Set V) (x : Γ.ExplodeVertex S) :
    (Γ.explode S).degree x ≠ 0 := by
  obtain ⟨e, b, h⟩ := exists_explode_ends (exists_ends_eq (Γ := Γ)) S x
  exact (Nat.card_pos_iff.2 ⟨⟨(e, b), h⟩, inferInstance⟩).ne'

omit [CharZero F] in
/-- If the graph is not a circle or if the set `S` is not empty, then every component of the
exploded graph contains a vertex of degree different from two. -/
theorem exists_degree_explode_ne_two {S : Set V}
    (hS : S.Nonempty ∨ ∃ v, Γ.degree v ≠ 2) (x : ConnectedComponents (Γ.explode S).Realization) :
    ∃ v, (Γ.explode S).degree v ≠ 2 ∧ ConnectedComponents.mk (.vertex v) = x := by
  have hV := exists_explode_ends (exists_ends_eq (Γ := Γ)) S
  obtain ⟨y, rfl⟩ := (componentsEquiv hV).symm.surjective x
  obtain ⟨e, rfl⟩ := y.exists_rep
  have h1 := (componentsEquiv_vertex hV e false).symm
  rw [← Equiv.symm_apply_eq] at h1
  rcases S.eq_empty_or_nonempty with rfl | hS'
  · obtain ⟨v, hv⟩ := hS.resolve_left Set.not_nonempty_empty
    have hv' : v ∉ (∅ : Set V) := id
    refine ⟨.inl ⟨v, hv'⟩, by rwa [degree_explode_inl], ?_⟩
    obtain ⟨e', b, rfl⟩ := exists_ends_eq (Γ := Γ) v
    refine Eq.trans ?_ h1.symm
    rw [← explode_ends_of_notMem hv']
    refine (mk_vertex_eq_iff hV).2 (((exists_reachable_edgeGraph (Γ := Γ) e).2 e').mono ?_)
    intro a a' h
    obtain ⟨h3, b, b', h4⟩ := h
    exact edgeGraph_explode_adj.2 ⟨h3, b, b', h4, id⟩
  · obtain ⟨u, hu, hu'⟩ := exists_leaf_explode hS' ((Γ.explode S).ends e false)
    exact ⟨u, by omega, hu'.trans h1.symm⟩

/-- **The invariants in degree `0` for the exploded graph.** Let `Γ` be a connected finite graph
with an edge, and let `S` be a set of vertices. If each vertex in `S` is replaced by one leaf for
each end of an edge, then the dimension for the content `c` of the invariants in degree `0` is
`partCount E^S Λ^S c`, where `E^S` components contain a vertex of degree at least three and `Λ^S`
components do not. Here `Γ` is not a circle or `S` is not empty. This is Proposition 3.10 of
arXiv:2510.00201 for the dimensions of the invariants. -/
theorem labelledBetti_explode_zero_eq_partCount [Finite V] [Finite E] {S : Set V}
    (hS : S.Nonempty ∨ ∃ v, Γ.degree v ≠ 2) (c : Multiset ℕ) :
    labelledBetti F (Γ.explode S) 0 c = partCount (Γ.numEssential S) (Γ.numInessential S) c := by
  cases nonempty_fintype E
  have := Fintype.ofFinite (Γ.ExplodeVertex S)
  exact labelledBetti_zero_eq_partCount F (Γ.degree_explode_ne_zero S)
    (Γ.exists_degree_explode_ne_two hS) c

end Zero

/-! ### Unordered points -/

/-- **The empty partition.** The multiplicity of the trivial representation in the homology of the
space of `k` ordered points is the Betti number of the space of `k` unordered points. -/
theorem multConf_zero_eq_finrank_unordered [CharZero F] [Fintype V] [Fintype E]
    {Γ : Multigraph V E} (hΓ : ∀ v, Γ.degree v ≠ 0) (l : Nat.Partition 0) (i k : ℕ) :
    multConf F Γ l i k =
      finrank F (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} F) i).obj
        (ModuleCat.of F F)).obj (TopCat.of (Γ.UnorderedPoints k))) := by
  have := finite_homologyRep_orderedConfiguration hΓ F i k
  let X := OrderedConfiguration Γ.Realization k
  let H : Subgroup (Equiv.Perm (Fin k)) := ⊤
  have h1 : orbitRel (Equiv.Perm (Fin k)) X = orbitRel H X := Setoid.ext fun x y =>
    ⟨fun ⟨σ, h⟩ => ⟨⟨σ, Subgroup.mem_top σ⟩, h⟩, fun ⟨σ, h⟩ => ⟨σ, h⟩⟩
  have h2 : ∀ s : Setoid X, s = orbitRel H X → IsQuotientCoveringMap (Quotient.mk s) H := by
    rintro _ rfl
    exact isQuotientCoveringMap_subgroup Γ H
  let p : TopCat.of X ⟶ TopCat.of (Γ.UnorderedPoints k) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hF : IsUnit (Nat.card H : F) := (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit
  have h3 : Representation.invariants (Γ.confRep F i k).ρ =
      Representation.invariants ((Γ.confRep F i k).ρ.comp H.subtype) := by
    ext x
    exact ⟨fun h σ => h σ, fun h σ => h ⟨σ, Subgroup.mem_top σ⟩⟩
  rw [multConf, paddedMult_zero, h3]
  exact (invariantsHomologyEquiv F (p := p) (h2 _ h1) hF).finrank_eq

end TopComb.Multigraph
