module

public import TopComb.GraphAsymptotics.AcyclicCover
public import TopComb.GraphAsymptotics.PatternChains
public import TopComb.GraphBraid.LabelledConfigurations

/-!
# The homology of configuration spaces of graphs and iterated cones

Let `Γ` be a finite graph. The families of words, one word for every edge, are the basis of a letter
module, on which letters are added at the ends of the words. This module describes the
configurations of labelled points on the graph without its vertices. The iterated cone of this
module, over all vertices of degree at least two, has the homology of the configuration spaces of
`Γ`, if `Γ` has no isolated vertices. This is the reduced form of the Świątkowski complex, with a
tensor factor of dimension `d - 1` in degree one for a vertex of degree `d`.

The proof is by induction over the vertices. Every step is given by quasi-isomorphisms of complexes
of letter modules, in both directions, and the cones preserve quasi-isomorphisms.

## Main definitions

* `TopComb.Multigraph.edgeWordModule`: the letter module of the families of words.
* `TopComb.Multigraph.endVertices`: the vertices of the ends in a list.

## Main results

* `TopComb.Multigraph.isZigzag_iteratedCone`: the iterated cone at a set of vertices, and the
  complex of the patterns in which exactly these vertices can be occupied.
* `TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone`: **the homology of configuration
  spaces is the homology of the iterated cone.**
* `TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone_append`: the iterated cone can be
  formed in two steps, for two disjoint sets of vertices.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.2.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TopComb.GraphAsymptotics TopComb.InverseBundle
open scoped Classical Simplicial

universe u

namespace TopComb.GraphAsymptotics

/-! ### Chains of a discrete poset -/

section Discrete

variable {F : Type u} [Field F] {P : PartOrd.{u}}

/-- The linear map from the chains in degree zero to the vector space with basis `P`. -/
def pointChains (F : Type u) [Field F] (P : PartOrd.{u}) :
    ((orderChains F).obj P).X 0 →ₗ[F] P →₀ F :=
  orderChainsDesc fun s => Finsupp.single (Functor.obj s 0) 1

theorem pointChains_simplexChain (s : (orderNerve.obj P) _⦋0⦌) :
    pointChains F P (simplexChain F s) = Finsupp.single (Functor.obj s 0) 1 :=
  orderChainsDesc_simplexChain _ _

theorem bijective_pointChains : Function.Bijective (pointChains F P) := by
  let ψ : (P →₀ F) →ₗ[F] ((orderChains F).obj P).X 0 :=
    Finsupp.linearCombination F fun p => simplexChain F (orderSimplex (fun _ => p) monotone_const)
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun z => ?_, fun z => ?_⟩
  · refine LinearMap.congr_fun (f := ψ.comp (pointChains F P)) (g := LinearMap.id)
      (orderChains_linearMap_ext fun s => ?_) z
    rw [LinearMap.comp_apply, pointChains_simplexChain, Finsupp.linearCombination_single, one_smul]
    refine congrArg (simplexChain F) (orderNerve_ext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · refine LinearMap.congr_fun (f := (pointChains F P).comp ψ) (g := LinearMap.id)
      (Finsupp.lhom_ext fun p a => ?_) z
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, pointChains_simplexChain]
    simp
    rfl

theorem pointChains_d (hP : ∀ p q : P, p ≤ q → p = q) (x : ((orderChains F).obj P).X 1) :
    pointChains F P (((orderChains F).obj P).d 1 0 x) = 0 := by
  refine LinearMap.congr_fun (f := (pointChains F P).comp (((orderChains F).obj P).d 1 0).hom)
    (g := 0) (orderChains_linearMap_ext fun s => ?_) x
  have h1 : ((orderChains F).obj P).d 1 0 (simplexChain F s) =
      simplexChain F ((orderNerve.obj P).δ 0 s) - simplexChain F ((orderNerve.obj P).δ 1 s) := by
    refine (ConcreteCategory.congr_hom
      ((orderNerve.obj P).ιChainComplex_d (R := ModuleCat.of F F) s) (1 : F)).trans ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  refine (congrArg (pointChains F P) h1).trans ?_
  rw [map_sub, pointChains_simplexChain, pointChains_simplexChain, LinearMap.zero_apply,
    sub_eq_zero]
  exact congrArg (fun p => Finsupp.single p 1)
    (hP _ _ (monotone_obj s (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))).symm

end Discrete

end TopComb.GraphAsymptotics

namespace TopComb.Multigraph

variable {V E : Type u} [Fintype V] [Fintype E] {I : Type} {Γ : Multigraph V E}

/-! ### The module of the families of words -/

/-- The families of words with content `c`, one word for every edge. -/
abbrev EdgeWords (E : Type u) [Fintype E] (c : Multiset I) : Type u :=
  {w : E → List I // ∑ e, (w e : Multiset I) = c}

/-- The addition of words at the two ends of every word of a family. -/
def EdgeWords.add {c d : LetterContent (E × Bool) I} (w : c ⟶ d) (x : EdgeWords E c.content) :
    EdgeWords E d.content :=
  ⟨fun e => w.word (e, false) ++ (x.1 e ++ (w.word (e, true)).reverse), by
    refine Eq.trans ?_ ((congrArg _ x.2).trans w.sum_word)
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_reverse]
    abel⟩

/-- **The letter module of the families of words**: the vector space for the content `c` has the
families of words with this content as a basis, one word for every edge, and letters are added at
the two ends of the words. -/
def edgeWordModule (E : Type u) [Fintype E] (I : Type) (F : Type u) [Field F] :
    LetterModule (E × Bool) I F where
  obj c := .of F (EdgeWords E c.content →₀ F)
  map w := ModuleCat.ofHom (Finsupp.lmapDomain F F (EdgeWords.add w))
  map_id c := ModuleCat.hom_ext ((congrArg (Finsupp.lmapDomain F F)
    (funext fun x => Subtype.ext (funext fun e => by simp [EdgeWords.add]))).trans
      (Finsupp.lmapDomain_id F F))
  map_comp w w' := ModuleCat.hom_ext ((congrArg (Finsupp.lmapDomain F F)
    (funext fun x => Subtype.ext (funext fun e => by simp [EdgeWords.add]))).trans
      (Finsupp.lmapDomain_comp F F (EdgeWords.add w) (EdgeWords.add w')))

@[simp] theorem edgeWordModule_map_single (F : Type u) [Field F] {c d : LetterContent (E × Bool) I}
    (w : c ⟶ d) (x : EdgeWords E c.content) (a : F) :
    (edgeWordModule E I F).map w (Finsupp.single x a) = Finsupp.single (x.add w) a :=
  Finsupp.mapDomain_single

omit [Fintype V] [Fintype E] in
theorem dominates_empty (Γ : Multigraph V E) : Γ.Dominates ∅ ∅ := fun _ h => h.elim

/-- The vector spaces with basis the patterns without occupied vertices and the families of
words. -/
def emptyPartLinearEquiv (Γ : Multigraph V E) (F : Type u) [Field F] (c : Multiset I) :
    (Γ.contentPart ∅ c →₀ F) ≃ₗ[F] EdgeWords E c →₀ F :=
  Finsupp.domLCongr (Γ.emptyPartEquiv c)

/-- The chains in degree zero of the patterns without occupied vertices, as combinations of the
families of words. -/
def emptyChains (Γ : Multigraph V E) (F : Type u) [Field F] (c : LetterContent (E × Bool) I) :
    ((patternChains I F Γ.dominates_empty).X 0).obj c →ₗ[F] EdgeWords E c.content →₀ F :=
  (Γ.emptyPartLinearEquiv F c.content).toLinearMap.comp (pointChains F _)

theorem emptyChains_simplexChain (F : Type u) [Field F] (c : LetterContent (E × Bool) I)
    (s : (orderNerve.obj (.of (Γ.contentPart ∅ c.content))) _⦋0⦌) :
    emptyChains Γ F c (simplexChain F s) =
      Finsupp.single (Γ.emptyPartEquiv c.content (Functor.obj s 0)) 1 :=
  (congrArg (Γ.emptyPartLinearEquiv F c.content) (pointChains_simplexChain s)).trans
    (Finsupp.domLCongr_single _ _ _)

/-- The patterns without occupied vertices and the families of words. -/
def emptyChainsHom (Γ : Multigraph V E) (I : Type) (F : Type u) [Field F] :
    (patternChains I F Γ.dominates_empty).X 0 ⟶ edgeWordModule E I F where
  app c := ModuleCat.ofHom (emptyChains Γ F c)
  naturality c d w := by
    refine ModuleCat.hom_ext (orderChains_linearMap_ext fun s => ?_)
    have h1 := (posetComplex_map_apply (𝒬 := patternPoset I Γ.dominates_empty) (F := F) 0 w
      (fun h hh => hh.elim) (simplexChain F s)).trans (orderChains_map_simplexChain _ s)
    refine (congrArg (emptyChains Γ F d) h1).trans ((emptyChains_simplexChain F d _).trans ?_)
    refine Eq.trans ?_ (congrArg ((edgeWordModule E I F).map w)
      (emptyChains_simplexChain F c s)).symm
    exact (edgeWordModule_map_single F w (Γ.emptyPartEquiv c.content (Functor.obj s 0)) 1).symm

instance (F : Type u) [Field F] : IsIso (emptyChainsHom Γ I F) := by
  have (c : LetterContent (E × Bool) I) : IsIso ((emptyChainsHom Γ I F).app c) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ((Γ.emptyPartLinearEquiv F c.content).bijective.comp bijective_pointChains)
  exact NatIso.isIso_of_isIso_app _

/-- **The chain map** from the complex of the patterns without occupied vertices to the module of
the families of words, placed in degree zero. -/
def edgeWordMap (Γ : Multigraph V E) (I : Type) (F : Type u) [Field F] :
    patternChains I F Γ.dominates_empty ⟶ (ChainComplex.single₀ _).obj (edgeWordModule E I F) :=
  mkHomToSingle (emptyChainsHom Γ I F) (by
    rintro _ rfl
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact (congrArg (Γ.emptyPartLinearEquiv F c.content)
      (pointChains_d (P := .of (Γ.contentPart ∅ c.content)) eq_of_le_of_empty x)).trans
        (map_zero _))

/-- There are finitely many patterns with a given content, for every set of labels. -/
theorem finite_contentPart_of_content (A : Set (E × Bool)) (c : Multiset I) :
    Finite (Γ.contentPart A c) := by
  have h1 : c.attach.map (Function.Embedding.subtype fun l => l ∈ c) = c := c.attach_map_val
  have h2 : Finite {l // l ∈ c} := (c.finite_toSet).to_subtype
  have h3 := Finite.of_equiv _
    (contentPartMapIso (Γ := Γ) (Function.Embedding.subtype fun l => l ∈ c) A c.attach).toEquiv
  rwa [h1] at h3

/-- **The patterns without occupied vertices**: the chain map to the module of the families of words
is a quasi-isomorphism. -/
theorem quasiIso_edgeWordMap (Γ : Multigraph V E) (I : Type) (F : Type u) [Field F] :
    _root_.QuasiIso (edgeWordMap Γ I F) := by
  rw [quasiIso_iff]
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [quasiIsoAt_iff' _ 1 0 0 (by simp) (by simp)]
    have h1 : IsIso ((edgeWordMap Γ I F).f 0) := by
      rw [edgeWordMap, mkHomToSingle_f]
      infer_instance
    have : Epi ((shortComplexFunctor' _ (.down ℕ) 1 0 0).map (edgeWordMap Γ I F)).τ₁ :=
      (isZero_single_obj_X (.down ℕ) 0 (edgeWordModule E I F) 1 one_ne_zero).epi _
    have : IsIso ((shortComplexFunctor' _ (.down ℕ) 1 0 0).map (edgeWordMap Γ I F)).τ₂ := h1
    have : Mono ((shortComplexFunctor' _ (.down ℕ) 1 0 0).map (edgeWordMap Γ I F)).τ₃ :=
      inferInstanceAs (Mono ((edgeWordMap Γ I F).f 0))
    exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    refine IsZero.isIso ?_ ?_ _
    · refine (Functor.isZero_iff _).2 fun c => ?_
      have := finite_contentPart_of_content (Γ := Γ) ∅ c.content
      have h1 : Subsingleton (orderHomology F i (Γ.contentPart ∅ c.content)) :=
        subsingleton_orderHomology_of_discrete eq_of_le_of_empty hi.ne'
      exact ModuleCat.isZero_of_iff_subsingleton.2
        (patternChainsHomologyEquiv F Γ.dominates_empty i c).toEquiv.subsingleton
    · exact isZero_single_obj_homology _ _ _ _ hi.ne'

/-! ### Iteration over the vertices -/

variable (Γ) in
/-- The set of the vertices of the ends in a list. -/
def endVertices (l : List (E × Bool)) : Set V := {v | v ∈ l.map fun h => Γ.ends h.1 h.2}

variable (Γ) in
omit [Fintype V] [Fintype E] in
theorem dominates_endsAt (R : Set V) : Γ.Dominates (Γ.endsAt R) (Γ.endsAt R) :=
  fun _ hk _ hh => (congrArg (· ∈ R) hh).mpr hk

theorem patternChains_congr (F : Type u) [Field F] {A A' S S' : Set (E × Bool)} (hA : A = A')
    (hS : S = S') (h : Γ.Dominates S A) (h' : Γ.Dominates S' A') :
    patternChains I F h = patternChains I F h' := by
  subst hA hS
  rfl

/-- **The iterated cone and the complex of patterns.** Let `l` be a list of ends of edges at
different vertices. The iterated cone at these vertices of the module of the families of words is
related by quasi-isomorphisms to the complex of the patterns in which exactly these vertices can be
occupied. -/
theorem isZigzag_iteratedCone (I : Type) (F : Type u) [Field F] (l : List (E × Bool))
    (hl : (l.map fun h => Γ.ends h.1 h.2).Nodup) :
    IsZigzag ((iteratedCone (l.map Γ.vertexDatum)).obj
        ((ChainComplex.single₀ _).obj (edgeWordModule E I F)))
      (patternChains I F (Γ.dominates_endsAt (Γ.endVertices l))) := by
  induction l with
  | nil =>
    have h1 : Γ.endVertices [] = ∅ := by simp [endVertices]
    rw [h1]
    exact (IsZigzag.of_quasiIso _ (quasiIso_edgeWordMap Γ I F)).symm
  | cons h l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    have h1 := (ih hl.2).map (vertexCone (Γ.vertexDatum h)) (quasiIso_vertexCone_map _)
    have hv : Γ.ends h.1 h.2 ∉ Γ.endVertices l := hl.1
    have h2 : Γ.endsAt (Γ.endVertices (h :: l)) =
        Γ.endsAt (Γ.endVertices l) ∪ Γ.endsAt {Γ.ends h.1 h.2} := by
      rw [← endsAt_insert]
      congr 1
      ext v
      simp [endVertices]
    have hB : Γ.Dominates (Γ.endsAt {Γ.ends h.1 h.2} ∪ Γ.endsAt (Γ.endVertices l))
        (Γ.endsAt (Γ.endVertices l) ∪ Γ.endsAt {Γ.ends h.1 h.2}) := by
      rw [Set.union_comm, ← h2]
      exact Γ.dominates_endsAt _
    rw [patternChains_congr F h2 (h2.trans (Set.union_comm _ _)) _ hB]
    exact h1.trans (isZigzag_patternChains F _ h (isFreeAt_endsAt hv)
      (Set.disjoint_left.2 fun k hk hk' => hv ((show Γ.ends k.1 k.2 = _ from hk') ▸ hk)) hB)

omit [Fintype V] in
/-- Every set of vertices with at least one end is the set of the vertices of a list of ends, with
one end for every vertex. -/
theorem exists_endVertices_eq [Finite V] (R : Set V) (hR : ∀ v ∈ R, Γ.degree v ≠ 0) :
    ∃ l : List (E × Bool), (l.map fun h => Γ.ends h.1 h.2).Nodup ∧ Γ.endVertices l = R := by
  have := Fintype.ofFinite V
  have h1 : ∀ v : {v // v ∈ R}, ∃ h : E × Bool, Γ.ends h.1 h.2 = v := fun v => by
    by_contra h2
    push Not at h2
    refine hR v v.2 ((card_endsAt_singleton v.1).symm.trans ?_)
    have : IsEmpty (Γ.endsAt {v.1}) := ⟨fun h => h2 h.1 h.2⟩
    exact Nat.card_of_isEmpty
  choose f hf using h1
  refine ⟨(Finset.univ : Finset {v // v ∈ R}).toList.map f, ?_, ?_⟩
  · rw [List.map_map, show (fun h : E × Bool => Γ.ends h.1 h.2) ∘ f = Subtype.val from funext hf]
    exact (Finset.nodup_toList _).map Subtype.val_injective
  · ext v
    simp [endVertices, hf]

/-! ### The homology of configuration spaces -/

omit [Fintype V] in
instance finite_edgeWords (c : Multiset I) : Finite (EdgeWords E c) := by
  let Γ : Multigraph PUnit.{u + 1} E := ⟨fun _ _ => PUnit.unit⟩
  have := finite_contentPart_of_content (Γ := Γ) ∅ c
  exact Finite.of_equiv _ (Γ.emptyPartEquiv c)

omit [Fintype V] in
instance (F : Type u) [Field F] (c : LetterContent (E × Bool) I) :
    FiniteDimensional F ((edgeWordModule E I F).obj c) :=
  inferInstanceAs (FiniteDimensional F (EdgeWords E c.content →₀ F))

/-- **The homology of the posets of patterns and iterated cones**, for every content `c`. -/
theorem nonempty_orderHomologyEquiv_iteratedCone (F : Type u) [Field F] {l : List (E × Bool)}
    (hl : (l.map fun h => Γ.ends h.1 h.2).Nodup) (i : ℕ) (c : LetterContent (E × Bool) I) :
    Nonempty (orderHomology F i (Γ.contentPart (Γ.endsAt (Γ.endVertices l)) c.content) ≃ₗ[F]
      (((iteratedCone (l.map Γ.vertexDatum)).obj
        ((ChainComplex.single₀ _).obj (edgeWordModule E I F))).homology i).obj c) := by
  obtain ⟨e⟩ := (Γ.isZigzag_iteratedCone I F l hl).nonempty_homology_iso i
  exact ⟨(patternChainsHomologyEquiv F _ i c).symm.trans (e.symm.app c).toLinearEquiv⟩

/-- **The homology of configuration spaces and iterated cones.** Let `Γ` be a finite graph without
isolated vertices, and let `l` be a list of ends of edges that has exactly one end at every vertex
of degree different from one. Then `H_i(F_k(Γ); F)` is the homology in degree `i` of the iterated
cone, at the vertices of the ends in `l`, of the module of the families of words. Here the content
`c` consists of `k` different labels from any set `I`. This is the reduced form of the Świątkowski
complex, Definition 3.12 and Theorem 3.14 of arXiv:2510.00201. -/
theorem nonempty_orderedHomologyEquiv_iteratedCone (hΓ : ∀ v, Γ.degree v ≠ 0) (F : Type u) [Field F]
    {l : List (E × Bool)} (hl : (l.map fun h => Γ.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.endVertices l ↔ Γ.degree v ≠ 1) (i : ℕ) (c : LetterContent (E × Bool) I)
    (hc : c.content.Nodup) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} F) i).obj (.of F F)).obj
        (TopCat.of (OrderedConfiguration Γ.Realization c.content.card)) ≃ₗ[F]
      (((iteratedCone (l.map Γ.vertexDatum)).obj
        ((ChainComplex.single₀ _).obj (edgeWordModule E I F))).homology i).obj c) := by
  have h1 : Γ.nonleafEnds = Γ.endsAt (Γ.endVertices l) := Set.ext fun h => (hl' _).symm
  obtain ⟨e⟩ := nonempty_orderIso_labelPart (Γ := Γ) Γ.nonleafEnds hc rfl
  obtain ⟨e'⟩ := nonempty_orderHomologyEquiv_iteratedCone F hl i c
  exact ⟨(orderedHomologyEquiv hΓ F i _).trans ((orderHomologyCongr e).trans
    ((LinearEquiv.cast (R := F) (M := fun A : Set (E × Bool) =>
      orderHomology F i (Γ.contentPart A c.content)) h1).trans e'))⟩

/-- **Two sets of vertices.** If the list of ends consists of two parts `l₁` and `l₂`, then
`H_i(F_k(Γ); F)` is the homology of the iterated cone at the vertices of `l₁` of the iterated cone
at the vertices of `l₂`. -/
theorem nonempty_orderedHomologyEquiv_iteratedCone_append (hΓ : ∀ v, Γ.degree v ≠ 0) (F : Type u)
    [Field F] {l₁ l₂ : List (E × Bool)} (hl : ((l₁ ++ l₂).map fun h => Γ.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.endVertices (l₁ ++ l₂) ↔ Γ.degree v ≠ 1) (i : ℕ)
    (c : LetterContent (E × Bool) I) (hc : c.content.Nodup) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} F) i).obj (.of F F)).obj
        (TopCat.of (OrderedConfiguration Γ.Realization c.content.card)) ≃ₗ[F]
      (((iteratedCone (l₁.map Γ.vertexDatum)).obj ((iteratedCone (l₂.map Γ.vertexDatum)).obj
        ((ChainComplex.single₀ _).obj (edgeWordModule E I F)))).homology i).obj c) := by
  have h := nonempty_orderedHomologyEquiv_iteratedCone hΓ F hl hl' i c hc
  rwa [List.map_append, iteratedCone_append] at h

end TopComb.Multigraph
