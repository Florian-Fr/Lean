module

public import TopComb.GraphAsymptotics.AuxiliaryWords
public import TopComb.GraphAsymptotics.GraphEstimate
public import TopComb.GraphAsymptotics.Truncation

/-!
# The growth of the homology of the iterated cone of a graph

The star subdivision of a graph `Γ` has the vertices of `Γ` and the midpoints of the edges as
vertices. The iterated cone for all these vertices except the leaves is formed in two steps. For the
vertices of degree at least three, the homology is a direct sum of auxiliary modules. For the
midpoints, the truncation lemma and the growth of `Tor_p` of the auxiliary modules give the
dimension of the homology up to small functions.

## Main results

* `TopComb.GraphAsymptotics.nonempty_vertexCone_iso`: the cone at a vertex depends only on the ends
  and on the pairs of ends, up to a bijection of the index sets.
* `TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds`: **the dimension
  of the homology of the iterated cone up to small functions**, for a growth scale.
* `TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub`: the statement for the scale of
  the Betti numbers.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex.homotopyCofiber
open Module Asymptotics Function
open scoped Classical

universe v v' u u'

namespace TopComb.GraphAsymptotics

attribute [local instance] Abelian.hasFiniteBiproducts

section Cone

variable {𝒜 : Type u'} [Category.{v'} 𝒜] [Abelian 𝒜] {ℬ : Type u} [Category.{v} ℬ] [Abelian ℬ]
  {T T' U : 𝒜 ⥤ ℬ} [T.Additive] [T'.Additive] [U.Additive]

/-- The mapping cones of two natural transformations with isomorphic sources. -/
def natConeSourceIso (φ : T ⟶ U) (φ' : T' ⟶ U) (e : T ≅ T') (h : e.hom ≫ φ' = φ) :
    natCone φ ≅ natCone φ' :=
  have h' : e.inv ≫ φ = φ' := by rw [← h, e.inv_hom_id_assoc]
  let a (C : ChainComplex 𝒜 ℕ) := (NatTrans.mapHomologicalComplex e.hom (.down ℕ)).app C
  let b (C : ChainComplex 𝒜 ℕ) := (NatTrans.mapHomologicalComplex e.inv (.down ℕ)).app C
  have ha (C) : a C ≫ natChainMap φ' C = natChainMap φ C ≫ 𝟙 _ := by
    ext i
    simp [a, ← h]
  have hb (C) : b C ≫ natChainMap φ C = natChainMap φ' C ≫ 𝟙 _ := by
    ext i
    simp [b, ← h']
  NatIso.ofComponents (fun C =>
    { hom := coneMap _ _ (a C) (𝟙 _) (ha C)
      inv := coneMap _ _ (b C) (𝟙 _) (hb C)
      hom_inv_id := ((coneMap_comp _ _).trans (coneMap_congr _ (by ext i; simp [a, b])
        (Category.comp_id _))).trans (mapArrowHom_id (natChainMap φ C) chainRel)
      inv_hom_id := ((coneMap_comp _ _).trans (coneMap_congr _ (by ext i; simp [a, b])
        (Category.comp_id _))).trans (mapArrowHom_id (natChainMap φ' C) chainRel) })
    fun {C D} f => ((coneMap_comp _ _).trans (coneMap_congr _ (by ext i; simp [a])
      ((Category.comp_id _).trans (Category.id_comp _).symm))).trans (coneMap_comp _ _).symm

end Cone

section Reindex

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-- The powers for two index sets with a bijection. -/
def letterPowIso {K K' : Type u} (σ : K ≃ K') :
    letterPow (X := X) (I := I) (F := F) K ≅ letterPow K' :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun c =>
    (LinearEquiv.funCongrLeft F (M.obj c) σ.symm).toModuleIso) fun _ => rfl) fun _ => rfl

/-- **The cone at a vertex** depends only on the ends and on the pairs of ends, up to a bijection of
the index sets. -/
theorem nonempty_vertexCone_iso {v v' : ConeDatum X} (h : v.ends = v'.ends) (σ : v.index ≃ v'.index)
    (hp : ∀ k, v'.pos (σ k) = v.pos k) (hn : ∀ k, v'.neg (σ k) = v.neg k) :
    Nonempty (vertexCone (I := I) (F := F) v ≅ vertexCone v') := by
  obtain ⟨S, K, p, n, hp₁, hn₁⟩ := v
  obtain ⟨S', K', p', n', hp₂, hn₂⟩ := v'
  obtain rfl : S = S' := h
  refine ⟨natConeSourceIso _ _ (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft letterShift (letterPowIso σ)) (killEnds S)) ?_⟩
  ext M c : 4
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (LinearMap.congr_fun (vertexMap_app_app ⟨S, K', p', n', hp₂, hn₂⟩ M c) _).trans
    (Eq.trans ?_ (LinearMap.congr_fun (vertexMap_app_app ⟨S, K, p, n, hp₁, hn₁⟩ M c) x).symm)
  refine (vertexLinear_apply _ M c _).trans (Eq.trans ?_ (vertexLinear_apply _ M c x).symm)
  refine (Fintype.sum_equiv σ _ _ fun k => ?_).symm
  have h1 : p' (σ k) = p k := hp k
  have h2 : n' (σ k) = n k := hn k
  have h3 : x (σ.symm (σ k)) = x k := congrArg x (σ.symm_apply_apply k)
  change actionMap M (p k) c (x k) - actionMap M (n k) c (x k) =
    actionMap M (p' (σ k)) c (x (σ.symm (σ k))) - actionMap M (n' (σ k)) c (x (σ.symm (σ k)))
  rw [h1, h2, h3]

/-- The iterated cones for two lists with isomorphic cones. -/
theorem nonempty_iteratedCone_iso {J : Type*} (v v' : J → ConeDatum X)
    (h : ∀ j, Nonempty (vertexCone (I := I) (F := F) (v j) ≅ vertexCone (v' j))) (l : List J) :
    Nonempty (iteratedCone (I := I) (F := F) (l.map v) ≅ iteratedCone (l.map v')) := by
  induction l with
  | nil => exact ⟨Iso.refl _⟩
  | cons j l ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := h j
    exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.isoWhiskerLeft _ e'⟩

/-- `Tor_p` of a finite direct sum, with an index set in any universe. -/
theorem letterDim_coneTor_biproduct_finite {J : Type*} [Fintype J] (M : J → LetterModule X I F)
    [∀ j c, FiniteDimensional F ((M j).obj c)] (l : List (ConeDatum X)) (p : ℕ)
    (c : LetterContent X I) :
    letterDim ((coneTor l p).obj (⨁ M)) c = ∑ j, letterDim ((coneTor l p).obj (M j)) c := by
  let e := (Fintype.equivFin J).symm
  refine (letterDim_congr ((coneTor l p).mapIso
    (biproduct.whiskerEquiv (f := M ∘ e) e fun _ => Iso.refl _).symm) c).trans ?_
  have h (j : Fin (Fintype.card J)) (c) : FiniteDimensional F (((M ∘ e) j).obj c) :=
    inferInstanceAs (FiniteDimensional F ((M (e j)).obj c))
  exact (letterDim_coneTor_biproduct l (M ∘ e) c).trans (e.sum_comp fun j =>
    letterDim ((coneTor l p).obj (M j)) c)

end Reindex

end TopComb.GraphAsymptotics

namespace TopComb.Multigraph

open GraphAsymptotics

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V E : Type u} [Fintype V] [Fintype E] {Γ : Multigraph V E} {I : Type} {F : Type u}
  [Field F]

omit [Fintype V] in
/-- The cone at the midpoint of an edge of the star subdivision. -/
theorem nonempty_vertexCone_midpoint_iso (e : E) : Nonempty (vertexCone (I := I) (F := F)
    (Γ.starSubdivision.vertexDatum ((e, true), true)) ≅ vertexCone (midpointCone e)) := by
  have h1 (x : (E × Bool) × Bool) : Γ.starSubdivision.ends x.1 x.2 = .inr e ↔
      ∃ b, ((e, b), true) = x := by
    obtain ⟨⟨e', b⟩, _ | _⟩ := x
    · exact iff_of_false (fun h => by cases h) fun ⟨_, h⟩ => by cases h
    · refine Sum.inr_injective.eq_iff.trans ⟨fun h => ⟨b, ?_⟩, fun ⟨_, h⟩ => ?_⟩
      · rw [← show e' = e from h]
      · exact (congrArg (fun x : (E × Bool) × Bool => x.1.1) h).symm
  have h2 : Subsingleton (Γ.starSubdivision.vertexDatum ((e, true), true)).index := by
    refine ⟨fun ⟨⟨x, hx⟩, hx'⟩ ⟨⟨y, hy⟩, hy'⟩ => Subtype.ext (Subtype.ext ?_)⟩
    obtain ⟨b, rfl⟩ := (h1 x).1 hx
    obtain ⟨b', rfl⟩ := (h1 y).1 hy
    have h3 : b ≠ true := fun h => hx' (Subtype.ext (by subst h; rfl))
    have h4 : b' ≠ true := fun h => hy' (Subtype.ext (by subst h; rfl))
    exact congrArg (fun b => ((e, b), true)) ((Bool.eq_false_iff.2 h3).trans
      (Bool.eq_false_iff.2 h4).symm)
  let k₀ : (Γ.starSubdivision.vertexDatum ((e, true), true)).index :=
    ⟨⟨((e, false), true), rfl⟩, fun h => by cases congrArg Subtype.val h⟩
  have h3 (k) : k = k₀ := Subsingleton.elim _ _
  refine nonempty_vertexCone_iso (Set.ext h1)
    ⟨fun _ => PUnit.unit, fun _ => k₀, fun k => (h3 k).symm, fun _ => rfl⟩ (fun k => ?_) fun k => ?_
  · rw [h3 k]
    rfl
  · rfl

variable (Γ) in
/-- The half-edge at a vertex that is used for the cone datum. -/
def baseHalfEdge (hV : ∀ v, ∃ e b, Γ.ends e b = v) (v : V) : E × Bool :=
  ((hV v).choose, (hV v).choose_spec.choose)

omit [Fintype V] [Fintype E] in
theorem ends_baseHalfEdge (hV : ∀ v, ∃ e b, Γ.ends e b = v) (v : V) :
    Γ.ends (Γ.baseHalfEdge hV v).1 (Γ.baseHalfEdge hV v).2 = v := (hV v).choose_spec.choose_spec

variable (Γ) in
/-- The cone datum of a vertex of the graph in the star subdivision. -/
def centerDatum (hV : ∀ v, ∃ e b, Γ.ends e b = v) (v : V) : ConeDatum ((E × Bool) × Bool) :=
  Γ.starSubdivision.vertexDatum (Γ.baseHalfEdge hV v, false)

omit [Fintype V] in
theorem isStarDatum_centerDatum (hV : ∀ v, ∃ e b, Γ.ends e b = v) {v : V} (h : 3 ≤ Γ.degree v) :
    IsStarDatum (fun h : E × Bool => Γ.ends h.1 h.2) v (Γ.centerDatum hV v) := by
  have h1 := Γ.isStarDatum_vertexDatum (Γ.baseHalfEdge hV v) (by rwa [ends_baseHalfEdge])
  rwa [ends_baseHalfEdge] at h1

omit [Fintype V] in
theorem card_centerDatum_index (hV : ∀ v, ∃ e b, Γ.ends e b = v) (v : V) :
    Fintype.card (Γ.centerDatum hV v).index = Γ.degree v - 1 := by
  refine (card_vertexDatum_index _).trans ?_
  rw [starSubdivision_ends_false, ends_baseHalfEdge, degree_starSubdivision_inl]

variable (Γ I F) in
/-- **The auxiliary modules of the graph** for a module `B` and a list of vertices. -/
abbrev auxModule (hV : ∀ v, ∃ e b, Γ.ends e b = v) (B : LetterModule ((E × Bool) × Bool) I F)
    (L : List V) (t : V → StarType) : LetterModule ((E × Bool) × Bool) I F :=
  (auxFunctor (fun h : E × Bool => Γ.ends h.1 h.2) I (Γ.centerDatum hV) F t L).obj B

theorem isStarFamily_auxModule (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (B : LetterModule ((E × Bool) × Bool) I F) {L : List V} (hL : ∀ v ∈ L, 3 ≤ Γ.degree v)
    (hn : L.Nodup) : IsStarFamily (Γ.centerDatum hV) (Γ.auxModule I F hV B L) L := by
  rintro t l l' v rfl hl
  have h1 := List.nodup_append.1 hn
  exact exists_shortExact_auxFunctor t (isStarDatum_centerDatum hV (hL v (by simp))).ends_eq
    (fun v' hv' => ⟨isStarDatum_centerDatum hV (hL v' (by simp [hv'])),
      fun h => h1.2.2 v' hv' v (by simp) h.symm, hl v' hv'⟩)
    (List.nodup_cons.1 h1.2.1).1 B fun _ => rfl

variable (Γ F) in
/-- **The homology of the iterated cone up to small functions**, for a growth scale `G`. Let `Γ` be
a connected graph with a vertex of degree at least three and without vertices of degree two, and let
the modules of the tuples of words and multisets satisfy the bounds with the exponent `d`. The
iterated cone is formed for all vertices of the star subdivision except the leaves. The dimension of
its homology in degree `i` is the sum over the sets `S` of `i` vertices of degree at least three of
the numbers `partCount E^S Λ^S c`, to which the operators `(d(w) - 1) σ - 1` for `w ∈ S` are
applied, up to `o(scale d)`. -/
theorem exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds [DecidableEq I]
    [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w) (h2 : ∀ v, Γ.degree v ≠ 2)
    {G : GrowthScale I} {i d : ℕ} (hb : Γ.HasStarBounds F G i d Finset.univ.toList) :
    ∃ l : List ((E × Bool) × Bool),
      (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup ∧
      (∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1) ∧
      (fun c : Multiset I =>
        (letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
          ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) I F))).homology i) ⟨c⟩ : ℝ) -
        ∑ S ∈ Γ.essentialSets i, multisetShiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
          (fun c => (partCount (Γ.numEssential S) (Γ.numInessential S) c : ℝ)) c)
        =o[G.filter] G.scale d := by
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨w₀, hw₀⟩ := hw
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le hw₀)
  have hV := exists_ends_eq (Γ := Γ)
  let L := Γ.essentialVertices.toList
  let l₀ : List E := Finset.univ.toList
  have hL (v : V) : v ∈ L ↔ 3 ≤ Γ.degree v :=
    Finset.mem_toList.trans mem_essentialVertices
  have hn : L.Nodup := Finset.nodup_toList _
  have hl : l₀.Nodup := Finset.nodup_toList _
  have hl' (e : E) : e ∈ l₀ := Finset.mem_toList.2 (Finset.mem_univ e)
  let B := Γ.leafWords I F
  have hM := isStarFamily_auxModule hV B (fun v hv => (hL v).1 hv) hn
  have hw (v : V) (hv : 3 ≤ Γ.degree v) := isStarDatum_centerDatum hV hv
  have hw' (v : V) (hv : v ∈ L) := hw v ((hL v).1 hv)
  let e (Q : Finset V) : Γ.auxModule I F hV B L (wordsType Q) ≅
      (killEnds (Γ.starInnerEnds Q)).obj ((Γ.starPlacement Q).partModule I F) :=
    (nonempty_auxFunctor_iso_starPlacement hL hw' hn fun v _ => by
      by_cases h : v ∈ Q <;> simp [wordsType, h]).some
  refine ⟨l₀.map (fun e => ((e, true), true)) ++ L.map (fun v => (Γ.baseHalfEdge hV v, false)),
    ?_, fun v => ?_, ?_⟩
  · have h1 : ((l₀.map (fun e => ((e, true), true)) ++ L.map
        (fun v => (Γ.baseHalfEdge hV v, false))).map fun h : (E × Bool) × Bool =>
          Γ.starSubdivision.ends h.1 h.2) = l₀.map Sum.inr ++ L.map Sum.inl := by
      simp [ends_baseHalfEdge, comp_def]
    rw [h1, List.nodup_append]
    refine ⟨hl.map Sum.inr_injective, hn.map Sum.inl_injective, fun x hx y hy => ?_⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
    exact Sum.inr_ne_inl
  · have h1 : v ∈ Γ.starSubdivision.endVertices (l₀.map (fun e => ((e, true), true)) ++ L.map
        (fun v => (Γ.baseHalfEdge hV v, false))) ↔ v ∈ l₀.map Sum.inr ++ L.map Sum.inl := by
      simp [endVertices, ends_baseHalfEdge]
    rw [h1]
    rcases v with v | e
    · have h3 : 0 < Γ.degree v := by
        obtain ⟨e, b, h⟩ := hV v
        exact h ▸ Γ.degree_ends_pos e b
      have h4 := h2 v
      simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
        Sum.inl.injEq, exists_eq_right, false_or, hL, degree_starSubdivision_inl]
      omega
    · simp [hl']
  · let M := Γ.auxModule I F hV B L
    let C := (iteratedCone (L.map (Γ.centerDatum hV))).obj ((ChainComplex.single₀ _).obj
      (edgeWordModule (E × Bool) I F))
    have hdeg {q : ℕ} {S : Finset V} (hS : S ∈ L.toFinset.powersetCard q) :
        (∀ v ∈ S, 3 ≤ Γ.degree v) ∧ S.card = q := by
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hS
      exact ⟨fun v hv => (hL v).1 (List.mem_toFinset.1 (h1 hv)), h2⟩
    have hC (q : ℕ) : Nonempty (C.homology q ≅
        ⨁ fun S : L.toFinset.powersetCard q => M (kernelType S.1)) :=
      nonempty_homology_iteratedCone_edgeWordModule_iso hL hw' hn q
    have hfin (q : ℕ) (S : L.toFinset.powersetCard q) (c) :
        FiniteDimensional F ((M (kernelType S.1)).obj c) := by
      refine hM.finiteDimensional (finiteDimensional_wordsType e) (fun v => ?_) c
      by_cases h : v ∈ S.1
      · exact .inl ((hL v).2 ((hdeg S.2).1 v h))
      · exact .inr (.inr (by simp [kernelType, h]))
    have hdim (q p : ℕ) (c) : letterDim ((coneTor (l₀.map midpointCone) p).obj (C.homology q)) c =
        ∑ S ∈ Γ.essentialSets q,
          letterDim ((coneTor (l₀.map midpointCone) p).obj (M (kernelType S))) c := by
      obtain ⟨φ⟩ := hC q
      refine (letterDim_congr ((coneTor _ p).mapIso φ) c).trans
        ((letterDim_coneTor_biproduct_finite _ _ p c).trans ?_)
      refine (Finset.sum_coe_sort (L.toFinset.powersetCard q) fun S =>
        letterDim ((coneTor (l₀.map midpointCone) p).obj (M (kernelType S))) c).trans ?_
      rw [Finset.toList_toFinset]
      rfl
    -- the homology of the iterated cone for the midpoints
    have h3 := isLittleO_homology_iteratedCone_sub (l := l₀.map midpointCone) (C := C) (i := i)
      (G := G) (d := d) fun q hq p => (GrowthScale.IsSmall.sum (Γ.essentialSets q) fun S hS =>
        hasSmallDim_coneTor_kernelType hw hL hM e hb (mem_essentialSets.1 hS).1
          ((mem_essentialSets.1 hS).2.trans_lt hq) p).mono fun c => (hdim q p _).le
    have h4 := IsLittleO.sum (s := Γ.essentialSets i) fun S hS =>
      isLittleO_letterDim_kernelType_sub hw hL hM e hb (mem_essentialSets.1 hS).1 h2 hV hl hl'
        (fun v _ => card_centerDatum_index hV v) (mem_essentialSets.1 hS).2
    refine (h3.add h4).congr_left fun c => ?_
    obtain ⟨φ⟩ := nonempty_iteratedCone_iso (I := I) (F := F) (J := E)
      (fun e => Γ.starSubdivision.vertexDatum ((e, true), true)) midpointCone
      nonempty_vertexCone_midpoint_iso l₀
    have h5 : letterDim (((iteratedCone ((l₀.map (fun e => ((e, true), true)) ++ L.map
        (fun v => (Γ.baseHalfEdge hV v, false))).map Γ.starSubdivision.vertexDatum)).obj
          ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) I F))).homology i) ⟨c⟩ =
        letterDim (((iteratedCone (l₀.map midpointCone)).obj C).homology i) ⟨c⟩ := by
      rw [List.map_append, List.map_map, List.map_map, iteratedCone_append]
      exact letterDim_congr ((homologyFunctor _ _ i).mapIso (φ.app C)) _
    rw [h5]
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [hdim i 0]
    push_cast
    ring

variable (Γ F) in
/-- **The homology of the iterated cone up to small functions.** Let `Γ` be a connected graph with a
vertex of degree at least three and without vertices of degree two, and let `Λ^i > 0`. The iterated
cone is formed for all vertices of the star subdivision except the leaves. The dimension of its
homology in degree `i` is the sum over the sets `S` of `i` vertices of degree at least three of the
numbers `mapWordCount E^S Λ^S k`, to which the operators `(d(w) - 1) σ - 1` for `w ∈ S` are applied,
up to `o(k ^ (Λ^i - 1) * k!)`. This is the growth in Section 6 of arXiv:2510.00201. -/
theorem exists_isLittleO_letterDim_iteratedCone_sub [DecidableEq I] [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) (h2 : ∀ v, Γ.degree v ≠ 2) {i : ℕ} (hi : 0 < Γ.maxInessential i) :
    ∃ l : List ((E × Bool) × Bool),
      (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup ∧
      (∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1) ∧
      (fun c : Finset I =>
        (letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
          ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) I F))).homology i) ⟨c.val⟩ : ℝ) -
        ∑ S ∈ Γ.essentialSets i, contentShiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
          (fun c => (mapWordCount (Γ.numEssential S) (Γ.numInessential S) c.card : ℝ)) c)
        =o[contentFilter I] contentScale (Γ.maxInessential i - 1) := by
  obtain ⟨w₀, hw₀⟩ := id hw
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le hw₀)
  obtain ⟨l, h3, h4, h5⟩ := exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds Γ F hw h2
    (hasStarBounds_factorialScale (I := I) F h2 (exists_ends_eq (Γ := Γ)) (Finset.nodup_toList _)
      (fun e => Finset.mem_toList.2 (Finset.mem_univ e)) hi)
  refine ⟨l, h3, h4, (isLittleO_map.1 h5).congr_left fun c => ?_⟩
  simp only [Function.comp_apply, multisetShiftFactors_partCount_val]

end TopComb.Multigraph
