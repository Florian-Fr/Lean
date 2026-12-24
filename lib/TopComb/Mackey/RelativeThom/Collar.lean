module

public import TopComb.Mackey.OrdinaryTheory.SphereProducts
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.RelSubcomplex

/-!
# Open collars of pairs of `G`-spaces, and the pairs `(X × V, A × V ∪ X × V₀)`

Let `(X, A)` be a pair of `G`-spaces for a discrete group `G`. We replace it by the pair

`X' = X × 0 ∪ A × [0, 1]`, `A' = A × (0, 1]`,

in which `A'` is open (`GSpacePair.collar`). If `A ⊆ X` is a `G`-cofibration, then the projection
`(X', A') → (X, A)` is an equivariant homotopy equivalence of pairs. For a representation `V` we
study the pair `(X × V, A × V ∪ X × V₀)` (`GSpacePair.relThomPair`), and show that the comparison of
its Bredon chains with the chains of the orbit spaces is a quasi-isomorphism if `X` is a
`G`-complex and `A` a subcomplex, `X × V` being replaced by `X' × V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Set unitInterval

universe u

namespace TopComb

variable {G : Type u} [Group G]

namespace GSpacePair

theorem GHomotopic.absSub {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) :
    GHomotopic ((absSub G).map f₀) ((absSub G).map f₁) := by
  obtain ⟨F, rfl, rfl⟩ := h
  refine ⟨⟨⟨fun x => ⟨F.toMap (x.1.1, x.2), F.mapsTo (x := (_, _)) x.1.2⟩, ?_⟩,
    fun g x => Subtype.ext (F.map_smul g (x.1.1, x.2)), fun hx => hx.elim⟩, rfl, rfl⟩
  exact (F.toMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

theorem GHomotopic.absSpace {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) :
    GHomotopic ((absSpace G).map f₀) ((absSpace G).map f₁) := by
  obtain ⟨F, rfl, rfl⟩ := h
  exact ⟨⟨F.toMap, F.map_smul, fun hx => hx.elim⟩, rfl, rfl⟩

section Thom

variable (V : Type u) [NormedAddCommGroup V] [DistribMulAction G V] [ContinuousConstSMul G V]

/-- The pair `(X × V, A × V ∪ X × V₀)`, `V₀ = V ∖ 0`, for a pair `(X, A)` of `G`-spaces and a
representation `V`. -/
def relThomPair (P : GSpacePair G) : GSpacePair G where
  carrier := P.carrier × V
  sub := {x | x.1 ∈ P.sub ∨ x.2 ≠ 0}
  smul_mem g _ hx := hx.imp (P.smul_mem g) fun h h0 => h ((smul_eq_zero_iff_eq g).1 h0)

variable {V} {P Q R : GSpacePair G}

/-- The map `(X × V, A × V ∪ X × V₀) → (Y × V, B × V ∪ Y × V₀)` of a map `(X, A) → (Y, B)`. -/
def relThomPairMap (f : P ⟶ Q) : relThomPair V P ⟶ relThomPair V Q :=
  ⟨⟨fun x => (f.toMap x.1, x.2), by fun_prop⟩, fun g x => Prod.ext (f.map_smul g x.1) rfl,
    fun hx => hx.imp f.mapsTo id⟩

theorem relThomPairMap_comp (f : P ⟶ Q) (h : Q ⟶ R) :
    relThomPairMap (V := V) (f ≫ h) = relThomPairMap f ≫ relThomPairMap h :=
  rfl

theorem relThomPairMap_id : relThomPairMap (V := V) (𝟙 P) = 𝟙 _ :=
  rfl

theorem GHomotopic.relThomPairMap {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) :
    GHomotopic (relThomPairMap (V := V) f₀) (relThomPairMap f₁) := by
  obtain ⟨F, rfl, rfl⟩ := h
  refine ⟨⟨⟨fun x => (F.toMap (x.1.1, x.2), x.1.2), ?_⟩, fun g x => ?_, fun hx => ?_⟩, rfl, rfl⟩
  · exact (F.toMap.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd)).prodMk (continuous_snd.comp continuous_fst)
  · exact Prod.ext (F.map_smul g (x.1.1, x.2)) rfl
  · exact hx.imp (F.mapsTo (x := (_, _))) id

end Thom

section Collar

variable (P : GSpacePair G)

/-- The action on `X × 0 ∪ A × [0, 1]`. -/
abbrev collarAction : MulAction G {z : P.carrier × I // z.2 = 0 ∨ z.1 ∈ P.sub} where
  smul g z := ⟨(g • z.1.1, z.1.2), z.2.imp id (P.smul_mem g)⟩
  one_smul z := Subtype.ext (Prod.ext (one_smul G z.1.1) rfl)
  mul_smul g h z := Subtype.ext (Prod.ext (mul_smul g h z.1.1) rfl)

/-- **The open collar** `(X × 0 ∪ A × [0, 1], A × (0, 1])` of a pair `(X, A)` of `G`-spaces. -/
def collar : GSpacePair G :=
  letI := P.collarAction
  { carrier := {z : P.carrier × I // z.2 = 0 ∨ z.1 ∈ P.sub}
    continuousAction := ⟨fun g => (((continuous_const_smul g).comp
      continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
    sub := {z | z.1.2 ≠ 0}
    smul_mem := fun _ _ hx => hx }

theorem continuous_collar_val :
    Continuous fun z : P.collar.carrier => (z.1 : P.carrier × I) :=
  continuous_subtype_val

theorem isOpen_collar_sub : IsOpen P.collar.sub :=
  isOpen_ne_fun P.continuous_collar_val.snd continuous_const

/-- The projection of the collar. -/
def collarProj : P.collar ⟶ P :=
  ⟨⟨fun z => z.1.1, P.continuous_collar_val.fst⟩, fun _ _ => rfl, fun {z} hz => z.2.resolve_left hz⟩

/-- **An equivariant collar retraction** of a pair `(X, A)`: an equivariant retraction of
`X × [0, 1]` onto `X × 0 ∪ A × [0, 1]`. -/
structure CollarRetraction where
  /-- The retraction. -/
  toFun : C(I × P.carrier, P.collar.carrier)
  map_smul (g : G) (t : I) (x : P.carrier) : toFun (t, g • x) = g • toFun (t, x)
  map_zero (x : P.carrier) : (toFun (0, x)).1 = (x, 0)
  map_sub (t : I) {x : P.carrier} (hx : x ∈ P.sub) : (toFun (t, x)).1 = (x, t)

variable {P}

namespace CollarRetraction

variable (r : CollarRetraction P)

theorem apply_collar (z : P.collar.carrier) : r.toFun (z.1.2, z.1.1) = z := by
  refine Subtype.ext ?_
  rcases z.2 with h | h
  · rw [h, r.map_zero]
    exact Prod.ext rfl h.symm
  · exact r.map_sub _ h

/-- The map `x ↦ r(x, 1)` from `(X, A)` to its collar. -/
def section' : P ⟶ P.collar :=
  ⟨⟨fun x => r.toFun (1, x), by fun_prop⟩, fun g x => r.map_smul g 1 x, fun {x} hx => by
    change (r.toFun (1, x)).1.2 ≠ 0
    rw [r.map_sub 1 hx]
    exact one_ne_zero⟩

/-- The set of all `x` with `r(x, 1) ∈ A × (0, 1]`, an open invariant neighbourhood of `A`. -/
def nhd : Set P.carrier :=
  {x | r.section'.toMap x ∈ P.collar.sub}

theorem isOpen_nhd : IsOpen r.nhd :=
  P.isOpen_collar_sub.preimage r.section'.toMap.continuous

theorem smul_mem_nhd (g : G) (x : P.carrier) (hx : x ∈ r.nhd) : g • x ∈ r.nhd := by
  change r.section'.toMap (g • x) ∈ P.collar.sub
  rw [r.section'.map_smul]
  exact P.collar.smul_mem g hx

theorem subset_nhd : P.sub ⊆ r.nhd :=
  fun _ hx => r.section'.mapsTo hx

theorem collarProj_section : GHomotopic (P.collarProj ≫ r.section') (𝟙 P.collar) := by
  refine GHomotopic.symm ⟨⟨⟨fun z => r.toFun (max z.1.1.2 z.2, z.1.1.1), ?_⟩, fun g z => ?_,
    fun {z} hz => ?_⟩, ?_, ?_⟩
  · have h := P.continuous_collar_val.comp (continuous_fst (X := P.collar.carrier) (Y := I))
    exact r.toFun.continuous.comp ((h.snd.max continuous_snd).prodMk h.fst)
  · exact r.map_smul g _ _
  · change (r.toFun (max z.1.1.2 z.2, z.1.1.1)).1.2 ≠ 0
    rw [r.map_sub _ (z.1.2.resolve_left hz)]
    exact ((unitInterval.pos_iff_ne_zero.2 hz).trans_le (le_max_left _ _)).ne'
  · refine hom_ext fun z => ?_
    change r.toFun (max z.1.2 0, z.1.1) = z
    rw [max_eq_left unitInterval.nonneg']
    exact r.apply_collar z
  · refine hom_ext fun z => ?_
    change r.toFun (max z.1.2 1, z.1.1) = r.toFun (1, z.1.1)
    rw [max_eq_right unitInterval.le_one']

theorem section_collarProj : GHomotopic (r.section' ≫ P.collarProj) (𝟙 P) := by
  refine GHomotopic.symm ⟨⟨⟨fun x => (r.toFun (x.2, x.1)).1.1, ?_⟩, fun g x => ?_,
    fun {x} hx => ?_⟩, ?_, ?_⟩
  · exact (P.continuous_collar_val.comp (r.toFun.continuous.comp
      (continuous_snd.prodMk continuous_fst))).fst
  · exact congrArg (fun z => z.1.1) (r.map_smul g x.2 x.1)
  · change (r.toFun (x.2, x.1)).1.1 ∈ P.sub
    rw [r.map_sub _ hx]
    exact hx
  · exact hom_ext fun x => congrArg Prod.fst (r.map_zero x)
  · exact hom_ext fun x => rfl

end CollarRetraction

/-- A `G`-cofibration has an equivariant collar retraction. -/
theorem nonempty_collarRetraction [TopologicalSpace G] [DiscreteTopology G]
    (hA : IsGCofibration G P.sub) : Nonempty (CollarRetraction P) := by
  classical
  have : ContinuousSMul G P.carrier := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  have : ContinuousSMul G P.collar.carrier :=
    ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  obtain ⟨-, hG, hE⟩ := hA
  let f : C(P.carrier, P.collar.carrier) :=
    ⟨fun x => ⟨(x, 0), .inl rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let φ : I × P.carrier → P.collar.carrier := fun p =>
    if h : p.2 ∈ P.sub then ⟨(p.2, p.1), .inr h⟩ else f p.2
  have hφ : ∀ t, ∀ a, (h : a ∈ P.sub) → φ (t, a) = ⟨(a, t), .inr h⟩ :=
    fun t a h => dite_eq_left h
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := hE P.collar.carrier f φ (fun _ _ => rfl) (by
      refine Topology.IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
      exact continuous_swap.continuousOn.congr fun p hp => by
        change (φ (p.1, p.2)).1 = p.swap
        rw [hφ _ _ hp.2]
        rfl)
    (fun g t a ha => by
      rw [hφ _ _ ha, hφ _ _ (hG g a ha)]
      rfl) (fun a ha => by
      rw [hφ _ _ ha]
      rfl)
  exact ⟨⟨Φ, hΦG, fun x => by rw [hΦ0]; rfl, fun t x hx => by rw [hΦA t x hx, hφ _ _ hx]⟩⟩

end Collar

end GSpacePair

open GSpacePair

section Comparison

theorem continuous_subtypeInterProd {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]
    (p : X → Prop) (q : W → Prop) : Continuous fun x : {y : X × W // p y.1 ∧ q y.2} =>
      ((⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩) : {x // p x} × {w // q w}) := by
  fun_prop

variable {V : Type u} [NormedAddCommGroup V] [DistribMulAction G V] [ContinuousConstSMul G V]
  {P : GSpacePair G} {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬)

include h𝒬

/-- The pair `(X × V, A × V ∪ X × V₀)` belongs to an excisive class if `A` is open in `X` and the
products of `X` and `A` with `V` and with `V₀` belong to the class. -/
theorem ExcisiveClass.relThomPair (hA : IsOpen P.sub)
    (h1 : 𝒬 (prodSpace V ((absSpace G).obj P))) (h2 : 𝒬 (prodSpace V ((absSub G).obj P)))
    (h3 : 𝒬 (prodSpace (PuncturedRep V) ((absSpace G).obj P)))
    (h4 : 𝒬 (prodSpace (PuncturedRep V) ((absSub G).obj P))) : 𝒬 (P.relThomPair V) := by
  let U : Set (P.relThomPair V).carrier := {x | x.1 ∈ P.sub}
  let W : Set (P.relThomPair V).carrier := {x | x.2 ≠ 0}
  have hU (g : G) (x) (hx : x ∈ U) : g • x ∈ U := P.smul_mem g hx
  have hW (g : G) (x) (hx : x ∈ W) : g • x ∈ W := fun h0 => hx ((smul_eq_zero_iff_eq g).1 h0)
  have h0 (g : G) (x) (hx : x ∈ (∅ : Set (P.relThomPair V).carrier)) :
      g • x ∈ (∅ : Set _) := hx.elim
  have hUo : IsOpen U := hA.preimage continuous_fst
  have hWo : IsOpen W := isOpen_ne.preimage continuous_snd
  have e2 : 𝒬 (ofSets U ∅ hU h0) := by
    refine (h𝒬.iff_of_iso ?_).1 h2
    exact
    { hom := ⟨⟨fun x => ⟨(x.1.1, x.2), x.1.2⟩, continuous_prodSubtype _⟩, fun _ _ => rfl,
        fun h => h.elim⟩
      inv := ⟨⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), continuous_subtypeProd _⟩, fun _ _ => rfl,
        fun h => h.elim⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have e3 : 𝒬 (ofSets W ∅ hW h0) := by
    refine (h𝒬.iff_of_iso ?_).1 h3
    exact
    { hom := ⟨⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩, PuncturedRep.continuous_prodMk⟩, fun _ _ => rfl,
        fun h => h.elim⟩
      inv := ⟨⟨fun x => (x.1.1, ⟨x.1.2, x.2⟩), PuncturedRep.continuous_prodFst⟩, fun _ _ => rfl,
        fun h => h.elim⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have e4 : 𝒬 (ofSets (U ∩ W) ∅ (fun g x hx => ⟨hU g x hx.1, hW g x hx.2⟩) h0) := by
    refine (h𝒬.iff_of_iso ?_).1 h4
    exact
    { hom := ⟨⟨fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩, Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (PuncturedRep.continuous_val.comp continuous_snd)) _⟩, fun _ _ => rfl,
        fun h => h.elim⟩
      inv := ⟨⟨fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩),
          continuous_subtypeInterProd (fun x => x ∈ P.sub) fun v : V => v ≠ 0⟩,
        fun _ _ => rfl, fun h => h.elim⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  refine h𝒬.pair _ ?_ ((h𝒬.iff_of_iso ?_).1 h1)
  · exact h𝒬.union (X := (P.relThomPair V).carrier) (hU := hU) (hV := hW)
      (hUV := fun g x hx => hx.imp (hU g x) (hW g x))
      (hI := fun g x hx => ⟨hU g x hx.1, hW g x hx.2⟩) hUo hWo e2 e3 e4
  · exact { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
            inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
            hom_inv_id := rfl
            inv_hom_id := rfl }

/-- The pairs `(X × V, X × V₀)` and `(X × V, A × V ∪ X × V₀)` of a pair with a collar retraction,
and those of its collar, belong to an excisive class if the products of `X` and `A` with `V` and
with `V₀` belong to the class. -/
theorem ExcisiveClass.collarThom (r : CollarRetraction P)
    (h1 : 𝒬 (prodSpace V ((absSpace G).obj P))) (h2 : 𝒬 (prodSpace V ((absSub G).obj P)))
    (h3 : 𝒬 (prodSpace (PuncturedRep V) ((absSpace G).obj P)))
    (h4 : 𝒬 (prodSpace (PuncturedRep V) ((absSub G).obj P))) :
    𝒬 (P.collar.relThomPair V) ∧ 𝒬 (P.collar.thomPair V) := by
  have key (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z] :
      (𝒬 (prodSpace Z ((absSpace G).obj P)) → 𝒬 (prodSpace Z ((absSpace G).obj P.collar))) ∧
      (𝒬 (prodSpace Z ((absSub G).obj P)) → 𝒬 (prodSpace Z ((absSub G).obj P.collar))) := by
    have h := h𝒬.productWith Z
    refine ⟨h.homotopy ((absSpace G).map r.section') ((absSpace G).map P.collarProj) ?_ ?_,
      h.homotopy ((absSub G).map r.section') ((absSub G).map P.collarProj) ?_ ?_⟩
    · exact r.section_collarProj.absSpace
    · exact r.collarProj_section.absSpace
    · exact r.section_collarProj.absSub
    · exact r.collarProj_section.absSub
  have h1' := (key V).1 h1
  have h3' := (key (PuncturedRep V)).1 h3
  refine ⟨h𝒬.relThomPair P.isOpen_collar_sub h1' ((key V).2 h2) h3' ((key _).2 h4), ?_⟩
  refine h𝒬.pair _ ((h𝒬.iff_of_iso ?_).1 h3') ((h𝒬.iff_of_iso ?_).1 h1')
  · exact
      { hom := ⟨⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩, PuncturedRep.continuous_prodMk⟩, fun _ _ => rfl,
          fun hx => False.elim hx⟩
        inv := ⟨⟨fun x => (x.1.1, ⟨x.1.2, x.2⟩), PuncturedRep.continuous_prodFst⟩, fun _ _ => rfl,
          fun hx => False.elim hx⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
  · exact { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
            inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
            hom_inv_id := rfl
            inv_hom_id := rfl }

end Comparison

end TopComb
