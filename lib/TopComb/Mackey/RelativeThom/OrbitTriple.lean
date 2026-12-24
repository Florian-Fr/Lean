module

public import TopComb.Mackey.RelativeThom.PairThom

/-!
# The exact sequence of `(X × V, A × V ∪ X × V₀, A × V)` for orbit spaces

Let `(X, A)` be a pair of `G`-spaces with an equivariant collar retraction, and `V` a
representation of `G`. The exact sequence of the triple and excision give a long exact sequence

`H^n((X × V)/G, (A × V ∪ X × V₀)/G) → H^n((X × V)/G, (A × V)/G) → H^n((X × V₀)/G, (A × V₀)/G)
  → H^{n+1}((X × V)/G, (A × V ∪ X × V₀)/G)`

(`exact_triple`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite TopPair TauCeti Module Set Topology

namespace TopComb

universe u

open GSpacePair

/-- Exactness is invariant under isomorphisms of sequences. -/
theorem exact_iff_of_bijective {A B C A' B' C' : Type*} [Zero C] [Zero C'] {f : A → B} {g : B → C}
    {f' : A' → B'} {g' : B' → C'} (a : A → A') (b : B → B') (c : C → C') (ha : a.Surjective)
    (hb : b.Bijective) (hc : c.Injective) (h0 : c 0 = 0) (h1 : ∀ x, f' (a x) = b (f x))
    (h2 : ∀ y, g' (b y) = c (g y)) : Function.Exact f g ↔ Function.Exact f' g' := by
  have h3 (y : B) : g' (b y) = 0 ↔ g y = 0 := by
    rw [h2]
    exact ⟨fun h => hc (h.trans h0.symm), fun h => by rw [h, h0]⟩
  have h4 (y : B) : b y ∈ range f' ↔ y ∈ range f := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := ha x
      exact ⟨x, hb.1 ((h1 x).symm.trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨a x, h1 x⟩
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 y
    exact (h3 y).trans ((h y).trans (h4 y).symm)
  · exact (h3 y).symm.trans ((h (b y)).trans (h4 y))

variable {G : Type u} [Group G] {V : Type u} [NormedAddCommGroup V] [DistribMulAction G V]
  [ContinuousConstSMul G V] {R : Type u} [CommRing R] (M : ModuleCat.{u} R) {P Q : GSpacePair G}

namespace GSpacePair

variable (V P) in
/-- The inclusion `(X × V, A × V) → (X × V, A × V ∪ X × V₀)`. -/
def toRelThomPair : prodSpace V P ⟶ relThomPair V P :=
  ⟨ContinuousMap.id _, fun _ _ => rfl, fun hx => .inl hx⟩

variable (V) in
/-- The inclusion `V₀ → V`. -/
def puncturedIncl : C(PuncturedRep V, V) :=
  ⟨Subtype.val, PuncturedRep.continuous_val⟩

variable (V P) in
/-- The inclusion `(X × V₀, A × V₀) → (X × V, A × V)`. -/
def fromPunctured : prodSpace (PuncturedRep V) P ⟶ prodSpace V P :=
  P.prodSpaceMapRight (puncturedIncl V) fun _ _ => rfl

theorem isEmbedding_fromPunctured : IsEmbedding (fromPunctured V P).toMap :=
  IsEmbedding.id.prodMap (IsEmbedding.subtypeVal (p := fun v : V => v ≠ 0))

theorem orbitImage_subset :
    (prodSpace V P).orbitImage ⊆ (show Set (prodSpace V P).orbitSpace from
      (relThomPair V P).orbitImage) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x => exact fun hx => mapsTo_orbitImage (toRelThomPair V P) hx

theorem mem_relThomPair_of_punctured (x : (prodSpace (PuncturedRep V) P).orbitSpace) :
    orbitSpaceMap (fromPunctured V P) x ∈ (show Set (prodSpace V P).orbitSpace from
      (relThomPair V P).orbitImage) := by
  induction x using Quotient.inductionOn with
  | h x => exact (mk_mem_orbitImage (P := relThomPair V P) (x.1, x.2.1)).2 (.inr x.2.2)

variable (V P) in
/-- The map of `((X × V₀)/G, (A × V₀)/G)` to the inner pair of the triple. -/
def puncturedToInner : (orbitPair G).obj (prodSpace (PuncturedRep V) P) ⟶
    interPair (X := (prodSpace V P).orbitSpace) (relThomPair V P).orbitImage
      (prodSpace V P).orbitImage :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x => ⟨orbitSpaceMap (fromPunctured V P) x,
      mem_relThomPair_of_punctured x⟩, (orbitSpaceMap (fromPunctured V P)).hom.continuous.subtype_mk
        _⟩)
    (TopCat.ofHom ⟨fun x => ⟨⟨orbitSpaceMap (fromPunctured V P)
      (((orbitPair G).obj (prodSpace (PuncturedRep V) P)).map x), mem_relThomPair_of_punctured _⟩,
        mapsTo_orbitImage (fromPunctured V P) ⟨x, rfl⟩⟩,
      (((orbitSpaceMap (fromPunctured V P)).hom.continuous.comp
        ((orbitPair G).obj (prodSpace (PuncturedRep V) P)).map.hom.continuous).subtype_mk
          _).subtype_mk _⟩) rfl

theorem puncturedToInner_excisionMap : puncturedToInner V P ≫
    excisionMap (X := (prodSpace V P).orbitSpace) (relThomPair V P).orbitImage
      (prodSpace V P).orbitImage =
        (orbitPair G).map (fromPunctured V P) ≫ (prodSpace V P).orbitPairIso.hom := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
  refine (excisionMap_fst_apply (X := (prodSpace V P).orbitSpace) _ _ _).trans ?_
  exact (fst_orbitPairIso_hom (P := prodSpace V P) _).symm

end GSpacePair

/-- Excision for `((X × V₀)/G, (A × V₀)/G)`, if `A` is open in `X`. -/
theorem bijective_puncturedToInner (hA : IsOpen P.sub) (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (puncturedToInner V P) n) := by
  let X := (prodSpace V P).orbitSpace
  let a : Set X := (relThomPair V P).orbitImage
  let b : Set X := (prodSpace V P).orbitImage
  let c : Set X := (thomPair V P).orbitImage
  have hb : IsOpen b := isOpen_orbitImage (P := prodSpace V P) (hA.preimage continuous_fst)
  have hc : IsOpen c := isOpen_orbitImage (P := thomPair V P) (isOpen_ne.preimage continuous_snd)
  have he : IsEmbedding (orbitSpaceMap (fromPunctured V P)) :=
    isEmbedding_orbitMap (fromPunctured V P).map_smul isEmbedding_fromPunctured
  have h1 := isIso_singularCohomologyMap_of_open_cover (R := ModuleCat.of R R) (k := R) (M := M)
    (puncturedToInner V P) (he.codRestrict a mem_relThomPair_of_punctured) (fun x hx => ?_)
    (fun i : Bool => bif i then (Subtype.val ⁻¹' b : Set a) else Subtype.val ⁻¹' c)
    (fun i => by
      cases i
      exacts [hc.preimage continuous_subtype_val, hb.preimage continuous_subtype_val]) ?_ ?_ n
  · exact (ConcreteCategory.isIso_iff_bijective _).1 h1
  · obtain ⟨y, hy⟩ := hx
    have h2 : orbitSpaceMap (fromPunctured V P) x ∈ b := by
      have h3 : y.1.1 = orbitSpaceMap (fromPunctured V P) x := congrArg Subtype.val hy
      rw [← h3]
      exact y.2
    induction x using Quotient.inductionOn with
    | h x =>
      have h3 : x.1 ∈ P.sub := (mk_mem_orbitImage (P := prodSpace V P) (x.1, x.2.1)).1 h2
      exact ⟨Quotient.mk (orbitRel G (prodSpace (PuncturedRep V) P).sub) ⟨x, h3⟩, rfl⟩
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨x, hx⟩ := x
    induction x using Quotient.inductionOn with
    | h x =>
      rcases (mk_mem_orbitImage (P := relThomPair V P) x).1 hx with h | h
      · exact ⟨true, (mk_mem_orbitImage (P := prodSpace V P) x).2 h⟩
      · exact ⟨false, (mk_mem_orbitImage (P := thomPair V P) x).2 h⟩
  · rintro (_ | _)
    · refine .inr fun x hx => ?_
      obtain ⟨x, hx'⟩ := x
      induction x using Quotient.inductionOn with
      | h x =>
        have h3 : x.2 ≠ 0 := (mk_mem_orbitImage (P := thomPair V P) x).1 hx
        exact ⟨Quotient.mk (orbitRel G (prodSpace (PuncturedRep V) P).carrier) (x.1, ⟨x.2, h3⟩),
          rfl⟩
    · exact .inl fun x hx => ⟨⟨x, hx⟩, rfl⟩

section Open

variable (V) in
/-- The connecting homomorphism of the triple for an open pair. -/
def openTripleHom (hA : IsOpen P.sub) (n : ℕ) :
    ((orbitPair G).obj (prodSpace (PuncturedRep V) P)).singularCohomology (ModuleCat.of R R) R M n
      →ₗ[R] ((orbitPair G).obj (relThomPair V P)).singularCohomology (ModuleCat.of R R) R M
        (n + 1) :=
  (TopPair.singularCohomologyMap (relThomPair V P).orbitPairIso.hom (n + 1)).hom ∘ₗ
    tripleConnecting M (X := (prodSpace V P).orbitSpace) orbitImage_subset n ∘ₗ
      (LinearEquiv.ofBijective (TopPair.singularCohomologyMap (puncturedToInner V P) n).hom
        (bijective_puncturedToInner M hA n)).symm.toLinearMap

theorem openTripleHom_apply (hA : IsOpen P.sub) (n : ℕ)
    (y : (interPair (X := (prodSpace V P).orbitSpace) (relThomPair V P).orbitImage
      (prodSpace V P).orbitImage).singularCohomology (ModuleCat.of R R) R M n) :
    openTripleHom V M hA n (TopPair.singularCohomologyMap (puncturedToInner V P) n y) =
      TopPair.singularCohomologyMap (relThomPair V P).orbitPairIso.hom (n + 1)
        (tripleConnecting M (X := (prodSpace V P).orbitSpace) orbitImage_subset n y) := by
  refine congrArg (fun x => TopPair.singularCohomologyMap (relThomPair V P).orbitPairIso.hom (n + 1)
    (tripleConnecting M (X := (prodSpace V P).orbitSpace) orbitImage_subset n x)) ?_
  exact LinearEquiv.ofBijective_symm_apply_apply (TopPair.singularCohomologyMap
    (puncturedToInner V P) n).hom (h := bijective_puncturedToInner M hA n) y

theorem orbitPairIso_tripleRestrict (n : ℕ)
    (x : (ofSubset (X := (prodSpace V P).orbitSpace)
      (relThomPair V P).orbitImage).singularCohomology
      (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap ((orbitPair G).map (toRelThomPair V P)) n
        (TopPair.singularCohomologyMap (relThomPair V P).orbitPairIso.hom n x) =
      TopPair.singularCohomologyMap (prodSpace V P).orbitPairIso.hom n
        (tripleRestrict M (X := (prodSpace V P).orbitSpace) orbitImage_subset n x) := by
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans
    (Eq.trans ?_ (singularCohomologyMap_comp_apply _ _ _ _))
  refine congrArg (fun f => TopPair.singularCohomologyMap f n x) ?_
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
  refine (fst_orbitPairIso_hom (P := relThomPair V P) _).trans (Eq.symm ?_)
  refine (ofSubsetMap_fst_apply (𝟙 (prodSpace V P).orbitSpace) _ _).trans ?_
  refine (fst_orbitPairIso_hom (P := prodSpace V P) x).trans ?_
  induction x using Quotient.inductionOn with
  | h x => rfl

theorem puncturedToInner_excisionRestrict (n : ℕ)
    (x : (ofSubset (X := (prodSpace V P).orbitSpace) (prodSpace V P).orbitImage).singularCohomology
      (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap ((orbitPair G).map (fromPunctured V P)) n
        (TopPair.singularCohomologyMap (prodSpace V P).orbitPairIso.hom n x) =
      TopPair.singularCohomologyMap (puncturedToInner V P) n
        (excisionRestrict M (X := (prodSpace V P).orbitSpace) (relThomPair V P).orbitImage
          (prodSpace V P).orbitImage n x) := by
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans
    (Eq.trans ?_ (singularCohomologyMap_comp_apply _ _ _ _))
  exact congrArg (fun f => TopPair.singularCohomologyMap f n x) puncturedToInner_excisionMap.symm

/-- The three exactness statements for an open pair. -/
theorem exact_openTriple (hA : IsOpen P.sub) (n : ℕ) :
    Function.Exact
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (toRelThomPair V P)) n)
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (fromPunctured V P)) n) ∧
    Function.Exact
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (fromPunctured V P)) n) (openTripleHom V M hA n) ∧
    Function.Exact (openTripleHom V M hA n)
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (toRelThomPair V P)) (n + 1)) := by
  have hT (n) := bijective_map_iso M n (relThomPair V P).orbitPairIso
  have hS (n) := bijective_map_iso M n (prodSpace V P).orbitPairIso
  have hW := bijective_puncturedToInner (V := V) M hA n
  have hs : (prodSpace V P).orbitImage ⊆ (show Set (prodSpace V P).orbitSpace from
      (relThomPair V P).orbitImage) := orbitImage_subset
  exact ⟨(exact_iff_of_bijective _ _ _ (hT n).2 (hS n) hW.1 (map_zero _)
      (orbitPairIso_tripleRestrict M n) (puncturedToInner_excisionRestrict M n)).1
        (exact_tripleRestrict_excisionRestrict M hs n),
    (exact_iff_of_bijective _ _ _ (hS n).2 hW (hT (n + 1)).1 (map_zero _)
      (puncturedToInner_excisionRestrict M n) (openTripleHom_apply M hA n)).1
        (exact_excisionRestrict_connecting M hs n),
    (exact_iff_of_bijective _ _ _ hW.2 (hT (n + 1)) (hS (n + 1)).1 (map_zero _)
      (openTripleHom_apply M hA n) (orbitPairIso_tripleRestrict M (n + 1))).1
        (exact_connecting_tripleRestrict M hs n)⟩

end Open

section Collar

variable (r : CollarRetraction P)

include r in
theorem bijective_prodSpaceMap_collarProj (Z : Type u) [TopologicalSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] (n : ℕ) : Function.Bijective
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (prodSpaceMap Z P.collarProj)) n) :=
  bijective_orbit_of_homotopy M _ (prodSpaceMap Z r.section')
    r.collarProj_section.prodSpaceMap r.section_collarProj.prodSpaceMap n

include r in
theorem bijective_relThomPairMap_collar (n : ℕ) : Function.Bijective
    (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) n) :=
  bijective_orbit_of_homotopy M _ (relThomPairMap r.section')
    (r.collarProj_section.relThomPairMap (V := V)) (r.section_collarProj.relThomPairMap (V := V)) n

variable (V) in
/-- The connecting homomorphism
`H^n((X × V₀)/G, (A × V₀)/G) → H^{n+1}((X × V)/G, (A × V ∪ X × V₀)/G)`. -/
def tripleHom (n : ℕ) :
    ((orbitPair G).obj (prodSpace (PuncturedRep V) P)).singularCohomology (ModuleCat.of R R) R M n
      →ₗ[R] ((orbitPair G).obj (relThomPair V P)).singularCohomology (ModuleCat.of R R) R M
        (n + 1) :=
  (LinearEquiv.ofBijective (TopPair.singularCohomologyMap
      ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) (n + 1)).hom
    (bijective_relThomPairMap_collar M r (n + 1))).symm.toLinearMap ∘ₗ
      openTripleHom V M P.isOpen_collar_sub n ∘ₗ
        (TopPair.singularCohomologyMap
          ((orbitPair G).map (prodSpaceMap (PuncturedRep V) P.collarProj)) n).hom

theorem collarProj_tripleHom (n : ℕ)
    (y : ((orbitPair G).obj (prodSpace (PuncturedRep V) P)).singularCohomology (ModuleCat.of R R) R
      M n) :
    TopPair.singularCohomologyMap ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) (n + 1)
        (tripleHom V M r n y) =
      openTripleHom V M P.isOpen_collar_sub n (TopPair.singularCohomologyMap
        ((orbitPair G).map (prodSpaceMap (PuncturedRep V) P.collarProj)) n y) :=
  LinearEquiv.apply_ofBijective_symm_apply (TopPair.singularCohomologyMap
      ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) (n + 1)).hom
    (h := bijective_relThomPairMap_collar M r (n + 1)) _

/-- **The exact sequence of the triple** `(X × V, A × V ∪ X × V₀, A × V)` for orbit spaces, with
`((X × V₀)/G, (A × V₀)/G)` as third pair. -/
theorem exact_triple (n : ℕ) :
    Function.Exact
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (toRelThomPair V P)) n)
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (fromPunctured V P)) n) ∧
    Function.Exact
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (fromPunctured V P)) n) (tripleHom V M r n) ∧
    Function.Exact (tripleHom V M r n)
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map (toRelThomPair V P)) (n + 1)) := by
  obtain ⟨h1, h2, h3⟩ := exact_openTriple (V := V) M P.isOpen_collar_sub n
  have hT (n) := bijective_relThomPairMap_collar (V := V) M r n
  have hS (n) := bijective_prodSpaceMap_collarProj M r V n
  have hW := bijective_prodSpaceMap_collarProj M r (PuncturedRep V) n
  have c1 (n) (x : ((orbitPair G).obj (relThomPair V P)).singularCohomology (ModuleCat.of R R) R
      M n) := (singularCohomologyMap_orbit_comp (toRelThomPair V P.collar)
        (relThomPairMap P.collarProj) n x).symm.trans
          (singularCohomologyMap_orbit_comp (prodSpaceMap V P.collarProj) (toRelThomPair V P) n x)
  have c2 (x : ((orbitPair G).obj (prodSpace V P)).singularCohomology (ModuleCat.of R R) R
      M n) := (singularCohomologyMap_orbit_comp (fromPunctured V P.collar)
        (prodSpaceMap V P.collarProj) n x).symm.trans
          (singularCohomologyMap_orbit_comp (prodSpaceMap (PuncturedRep V) P.collarProj)
            (fromPunctured V P) n x)
  have c3 (y) := (collarProj_tripleHom (V := V) M r n y).symm
  exact ⟨(exact_iff_of_bijective _ _ _ (hT n).2 (hS n) hW.1 (map_zero _) (c1 n) c2).2 h1,
    (exact_iff_of_bijective _ _ _ (hS n).2 hW (hT (n + 1)).1 (map_zero _) c2 c3).2 h2,
    (exact_iff_of_bijective _ _ _ hW.2 (hT (n + 1)) (hS (n + 1)).1 (map_zero _) c3
      (c1 (n + 1))).2 h3⟩

end Collar

end TopComb
