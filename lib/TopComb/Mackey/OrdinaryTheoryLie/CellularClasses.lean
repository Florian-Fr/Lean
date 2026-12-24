module

public import TopComb.AdditiveInvariant.GComplex.Cylinder
public import TopComb.Mackey.OrdinaryTheoryLie.ComplexConstructions

/-!
# Classes of pairs of `G`-complexes

The statements on ordinary homology theories of `G`-complexes hold for every class `C` of pairs of
`G`-spaces with the following properties (`GTopPair.IsCellularClass a C`): `C` is closed under
isomorphisms; every pair in `C` is a relative `G`-complex of finite dimension (with finitely many
cells, unless the condition `a` holds) whose pairs of skeleta `(X, X_{<n})` and
`(X_{<n+1}, X_{<n})` belong to `C`; and `C` contains the pairs `(Dⁿ, S^{n-1}) × ⨿_j G/K_j` and the
spaces `S^{n-1} × G/H`. There are two examples:

* `GTopPair.isCellularClass_isSubcomplexPair`: the pairs of a (finite) `G`-complex and a subcomplex,
  `GTopPair.IsSubcomplexPair a`;
* `GTopPair.isCellularClass_isComplexPair`: all (finite) relative `G`-complexes,
  `GTopPair.IsComplexPair a`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology unitInterval

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace RelGCWComplex

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {a : Prop} {K : RelGCWComplex.{u, u} G C D}

theorem IsFiniteOr.rel (hK : K.IsFiniteOr a) {E : Set X} (hE : K.IsSubcomplex E D) :
    hE.rel.IsFiniteOr a := by
  obtain ⟨N, hN⟩ := hK.exists_dim
  refine .of_attachments (N := N) ((congrArg (E ∪ ·) hN).trans (union_eq_right.2 hE.subset))
    fun m => ⟨(K.cells m).relUnion (K.isClosed_skeletonLT m) E hE.isClosed hE.smul_mem
      (hE.closedCell_subset m), (hK.finite_cell m).imp_right fun (_ : Finite (K.cell m)) =>
        Subtype.finite (p := fun j : K.cell m => ¬(K.openCell m j ∩ E).Nonempty)⟩

theorem IsFiniteOr.toRelGCWComplex (hK : K.IsFiniteOr a) {E E₀ : Set X}
    (hE : K.IsSubcomplex E E₀) : hE.toRelGCWComplex.IsFiniteOr a where
  exists_dim := by
    obtain ⟨N, hN⟩ := hK.exists_dim
    exact ⟨N, (congrArg (E ∩ ·) hN).trans (inter_eq_left.2 hE.subset)⟩
  finite_cells := hK.finite_cells.imp_right fun (_ : Finite K.Cells) => by
    obtain ⟨e, -⟩ := hE.exists_cellsEquiv
    exact Finite.of_equiv _ e.symm

theorem IsFiniteOr.absCylinder {K : GCWComplex.{u, u} G C} (hK : K.IsFiniteOr a) :
    K.absCylinder.IsFiniteOr a where
  exists_dim := by
    obtain ⟨N, hN⟩ := hK.exists_dim
    exact ⟨N + 1, Subset.antisymm (K.absCylinder.skeletonLT_subset _) fun _ hp => .inr (hN.ge hp)⟩
  finite_cells := hK.finite_cells.imp_right fun (_ : Finite K.Cells) => inferInstance

/-- The part `∂I × X ∪ I × E` of the cylinder of a `G`-complex `X` with a subcomplex `E` is a
subcomplex. -/
theorem IsSubcomplex.absCylinder {K : GCWComplex.{u, u} G (univ : Set X)} {E : Set X}
    (hE : K.IsSubcomplex E ∅) :
    K.absCylinder.IsSubcomplex {p : GCyl X | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 ∈ E} ∅ := by
  refine .of_openCell (fun _ _ => trivial) ?_ (inter_empty _)
    (fun g p hp => hp.imp id (hE.smul_mem g p.2)) fun p ⟨z, hz, hzE⟩ => ?_
  · exact ((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_fst)).union
        (hE.isClosed.preimage (continuous_snd (X := I) (Y := X)))
  · obtain ⟨q, ⟨ε, hε, -, h⟩ | ⟨-, h⟩⟩ := K.absCylinder_openCell p
    · intro w hw
      have h1 : w.1 = ε := (h.subset hw).1
      exact .inl (h1.symm ▸ hε)
    · have h1 := h.subset hz
      have h2 : z.2 ∈ E := hzE.resolve_left fun h => h.elim h1.1 h1.2.1
      exact fun w hw => .inr (hE.openCell_subset ⟨z.2, h1.2.2, h2⟩ (h.subset hw).2.2)

end RelGCWComplex

namespace GTopPair

variable {a : Prop} {P Q : GTopPair G}

/-! ### Pairs of a complex and a subcomplex -/

/-- The pair `P = (X, A)` consists of a `G`-complex `X` of finite dimension, with finitely many
cells unless the condition `a` holds, and a subcomplex `A`. -/
def IsSubcomplexPair (a : Prop) (P : GTopPair G) : Prop :=
  ∃ K : GCWComplex.{u, u} G (univ : Set P.carrier),
    K.IsFiniteOr a ∧ K.IsSubcomplex (P.sub : Set P.carrier) ∅

/-- A `G`-complex with a subcomplex is a relative `G`-complex. -/
theorem IsSubcomplexPair.isComplexPair (hP : P.IsSubcomplexPair a) : P.IsComplexPair a :=
  let ⟨_, hK, hE⟩ := hP
  ⟨hE.rel, hK.rel hE⟩

theorem IsSubcomplexPair.of_iso (e : P ≅ Q) (hP : P.IsSubcomplexPair a) :
    Q.IsSubcomplexPair a := by
  obtain ⟨K, hK, hE⟩ := hP
  let i := isoHomeomorph e
  have hiG : ∀ (g : G) x, i (g • x) = g • i x := e.hom.toMap.map_smul
  have hsub := image_isoHomeomorph_sub e
  have h1 : (univ : Set Q.carrier) = i '' univ := by rw [image_univ, i.surjective.range_eq]
  have h2 : (∅ : Set Q.carrier) = i '' ∅ := (image_empty _).symm
  let L : GCWComplex.{u, u} G (univ : Set Q.carrier) :=
    (K.image i.isClosedEmbedding hiG).copy h1 h2
  refine ⟨L, (hK.image i.isClosedEmbedding hiG).copy h1 h2, .of_openCell (subset_univ _) ?_
    (inter_empty _) (fun g _ hy => Q.sub.smul_mem g hy) ?_⟩
  · exact hsub ▸ i.isClosedMap _ hE.isClosed
  · rintro ⟨n, j⟩ ⟨y, hy, hyE⟩
    obtain ⟨j', hj'⟩ := (L.exists_openCell_eq_iff ((K.cells n).image i.isClosedEmbedding hiG)
      rfl rfl).1 j
    have h3 : L.openCell n j = i '' K.openCell n j' := by
      refine hj'.symm.trans (Set.ext fun y => ⟨?_, ?_⟩)
      · rintro ⟨g, x, hx, rfl⟩
        exact ⟨_, ⟨g, x, hx, rfl⟩, hiG g _⟩
      · rintro ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
        exact ⟨g, x, hx, (hiG g _).symm⟩
    obtain ⟨x, hx, rfl⟩ := h3.subset hy
    have hxE : x ∈ (P.sub : Set P.carrier) := (i.injective.mem_set_image).1 (hsub.ge hyE)
    change L.openCell n j ⊆ _
    rw [h3, ← hsub]
    exact image_mono (hE.openCell_subset ⟨x, hx, hxE⟩)

section Within

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  {K : GCWComplex.{u, u} G (univ : Set Z)} (hK : K.IsFiniteOr a) {S B : SubMulAction G Z}

include hK

/-- Two subcomplexes `S` and `B` of a `G`-complex give the pair `(S, S ∩ B)` of a complex and a
subcomplex. -/
theorem isSubcomplexPair_within (hS : K.IsSubcomplex (S : Set Z) ∅)
    (hB : K.IsSubcomplex (B : Set Z) ∅) : (within S B).IsSubcomplexPair a := by
  let L := hS.toRelGCWComplex.toSubtype
  obtain ⟨e, he⟩ := hS.toRelGCWComplex.exists_cellsEquiv_toSubtype
  obtain ⟨e', he'⟩ := hS.exists_cellsEquiv
  have h2 : (∅ : Set S) = Subtype.val ⁻¹' ∅ := rfl
  refine ⟨L.copy rfl h2, ((hK.toRelGCWComplex hS).toSubtype).copy rfl h2,
    .of_openCell (subset_univ _) (hB.isClosed.preimage continuous_subtype_val) (inter_empty _)
      (fun g _ hx => hB.smul_mem g _ hx) ?_⟩
  rintro p ⟨x, hx, hxB⟩ y hy
  have h3 : Subtype.val '' RelGCWComplex.Cells.openCell (K := L) p =
      (e' (e p)).1.openCell := (he p).2.2.trans (he' (e p)).2.2
  exact hB.openCell_subset ⟨x.1, h3.subset ⟨x, hx, rfl⟩, hxB⟩ (h3.subset ⟨y, hy, rfl⟩)

/-- A subcomplex is a `G`-complex. -/
theorem isSubcomplexPair_ofSpace (hS : K.IsSubcomplex (S : Set Z) ∅) :
    (ofSpace S : GTopPair G).IsSubcomplexPair a :=
  (isSubcomplexPair_within (B := ⊥) hK hS K.isSubcomplex_base).of_iso
    ⟨⟨EquivariantMap.id G _, fun _ h => h.elim⟩, ⟨EquivariantMap.id G _, fun _ h => h.elim⟩,
      rfl, rfl⟩

end Within

/-- The suspension `(I × X, ∂I × X ∪ I × A)` of a `G`-complex with a subcomplex. -/
theorem IsSubcomplexPair.suspend (hP : P.IsSubcomplexPair a) :
    (suspend P).IsSubcomplexPair a := by
  obtain ⟨K, hK, hE⟩ := hP
  exact ⟨K.absCylinder, hK.absCylinder, hE.absCylinder⟩

/-- For a pair of a complex and a subcomplex, the subcomplex belongs to the class as well. -/
theorem IsSubcomplexPair.sub (hP : P.IsSubcomplexPair a) :
    (ofSpace P.sub : GTopPair G).IsSubcomplexPair a :=
  let ⟨_, hK, hE⟩ := hP
  isSubcomplexPair_ofSpace hK hE

variable [IsTopologicalGroup G]

theorem isSubcomplexPair_diskPair {J : Type u} (hJ : a ∨ Finite J) (K : J → OrbitCat G) (n : ℕ) :
    (diskPair n (OrbitSum K) : GTopPair G).IsSubcomplexPair a := by
  induction n with
  | zero =>
    let c := GCellAttachment.ofOrbits K 0
    have h1 : ((diskPair 0 (OrbitSum K) : GTopPair G).sub : Set (DiskProd 0 (OrbitSum K))) = ∅ :=
      eq_empty_of_forall_notMem fun p hp => (diskPairZeroIso (OrbitSum K)).inv.mapsTo p hp
    let L : GCWComplex.{u, u} G (univ : Set (DiskProd 0 (OrbitSum K))) :=
      (c.toComplex (GCellAttachment.isClosed_diskPair_sub 0 _)).copy rfl h1.symm
    refine ⟨L, (c.isFiniteOr_toComplex _ hJ).copy rfl h1.symm, ?_⟩
    rw [h1]
    exact L.isSubcomplex_base
  | succ n ih => exact ih.suspend.of_iso (diskPairSuccIso n _).symm

/-! ### Classes of pairs -/

/-- **A cellular class of pairs of `G`-spaces**: a class `C`, closed under isomorphisms, of relative
`G`-complexes of finite dimension (with finitely many cells unless `a` holds) which contains the
pairs of skeleta of its members, the pairs `(Dⁿ, S^{n-1}) × ⨿_j G/K_j` (for finite index sets,
unless `a` holds) and the spaces `S^{n-1} × G/H`. -/
structure IsCellularClass (a : Prop) (C : GTopPair G → Prop) : Prop where
  of_iso : ∀ {P Q : GTopPair G}, (P ≅ Q) → C P → C Q
  exists_complex : ∀ P, C P → ∃ K : RelGCWComplex.{u, u} G (univ : Set P.carrier)
    (P.sub : Set P.carrier), K.IsFiniteOr a ∧ ∀ n, C (K.over n) ∧ C (K.layer n)
  diskPair : ∀ {J : Type u}, a ∨ Finite J → ∀ (K : J → OrbitCat G) (n : ℕ),
    C (diskPair n (OrbitSum K))
  sphere : ∀ (K : PUnit.{u + 1} → OrbitCat G) (n : ℕ),
    C (ofSpace (GTopPair.diskPair n (OrbitSum K) : GTopPair G).sub)

/-- The finite `G`-complexes with a subcomplex form a cellular class. -/
theorem isCellularClass_isSubcomplexPair : IsCellularClass (G := G) a (IsSubcomplexPair a) where
  of_iso := IsSubcomplexPair.of_iso
  exists_complex P hP := by
    obtain ⟨K, hK, hE⟩ := hP
    have h1 : ∀ n, K.IsSubcomplex ((P.sub : Set P.carrier) ∪ K.skeletonLT n) ∅ := fun n =>
      hE.union (K.isSubcomplex_skeletonLT n)
    exact ⟨hE.rel, hK.rel hE, fun n => ⟨⟨K, hK, h1 n⟩,
      isSubcomplexPair_within (S := hE.rel.skel (n + 1)) (B := hE.rel.skel n) hK (h1 _) (h1 _)⟩⟩
  diskPair := isSubcomplexPair_diskPair
  sphere K n := (isSubcomplexPair_diskPair (.inr inferInstance) K n).sub

/-- The finite relative `G`-complexes form a cellular class. -/
theorem isCellularClass_isComplexPair : IsCellularClass (G := G) a (IsComplexPair a) where
  of_iso := IsComplexPair.of_iso
  exists_complex _ hP :=
    let ⟨K, hK⟩ := hP
    ⟨K, hK, fun n => ⟨isComplexPair_over hK n, isComplexPair_layer hK n⟩⟩
  diskPair := isComplexPair_diskPair
  sphere K n := (isSubcomplexPair_diskPair (.inr inferInstance) K n).sub.isComplexPair

theorem IsCellularClass.isComplexPair {C : GTopPair G → Prop} (hC : IsCellularClass a C)
    (hP : C P) : P.IsComplexPair a :=
  let ⟨K, hK, _⟩ := hC.exists_complex P hP
  ⟨K, hK⟩

/-- `(Dⁿ, S^{n-1}) × ⨿_{j ∈ J} G/H ≅ (Dⁿ, S^{n-1}) × G/H` for a set `J` with one element. -/
def diskPairUnitIso (H : OrbitCat G) (n : ℕ) :
    (GTopPair.diskPair n (OrbitSum fun _ : PUnit.{u + 1} => H) : GTopPair G) ≅
      GTopPair.diskPair n (G ⧸ H.sub) where
  hom := diskPairMap n ⟨⟨fun p => p.2, continuous_sigma fun _ => continuous_id⟩, fun _ _ => rfl⟩
  inv := diskPairMap n (GHomologyTheory.sigmaIncl (fun _ : PUnit.{u + 1} => G ⧸ H.sub)
    PUnit.unit).toMap
  hom_inv_id := hom_ext fun _ => Prod.ext rfl rfl
  inv_hom_id := hom_ext fun _ => rfl

/-- `(Dⁿ, S^{n-1}) × G/H` belongs to every cellular class. -/
theorem IsCellularClass.diskPair_orbit {C : GTopPair G → Prop} (hC : IsCellularClass a C)
    (H : OrbitCat G) (n : ℕ) : C (GTopPair.diskPair n (G ⧸ H.sub)) :=
  hC.of_iso (diskPairUnitIso H n) (hC.diskPair (.inr inferInstance) _ n)

/-- The homogeneous spaces `G/H`, for closed subgroups `H`, belong to every cellular class. -/
theorem IsCellularClass.orbit {C : GTopPair G → Prop} (hC : IsCellularClass a C)
    (H : OrbitCat G) : C (ofSpace (G ⧸ H.sub)) :=
  hC.of_iso (diskPairZeroIso (G ⧸ H.sub)).symm (hC.diskPair_orbit H 0)

end GTopPair

end TopComb
