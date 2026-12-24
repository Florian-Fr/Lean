module

public import TopComb.Smith.ExercisesIIIPairComparison
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Smith theory for pairs in singular homology of the realization

The topological forms of Bredon's Theorems III.4.3 and III.5.2 for pairs (*Introduction to
Compact Transformation Groups*, pp. 127–130): `G` acts simplicially on a finite-dimensional
complex `K`, `L` is an invariant subcomplex, and the hypotheses and conclusions concern the
relative singular homology of `(|K|, |L|)`, of `(|K|^G, |L|^G)` and of `(|K|/G, |L|/G)`. Here
`|L| ⊆ |K|` is the set of points whose support is a face of `L` (`Smith.polyhedron`),
`|L|^G = |K|^G ∩ |L|`, and `|L|/G` is the image of `|L|` in `|K|/G`.

The second barycentric subdivision `K'` of `K` is a regular `G`-complex, and `|L|` corresponds
to the polyhedron of the full subcomplex of `K'` on an invariant set `S` of vertices
(`Smith.exists_regularModel_pair`). For full subcomplexes the relative simplicial homology has
the rank of the relative singular homology (`Smith.rank_relHomology_restrictSubcomplex`); the
fixed and orbit subcomplexes of a full subcomplex are again full
(`Smith.preFixedComplex_restrictSubcomplex`, `Smith.preQuotient_restrictSubcomplex`), and
`|K'^G| ≅ |K'|^G`, `|K'/G| ≅ |K'|/G` carry them onto the fixed and orbit pairs.

* `Smith.singular_floyd_euler_pair`: Theorem III.4.3.
* `Smith.singular_fixed_isModHomologyDisk_pair`: Theorem III.5.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.Smith

universe u

section Polyhedron

variable {V : Type} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)

/-- The polyhedron `|L| ⊆ |K|` of a subcomplex: the points whose support is a face of `L`. -/
def polyhedron : Set K.Realization := {x | x.1.support ∈ L}

/-- The polyhedron of the full subcomplex `K|S` is the set of points supported on `S`. -/
theorem polyhedron_restrictSubcomplex (S : Set V) :
    polyhedron K (restrictSubcomplex K S) = restrictPolyhedron K S := by
  ext x
  exact ⟨fun h => h.2, fun h => ⟨support_mem K x, h⟩⟩

end Polyhedron

section Model

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- A set of faces is invariant when its defining subcomplex is. -/
theorem smul_face_mem_iff [K.IsSimplicialAction G] (L : PreAbstractSimplicialComplex V)
    [IsInvariant L G] (g : G) (σ : Face K) :
    (letI := faceMulAction K G; (g • σ).1 ∈ L) ↔ σ.1 ∈ L := by
  let _ := faceMulAction K G
  refine ⟨fun h => ?_, fun h => IsInvariant.smul_mem g h⟩
  have h' := IsInvariant.smul_mem (L := L) g⁻¹ h
  convert h'
  ext v
  change v ∈ σ.1 ↔ v ∈ (σ.1.map ⟨(g • ·), MulAction.injective g⟩).map _
  simp

/-- Faces contained in an invariant set of vertices form an invariant set of faces. -/
theorem smul_face_subset_iff [K.IsSimplicialAction G] {S : Set V}
    (hS : ∀ (g : G) v, g • v ∈ S ↔ v ∈ S) (g : G) (σ : Face K) :
    (letI := faceMulAction K G; ((g • σ).1 : Set V) ⊆ S) ↔ (σ.1 : Set V) ⊆ S := by
  let _ := faceMulAction K G
  change ((σ.1.map ⟨(g • ·), MulAction.injective g⟩ : Finset V) : Set V) ⊆ S ↔ _
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.image_subset_iff]
  exact ⟨fun h v hv => (hS g v).mp (h hv), fun h v hv => (hS g v).mpr (h hv)⟩

/-- **Regular models of pairs**: for an invariant subcomplex `L` of a simplicial `G`-complex
`K`, the second barycentric subdivision `K'` is a regular `G`-complex, `G`-homeomorphic to `K`,
under which `|L|` corresponds to the polyhedron of the full subcomplex of `K'` on an invariant set
of vertices (every subcomplex becomes full after one subdivision). -/
theorem exists_regularModel_pair [K.IsSimplicialAction G] (L : PreAbstractSimplicialComplex V)
    [IsInvariant L G] :
    letI := realizationMulAction K G
    ∃ (W : Type u) (_ : MulAction G W) (K' : AbstractSimplicialComplex W)
      (_ : IsRegularAction K' G) (e : K'.Realization ≃ₜ K.Realization),
      (letI := realizationMulAction K' G; ∀ (g : G) x, e (g • x) = g • e x) ∧
      ((∃ N, ∀ s ∈ K, s.card ≤ N) → ∃ N, ∀ s ∈ K', s.card ≤ N) ∧
      ∃ S : Set W, (∀ (g : G) v, g • v ∈ S ↔ v ∈ S) ∧
        ∀ x, (x.1.support : Set W) ⊆ S ↔ (e x).1.support ∈ L := by
  let _ := realizationMulAction K G
  let _ := faceMulAction K G
  have : K.barycentricSubdivision.IsSimplicialAction G := IsSimplicialAction.barycentricSubdivision
  let _ := faceMulAction K.barycentricSubdivision G
  let S₁ : Set (Face K) := {σ | σ.1 ∈ L}
  have hS₁ : ∀ (g : G) σ, g • σ ∈ S₁ ↔ σ ∈ S₁ := smul_face_mem_iff K G L
  let S₂ : Set (Face K.barycentricSubdivision) := {τ | (τ.1 : Set (Face K)) ⊆ S₁}
  refine ⟨_, faceMulAction K.barycentricSubdivision G,
    K.barycentricSubdivision.barycentricSubdivision,
    isRegularAction_sd_sd (K := K) (G := G),
    K.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph.trans
      K.barycentricSubdivisionRealizationHomeomorph, fun g x => ?_, ?_, S₂,
    smul_face_subset_iff K.barycentricSubdivision G hS₁, fun x => ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply,
      K.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph_smul,
      K.barycentricSubdivisionRealizationHomeomorph_smul]
  · rintro ⟨N, hN⟩
    exact ⟨N, fun s hs => TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (fun t ht => TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
        hN ht) hs⟩
  · have h1 := Set.ext_iff.mp
      (preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem K L)
    have h2 := Set.ext_iff.mp
      (preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem
        K.barycentricSubdivision (restrictSubcomplex K.barycentricSubdivision S₁))
    rw [Homeomorph.trans_apply]
    refine Iff.trans ?_ ((h2 x).symm.trans ?_)
    · exact ⟨fun h τ hτ => ⟨τ.2, h hτ⟩, fun h τ hτ => (h hτ).2⟩
    · refine Iff.trans ⟨fun h => h.2, fun h => ⟨support_mem _ _, h⟩⟩ (h1 _).symm

end Model

section FixedQuotient

variable {G : Type*} [Group G] {W : Type} [MulAction G W] (K' : AbstractSimplicialComplex W)
  {S : Set W} (hS : ∀ (g : G) v, g • v ∈ S ↔ v ∈ S)

/-- The fixed subcomplex of the full subcomplex on `S` is the full subcomplex of `K^G` on the fixed
vertices in `S`. -/
theorem preFixedComplex_restrictSubcomplex :
    preFixedComplex G (restrictSubcomplex K' S) =
      restrictSubcomplex (fixedComplex G K') (Subtype.val ⁻¹' S) := by
  ext σ
  have h1 : σ ∈ K'.restrict (MulAction.fixedPoints G W) ↔
      σ.map (Function.Embedding.subtype _) ∈ K' := by
    rw [← mem_toPreAbstractSimplicialComplex, restrict_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_restrict_iff_map, mem_toPreAbstractSimplicialComplex]
  rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_faces,
    preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map, mem_restrictSubcomplex,
    mem_restrictSubcomplex, fixedComplex, Finset.coe_map, Function.Embedding.coe_subtype,
    Set.image_subset_iff, h1]

include hS in
/-- For an invariant set `S`, a set of vertices lies in `S` iff its orbits lie in `S/G`. -/
theorem image_orbitQuotMk_subset_iff (T : Set W) :
    orbitQuotMk G '' T ⊆ orbitQuotMk G '' S ↔ T ⊆ S := by
  refine ⟨fun h v hv => ?_, Set.image_mono⟩
  obtain ⟨w, hw, hwv⟩ := h (Set.mem_image_of_mem _ hv)
  obtain ⟨g, rfl⟩ := Quotient.exact hwv
  exact (hS g v).mp hw

include hS in
/-- The orbit subcomplex of the full subcomplex on an invariant set `S` is the full subcomplex of
`K/G` on `S/G`. -/
theorem preQuotient_restrictSubcomplex :
    preQuotient G (restrictSubcomplex K' S) =
      restrictSubcomplex (K'.quotient G) (orbitQuotMk G '' S) := by
  ext s
  change (∃ σ ∈ restrictSubcomplex K' S, orbitQuotMk G '' (σ : Set W) = (s : Set _)) ↔
    (∃ σ ∈ K', orbitQuotMk G '' (σ : Set W) = (s : Set _)) ∧ (s : Set _) ⊆ orbitQuotMk G '' S
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨⟨σ, hσ.1, h⟩, h ▸ Set.image_mono hσ.2⟩
  · rintro ⟨⟨σ, hσ, h⟩, hs⟩
    exact ⟨σ, ⟨hσ, (image_orbitQuotMk_subset_iff hS _).mp (h ▸ hs)⟩, h⟩

include hS in
/-- The full subcomplex on an invariant set of vertices is an invariant subcomplex. -/
theorem isInvariant_restrictSubcomplex [K'.IsSimplicialAction G] :
    IsInvariant (restrictSubcomplex K' S) G :=
  ⟨fun g s hs => ⟨IsSimplicialAction.smul_mem g hs.1, by
    rw [Finset.coe_map, Function.Embedding.coeFn_mk, Set.image_subset_iff]
    exact fun v hv => (hS g v).mpr (hs.2 hv)⟩⟩

end FixedQuotient

section Homeomorph

variable {G : Type*} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
  {A : Set X} {B : Set Y} (hAB : ∀ x, x ∈ A ↔ e x ∈ B)

include hAB in
/-- A `G`-homeomorphism of pairs induces a homeomorphism of the orbit pairs. -/
theorem mem_image_mk_iff_orbitRelQuotientHomeomorph (q : MulAction.orbitRel.Quotient G X) :
    q ∈ Quotient.mk _ '' A ↔ orbitRelQuotientHomeomorph e he q ∈ Quotient.mk _ '' B := by
  induction q using Quotient.inductionOn with
  | h x =>
    constructor
    · rintro ⟨a, ha, hax⟩
      exact ⟨e a, (hAB a).mp ha, congrArg (orbitRelQuotientHomeomorph e he) hax⟩
    · rintro ⟨b, hb, hbx⟩
      refine ⟨e.symm b, (hAB _).mpr (by rwa [e.apply_symm_apply]), ?_⟩
      apply (orbitRelQuotientHomeomorph e he).injective
      refine Eq.trans ?_ hbx
      exact congrArg (Quotient.mk _) (e.apply_symm_apply b)

end Homeomorph

section OrbitSupport

attribute [local instance] Classical.decEq

/-- The support of the realized orbit map is the image of the support. -/
theorem coe_support_realizationOrbitMap {G : Type*} [Group G] {W : Type} [MulAction G W]
    (K' : AbstractSimplicialComplex W) [K'.IsSimplicialAction G] (x : K'.Realization) :
    ((realizationOrbitMap K' G x).1.support : Set (MulAction.orbitRel.Quotient G W)) =
      orbitQuotMk G '' (x.1.support : Set W) := by
  rw [support_realizationOrbitMap, Finset.coe_image]

end OrbitSupport

section ModelHomology

variable {G : Type*} [Group G] {W : Type} [LinearOrder W] [MulAction G W]
  {K' : AbstractSimplicialComplex W} [IsRegularAction K' G] {S : Set W} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] (e : K'.Realization ≃ₜ Y)
  (he : letI := realizationMulAction K' G; ∀ (g : G) x, e (g • x) = g • e x) {A : Set Y}
  (hA : ∀ x, (x.1.support : Set W) ⊆ S ↔ e x ∈ A) (k : Type) [Field k]

include hA in
/-- `H_j(K', K'|S; k)` and `H_j(Y, A; k)` have the same rank for a homeomorphism `|K'| ≅ Y`
carrying `|K'|S|` onto `A`. -/
theorem rankENat_relHomology_model (j : ℕ) :
    rankENat k ((relChainComplex K' (restrictSubcomplex K' S) k).homology j) =
      rankENat k (singularPairHomology k Y A j) :=
  (rankENat_relHomology_restrictSubcomplex K' S k j).trans
    (rankENat_congr (singularPairHomologyEquivOfHomeomorph k e hA j))

include he hA in
/-- `H_j(K'^G, (K'|S)^G; k)` and `H_j(Y^G, A^G; k)` have the same rank. -/
theorem rankENat_fixedHomology_model (j : ℕ) :
    rankENat k ((relChainComplex (fixedComplex G K')
        (preFixedComplex G (restrictSubcomplex K' S)) k).homology j) =
      rankENat k (singularPairHomology k (MulAction.fixedPoints G Y) (Subtype.val ⁻¹' A) j) := by
  let _ := realizationMulAction K' G
  rw [preFixedComplex_restrictSubcomplex,
    rankENat_relHomology_restrictSubcomplex (fixedComplex G K') _ k j]
  refine rankENat_congr (singularPairHomologyEquivOfHomeomorph k
    ((fixedRealizationHomeomorph K' G IsRegularAction.conditionA).trans
      (fixedPointsHomeomorph e he)) (fun y => ?_) j)
  refine Iff.trans ?_ (hA (fixedRealizationMap K' G y))
  change (y.1.support : Set (MulAction.fixedPoints G W)) ⊆ Subtype.val ⁻¹' S ↔ _
  rw [fixedRealizationMap_val, Finsupp.mapDomain_support_of_injective Subtype.val_injective,
    Finset.coe_image, Set.image_subset_iff]

omit [LinearOrder W] in
include he hA in
/-- `H_j(K'/G, (K'|S)/G; k)` and `H_j(Y/G, A/G; k)` have the same rank, for an invariant set
`S`. -/
theorem rankENat_quotientHomology_model [LinearOrder (MulAction.orbitRel.Quotient G W)]
    (hS : ∀ (g : G) v, g • v ∈ S ↔ v ∈ S) (j : ℕ) :
    rankENat k ((relChainComplex (K'.quotient G)
        (preQuotient G (restrictSubcomplex K' S)) k).homology j) =
      rankENat k (singularPairHomology k (MulAction.orbitRel.Quotient G Y)
        (Quotient.mk _ '' A) j) := by
  let _ := realizationMulAction K' G
  rw [preQuotient_restrictSubcomplex K' hS,
    rankENat_relHomology_restrictSubcomplex (K'.quotient G) _ k j]
  refine rankENat_congr (singularPairHomologyEquivOfHomeomorph k
    ((realizationQuotientHomeomorph K' G).symm.trans (orbitRelQuotientHomeomorph e he))
    (fun z => ?_) j)
  obtain ⟨q, rfl⟩ := (realizationQuotientHomeomorph K' G).surjective z
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    ← mem_image_mk_iff_orbitRelQuotientHomeomorph e he (A := restrictPolyhedron K' S) hA]
  induction q using Quotient.inductionOn with
  | h x =>
    change ↑(realizationOrbitMap K' G x).1.support ⊆ orbitQuotMk G '' S ↔ _
    rw [coe_support_realizationOrbitMap, image_orbitQuotMk_subset_iff hS]
    refine ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
    have h := congrArg (fun z => ((realizationQuotientHomeomorph K' G z).1.support :
      Set (MulAction.orbitRel.Quotient G W))) hyx
    simp only [realizationQuotientHomeomorph_mk, coe_support_realizationOrbitMap] at h
    rw [← image_orbitQuotMk_subset_iff hS, ← h, image_orbitQuotMk_subset_iff hS]
    exact hy

end ModelHomology

section Definitions

variable (p : ℕ) (k : Type) [Field k] (X : Type) [TopologicalSpace X] (A : Set X)

/-- The **Euler characteristic** `∑ (−1)^i dim H_i(X, A; k)` of a pair in singular homology over a
field `k` (a `finsum`; meaningful when the total rank is finite). -/
def singularPairEulerChar : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank k (singularPairHomology k X A j) : ℤ)

/-- A pair is a **mod `p` homology `n`-disk** in singular homology: `H_i(X, A; 𝔽_p) ≅ 𝔽_p` for
`i = n` and `H_i(X, A; 𝔽_p) = 0` otherwise. -/
def IsSingularModHomologyDisk (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) (singularPairHomology (ZMod p) X A i) = ((if i = n then 1 else 0 : ℕ) : ℕ∞)

variable {k X A} in
/-- Degreewise equal ranks give equal Euler characteristics. -/
theorem homologyEulerChar_eq_singularPairEulerChar {ι : Type} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (h : ∀ j, rankENat k ((relChainComplex K L k).homology j) =
      rankENat k (singularPairHomology k X A j)) :
    homologyEulerChar (relChainComplex K L k) = singularPairEulerChar k X A :=
  finsum_congr fun j => by
    rw [show Module.finrank k ((relChainComplex K L k).homology j) =
      Module.finrank k (singularPairHomology k X A j) from congrArg ENat.toNat (h j)]

end Definitions

section Forms

variable {V : Type} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [MulAction G V] [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ}
  [Fact p.Prime]

/-- **Floyd's Euler characteristic formula for pairs in singular homology** (Bredon, Theorem
III.4.3): for a simplicial action of a group of prime order `p` on a finite-dimensional complex
`K` and an invariant subcomplex `L` such that `H(|K|, |L|; 𝔽_p)` has finite total rank, the pairs
`(|K|^G, |L|^G)` and `(|K|/G, |L|/G)` have finite total rank and
`χ(|K|, |L|) + (p − 1) χ(|K|^G, |L|^G) = p χ(|K|/G, |L|/G)`; in particular
`χ(|K|^G, |L|^G) ≡ χ(|K|, |L|) (mod p)`. -/
theorem singular_floyd_euler_pair (hG : Nat.card G = p) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p)
      (singularPairHomology (ZMod p) K.Realization (polyhedron K L) j) < ⊤) :
    letI := realizationMulAction K G
    ∑' j, rankENat (ZMod p) (singularPairHomology (ZMod p)
        (MulAction.fixedPoints G K.Realization) (Subtype.val ⁻¹' polyhedron K L) j) < ⊤ ∧
      ∑' j, rankENat (ZMod p) (singularPairHomology (ZMod p)
        (MulAction.orbitRel.Quotient G K.Realization) (Quotient.mk _ '' polyhedron K L) j) < ⊤ ∧
      singularPairEulerChar (ZMod p) K.Realization (polyhedron K L) +
          ((p : ℤ) - 1) * singularPairEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization)
            (Subtype.val ⁻¹' polyhedron K L) =
        (p : ℤ) * singularPairEulerChar (ZMod p) (MulAction.orbitRel.Quotient G K.Realization)
          (Quotient.mk _ '' polyhedron K L) ∧
      singularPairEulerChar (ZMod p) (MulAction.fixedPoints G K.Realization)
          (Subtype.val ⁻¹' polyhedron K L) ≡
        singularPairEulerChar (ZMod p) K.Realization (polyhedron K L) [ZMOD p] := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hK', S, hS, hSL⟩ := exists_regularModel_pair K G L
  let _ := orbitLinearOrder G W
  let _ := orbitQuotientLinearOrder G W
  have := isOrbitOrder_orbitLinearOrder G W
  have := isInvariant_restrictSubcomplex K' hS
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hSm := SmithHypotheses.of_isRegularAction (K := K') hG hg
  have hLK : restrictSubcomplex K' S ≤ K'.toPreAbstractSimplicialComplex := fun _ h => h.1
  have E0 := rankENat_relHomology_model e (A := polyhedron K L) hSL (ZMod p)
  have E1 := rankENat_fixedHomology_model e he (A := polyhedron K L) hSL (ZMod p)
  have E2 := rankENat_quotientHomology_model e he (A := polyhedron K L) hSL (ZMod p) hS
  have hfin' : ∑' j, rankENat (ZMod p) (relHomology K' (restrictSubcomplex K' S) p j) < ⊤ := by
    rwa [tsum_congr E0]
  obtain ⟨h1, h2, h3⟩ := floyd_euler hSm hLK (hK' hK) hfin'
  have hm := floyd_euler_modEq hSm hLK (hK' hK) hfin'
  rw [homologyEulerChar_eq_singularPairEulerChar E0, homologyEulerChar_eq_singularPairEulerChar E1,
    homologyEulerChar_eq_singularPairEulerChar E2] at h3
  rw [homologyEulerChar_eq_singularPairEulerChar E0,
    homologyEulerChar_eq_singularPairEulerChar E1] at hm
  exact ⟨(tsum_congr E1).symm.trans_lt h1, (tsum_congr E2).symm.trans_lt h2, h3, hm⟩

/-- **Smith's theorem on homology disks in singular homology** (Bredon, Theorem III.5.2): if a
`p`-group acts simplicially on a finite-dimensional complex `K` and `L` is an invariant
subcomplex such that `(|K|, |L|)` is a mod `p` homology `n`-disk, then `(|K|^G, |L|^G)` is a mod
`p` homology `r`-disk for some `0 ≤ r ≤ n`; if `p` is odd, then `n − r` is even. -/
theorem singular_fixed_isModHomologyDisk_pair [Finite G] (hG : IsPGroup p G)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hD : IsSingularModHomologyDisk p K.Realization (polyhedron K L) n) :
    letI := realizationMulAction K G
    ∃ r ≤ n, IsSingularModHomologyDisk p (MulAction.fixedPoints G K.Realization)
        (Subtype.val ⁻¹' polyhedron K L) r ∧ (p ≠ 2 → Even (n - r)) := by
  let _ := realizationMulAction K G
  obtain ⟨W, _, K', _, e, he, hK', S, hS, hSL⟩ := exists_regularModel_pair K G L
  let _ := orbitLinearOrder G W
  let _ := orbitQuotientLinearOrder G W
  have := isOrbitOrder_orbitLinearOrder G W
  have := isInvariant_restrictSubcomplex K' hS
  have hD' : IsModHomologyDisk p K' (restrictSubcomplex K' S) n := fun i => by
    rw [rankENat_relHomology_model e (A := polyhedron K L) hSL (ZMod p) i]
    exact hD i
  obtain ⟨r, hr, hdisk, hpar⟩ := fixed_isModHomologyDisk _ rfl hG K' (restrictSubcomplex K' S)
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') (hK' hK) hD'
  refine ⟨r, hr, fun i => ?_, hpar⟩
  rw [← rankENat_fixedHomology_model e he (A := polyhedron K L) hSL (ZMod p) i]
  exact hdisk i

end Forms

end TopComb.Smith
