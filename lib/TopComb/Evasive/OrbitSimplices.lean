module

public import TopComb.Smith.Singular
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# The fixed point set of a simplicial action as a simplicial complex

Let a group `G` act on a finite simplicial complex `K` by simplicial maps. An element of `G` may
map a simplex to itself without fixing its vertices, and then the fixed point set `|K|^G` is not a
subcomplex of `K`. It is the realization of another complex: its vertices are the orbits of vertices
that are simplices of `K`, and a set of orbits is a simplex if the union of the orbits is a simplex
of `K`. A vertex of this complex corresponds to the barycentre of the orbit.

* `orbitSimplices K G`: this complex, on the set of the orbits;
* `fixedPointsHomeomorphOrbitSimplices`: `|K|^G` is homeomorphic to its realization;
* `eulerChar_fixedPoints_realization`: the Euler characteristic of `|K|^G` is the number of the
  invariant simplices of `K`, where a simplex that consists of `m` orbits has the sign `(-1)^(m-1)`.
-/

@[expose] public section

noncomputable section

open Set TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Smith

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- The simplices of `K` that are mapped to themselves by all elements of `G`. -/
def invariantFaces : Set (Finset V) :=
  {σ | σ ∈ K ∧ ∀ g : G, ∀ v ∈ σ, g • v ∈ σ}

/-- **The complex of the invariant simplices**: a nonempty finite set of orbits is a simplex if
the union of the orbits is a simplex of `K`. -/
def orbitSimplices : PreAbstractSimplicialComplex (MulAction.orbitRel.Quotient G V) where
  faces := {T | T.Nonempty ∧ ∃ σ ∈ K, ∀ v, v ∈ σ ↔ orbitQuotMk G v ∈ T}
  isRelLowerSet_faces := by
    classical
    rintro T ⟨hT, σ, hσ, h⟩
    refine ⟨hT, fun T' hT' hne => ⟨hne, σ.filter (orbitQuotMk G · ∈ T'), ?_, fun v => ?_⟩⟩
    · obtain ⟨o, ho⟩ := hne
      obtain ⟨v, rfl⟩ := Quotient.exists_rep o
      exact (K.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ _)
        ⟨v, Finset.mem_filter.2 ⟨(h v).2 (hT' ho), ho⟩⟩
    · rw [Finset.mem_filter, h]
      exact and_iff_right_of_imp fun hv => hT' hv

variable {K G}

theorem mem_orbitSimplices {T : Finset (MulAction.orbitRel.Quotient G V)} :
    T ∈ orbitSimplices K G ↔ T.Nonempty ∧ ∃ σ ∈ K, ∀ v, v ∈ σ ↔ orbitQuotMk G v ∈ T := Iff.rfl

theorem orbitSimplices_le_quotient :
    orbitSimplices K G ≤ (K.quotient G).toPreAbstractSimplicialComplex := by
  classical
  rintro T ⟨-, σ, hσ, h⟩
  refine mem_quotient_iff_image.2 ⟨σ, hσ, Finset.ext fun o => ?_⟩
  obtain ⟨v, rfl⟩ := Quotient.exists_rep o
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, hwv⟩
    exact hwv ▸ (h w).1 hw
  · exact fun hv => ⟨v, (h v).2 hv, rfl⟩

section Fixed

variable [K.IsSimplicialAction G]

/-- A point of the realization is fixed if and only if its barycentric coordinates are constant on
the orbits. -/
theorem mem_fixedPoints_realization_iff {x : K.Realization} :
    x ∈ MulAction.fixedPoints G K.Realization ↔ ∀ (g : G) (v : V), x.1 (g • v) = x.1 v := by
  have key : ∀ (g : G) (v : V), (g • x).1 (g • v) = x.1 v := fun g v => by
    rw [realizationMulAction_smul_val]
    exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ v
  constructor
  · intro h g v
    rw [← key g v, h g]
  · refine fun h g => Subtype.ext (Finsupp.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := MulAction.surjective g v
    rw [key, h]

/-- The simplex that contains a fixed point in its interior is invariant. -/
theorem support_mem_invariantFaces {x : K.Realization}
    (hx : x ∈ MulAction.fixedPoints G K.Realization) : x.1.support ∈ invariantFaces K G := by
  refine ⟨support_mem K x, fun g v hv => ?_⟩
  rw [Finsupp.mem_support_iff] at hv ⊢
  rwa [mem_fixedPoints_realization_iff.1 hx]

/-- The coordinates of the image of a fixed point in `|K/G|`. -/
theorem realizationOrbitMap_apply_of_mem_fixedPoints [Finite V] {x : K.Realization}
    (hx : x ∈ MulAction.fixedPoints G K.Realization) (v : V) :
    (realizationOrbitMap K G x).1 (orbitQuotMk G v) =
      (Nat.card {w : V // orbitQuotMk G w = orbitQuotMk G v} : ℝ) * x.1 v := by
  classical
  have := Fintype.ofFinite V
  rw [realizationOrbitMap_val, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨g, rfl⟩ := Quotient.exact (Finset.mem_filter.1 hw).2
  exact mem_fixedPoints_realization_iff.1 hx g v

variable (K G) in
/-- **The fixed point set of a simplicial action** on a finite complex `K` is the realization of the
complex of the invariant simplices, here as a polyhedron in `|K/G|`. -/
def fixedPointsHomeomorphPolyhedron [Finite V] : MulAction.fixedPoints G K.Realization ≃ₜ
    {y : (K.quotient G).Realization // y.1.support ∈ orbitSimplices K G} := by
  classical
  have hcard : ∀ v : V, (0 : ℝ) < Nat.card {w : V // orbitQuotMk G w = orbitQuotMk G v} :=
    fun v => Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨v, rfl⟩, inferInstance⟩)
  have hmem : ∀ x : MulAction.fixedPoints G K.Realization,
      (realizationOrbitMap K G x).1.support ∈ orbitSimplices K G := fun x => by
    refine ⟨?_, x.1.1.support, support_mem K x.1, fun v => ?_⟩
    · exact ((K.quotient G).isRelLowerSet_faces (support_mem _ _)).1
    · rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff,
        realizationOrbitMap_apply_of_mem_fixedPoints x.2, mul_ne_zero_iff]
      exact (and_iff_right (hcard v).ne').symm
  let F : MulAction.fixedPoints G K.Realization →
      {y : (K.quotient G).Realization // y.1.support ∈ orbitSimplices K G} :=
    fun x => ⟨realizationOrbitMap K G x, hmem x⟩
  have hF : Continuous F :=
    ((realizationOrbitMap K G).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective F := fun x y h => by
    refine Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
    have h₁ : (realizationOrbitMap K G x).1 (orbitQuotMk G v) =
        (realizationOrbitMap K G y).1 (orbitQuotMk G v) :=
      congrArg (fun z => z.1.1 (orbitQuotMk G v)) h
    rw [realizationOrbitMap_apply_of_mem_fixedPoints x.2,
      realizationOrbitMap_apply_of_mem_fixedPoints y.2] at h₁
    exact mul_left_cancel₀ (hcard v).ne' h₁
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy⟩
    have := Fintype.ofFinite V
    obtain ⟨-, σ, hσ, h⟩ := hy
    let x : V →₀ ℝ := Finsupp.equivFunOnFinite.symm fun v =>
      y.1 (orbitQuotMk G v) / Nat.card {w : V // orbitQuotMk G w = orbitQuotMk G v}
    have hx : ∀ v, x v =
      y.1 (orbitQuotMk G v) / Nat.card {w : V // orbitQuotMk G w = orbitQuotMk G v} := fun _ => rfl
    have hxy : ∀ v, Finsupp.mapDomain (orbitQuotMk G) x (orbitQuotMk G v) =
        y.1 (orbitQuotMk G v) := fun v => by
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply]
      rw [← Finset.sum_filter, Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, mul_div_cancel₀ _ (hcard v).ne']
      rw [hx, (Finset.mem_filter.1 hw).2]
    have hmap : Finsupp.mapDomain (orbitQuotMk G) x = y.1 := Finsupp.ext fun o => by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep o
      exact hxy v
    have hxK : x ∈ (standardGeometricComplex K).space := by
      refine mem_realization_iff.2 ⟨σ, hσ, ?_⟩
      have : x ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)) := by
        rw [mem_standardSimplex_iff]
        refine ⟨fun v => div_nonneg (Realization.nonneg _ y _) (hcard v).le, ?_, fun v hv => ?_⟩
        · rw [← Realization.sum_eq_one _ y, ← hmap,
            Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
        · refine (h v).2 (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hv ?_)
          rw [hx, h0, zero_div]
      simpa only [Finset.coe_image] using this
    refine ⟨⟨⟨x, hxK⟩, mem_fixedPoints_realization_iff.2 fun g v => ?_⟩,
      Subtype.ext (Subtype.ext ?_)⟩
    · change x (g • v) = x v
      rw [hx, hx, show orbitQuotMk G (g • v) = orbitQuotMk G v from
        Quotient.sound (MulAction.mem_orbit v g)]
    · exact (realizationOrbitMap_val _).trans hmap
  have hcl : IsClosed (MulAction.fixedPoints G K.Realization) := by
    have := K.continuousConstSMul_realization G
    rw [MulAction.fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  have : CompactSpace (MulAction.fixedPoints G K.Realization) :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF)

open Classical in
variable (K G) in
/-- **The fixed point set of a simplicial action** on a finite complex `K` is homeomorphic to the
realization of the complex of the invariant simplices (on its set of vertices). -/
def fixedPointsHomeomorphOrbitSimplices [Finite V] :
    MulAction.fixedPoints G K.Realization ≃ₜ (orbitSimplices K G).vertexComplex.Realization :=
  (fixedPointsHomeomorphPolyhedron K G).trans
    (subcomplexPolyhedronHomeomorph orbitSimplices_le_quotient).symm

/-- The fixed point set of a simplicial action on a finite complex has the homotopy type of a finite
CW complex. -/
instance finiteCWType_fixedPoints_realization [Finite V] :
    FiniteCWType (MulAction.fixedPoints G K.Realization) := by
  classical
  exact (fixedPointsHomeomorphOrbitSimplices K G).finiteCWType

variable (K G) in
/-- **The Euler characteristic of the fixed point set** of a simplicial action on a finite complex
`K` is the number of the invariant simplices, where a simplex that is the union of `m` orbits of
vertices is counted with the sign `(-1)^(m-1)`. -/
theorem eulerChar_fixedPoints_realization [Finite V] :
    TauCeti.eulerChar (MulAction.fixedPoints G K.Realization) =
      ∑ᶠ σ ∈ invariantFaces K G, (-1 : ℤ) ^ ((orbitQuotMk G '' (σ : Set V)).ncard + 1) := by
  classical
  have := Fintype.ofFinite V
  rw [(fixedPointsHomeomorphOrbitSimplices K G).eulerChar_eq, eulerChar_realization]
  let U : Finset (orbitSimplices K G).vertices → Finset V := fun S =>
    Finset.univ.filter fun v => orbitQuotMk G v ∈ S.image Subtype.val
  have hU : ∀ S v, v ∈ U S ↔ orbitQuotMk G v ∈ S.image Subtype.val := by simp [U]
  have hUim : ∀ S, orbitQuotMk G '' (U S : Set V) = (S.image Subtype.val : Finset _) := fun S => by
    ext o
    obtain ⟨v, rfl⟩ := Quotient.exists_rep o
    constructor
    · rintro ⟨w, hw, hwv⟩
      exact hwv ▸ (hU S w).1 hw
    · exact fun hv => ⟨v, (hU S v).2 hv, rfl⟩
  have hmem : ∀ S : TauCeti.SetLike.Face (orbitSimplices K G).vertexComplex,
      U S.1 ∈ invariantFaces K G := by
    rintro ⟨S, hS⟩
    obtain ⟨-, σ, hσ, h⟩ := mem_vertexComplex.1 hS
    have hσU : U S = σ := Finset.ext fun v => (hU S v).trans (h v).symm
    refine ⟨hσU ▸ hσ, fun g v hv => ?_⟩
    rw [hU] at hv ⊢
    rwa [show orbitQuotMk G (g • v) = orbitQuotMk G v from
      Quotient.sound (MulAction.mem_orbit v g)]
  rw [← finsum_set_coe_eq_finsum_mem]
  refine finsum_eq_of_bijective (fun S => ⟨U S.1, hmem S⟩) ⟨fun S S' h => ?_, ?_⟩ fun S => ?_
  · have h₁ := (hUim S.1).symm.trans
      ((congrArg (fun σ : Finset V => orbitQuotMk G '' (σ : Set V))
        (congrArg Subtype.val h)).trans (hUim S'.1))
    exact Subtype.ext (Finset.image_injective Subtype.val_injective (Finset.coe_injective h₁))
  · rintro ⟨σ, hσ, hinv⟩
    have hT : σ.image (orbitQuotMk G) ∈ orbitSimplices K G := by
      refine ⟨(K.isRelLowerSet_faces hσ).1.image _, σ, hσ, fun v =>
        ⟨fun hv => Finset.mem_image_of_mem _ hv, fun hv => ?_⟩⟩
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv
      obtain ⟨g, rfl⟩ := Quotient.exact hwv
      have := hinv g⁻¹ _ hw
      rwa [inv_smul_smul] at this
    let S : Finset (orbitSimplices K G).vertices :=
      (σ.image (orbitQuotMk G)).subtype (· ∈ (orbitSimplices K G).vertices)
    have hS : S.image Subtype.val = σ.image (orbitQuotMk G) := by
      simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
        Finset.subtype_map_of_mem (s := σ.image (orbitQuotMk G))
          (p := (· ∈ (orbitSimplices K G).vertices)) fun o ho => mem_vertices_of_mem hT ho
    refine ⟨⟨S, mem_vertexComplex.2 (hS ▸ hT)⟩, Subtype.ext (Finset.ext fun v => ?_)⟩
    rw [hU, hS]
    obtain ⟨-, σ', -, h'⟩ := hT
    refine ⟨fun hv => ?_, fun hv => Finset.mem_image_of_mem _ hv⟩
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv
    obtain ⟨g, rfl⟩ := Quotient.exact hwv
    have := hinv g⁻¹ _ hw
    rwa [inv_smul_smul] at this
  · change _ = (-1 : ℤ) ^ ((orbitQuotMk G '' (U S.1 : Set V)).ncard + 1)
    rw [hUim, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]

end Fixed

end TopComb
