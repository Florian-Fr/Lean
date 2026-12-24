module

public import TopComb.Cohomology.BorelDimension.ThomClass

/-!
# The Thom class of a pair with the cohomology of a disk and its boundary

Let `G` be a discrete group and `(F, A)` a pair of `G`-spaces for which `H^*(F, A; k)` is a
one-dimensional vector space in degree `r` and zero in the other degrees. If `G` acts trivially on
`H^r(F, A; k)`, then a generator `u` is the restriction of a class `t ∈ H^r_G(F, A; k)`, and
`H^q(BG; k) → H^{q+r}_G(F, A; k)`, `a ↦ p^*a ⌣ t`, is an isomorphism. In Milnor's model `EG` is a
join of countably many copies of `G`; the sets where the `i`-th barycentric coordinate does not
vanish form a countable open covering of `BG` over which `EG → BG` is a product.

* `TopComb.BorelDimension.columnLabel`: the trivialization over the `i`-th set;
* `TopComb.BorelDimension.IsThomClass`, `TopComb.BorelDimension.exists_borelThomClass`: the class
  and the isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology

namespace TopComb.BorelDimension

variable {G : Type} [Group G]

/-! ### The covering of `BG` -/

/-- The points of `EG` whose barycentric coordinate at the unit element in the `i`-th copy of `G` is
positive. -/
def columnSheet (G : Type) [Group G] (i : ℕ) : Set (universalGSpace G) := {e | 0 < e.1 ⟨i, 1⟩}

/-- The points of `BG` with nonzero `i`-th join coordinate. -/
def columnSet (G : Type) [Group G] (i : ℕ) : Set (classifyingSpace G) :=
  classifyingSpaceProj G '' columnSheet G i

theorem isOpen_columnSheet (i : ℕ) : IsOpen (columnSheet G i) :=
  isOpen_lt continuous_const (continuous_coord _)

theorem isOpen_columnSet (i : ℕ) : IsOpen (columnSet G i) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.isOpenMap _
    (isOpen_columnSheet i)

theorem mem_columnSet_iff {e : universalGSpace G} {i : ℕ} :
    classifyingSpaceProj G e ∈ columnSet G i ↔ ∃ g, 0 < e.1 ⟨i, g⟩ := by
  constructor
  · rintro ⟨e', he', h⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_classifyingSpaceProj_eq h
    refine ⟨g⁻¹, ?_⟩
    have h' : 0 < (g • e : universalGSpace G).1 ⟨i, 1⟩ := he'
    rwa [universalGSpace_smul_apply, mul_one] at h'
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹ • e, ?_, classifyingSpaceProj_smul _ _⟩
    change 0 < (g⁻¹ • e : universalGSpace G).1 ⟨i, 1⟩
    rwa [universalGSpace_smul_apply, inv_inv, mul_one]

theorem iUnion_columnSet : ⋃ i, columnSet G i = univ := by
  refine eq_univ_of_forall fun b ↦ ?_
  obtain ⟨e, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).surjective b
  obtain ⟨⟨i, g⟩, hv⟩ := support_nonempty e
  exact mem_iUnion.2 ⟨i, mem_columnSet_iff.2 ⟨g, (coord_pos_iff e _).2 hv⟩⟩

theorem columnSheet_disjoint (i : ℕ) (g : G)
    (h : ((g • ·) '' columnSheet G i ∩ columnSheet G i).Nonempty) : g = 1 := by
  obtain ⟨_, ⟨e, he, rfl⟩, he'⟩ := h
  have h₁ : 0 < (g • e : universalGSpace G).1 ⟨i, 1⟩ := he'
  rw [universalGSpace_smul_apply, mul_one] at h₁
  have h₂ := eq_of_mem_support ((coord_pos_iff e _).1 h₁) ((coord_pos_iff e _).1 he) rfl
  simpa using h₂

open Classical in
/-- The element `g` of the `i`-th copy of `G` whose coordinate is positive. -/
def columnValue (i : ℕ) (e : universalGSpace G) : G :=
  if h : ∃ g, 0 < e.1 ⟨i, g⟩ then h.choose else 1

theorem columnValue_eq {i : ℕ} {e : universalGSpace G} {g : G} (hg : 0 < e.1 ⟨i, g⟩) :
    columnValue i e = g := by
  have h : ∃ g, 0 < e.1 ⟨i, g⟩ := ⟨g, hg⟩
  have h₂ := eq_of_mem_support ((coord_pos_iff e _).1 h.choose_spec) ((coord_pos_iff e _).1 hg) rfl
  rw [columnValue, dite_eq_left h]
  simpa using h₂

/-- The trivialization of `EG → BG` over the points with nonzero `i`-th join coordinate. -/
def columnLabel (G : Type) [Group G] (i : ℕ) : Label (columnSet G i) where
  toFun := columnValue i
  map_smul g e he := by
    obtain ⟨h, hh⟩ := mem_columnSet_iff.1 he
    rw [columnValue_eq hh, columnValue_eq (g := g * h)]
    rwa [universalGSpace_smul_apply, inv_mul_cancel_left]
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).2 fun e ↦ by
    obtain ⟨h, hh⟩ := mem_columnSet_iff.1 e.2
    filter_upwards [((isOpen_lt continuous_const (continuous_coord ⟨i, h⟩)).preimage
      continuous_subtype_val).mem_nhds hh] with e' he'
    rw [columnValue_eq hh, columnValue_eq he']

/-! ### The class -/

variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (A : SubMulAction G F) {k : Type} [Field k] {r : ℕ}

local notation "kk" => ModuleCat.of k k

/-- The product chart of the pair `(F_G, A_G)` over an open set of points with nonzero `i`-th join
coordinate. -/
def columnChart (i : ℕ) {S : Set (classifyingSpace G)} (hS : S ⊆ columnSet G i) (hSo : IsOpen S) :
    PairChart (F := of F) (A : Set F) (borelProjHom G F) (borelRange A) S where
  base := of ↥(columnSheet G i ∩ classifyingSpaceProj G ⁻¹' S)
  total := borelChartHomeomorph (columnSheet_disjoint i) (isOpen_columnSheet i) hSo hS
  baseHomeo := borelChartBaseHomeomorph (columnSheet_disjoint i) (isOpen_columnSheet i) hSo hS
  mem_iff z := borelMk_mem_range_subMulActionIncl_iff A z.1.1 z.2
  proj z := borelBaseProj_mk z.1.1 z.2

/-- **An invariant generator extends to the Borel construction.** -/
theorem exists_borelClass
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk r}
    (hu : IsGenerator (k := k) u) (hi : IsInvariantClass A u) :
    ∃ t : (borelPair A).singularCohomology kk k kk r,
      ∀ e : universalGSpace G,
        TopPair.singularCohomologyMap (borelPairFiberInclAt A e) r t = u := by
  obtain ⟨v, hv⟩ := exists_class_of_cover (borelProjHom G F) (borelRange A)
    (isOpen_columnSet (G := G)) (iUnion_columnSet (G := G))
    (fun i S hS hSo v hv ↦ eq_zero_of_chart hu (columnChart A i hS hSo) v hv)
    (fun i ↦ TopPair.singularCohomologyMap ((columnLabel G i).pairMap A) r u)
    (fun i j ↦ Label.singularCohomologyMap_pairMap_eq A (columnLabel G i) (columnLabel G j) hi)
  refine ⟨TopPair.singularCohomologyMap (borelRangeIso A).hom r v, fun e ↦ ?_⟩
  have hb : classifyingSpaceProj G (universalGSpaceBasepoint G) ∈ columnSet G 0 := by
    refine mem_columnSet_iff.2 ⟨1, ?_⟩
    rw [universalGSpaceBasepoint_val, Finsupp.single_eq_same]
    exact one_pos
  rw [singularCohomologyMap_borelPairFiberInclAt_eq A e (universalGSpaceBasepoint G),
    ← TopPair.singularCohomologyMap_comp_apply, ← fiberOver_restrictPreimagePairMap A _ hb,
    TopPair.singularCohomologyMap_comp_apply, hv, ← TopPair.singularCohomologyMap_comp_apply,
    fiberOver_pairMap]
  exact hi _

/-- A class `t ∈ H^r_G(F, A; k)` is a **Thom class** if `a ↦ p^*a ⌣ t` is an isomorphism from
`H^q(BG; k)` to `H^{q+r}_G(F, A; k)` for every `q`, and `H^m_G(F, A; k) = 0` for `m < r`. -/
structure IsThomClass (t : (borelPair A).singularCohomology kk k kk r) : Prop where
  bijective : ∀ (q m : ℕ) (h : q + r = m), Function.Bijective
    ((borelPair A).pullbackCup kk (borelProjHom G F) r q m h t)
  vanish : ∀ m < r, Subsingleton ((borelPair A).singularCohomology kk k kk m)

/-- **The Thom isomorphism** for a pair `(F, A)` of `G`-spaces with the cohomology of a disk and its
boundary and trivial action on the cohomology: there is a Thom class with restriction `u` to the
fibres. -/
theorem exists_borelThomClass
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk r}
    (hu : IsGenerator (k := k) u) (hi : IsInvariantClass A u) :
    ∃ t : (borelPair A).singularCohomology kk k kk r,
      (∀ e : universalGSpace G,
        TopPair.singularCohomologyMap (borelPairFiberInclAt A e) r t = u) ∧
      IsThomClass A t := by
  obtain ⟨t, ht⟩ := exists_borelClass A hu hi
  have hb (m : ℕ) := bijective_pairLerayHirsch_borelBaseProj A (oneClass t)
    (universalGSpaceBasepoint G) (fun p ↦ by
      rw [show (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A
        (universalGSpaceBasepoint G)) p (oneClass t p i)) = oneClass u p from funext fun i ↦ by
          rw [singularCohomologyMap_oneClass, ht]]
      exact hu p) m
  refine ⟨t, ht, fun q m h ↦ bijective_pullbackCup_of_oneClass _ t q m h (hb m), fun m hm ↦ ?_⟩
  have : IsEmpty (LHIndex (fun p ↦ PLift (p = r)) m) :=
    ⟨fun ⟨⟨⟨p, q⟩, h⟩, ⟨h'⟩⟩ ↦ by simp only at h h'; omega⟩
  exact (hb m).2.subsingleton

end TopComb.BorelDimension
