module

public import TopComb.TransformationGroups.UniversalBundle
public import TopComb.TransformationGroups.StiefelBundle
public import TopComb.TransformationGroups.OrbitEmbedding
public import TopComb.TransformationGroups.OnePointAction
public import TopComb.Dimension.OrbitSpace
public import TopComb.CompactLie.Orthogonal

/-!
# Mostow's embedding theorem

Theorem II.10.1 and Corollary II.10.2 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 110–112: a separable metrizable `G`-space `X`, `G` a compact
Lie group, of finite dimension and with finitely many orbit types, embeds equivariantly in an
orthogonal representation of `G` on a euclidean space; for locally compact `X` the embedding can be
closed.

* `orthogonalContRep`, `piContRep`, `prodContRep`: an orthogonal representation `ρ : G →* O(m)`
  as a continuous representation on `ℝᵐ`, and direct sums of continuous representations, acting
  diagonally on products; `exists_orthogonalOp_of_contRepresentation`: a continuous
  representation of a compact group on a finite-dimensional real normed space is linearly
  equivalent to an orthogonal one (Theorem 0.3.5);
* `ClosedCone.toProd`: for `e : Y → E`, the map `CY → E × ℝ`, `t y ↦ (t e(y), t)`, onto the cone
  with vertex `0` over `e(Y) × {1}`; an embedding for injective `e` and compact `Y`;
* `exists_isClosedEmbedding_pi_closedCone`, `exists_isEmbedding_palaisJoin`: equivariant
  embeddings `eᵢ` of `Yᵢ` in orthogonal representations give an equivariant embedding of
  `CY₁ × ⋯ × CY_k`, hence of the Palais join `Y₁ ⊛ ⋯ ⊛ Y_k`, in an orthogonal representation;
* `exists_orthogonal_forall_isEmbedding_of_isNUniversal`: an `n`-universal `G`-space of type `S`
  with an injective equivariant map into an orthogonal representation gives one orthogonal
  representation in which every separable metrizable `G`-space of type `S` with `dim X/G ≤ n`
  embeds equivariantly;
* `exists_orthogonal_forall_isEmbedding_of_lieGroup`: the remark after Corollary II.10.2, the
  representation depends only on `n` and the orbit types `(H₁, …, H_k)`;
* `exists_isEmbedding_orthogonal_of_lieGroup`: **Theorem II.10.1**;
* `exists_isClosedEmbedding_orthogonal_of_lieGroup`: **Corollary II.10.2**.

The proof of Theorem II.10.1 is the book's: the space `Y` is the Palais join of the associated
bundles `(G/Hᵢ) ×_{Kᵢ} Pᵢ` with the Stiefel spaces `Pᵢ` (`TopComb.exists_stiefelSpace_of_lieGroup`),
`n`-universal by Theorem II.9.5
(`TopComb.isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract`); `X/G`
embeds in `ℝ^(2n+1)` (Nöbeling–Pontryagin); and `f = (f₁ ∘ π, f₂)` is an embedding by Chapter I,
Exercise 10 (`TopComb.isEmbedding_of_comp_eq_comp_orbitRel_mk`). The cones `CYᵢ` are embedded as
linear cones over `eᵢ(Yᵢ) × {1}` in `ℝ^mᵢ × ℝ` rather than as cones over subsets of unit spheres.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TopologicalSpace TauCeti

open scoped ContDiff

universe u v w

namespace TopComb

/-! ### Orthogonal representations and direct sums -/

section Representations

variable {G : Type v} [Group G]

/-- **An orthogonal representation as a continuous representation**: `ρ : G →* O(m)` acting on
`ℝᵐ` by the operators `orthogonalOp ρ g`. -/
def orthogonalContRep {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) :
    ContRepresentation ℝ G (EuclideanSpace ℝ (Fin m)) :=
  .ofMonoidHom
    { toFun := orthogonalOp ρ
      map_one' := orthogonalOp_one ρ
      map_mul' := orthogonalOp_mul ρ }

theorem orthogonalContRep_apply {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (g : G) :
    orthogonalContRep ρ g = orthogonalOp ρ g :=
  rfl

/-- **Direct products of representations**: continuous representations `πᵢ` of `G` on `Vᵢ` give
the representation `(vᵢ) ↦ (πᵢ(g) vᵢ)` on `∏ Vᵢ`, `G` acting diagonally. -/
def piContRep {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] (π : ∀ i, ContRepresentation ℝ G (V i)) :
    ContRepresentation ℝ G (∀ i, V i) :=
  .ofMonoidHom
    { toFun := fun g => ContinuousLinearMap.pi fun i => (π i g).comp (ContinuousLinearMap.proj i)
      map_one' := ContinuousLinearMap.ext fun v => funext fun i => by
        change π i 1 (v i) = v i
        rw [map_one]
        rfl
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => funext fun i => by
        change π i (g * h) (v i) = π i g (π i h (v i))
        rw [map_mul]
        rfl }

theorem piContRep_apply {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] (π : ∀ i, ContRepresentation ℝ G (V i)) (g : G) (v : ∀ i, V i)
    (i : ι) : piContRep π g v i = π i g (v i) :=
  rfl

/-- **Direct sums of two representations**: `(v, w) ↦ (π₁(g) v, π₂(g) w)` on `V × W`. -/
def prodContRep {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (π₁ : ContRepresentation ℝ G V) (π₂ : ContRepresentation ℝ G W) :
    ContRepresentation ℝ G (V × W) :=
  .ofMonoidHom
    { toFun := fun g => (π₁ g).prodMap (π₂ g)
      map_one' := ContinuousLinearMap.ext fun v => by
        change (π₁ 1 v.1, π₂ 1 v.2) = v
        rw [map_one, map_one]
        rfl
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => by
        change (π₁ (g * h) v.1, π₂ (g * h) v.2) = (π₁ g (π₁ h v.1), π₂ g (π₂ h v.2))
        rw [map_mul, map_mul]
        rfl }

theorem prodContRep_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (π₁ : ContRepresentation ℝ G V)
    (π₂ : ContRepresentation ℝ G W) (g : G) (v : V × W) :
    prodContRep π₁ π₂ g v = (π₁ g v.1, π₂ g v.2) :=
  rfl

variable [TopologicalSpace G]

theorem continuous_orthogonalContRep {m : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ}
    (hρ : Continuous ρ) : Continuous (orthogonalContRep ρ) :=
  continuous_orthogonalOp ρ hρ

theorem continuous_piContRep {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {π : ∀ i, ContRepresentation ℝ G (V i)} (hπ : ∀ i, Continuous (π i)) :
    Continuous (piContRep π) :=
  continuous_clm_apply.mpr fun v => continuous_pi fun i => continuous_clm_apply.mp (hπ i) (v i)

theorem continuous_prodContRep {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {π₁ : ContRepresentation ℝ G V} {π₂ : ContRepresentation ℝ G W} (h₁ : Continuous π₁)
    (h₂ : Continuous π₂) : Continuous (prodContRep π₁ π₂) :=
  continuous_clm_apply.mpr fun v =>
    (continuous_clm_apply.mp h₁ v.1).prodMk (continuous_clm_apply.mp h₂ v.2)

theorem continuous_trivialContRep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous (ContRepresentation.trivial ℝ G V) :=
  continuous_const

/-- **Orthogonalization** (Theorem 0.3.5 of Bredon, *Introduction to Compact Transformation
Groups*, p. 12). A continuous representation `π` of a compact group on a finite-dimensional real
normed space `V` is linearly equivalent to an orthogonal representation: there are a continuous
`ρ : G →* O(m)` and a linear isomorphism `e : V ≃ ℝᵐ` with `e (π(g) v) = ρ(g) (e v)`. -/
theorem exists_orthogonalOp_of_contRepresentation [IsTopologicalGroup G] [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
      (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin m)), Continuous ρ ∧
        ∀ (g : G) (v : V), e (π g v) = orthogonalOp ρ g (e v) := by
  obtain ⟨e, ψ, hψ, h⟩ := exists_orthogonalHom_of_contRepresentation π hπ
  refine ⟨_, ψ, e, hψ, fun g v => ?_⟩
  rw [← h, orthogonalOp, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

end Representations

/-! ### Cones in vector spaces -/

namespace ClosedCone

variable {Y : Type*} [TopologicalSpace Y]

/-- The closed cone over a compact space is compact. -/
instance instCompactSpace [CompactSpace Y] : CompactSpace (ClosedCone Y) :=
  mk_surjective.compactSpace continuous_mk

/-- **The cone over a subset of a vector space**: for `e : Y → E`, the map `CY → E × ℝ`,
`t y ↦ (t e(y), t)`, onto the cone with vertex `0` over the copy `e(Y) × {1}` of `e(Y)`. -/
def toProd {E : Type*} [AddCommGroup E] [Module ℝ E] (e : Y → E) : ClosedCone Y → E × ℝ :=
  Quotient.lift (fun p : unitInterval × Y => ((p.1 : ℝ) • e p.2, (p.1 : ℝ))) fun p q h => by
    obtain ⟨h1, h2⟩ := coneSetoid_iff.1 h
    rcases h2 with h0 | h2
    · rw [← h1, h0]
      simp
    · rw [h1, h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : Y → E}

omit [TopologicalSpace Y] in
@[simp]
theorem toProd_mk (t : unitInterval) (y : Y) : toProd e (mk t y) = ((t : ℝ) • e y, (t : ℝ)) :=
  rfl

theorem continuous_toProd (he : Continuous e) : Continuous (toProd e) :=
  continuous_quot_lift _ <|
    ((continuous_subtype_val.comp continuous_fst).smul (he.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst)

omit [TopologicalSpace Y] in
theorem toProd_injective (he : Injective e) : Injective (toProd e) := by
  intro c c' h
  induction c using ClosedCone.ind with
  | h t y =>
  induction c' using ClosedCone.ind with
  | h t' y' =>
  rw [toProd_mk, toProd_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ht : t = t' := Subtype.ext h2
  subst ht
  refine mk_eq_mk_iff.2 ⟨rfl, ?_⟩
  by_cases ht : t = 0
  · exact Or.inl ht
  · exact Or.inr (he (smul_right_injective E (fun h => ht (Subtype.ext h)) h1))

/-- For injective `e` on a compact `Y`, `t y ↦ (t e(y), t)` is a closed embedding `CY → E × ℝ`. -/
theorem isClosedEmbedding_toProd [CompactSpace Y] (he : Continuous e) (hinj : Injective e) :
    IsClosedEmbedding (toProd e) :=
  (continuous_toProd he).isClosedEmbedding (toProd_injective hinj)

omit [TopologicalSpace Y] in
/-- `t y ↦ (t e(y), t)` is equivariant for `π ⊕ 1` on `E × ℝ` when `e` is equivariant for `π`. -/
theorem toProd_smul {G : Type*} [Group G] [MulAction G Y] {π : ContRepresentation ℝ G E}
    (he : ∀ (g : G) (y : Y), e (g • y) = π g (e y)) (g : G) (c : ClosedCone Y) :
    toProd e (g • c) = prodContRep π (ContRepresentation.trivial ℝ G ℝ) g (toProd e c) := by
  induction c using ClosedCone.ind with
  | h t y =>
  rw [smul_mk, toProd_mk, toProd_mk, prodContRep_apply, he, map_smul]
  rfl

end ClosedCone

/-! ### Products of cones and the Palais join in euclidean space -/

section Join

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type*} [Fintype ι] {Y : ι → Type w} [∀ i, TopologicalSpace (Y i)] [∀ i, MulAction G (Y i)]

/-- **Products of cones in an orthogonal representation** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem II.10.1 (p. 111)). Equivariant embeddings
`eᵢ : Yᵢ → ℝ^mᵢ` of compact `G`-spaces in orthogonal representations `ρᵢ` give an equivariant
closed embedding of `CY₁ × ⋯ × CY_k` in an orthogonal representation of `G`, through
`(tᵢyᵢ) ↦ (tᵢ eᵢ(yᵢ), tᵢ)` into `∏ (ℝ^mᵢ × ℝ)`. -/
theorem exists_isClosedEmbedding_pi_closedCone [∀ i, CompactSpace (Y i)] {m : ι → ℕ}
    (ρ : ∀ i, G →* Matrix.orthogonalGroup (Fin (m i)) ℝ) (hρ : ∀ i, Continuous (ρ i))
    (e : ∀ i, Y i → EuclideanSpace ℝ (Fin (m i))) (he : ∀ i, Continuous (e i))
    (hinj : ∀ i, Injective (e i))
    (heG : ∀ i (g : G) (y : Y i), e i (g • y) = orthogonalOp (ρ i) g (e i y)) :
    ∃ (M : ℕ) (ρ' : G →* Matrix.orthogonalGroup (Fin M) ℝ)
      (j : (∀ i, ClosedCone (Y i)) → EuclideanSpace ℝ (Fin M)), Continuous ρ' ∧
        IsClosedEmbedding j ∧ ∀ (g : G) (p : ∀ i, ClosedCone (Y i)),
          j (g • p) = orthogonalOp ρ' g (j p) := by
  let π := piContRep fun i =>
    prodContRep (orthogonalContRep (ρ i)) (ContRepresentation.trivial ℝ G ℝ)
  have hπ : Continuous π := continuous_piContRep fun i =>
    continuous_prodContRep (continuous_orthogonalContRep (hρ i)) continuous_trivialContRep
  obtain ⟨M, ρ', L, hρ', hL⟩ := exists_orthogonalOp_of_contRepresentation π hπ
  let c : (∀ i, ClosedCone (Y i)) → ∀ i, EuclideanSpace ℝ (Fin (m i)) × ℝ :=
    fun p i => ClosedCone.toProd (e i) (p i)
  have hc : IsClosedEmbedding c :=
    (continuous_pi fun i => (ClosedCone.continuous_toProd (he i)).comp (continuous_apply i)
      ).isClosedEmbedding fun p q h =>
        funext fun i => ClosedCone.toProd_injective (hinj i) (congrFun h i)
  refine ⟨M, ρ', L ∘ c, hρ', L.toHomeomorph.isClosedEmbedding.comp hc, fun g p => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← hL]
  congr 1
  funext i
  exact ClosedCone.toProd_smul (heG i) g (p i)

/-- **The Palais join in an orthogonal representation** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem II.10.1 (p. 111)). Equivariant embeddings of compact
`G`-spaces `Yᵢ` in orthogonal representations give an equivariant embedding of the Palais join
`Y₁ ⊛ ⋯ ⊛ Y_k ⊆ CY₁ × ⋯ × CY_k` in an orthogonal representation of `G`. -/
theorem exists_isEmbedding_palaisJoin {k : ℕ} {Y : Fin k → Type w} [∀ i, TopologicalSpace (Y i)]
    [∀ i, MulAction G (Y i)] [∀ i, CompactSpace (Y i)] {m : Fin k → ℕ}
    (ρ : ∀ i, G →* Matrix.orthogonalGroup (Fin (m i)) ℝ) (hρ : ∀ i, Continuous (ρ i))
    (e : ∀ i, Y i → EuclideanSpace ℝ (Fin (m i))) (he : ∀ i, IsEmbedding (e i))
    (heG : ∀ i (g : G) (y : Y i), e i (g • y) = orthogonalOp (ρ i) g (e i y)) :
    ∃ (M : ℕ) (ρ' : G →* Matrix.orthogonalGroup (Fin M) ℝ)
      (j : palaisJoin G Y → EuclideanSpace ℝ (Fin M)), Continuous ρ' ∧ IsEmbedding j ∧
        ∀ (g : G) (p : palaisJoin G Y), j (g • p) = orthogonalOp ρ' g (j p) := by
  obtain ⟨M, ρ', j, hρ', hj, hjG⟩ := exists_isClosedEmbedding_pi_closedCone ρ hρ e
    (fun i => (he i).continuous) (fun i => (he i).injective) heG
  exact ⟨M, ρ', j ∘ (↑), hρ', hj.isEmbedding.comp IsEmbedding.subtypeVal,
    fun g p => hjG g (p : ∀ i, ClosedCone (Y i))⟩

end Join

/-! ### Embedding `G`-spaces of a given type -/

section Universal

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Embedding through an `n`-universal `G`-space** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem II.10.1 (p. 111)). Let `Y` be `n`-universal for
`G`-structures of type `S`, with a continuous injective equivariant map `j` into an orthogonal
representation `ρ_Y`. Then there is one continuous orthogonal representation `ρ` of `G` such that
every separable metrizable `G`-space `X` of type `S` with `dim X/G ≤ n` embeds equivariantly in
it: with an embedding `f₁ : X/G → ℝ^(2n+1)` and an orbit structure preserving equivariant
`f₂ : X → Y`, `x ↦ (f₁(Gx), j(f₂(x)))` is an equivariant embedding into `ℝ^(2n+1) × ℝ^M`, on
which `G` acts by `1 ⊕ ρ_Y`. -/
theorem exists_orthogonal_forall_isEmbedding_of_isNUniversal {n : ℕ} {S : Set (OrbitType G)}
    {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (hY : IsNUniversal.{u} G n S Y) {M : ℕ}
    (ρY : G →* Matrix.orthogonalGroup (Fin M) ℝ) (hρY : Continuous ρY)
    (j : Y → EuclideanSpace ℝ (Fin M)) (hj : Continuous j) (hjinj : Injective j)
    (hjG : ∀ (g : G) (y : Y), j (g • y) = orthogonalOp ρY g (j y)) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] [MulAction G X]
        [ContinuousSMul G X], HasOrbitTypesIn G S X → HasCoveringDimLE (orbitRel.Quotient G X) n →
        ∃ f : X → EuclideanSpace ℝ (Fin m), IsEmbedding f ∧
          ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) := by
  let π := prodContRep (ContRepresentation.trivial ℝ G (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (orthogonalContRep ρY)
  have hπ : Continuous π :=
    continuous_prodContRep continuous_trivialContRep (continuous_orthogonalContRep hρY)
  obtain ⟨m, ρ, L, hρ, hL⟩ := exists_orthogonalOp_of_contRepresentation π hπ
  refine ⟨m, ρ, hρ, fun X _ _ _ _ _ hXS hdim => ?_⟩
  obtain ⟨_, _⟩ := metrizableSpace_separableSpace_orbitRel_quotient (G := G) (X := X)
  obtain ⟨f₁, hf₁⟩ := hdim.exists_isEmbedding_euclideanSpace
  -- An orbit structure preserving equivariant map `f₂ : X → Y`, from `A = ∅`.
  let A : SubMulAction G X := { carrier := ∅, smul_mem' := fun _ _ h => h.elim }
  have : IsEmpty A := ⟨fun a => a.2.elim⟩
  obtain ⟨f₂, hf₂, -⟩ := hY.2 X hXS hdim A isClosed_empty (EquivariantMap.ofIsEmpty G A Y)
    fun q => isEmptyElim (Quotient.out q)
  have hf₂st : ∀ x, stabilizer G (f₂ x) = stabilizer G x :=
    (preservesOrbitStructure_iff_stabilizer_eq f₂.map_smul).1 hf₂
  let F : X → EuclideanSpace ℝ (Fin m) := fun x => L (f₁ (Quotient.mk _ x), j (f₂ x))
  have hFG : ∀ (g : G) (x : X), F (g • x) = orthogonalOp ρ g (F x) := fun g x => by
    change L (f₁ (Quotient.mk _ (g • x)), j (f₂ (g • x))) = _
    rw [← hL, prodContRep_apply, quotient_mk_orbitRel_smul, f₂.map_smul, hjG]
    rfl
  refine ⟨F, ?_, hFG⟩
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hFc : Continuous F := L.continuous.comp
    ((hf₁.continuous.comp continuous_quotient_mk').prodMk (hj.comp f₂.continuous))
  have hFinj : Injective F := by
    intro x x' h
    have h' := L.injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact (hf₁.injective h'.1))
    have h2 : f₂ (g • x') = f₂ x' := hjinj h'.2
    rw [f₂.map_smul] at h2
    have hg : g ∈ stabilizer G x' := by
      rw [← hf₂st]
      exact h2
    exact hg
  refine isEmbedding_of_comp_eq_comp_orbitRel_mk hFc hFG hFinj
    (φ := fun w => (L.symm w).1) (continuous_fst.comp L.symm.continuous) (fun g w => ?_) hf₁
    fun x => ?_
  · have h := hL g (L.symm w)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    change (L.symm (orthogonalOp ρ g w)).1 = _
    rw [← h, ContinuousLinearEquiv.symm_apply_apply, prodContRep_apply]
    rfl
  · change (L.symm (L _)).1 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]

end Universal

/-! ### Theorem II.10.1 and Corollary II.10.2 -/

section LieGroup

/-- **Representatives of finitely many orbit types.** If a `G`-space `X`, `T₁` with a continuous
action, has finitely many orbit types, then they are the types of closed subgroups
`H₁, …, H_k` representing distinct types: `X` has type `(H₁, …, H_k)`. -/
theorem exists_subgroups_of_finite_range_orbitTypeOf {G : Type v} [Group G] [TopologicalSpace G]
    {X : Type*} [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X]
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (k : ℕ) (Hs : Fin k → Subgroup G), (∀ i, IsClosed (Hs i : Set G)) ∧
      (∀ i j, OrbitType.mk (Hs i) = OrbitType.mk (Hs j) → i = j) ∧
        HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X := by
  have : Finite (range (orbitTypeOf G : X → OrbitType G)) := hfin.to_subtype
  let eqv := (Finite.equivFin (range (orbitTypeOf G : X → OrbitType G))).symm
  have hx : ∀ i, ∃ x : X, orbitTypeOf G x = eqv i := fun i => (eqv i).2
  choose x hx using hx
  refine ⟨_, fun i => stabilizer G (x i), fun i => isClosed_stabilizer_of_continuousSMul (x i),
    fun i j h => eqv.injective (Subtype.ext ?_), fun y => ⟨eqv.symm ⟨_, y, rfl⟩, ?_⟩⟩
  · rw [← hx i, ← hx j]
    exact h
  · change orbitTypeOf G (x _) = _
    rw [hx, Equiv.apply_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type v} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

include I

attribute [local instance] balancedProductSMulLeft

/-- **The representation of Theorem II.10.1 depends only on `dim X/G` and the orbit types**
(Bredon, *Introduction to Compact Transformation Groups*, the remark after Corollary II.10.2
(p. 112)). Let `G` be a compact Lie group, `H₁, …, H_k` closed subgroups representing distinct
types and `n : ℕ`. There is a continuous orthogonal representation `ρ : G →* O(m)` such that every
separable metrizable `G`-space `X` of type `(H₁, …, H_k)` with `dim X/G ≤ n` embeds
equivariantly in `ℝᵐ`. -/
theorem exists_orthogonal_forall_isEmbedding_of_lieGroup {k : ℕ} (Hs : Fin k → Subgroup G)
    (hHs : ∀ i, IsClosed (Hs i : Set G))
    (hnc : ∀ i j, OrbitType.mk (Hs i) = OrbitType.mk (Hs j) → i = j) (n : ℕ) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] [MulAction G X]
        [ContinuousSMul G X], HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X →
        HasCoveringDimLE (orbitRel.Quotient G X) n →
        ∃ f : X → EuclideanSpace ℝ (Fin m), IsEmbedding f ∧
          ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  choose r σ _ hfree hconn hENR hONR using fun i => exists_stiefelSpace_of_lieGroup I (hHs i) n
  have hU := isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract.{u} I Hs
    hHs hnc (fun i => StiefelSpace (σ i) n) hfree hENR hconn hONR
  have : ∀ i, CompactSpace
      (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (StiefelSpace (σ i) n)) :=
    fun i => compactSpace_balancedProduct
  unfold IsOrthogonalNeighborhoodRetract at hONR
  choose mY ρY eY _ _ hρY heY heYG _ _ _ _ _ _ using hONR
  obtain ⟨M, ρ', j, hρ', hj, hjG⟩ := exists_isEmbedding_palaisJoin ρY hρY eY heY heYG
  exact exists_orthogonal_forall_isEmbedding_of_isNUniversal hU ρ' hρ' j hj.continuous
    hj.injective hjG

/-- **Theorem II.10.1** (Mostow; Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.10.1 (p. 111)). If `X` is a finite-dimensional, separable metrizable `G`-space, `G` a
compact Lie group, with only finitely many orbit types, then there is an equivariant embedding of
`X` in some euclidean space `ℝᵐ` with an orthogonal action of `G`, given by a continuous
`ρ : G →* O(m)`; its image is an invariant subspace. -/
theorem exists_isEmbedding_orthogonal_of_lieGroup {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] [MulAction G X] [ContinuousSMul G X] {d : ℕ}
    (hX : HasCoveringDimLE X d) (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (f : X → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsEmbedding f ∧ ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨k, Hs, hHs, hnc, hXS⟩ := exists_subgroups_of_finite_range_orbitTypeOf hfin
  have hdim := hasCoveringDimLE_orbitRel_quotient (isFiniteDimRealLieGroup_of_lieGroup I G)
    hfin.countable hX
  obtain ⟨m, ρ, hρ, h⟩ := exists_orthogonal_forall_isEmbedding_of_lieGroup.{u} I Hs hHs hnc d
  obtain ⟨f, hf, hfG⟩ := h X hXS hdim
  exact ⟨m, ρ, f, hρ, hf, hfG⟩

/-- **Corollary II.10.2** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary II.10.2 (p. 111)). If `X` in Theorem II.10.1 is also locally compact, then the
equivariant embedding in an orthogonal action on `ℝᵐ` can be taken onto a closed subspace. The
one-point compactification `X⁺` embeds by Theorem II.10.1; `∞` is fixed, so the translation taking
its image to `0` is equivariant, and the inversion `y ↦ y/‖y‖²` of `ℝᵐ \ {0}` takes `X` onto a
closed subspace. -/
theorem exists_isClosedEmbedding_orthogonal_of_lieGroup {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] [LocallyCompactSpace X] [MulAction G X]
    [ContinuousSMul G X] {d : ℕ} (hX : HasCoveringDimLE X d)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (f : X → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsClosedEmbedding f ∧
        ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨_, _⟩ := metrizableSpace_separableSpace_onePoint (X := X)
  obtain ⟨m, ρ, F, hρ, hF, hFG⟩ := exists_isEmbedding_orthogonal_of_lieGroup I
    (hasCoveringDimLE_onePoint hX) (finite_range_orbitTypeOf_onePoint hfin)
  -- Translate the image of `∞` to `0`.
  set c := F OnePoint.infty
  let F' : OnePoint X → EuclideanSpace ℝ (Fin m) := fun p => F p - c
  have hF' : IsEmbedding F' := (Homeomorph.subRight c).isEmbedding.comp hF
  have hF'G : ∀ (g : G) (p : OnePoint X), F' (g • p) = orthogonalOp ρ g (F' p) := fun g p => by
    have hc : orthogonalOp ρ g c = c := by
      rw [← hFG, onePoint_smul_infty]
    simp only [F', hFG, map_sub, hc]
  have hF'0 : ∀ x : X, F' x ≠ 0 := fun x h => by
    have : F' x = F' OnePoint.infty := h.trans (sub_self c).symm
    exact OnePoint.coe_ne_infty x (hF'.injective this)
  -- The inversion `y ↦ y/‖y‖²`.
  let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y => (‖y‖ ^ 2)⁻¹ • y
  have hιc : ContinuousOn ι {y | y ≠ 0} :=
    ((continuous_norm.pow 2).continuousOn.inv₀ fun y hy =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 hy)).smul continuousOn_id
  have hιn : ∀ y, ‖ι y‖ = ‖y‖⁻¹ := fun y => by
    by_cases hy : y = 0
    · simp [ι, hy]
    have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
  have hι0 : ∀ y, y ≠ 0 → ι y ≠ 0 := fun y hy h => by
    have := hιn y
    rw [h, norm_zero] at this
    exact inv_ne_zero (norm_ne_zero_iff.2 hy) this.symm
  have hιι : ∀ y, ι (ι y) = y := fun y => by
    by_cases hy : y = 0
    · simp [ι, hy]
    have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    change (‖ι y‖ ^ 2)⁻¹ • ι y = y
    rw [hιn, smul_smul]
    field_simp
    exact one_smul ℝ y
  have hιG : ∀ (g : G) (y : EuclideanSpace ℝ (Fin m)),
      ι (orthogonalOp ρ g y) = orthogonalOp ρ g (ι y) := fun g y => by
    simp only [ι, map_smul,
      ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ g)]
  -- `ι` is a homeomorphism of `ℝᵐ \ {0}`.
  let U := {y : EuclideanSpace ℝ (Fin m) | y ≠ 0}
  have hιU : Continuous fun y : U => (⟨ι y, hι0 y y.2⟩ : U) :=
    (hιc.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _
  let ιU : U ≃ₜ U :=
    { toFun := fun y => ⟨ι y, hι0 y y.2⟩
      invFun := fun y => ⟨ι y, hι0 y y.2⟩
      left_inv := fun y => Subtype.ext (hιι y)
      right_inv := fun y => Subtype.ext (hιι y)
      continuous_toFun := hιU
      continuous_invFun := hιU }
  let f : X → EuclideanSpace ℝ (Fin m) := fun x => ι (F' x)
  have hFX : IsEmbedding (Set.codRestrict (F' ∘ OnePoint.some) U hF'0) :=
    (hF'.comp OnePoint.isOpenEmbedding_coe.isEmbedding).codRestrict U hF'0
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (ιU.isEmbedding.comp hFX)
  refine ⟨m, ρ, f, hρ, ⟨hf, ?_⟩, fun g x => ?_⟩
  · -- The image is `{z | ‖z‖ ≥ R⁻¹} ∩ ι⁻¹(F'(X⁺))`, closed since `F'(X⁺)` is compact.
    have hK : IsCompact (range F') := isCompact_range hF'.continuous
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
    set R := max C 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right C 1)
    have hrange : range f = {z | R⁻¹ ≤ ‖z‖} ∩ ι ⁻¹' range F' := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨?_, x, (hιι _).symm⟩
        change R⁻¹ ≤ ‖ι (F' x)‖
        rw [hιn]
        exact inv_anti₀ (norm_pos_iff.2 (hF'0 x))
          ((hC _ ⟨x, rfl⟩).trans (le_max_left C 1))
      · rintro ⟨hz, p, hp⟩
        have hz0 : z ≠ 0 := fun h => by
          have hz' : R⁻¹ ≤ ‖z‖ := hz
          rw [h, norm_zero] at hz'
          exact (inv_pos.2 hR).not_ge hz'
        cases p with
        | infty =>
          exact absurd (hp.symm.trans (sub_self c)) (hι0 z hz0)
        | coe x =>
          exact ⟨x, by change ι (F' x) = z; rw [hp, hιι]⟩
    rw [hrange]
    refine (hιc.mono fun z hz h => ?_).preimage_isClosed_of_isClosed
      (isClosed_le continuous_const continuous_norm) hK.isClosed
    have hz' : R⁻¹ ≤ ‖z‖ := hz
    rw [h, norm_zero] at hz'
    exact (inv_pos.2 hR).not_ge hz'
  · change ι (F' (g • (x : OnePoint X))) = orthogonalOp ρ g (ι (F' x))
    rw [hF'G, hιG]

end LieGroup

end TopComb
