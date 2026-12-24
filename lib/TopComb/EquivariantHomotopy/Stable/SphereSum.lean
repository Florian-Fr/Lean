module

public import TopComb.EquivariantHomotopy.Suspension.SuspensionClasses

/-!
# The sphere of a sum of representations

Let `U`, `V`, `W` be finite dimensional real representations of a group `G` and let
`φ : U ⊕ V ≅ W` be an equivariant linear isomorphism. For a pointed `G`-space `X` this file
constructs the `G`-homeomorphism `S^U ∧ (S^V ∧ X) ≅ S^W ∧ X`, `u ∧ v ∧ x ↦ φ(u, v) ∧ x`
(`TopComb.sphereSumHomeomorph`), and the map

`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^W ∧ X, S^W ∧ Y]⁰_G`,

which is suspension with `S^U` followed by this identification (`TopComb.stabClasses`). These are
the maps `b_{W,V}` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140.

The map `f'` which represents the image of the class of `f` satisfies
`f'(u + z) = u + f(z)`, where `u + (v ∧ x) = φ(u, v) ∧ x` for `u ∈ U`
(`TopComb.stabMap_translate`), and is determined by this property
(`TopComb.eq_stabMap_of_translate`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti Filter

universe u

namespace TopComb

/-! ### Quotient maps which collapse a subset -/

/-- The map `q : P → Z` is a quotient map which collapses exactly the subset `A` to the point
`z₀`. -/
structure IsCollapse {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] (q : P → Z)
    (A : Set P) (z₀ : Z) : Prop where
  isQuotientMap : IsQuotientMap q
  map_eq : ∀ p ∈ A, q p = z₀
  eq_of_map_eq : ∀ p p', q p = q p' → p = p' ∨ p ∈ A ∧ p' ∈ A

theorem IsCollapse.map_eq_map_iff {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    {q : P → Z} {A : Set P} {z₀ : Z} (h : IsCollapse q A z₀) (p p' : P) :
    q p = q p' ↔ p = p' ∨ p ∈ A ∧ p' ∈ A := by
  refine ⟨h.eq_of_map_eq p p', ?_⟩
  rintro (rfl | ⟨h1, h2⟩)
  · rfl
  · rw [h.map_eq p h1, h.map_eq p' h2]

/-- The quotient map onto a smash product collapses the wedge. -/
theorem Smash.isCollapse_mk {G S Y : Type*} [Group G] [MulAction G S] [MulAction G Y]
    [TopologicalSpace S] [TopologicalSpace Y] {s₀ : S} {y₀ : Y} (hs₀ : ∀ g : G, g • s₀ = s₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) :
    IsCollapse (fun p : S × Y ↦ (Smash.mk p.1 p.2 : Smash hs₀ hy₀)) {p | p.1 = s₀ ∨ p.2 = y₀}
      Smash.base where
  isQuotientMap := by
    refine isQuotientMap_iff_isClosed.2 ⟨fun z ↦ ?_, fun C ↦ Collapse.isClosed_iff⟩
    rcases Collapse.mk_or_pt z with ⟨p, rfl⟩ | rfl
    exacts [⟨p, rfl⟩, ⟨(s₀, y₀), Smash.mk_left y₀⟩]
  map_eq _ hp := Collapse.mk_of_mem hp
  eq_of_map_eq p p' h := by
    by_cases hp : p ∈ wedgeSubMulAction hs₀ hy₀
    · exact .inr ⟨hp, Collapse.mk_eq_pt_iff.1 (h.symm.trans (Collapse.mk_of_mem hp))⟩
    · exact .inl ((Collapse.mk_eq_mk_iff hp).1 h)

/-! ### The sum of two spheres -/

section Sum

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `S^U × S^V → S^W`, `(u, v) ↦ φ(u, v)`, which sends `(∞, v)` and `(u, ∞)` to `∞`. -/
def sphereAdd (φ : (U × V) ≃ₗ[ℝ] W) (p : OnePoint U × OnePoint V) : OnePoint W :=
  p.1.elim ∞ fun u ↦ p.2.elim ∞ fun v ↦ (φ (u, v) : OnePoint W)

@[simp]
theorem sphereAdd_coe (φ : (U × V) ≃ₗ[ℝ] W) (u : U) (v : V) :
    sphereAdd φ ((u : OnePoint U), (v : OnePoint V)) = (φ (u, v) : OnePoint W) := rfl

@[simp]
theorem sphereAdd_infty_left (φ : (U × V) ≃ₗ[ℝ] W) (v : OnePoint V) :
    sphereAdd φ (∞, v) = ∞ := rfl

@[simp]
theorem sphereAdd_infty_right (φ : (U × V) ≃ₗ[ℝ] W) (u : OnePoint U) :
    sphereAdd φ (u, ∞) = ∞ := by
  cases u <;> rfl

theorem sphereAdd_eq_infty_iff (φ : (U × V) ≃ₗ[ℝ] W) (p : OnePoint U × OnePoint V) :
    sphereAdd φ p = ∞ ↔ p.1 = ∞ ∨ p.2 = ∞ := by
  obtain ⟨p, q⟩ := p
  cases p with
  | infty => exact iff_of_true rfl (.inl rfl)
  | coe u =>
    cases q with
    | infty => exact iff_of_true rfl (.inr rfl)
    | coe v => exact iff_of_false (OnePoint.coe_ne_infty _) (by simp)

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

theorem continuous_sphereAdd (φ : (U × V) ≃ₗ[ℝ] W) : Continuous (sphereAdd φ) := by
  -- The preimage of the complement of a compact set is open, as its complement is compact.
  let e : U × V ≃ₜ W := φ.toContinuousLinearEquiv.toHomeomorph
  let j : U × V → OnePoint U × OnePoint V := Prod.map (↑) (↑)
  have hj : IsOpenEmbedding j := isOpenEmbedding_coe.prodMap isOpenEmbedding_coe
  have hcomp : ∀ p, sphereAdd φ (j p) = (e p : OnePoint W) := fun _ ↦ rfl
  have hr : ∀ p, sphereAdd φ p ≠ ∞ → ∃ q, j q = p := by
    rintro ⟨p, q⟩ h
    rw [Ne, sphereAdd_eq_infty_iff, not_or] at h
    obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h.1
    obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h.2
    exact ⟨(u, v), rfl⟩
  rw [continuous_iff_isClosed]
  intro C hC
  by_cases h : ∞ ∈ C
  · rw [← isOpen_compl_iff]
    have : (sphereAdd φ ⁻¹' C)ᶜ = j '' (e ⁻¹' ((↑) ⁻¹' Cᶜ)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, rfl⟩ := hr p fun h' ↦ hp (h' ▸ h : sphereAdd φ p ∈ C)
        exact ⟨q, hp, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [this]
    exact hj.isOpenMap _ ((hC.isOpen_compl.preimage continuous_coe).preimage e.continuous)
  · have hK : IsCompact ((↑) ⁻¹' C : Set W) := ((isClosed_iff_of_notMem h).1 hC).2
    have : sphereAdd φ ⁻¹' C = j '' (e ⁻¹' ((↑) ⁻¹' C)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, rfl⟩ := hr p fun h' ↦ h (h' ▸ hp)
        exact ⟨q, hp, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [this]
    exact ((e.isCompact_preimage.2 hK).image hj.continuous).isClosed

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
theorem sphereAdd_smul {G : Type*} [Group G] [DistribMulAction G U] [DistribMulAction G V]
    [DistribMulAction G W] (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (g : G) (p : OnePoint U × OnePoint V) : sphereAdd φ (g • p) = g • sphereAdd φ p := by
  obtain ⟨p, q⟩ := p
  cases p with
  | infty => rfl
  | coe u =>
    cases q with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (hφ g (u, v))

theorem isCollapse_sphereAdd (φ : (U × V) ≃ₗ[ℝ] W) :
    IsCollapse (sphereAdd φ) {p | p.1 = ∞ ∨ p.2 = ∞} ∞ where
  isQuotientMap := by
    have : FiniteDimensional ℝ W := φ.finiteDimensional
    refine (continuous_sphereAdd φ).isClosedMap.isQuotientMap (continuous_sphereAdd φ) fun w ↦ ?_
    cases w with
    | infty => exact ⟨(∞, ∞), rfl⟩
    | coe w => exact ⟨((φ.symm w).1, (φ.symm w).2), congrArg OnePoint.some (φ.apply_symm_apply w)⟩
  map_eq p hp := (sphereAdd_eq_infty_iff φ p).2 hp
  eq_of_map_eq p q h := by
    by_cases hp : p.1 = ∞ ∨ p.2 = ∞
    · refine .inr ⟨hp, (sphereAdd_eq_infty_iff φ q).1 ?_⟩
      rw [← h]
      exact (sphereAdd_eq_infty_iff φ p).2 hp
    · have hq : ¬ (q.1 = ∞ ∨ q.2 = ∞) := fun hq ↦ hp ((sphereAdd_eq_infty_iff φ p).1
        (h.trans ((sphereAdd_eq_infty_iff φ q).2 hq)))
      obtain ⟨p, p'⟩ := p
      obtain ⟨q, q'⟩ := q
      rw [not_or] at hp hq
      obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp.1
      obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp.2
      obtain ⟨u', rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq.1
      obtain ⟨v', rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq.2
      have h1 := φ.injective (OnePoint.coe_injective h)
      exact .inl (Prod.ext (congrArg (fun z : U × V ↦ (z.1 : OnePoint U)) h1)
        (congrArg (fun z : U × V ↦ (z.2 : OnePoint V)) h1))

end Sum

/-! ### The homeomorphism `S^U ∧ (S^V ∧ X) ≅ S^W ∧ X` -/

section Smash

variable {G : Type*} [Group G] {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W] {X : Type*}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

variable (G U V) in
/-- The double suspension `Σ^U Σ^V X = S^U ∧ (S^V ∧ X)`. -/
abbrev RepSuspension₂ : Type _ :=
  RepSuspension G U (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) =
    Smash.base)

omit [NormedSpace ℝ V] in
theorem isCollapse_smash₂ [FiniteDimensional ℝ U] :
    IsCollapse (fun p : (OnePoint U × OnePoint V) × X ↦
        (Smash.mk p.1.1 (Smash.mk p.1.2 p.2) : RepSuspension₂ G U V hx₀))
      {p | (p.1.1 = ∞ ∨ p.1.2 = ∞) ∨ p.2 = x₀} Smash.base where
  isQuotientMap := by
    have h1 := (Smash.isCollapse_mk (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)
      hx₀).isQuotientMap
    have h2 := h1.prodMap_id_of_locallyCompact (C := OnePoint U)
    have h3 := (Smash.isCollapse_mk (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint U) = ∞)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) =
        Smash.base)).isQuotientMap
    let e : (OnePoint U × OnePoint V) × X ≃ₜ (OnePoint V × X) × OnePoint U :=
      (Homeomorph.prodAssoc _ _ _).trans (Homeomorph.prodComm _ _)
    exact (h3.comp (Homeomorph.prodComm _ _).isQuotientMap).comp (h2.comp e.isQuotientMap)
  map_eq := by
    rintro ⟨⟨u, v⟩, x⟩ ((hu | hv) | hx)
    · obtain rfl : u = ∞ := hu
      exact Smash.mk_left _
    · obtain rfl : v = ∞ := hv
      exact (congrArg (Smash.mk u) (Smash.mk_left x)).trans (Smash.mk_right u)
    · obtain rfl : x = x₀ := hx
      exact (congrArg (Smash.mk u) (Smash.mk_right v)).trans (Smash.mk_right u)
  eq_of_map_eq := by
    have key : ∀ p : (OnePoint U × OnePoint V) × X, (p.1.1 = ∞ ∨
        (Smash.mk p.1.2 p.2 : RepSuspension G V hx₀) = Smash.base) →
        (p.1.1 = ∞ ∨ p.1.2 = ∞) ∨ p.2 = x₀ := by
      rintro p (h | h)
      · exact .inl (.inl h)
      · rcases Collapse.mk_eq_pt_iff.1 h with h | h
        exacts [.inl (.inr h), .inr h]
    rintro ⟨⟨u, v⟩, x⟩ ⟨⟨u', v'⟩, x'⟩ h
    rcases (Smash.isCollapse_mk (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint U) = ∞)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) =
        Smash.base)).eq_of_map_eq (u, Smash.mk v x) (u', Smash.mk v' x') h with h1 | ⟨h1, h2⟩
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
      rcases (Smash.isCollapse_mk (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞)
        hx₀).eq_of_map_eq (v, x) (v', x') h2 with h3 | ⟨h3, h4⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        exact .inl rfl
      · exact .inr ⟨h3.imp .inr id, h4.imp .inr id⟩
    · exact .inr ⟨key ((u, v), x) h1, key ((u', v'), x') h2⟩

omit [DistribMulAction G U] [DistribMulAction G V] in
theorem isCollapse_sphereAdd_smash [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (φ : (U × V) ≃ₗ[ℝ] W) :
    IsCollapse (fun p : (OnePoint U × OnePoint V) × X ↦
        (Smash.mk (sphereAdd φ p.1) p.2 : RepSuspension G W hx₀))
      {p | (p.1.1 = ∞ ∨ p.1.2 = ∞) ∨ p.2 = x₀} Smash.base where
  isQuotientMap := by
    have : FiniteDimensional ℝ W := φ.finiteDimensional
    have h1 := isCollapse_sphereAdd φ
    have h2 : IsQuotientMap (Prod.map (sphereAdd φ) (id : X → X)) :=
      (((continuous_sphereAdd φ).isProperMap.prodMap isProperMap_id).isClosedMap).isQuotientMap
        ((continuous_sphereAdd φ).prodMap continuous_id)
        (h1.isQuotientMap.surjective.prodMap Function.surjective_id)
    exact (Smash.isCollapse_mk (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞)
      hx₀).isQuotientMap.comp h2
  map_eq := by
    rintro ⟨p, x⟩ (hp | hx)
    · exact Collapse.mk_of_mem (.inl ((sphereAdd_eq_infty_iff φ p).2 hp))
    · exact Collapse.mk_of_mem (.inr hx)
  eq_of_map_eq := by
    rintro ⟨p, x⟩ ⟨p', x'⟩ h
    rcases (Smash.isCollapse_mk (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞)
      hx₀).eq_of_map_eq (sphereAdd φ p, x) (sphereAdd φ p', x') h with h1 | ⟨h1, h2⟩
    · obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
      rcases (isCollapse_sphereAdd φ).eq_of_map_eq p p' h2 with rfl | ⟨h3, h4⟩
      exacts [.inl rfl, .inr ⟨.inl h3, .inl h4⟩]
    · exact .inr ⟨h1.imp (sphereAdd_eq_infty_iff φ p).1 id,
        h2.imp (sphereAdd_eq_infty_iff φ p').1 id⟩

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (φ : (U × V) ≃ₗ[ℝ] W)

/-- **The homeomorphism** `S^U ∧ (S^V ∧ X) ≅ S^W ∧ X`, `u ∧ v ∧ x ↦ φ(u, v) ∧ x`, for a linear
isomorphism `φ : U ⊕ V ≅ W` (tom Dieck, *Transformation Groups*, p. 140). -/
def sphereSumHomeomorph : RepSuspension₂ G U V hx₀ ≃ₜ RepSuspension G W hx₀ :=
  (isCollapse_smash₂ hx₀).isQuotientMap.homeomorphOfFibers
    (isCollapse_sphereAdd_smash hx₀ φ).isQuotientMap fun p p' ↦ by
      rw [(isCollapse_smash₂ hx₀).map_eq_map_iff, (isCollapse_sphereAdd_smash hx₀ φ).map_eq_map_iff]

theorem sphereSumHomeomorph_mk (u : OnePoint U) (v : OnePoint V) (x : X) :
    sphereSumHomeomorph hx₀ φ (Smash.mk u (Smash.mk v x)) = Smash.mk (sphereAdd φ (u, v)) x :=
  (isCollapse_smash₂ hx₀).isQuotientMap.homeomorphOfFibers_apply
    (isCollapse_sphereAdd_smash hx₀ φ).isQuotientMap _ ((u, v), x)

omit [FiniteDimensional ℝ V] in
omit [NormedSpace ℝ V] in
theorem smash₂_induction {p : RepSuspension₂ G U V hx₀ → Prop}
    (h : ∀ u v x, p (Smash.mk u (Smash.mk v x))) (z) : p z := by
  obtain ⟨⟨⟨u, v⟩, x⟩, rfl⟩ := (isCollapse_smash₂ (U := U) (V := V) hx₀).isQuotientMap.surjective z
  exact h u v x

theorem sphereSumHomeomorph_base :
    sphereSumHomeomorph hx₀ φ (Smash.base : RepSuspension₂ G U V hx₀) = Smash.base := by
  have h : (Smash.base : RepSuspension₂ G U V hx₀) = Smash.mk ∞ (Smash.mk ∞ x₀) :=
    (Smash.mk_left _).symm
  rw [h, sphereSumHomeomorph_mk]
  exact Smash.mk_left _

theorem sphereSumHomeomorph_smul (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (g : G)
    (z : RepSuspension₂ G U V hx₀) :
    sphereSumHomeomorph hx₀ φ (g • z) = g • sphereSumHomeomorph hx₀ φ z := by
  induction z using smash₂_induction with
  | h u v x =>
    rw [sphereSumHomeomorph_mk]
    change sphereSumHomeomorph hx₀ φ (Smash.mk (g • u) (Smash.mk (g • v) (g • x))) = _
    rw [sphereSumHomeomorph_mk]
    exact congrArg (fun w ↦ (Smash.mk w (g • x) : RepSuspension G W hx₀))
      (sphereAdd_smul φ hφ g (u, v))

end Smash

/-! ### Composition of pointed maps -/

section Comp

variable {G A B C : Type*} [Group G] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [MulAction G A] [MulAction G B] [MulAction G C] {a₀ : A} {b₀ : B} {c₀ : C}

/-- The composite of two pointed `G`-maps. -/
def PointedEquivariantMap.comp (f' : PointedEquivariantMap G B C b₀ c₀)
    (f : PointedEquivariantMap G A B a₀ b₀) : PointedEquivariantMap G A C a₀ c₀ :=
  ⟨f'.1.comp f.1, (congrArg f'.1 f.2).trans f'.2⟩

@[simp]
theorem PointedEquivariantMap.comp_apply (f' : PointedEquivariantMap G B C b₀ c₀)
    (f : PointedEquivariantMap G A B a₀ b₀) (a : A) : (f'.comp f).1 a = f'.1 (f.1 a) := rfl

/-- Composites of homotopic pointed `G`-maps are homotopic. -/
theorem PointedEquivariantHomotopic.comp {f₀' f₁' : PointedEquivariantMap G B C b₀ c₀}
    {f₀ f₁ : PointedEquivariantMap G A B a₀ b₀} (h' : PointedEquivariantHomotopic f₀' f₁')
    (h : PointedEquivariantHomotopic f₀ f₁) :
    PointedEquivariantHomotopic (f₀'.comp f₀) (f₁'.comp f₁) := by
  obtain ⟨K', hK'⟩ := h'
  obtain ⟨K, hK⟩ := h
  exact ⟨{
    toFun := fun p ↦ K' (p.1, K p)
    continuous_toFun := K'.continuous.comp (continuous_fst.prodMk K.continuous)
    map_zero_left := fun a ↦ (congrArg (fun b ↦ K' (0, b)) (K.apply_zero a)).trans
      (K'.apply_zero _)
    map_one_left := fun a ↦ (congrArg (fun b ↦ K' (1, b)) (K.apply_one a)).trans (K'.apply_one _)
    prop' := fun t g a ↦ (congrArg (fun b ↦ K' (t, b)) (K.map_smul t g a)).trans
      (K'.map_smul t g _) },
    fun t ↦ (congrArg (fun b ↦ K' (t, b)) (hK t)).trans (hK' t)⟩

end Comp

/-! ### The stabilization map -/

section Stab

variable {G : Type*} [Group G] {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W] {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (φ : (U × V) ≃ₗ[ℝ] W)
  (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The homeomorphism `S^U ∧ (S^V ∧ X) ≅ S^W ∧ X` as a pointed `G`-map. -/
def sphereSumMap : PointedEquivariantMap G (RepSuspension₂ G U V hx₀) (RepSuspension G W hx₀)
    Smash.base Smash.base :=
  ⟨⟨⟨sphereSumHomeomorph hx₀ φ, (sphereSumHomeomorph hx₀ φ).continuous⟩,
    sphereSumHomeomorph_smul hx₀ φ hφ⟩, sphereSumHomeomorph_base hx₀ φ⟩

/-- The inverse homeomorphism `S^W ∧ X ≅ S^U ∧ (S^V ∧ X)` as a pointed `G`-map. -/
def sphereSumInv : PointedEquivariantMap G (RepSuspension G W hx₀) (RepSuspension₂ G U V hx₀)
    Smash.base Smash.base :=
  ⟨⟨⟨(sphereSumHomeomorph hx₀ φ).symm, (sphereSumHomeomorph hx₀ φ).symm.continuous⟩,
    fun g z ↦ (Homeomorph.symm_apply_eq _).2
      ((sphereSumHomeomorph_smul hx₀ φ hφ g _).trans
        (congrArg (g • ·) (Homeomorph.apply_symm_apply _ z))).symm⟩,
    (Homeomorph.symm_apply_eq _).2 (sphereSumHomeomorph_base hx₀ φ).symm⟩

/-- The translation `S^V ∧ X → S^W ∧ X`, `v ∧ x ↦ φ(u, v) ∧ x`, by a vector `u ∈ U`. -/
def translate (u : U) (z : RepSuspension G V hx₀) : RepSuspension G W hx₀ :=
  sphereSumHomeomorph hx₀ φ (Smash.mk (u : OnePoint U) z)

theorem translate_mk (u : U) (v : V) (x : X) :
    translate hx₀ φ u (Smash.mk (v : OnePoint V) x) = Smash.mk (φ (u, v) : OnePoint W) x :=
  sphereSumHomeomorph_mk hx₀ φ u v x

theorem translate_base (u : U) : translate hx₀ φ u Smash.base = Smash.base :=
  (congrArg (sphereSumHomeomorph hx₀ φ) (Smash.mk_right _)).trans (sphereSumHomeomorph_base hx₀ φ)

theorem exists_translate_eq (z : RepSuspension G W hx₀) :
    ∃ (u : U) (z' : RepSuspension G V hx₀), translate hx₀ φ u z' = z := by
  rcases Collapse.mk_or_pt z with ⟨⟨w, x⟩, rfl⟩ | rfl
  · cases w with
    | infty => exact ⟨0, Smash.base, (translate_base hx₀ φ 0).trans (Smash.mk_left x).symm⟩
    | coe w =>
      refine ⟨(φ.symm w).1, Smash.mk ((φ.symm w).2 : OnePoint V) x, ?_⟩
      rw [translate_mk]
      exact congrArg (fun w : W ↦ (Smash.mk (w : OnePoint W) x : RepSuspension G W hx₀))
        (φ.apply_symm_apply w)
  · exact ⟨0, Smash.base, translate_base hx₀ φ 0⟩

variable {hx₀ hy₀} in
/-- **The stabilization map on representatives**: the map `S^W ∧ X → S^W ∧ Y` which corresponds to
`id ∧ f : S^U ∧ (S^V ∧ X) → S^U ∧ (S^V ∧ Y)`. -/
def stabMap (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G W hx₀) (RepSuspension G W hy₀) Smash.base
      Smash.base :=
  (sphereSumMap hy₀ φ hφ).comp ((smashMap onePoint_smul_infty Smash.smul_base Smash.smul_base f
    ).comp (sphereSumInv hx₀ φ hφ))

variable (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base)

/-- The defining property of the stabilization map: `f'(u + z) = u + f(z)`. -/
theorem stabMap_translate (u : U) (z : RepSuspension G V hx₀) :
    (stabMap φ hφ f).1 (translate hx₀ φ u z) = translate hy₀ φ u (f.1 z) := by
  change sphereSumHomeomorph hy₀ φ ((smashMap onePoint_smul_infty Smash.smul_base
    Smash.smul_base f).1 ((sphereSumHomeomorph hx₀ φ).symm (sphereSumHomeomorph hx₀ φ
      (Smash.mk (u : OnePoint U) z)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem eq_stabMap_of_translate {f' : PointedEquivariantMap G (RepSuspension G W hx₀)
    (RepSuspension G W hy₀) Smash.base Smash.base}
    (h : ∀ u z, f'.1 (translate hx₀ φ u z) = translate hy₀ φ u (f.1 z)) : f' = stabMap φ hφ f := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  obtain ⟨u, z, rfl⟩ := exists_translate_eq hx₀ φ z
  rw [h, stabMap_translate]

/-- **The maps `b_{W,V}`** of T. tom Dieck, *Transformation Groups*, p. 140, for an equivariant
isomorphism `φ : U ⊕ V ≅ W`: suspension with `S^U`, followed by the homeomorphisms given by
`φ`. -/
def stabClasses : PointedEquivariantHomotopyClasses G (RepSuspension G V hx₀)
      (RepSuspension G V hy₀) Smash.base Smash.base →
    PointedEquivariantHomotopyClasses G (RepSuspension G W hx₀) (RepSuspension G W hy₀)
      Smash.base Smash.base :=
  Quotient.map (stabMap φ hφ) fun f₀ f₁ h ↦ by
    have h1 : smashClasses (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint U) = ∞)
        Smash.smul_base Smash.smul_base (.mk f₀) = smashClasses onePoint_smul_infty
          Smash.smul_base Smash.smul_base (.mk f₁) := congrArg _ (Quotient.sound h)
    exact (PointedEquivariantHomotopic.refl _).comp
      ((Quotient.exact h1).comp (PointedEquivariantHomotopic.refl _))

theorem stabClasses_mk : stabClasses hx₀ hy₀ φ hφ (.mk f) = .mk (stabMap φ hφ f) := rfl

end Stab

end TopComb
