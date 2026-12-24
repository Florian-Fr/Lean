module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories

/-!
# Shift maps between the groups `ω₀ᴳ(S^U ∧ K; S^V ∧ X)`

Let `U`, `V` and `A` be real representations of `G`. For equivariant isomorphisms `φ : A ⊕ U ≅ U'`
and `ψ : A ⊕ V ≅ V'` the suspension with `S^A` gives an isomorphism of groups

`ω₀ᴳ(S^U ∧ K; S^V ∧ X) ≅ ω₀ᴳ(S^{U'} ∧ K; S^{V'} ∧ X)`,

the shift map `StableClasses.shift`. It is used to define the groups `ω_aᴳ(K; X)` for virtual
representations `a = U - V`; see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 144.

* `StableClasses.shift_shift`: composites of shift maps are shift maps;
* `StableClasses.shift_congr`: the shift map depends on `A` only up to isomorphism;
* `StableClasses.shift_eq_of_homotopic`: homotopic isomorphisms have the same shift map;
* `StableClasses.shift_map`: naturality in `K` and `X`;
* `StableClasses.map_sphereSumMap_shift`: the shift maps and the homeomorphisms
  `S^V ∧ S^E ∧ X ≅ S^N ∧ X`, for `V ⊕ E ≅ N`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G]

section Rep

variable {A B U V U' V' U'' V'' E N N' : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [DistribMulAction G U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [DistribMulAction G U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [DistribMulAction G V']
  [NormedAddCommGroup U''] [NormedSpace ℝ U''] [DistribMulAction G U'']
  [NormedAddCommGroup V''] [NormedSpace ℝ V''] [DistribMulAction G V'']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [DistribMulAction G N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N'] [DistribMulAction G N']
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [DistribMulAction G M]
  {K X : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} (hk₀ : ∀ g : G, g • k₀ = k₀)
  [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-! ### Shift maps on representatives -/

/-- The map `S^M ∧ S^U ∧ X → S^M ∧ S^{U'} ∧ X`, `m ∧ u ∧ x ↦ m ∧ φ(a, u) ∧ x`, of a point
`a ∈ A`. -/
def insShift (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (a : A)
    (w : RepSuspension G M (suspBase U hx₀)) : RepSuspension G M (suspBase U' hx₀) :=
  (repSmashMap (suspBase A (suspBase U hx₀)) (suspBase U' hx₀) M (sphereSumMap hx₀ φ hφ)).1
    (insertPoint (suspBase U hx₀) a w)

theorem insShift_mk (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (a : A)
    (m : OnePoint M) (u : OnePoint U) (x : X) :
    insShift hx₀ φ hφ a (Smash.mk m (Smash.mk u x)) =
      Smash.mk m (Smash.mk (sphereAdd φ ((a : OnePoint A), u)) x) := by
  rw [insShift, insertPoint_mk_onePoint]
  exact congrArg (Smash.mk m) (sphereSumHomeomorph_mk hx₀ φ (a : OnePoint A) u x)

theorem exists_insShift_eq (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (y : RepSuspension G M (suspBase U' hx₀)) :
    ∃ (a : A) (w : RepSuspension G M (suspBase U hx₀)), insShift hx₀ φ hφ a w = y := by
  induction y using smash₂_induction with
  | h m u' x =>
    cases u' with
    | infty =>
      refine ⟨0, Smash.mk m (Smash.mk ∞ x), (insShift_mk hx₀ φ hφ 0 m ∞ x).trans ?_⟩
      rw [sphereAdd_infty_right]
    | coe u' =>
      obtain ⟨⟨a, u⟩, rfl⟩ := φ.surjective u'
      exact ⟨a, Smash.mk m (Smash.mk (u : OnePoint U) x), insShift_mk hx₀ φ hφ a m _ x⟩

/-- Composites of the maps `m ∧ u ∧ x ↦ m ∧ φ(a, u) ∧ x`. -/
theorem insShift_insShift [FiniteDimensional ℝ U'] (φ : (A × U) ≃ₗ[ℝ] U')
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (φ' : (B × U') ≃ₗ[ℝ] U'')
    (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p) (φ'' : (E × U) ≃ₗ[ℝ] U'')
    (hφ'' : ∀ (g : G) p, φ'' (g • p) = g • φ'' p) {e : E} {b : B} {a : A}
    (h : ∀ u, φ'' (e, u) = φ' (b, φ (a, u))) (w : RepSuspension G M (suspBase U hx₀)) :
    insShift hx₀ φ' hφ' b (insShift hx₀ φ hφ a w) = insShift hx₀ φ'' hφ'' e w := by
  induction w using smash₂_induction with
  | h m u x =>
    rw [insShift_mk, insShift_mk, insShift_mk]
    refine congrArg (fun u ↦ Smash.mk m (Smash.mk u x)) ?_
    cases u with
    | infty => rfl
    | coe u => exact congrArg OnePoint.some (h u).symm

theorem insShift_congr (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (φ' : (B × U) ≃ₗ[ℝ] U') (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p) {a : A} {b : B}
    (h : ∀ u, φ' (b, u) = φ (a, u)) (w : RepSuspension G M (suspBase U hx₀)) :
    insShift hx₀ φ' hφ' b w = insShift hx₀ φ hφ a w := by
  induction w using smash₂_induction with
  | h m u x =>
    rw [insShift_mk, insShift_mk]
    refine congrArg (fun u ↦ Smash.mk m (Smash.mk u x)) ?_
    cases u with
    | infty => rfl
    | coe u => exact congrArg OnePoint.some (h u)

variable {hk₀ hx₀}

/-- The shift map on representatives. -/
def repShiftMap (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (A × V) ≃ₗ[ℝ] V') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (f : PointedEquivariantMap G (RepSuspension G M (suspBase U hk₀))
      (RepSuspension G M (suspBase V hx₀)) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G M (suspBase U' hk₀))
      (RepSuspension G M (suspBase V' hx₀)) Smash.base Smash.base :=
  (repSmashMap (suspBase A (suspBase V hx₀)) (suspBase V' hx₀) M (sphereSumMap hx₀ ψ hψ)).comp
    ((suspendMap A f).comp (repSmashMap (suspBase U' hk₀) (suspBase A (suspBase U hk₀)) M
      (sphereSumInv hk₀ φ hφ)))

variable {φ : (A × U) ≃ₗ[ℝ] U'} {hφ : ∀ (g : G) p, φ (g • p) = g • φ p}
  {ψ : (A × V) ≃ₗ[ℝ] V'} {hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p}
  (f : PointedEquivariantMap G (RepSuspension G M (suspBase U hk₀))
    (RepSuspension G M (suspBase V hx₀)) Smash.base Smash.base)

theorem repShiftMap_insShift (a : A) (w : RepSuspension G M (suspBase U hk₀)) :
    (repShiftMap φ hφ ψ hψ f).1 (insShift hk₀ φ hφ a w) = insShift hx₀ ψ hψ a (f.1 w) := by
  have h1 : ∀ z, (repSmashMap (suspBase U' hk₀) (suspBase A (suspBase U hk₀)) M
      (sphereSumInv hk₀ φ hφ)).1 ((repSmashMap (suspBase A (suspBase U hk₀)) (suspBase U' hk₀) M
        (sphereSumMap hk₀ φ hφ)).1 z) = z := fun z ↦ by
    induction z using Smash.mk_induction with
    | h m z =>
      exact congrArg (Smash.mk m) (Homeomorph.symm_apply_apply (sphereSumHomeomorph hk₀ φ) z)
  refine congrArg (repSmashMap (suspBase A (suspBase V hx₀)) (suspBase V' hx₀) M
    (sphereSumMap hx₀ ψ hψ)).1 ((congrArg (suspendMap A f).1 (h1 _)).trans ?_)
  exact suspendMap_insertPoint f a w

/-- A map which is compatible with the maps `m ∧ u ∧ x ↦ m ∧ φ(a, u) ∧ x` is the shift map. -/
theorem eq_repShiftMap {f' : PointedEquivariantMap G (RepSuspension G M (suspBase U' hk₀))
      (RepSuspension G M (suspBase V' hx₀)) Smash.base Smash.base}
    (h : ∀ a w, f'.1 (insShift hk₀ φ hφ a w) = insShift hx₀ ψ hψ a (f.1 w)) :
    f' = repShiftMap φ hφ ψ hψ f := by
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  obtain ⟨a, w, rfl⟩ := exists_insShift_eq hk₀ φ hφ y
  exact (h a w).trans (repShiftMap_insShift f a w).symm

/-! ### Shift maps on stable classes -/

namespace StableClasses

/-- **The shift map** `ω₀ᴳ(S^U ∧ K; S^V ∧ X) → ω₀ᴳ(S^{U'} ∧ K; S^{V'} ∧ X)` of isomorphisms
`A ⊕ U ≅ U'` and `A ⊕ V ≅ V'`: suspension with `S^A`. -/
def shift (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (A × V) ≃ₗ[ℝ] V') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p) :
    StableClasses (suspBase U hk₀) (suspBase V hx₀) →+
      StableClasses (suspBase U' hk₀) (suspBase V' hx₀) :=
  (mapHom (sphereSumInv hk₀ φ hφ) (sphereSumMap hx₀ ψ hψ)).comp
    (AddMonoidHom.mk' (suspend A) (suspend_add A))

variable (φ hφ ψ hψ) in
theorem shift_apply (z : StableClasses (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ z : StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) =
      StableClasses.map (sphereSumInv hk₀ φ hφ) (sphereSumMap hx₀ ψ hψ) (suspend A z) := rfl

theorem bijective_shift [SMulCommClass G ℝ A] : Function.Bijective (shift φ hφ ψ hψ :
    StableClasses (suspBase U hk₀) (suspBase V hx₀) →
      StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) :=
  (bijective_map (sphereSumInv hk₀ φ hφ) (sphereSumMap hx₀ ψ hψ) (sphereSumMap hk₀ φ hφ)
    (sphereSumInv hx₀ ψ hψ) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
    (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)).comp (bijective_suspend A)

theorem shift_stableClass {M : ComplexModule G}
    (f : PointedEquivariantMap G (RepSuspension G M.Space (suspBase U hk₀))
      (RepSuspension G M.Space (suspBase V hx₀)) Smash.base Smash.base) :
    (shift φ hφ ψ hψ (stableClass (.mk f)) : StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) =
      stableClass (.mk (repShiftMap φ hφ ψ hψ f)) := by
  rw [shift_apply, suspend_stableClass]
  exact map_stableClass _ _ _

/-- **Composites of shift maps are shift maps.** -/
theorem shift_shift [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V']
    {φ' : (B × U') ≃ₗ[ℝ] U''} {hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p}
    {ψ' : (B × V') ≃ₗ[ℝ] V''} {hψ' : ∀ (g : G) p, ψ' (g • p) = g • ψ' p}
    (φ'' : (E × U) ≃ₗ[ℝ] U'') (hφ'' : ∀ (g : G) p, φ'' (g • p) = g • φ'' p)
    (ψ'' : (E × V) ≃ₗ[ℝ] V'') (hψ'' : ∀ (g : G) p, ψ'' (g • p) = g • ψ'' p)
    (h : ∀ e, ∃ b a, (∀ u, φ'' (e, u) = φ' (b, φ (a, u))) ∧ ∀ v, ψ'' (e, v) = ψ' (b, ψ (a, v)))
    (z : StableClasses (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ' hφ' ψ' hψ' (shift φ hφ ψ hψ z :
      StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) :
        StableClasses (suspBase U'' hk₀) (suspBase V'' hx₀)) = shift φ'' hφ'' ψ'' hψ'' z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (shift_stableClass f)).trans ((shift_stableClass _).trans
    (Eq.trans ?_ (shift_stableClass f).symm))
  refine congrArg (fun f ↦ stableClass (.mk f)) (eq_repShiftMap f fun e w ↦ ?_)
  obtain ⟨b, a, h1, h2⟩ := h e
  rw [← insShift_insShift hk₀ φ hφ φ' hφ' φ'' hφ'' h1,
    ← insShift_insShift hx₀ ψ hψ ψ' hψ' ψ'' hψ'' h2, repShiftMap_insShift, repShiftMap_insShift]

/-- **The shift map depends on `A` only up to isomorphism.** -/
theorem shift_congr (φ' : (B × U) ≃ₗ[ℝ] U') (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (ψ' : (B × V) ≃ₗ[ℝ] V') (hψ' : ∀ (g : G) p, ψ' (g • p) = g • ψ' p)
    (h : ∀ b, ∃ a, (∀ u, φ' (b, u) = φ (a, u)) ∧ ∀ v, ψ' (b, v) = ψ (a, v))
    (z : StableClasses (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ z : StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) =
      shift φ' hφ' ψ' hψ' z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (shift_stableClass f).trans (Eq.trans ?_ (shift_stableClass f).symm)
  refine congrArg (fun f ↦ stableClass (.mk f)) (eq_repShiftMap f fun b w ↦ ?_)
  obtain ⟨a, h1, h2⟩ := h b
  rw [insShift_congr hk₀ φ hφ φ' hφ' h1, insShift_congr hx₀ ψ hψ ψ' hψ' h2, repShiftMap_insShift]

/-- **Isomorphisms which induce homotopic maps of spheres have the same shift map.** -/
theorem shift_eq_of_homotopic (φ' : (A × U) ≃ₗ[ℝ] U') (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (ψ' : (A × V) ≃ₗ[ℝ] V') (hψ' : ∀ (g : G) p, ψ' (g • p) = g • ψ' p)
    (h : PointedEquivariantHomotopic (sphereSumInv hk₀ φ hφ) (sphereSumInv hk₀ φ' hφ'))
    (h' : PointedEquivariantHomotopic (sphereSumMap hx₀ ψ hψ) (sphereSumMap hx₀ ψ' hψ'))
    (z : StableClasses (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ z : StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) =
      shift φ' hφ' ψ' hψ' z :=
  map_congr h h' _

variable {K' X' : Type*} [TopologicalSpace K'] [MulAction G K'] {k₀' : K'}
  {hk₀' : ∀ g : G, g • k₀' = k₀'} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'}

variable (φ hφ ψ hψ) in
/-- **Naturality of the shift maps.** -/
theorem shift_map (α : PointedEquivariantMap G K' K k₀' k₀)
    (β : PointedEquivariantMap G X X' x₀ x₀')
    (z : StableClasses (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ (StableClasses.map (repSmashMap hk₀' hk₀ U α) (repSmashMap hx₀ hx₀' V β) z :
      StableClasses (suspBase U hk₀') (suspBase V hx₀')) :
        StableClasses (suspBase U' hk₀') (suspBase V' hx₀')) =
      StableClasses.map (repSmashMap hk₀' hk₀ U' α) (repSmashMap hx₀ hx₀' V' β)
        (shift φ hφ ψ hψ z : StableClasses (suspBase U' hk₀) (suspBase V' hx₀)) := by
  rw [shift_apply, shift_apply, suspend_map]
  refine (map_map _ _ _ _ _).trans (Eq.trans ?_ (map_map _ _ _ _ _).symm)
  rw [← sphereSumInv_naturality, sphereSumMap_naturality]

variable (φ hφ ψ hψ) in
/-- **The shift maps are compatible with the homeomorphisms** `S^V ∧ S^E ∧ X ≅ S^N ∧ X` of
isomorphisms `V ⊕ E ≅ N`. -/
theorem map_sphereSumMap_shift [FiniteDimensional ℝ V'] {μ : (V × E) ≃ₗ[ℝ] N}
    {hμ : ∀ (g : G) p, μ (g • p) = g • μ p} [FiniteDimensional ℝ N] {μ' : (V' × E) ≃ₗ[ℝ] N'}
    {hμ' : ∀ (g : G) p, μ' (g • p) = g • μ' p} (χ : (A × N) ≃ₗ[ℝ] N')
    (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (h : ∀ a v e, χ (a, μ (v, e)) = μ' (ψ (a, v), e))
    (z : StableClasses (suspBase U hk₀) (suspBase V (suspBase E hx₀))) :
    (StableClasses.map (.id G Smash.base) (sphereSumMap hx₀ μ' hμ')
      (shift φ hφ ψ hψ z : StableClasses (suspBase U' hk₀) (suspBase V' (suspBase E hx₀))) :
        StableClasses (suspBase U' hk₀) (suspBase N' hx₀)) =
      shift φ hφ χ hχ (StableClasses.map (.id G Smash.base) (sphereSumMap hx₀ μ hμ) z :
        StableClasses (suspBase U hk₀) (suspBase N hx₀)) := by
  rw [shift_apply, shift_apply, suspend_map, repSmashMap_id]
  refine (map_map _ _ _ _ _).trans (Eq.trans ?_ (map_map _ _ _ _ _).symm)
  refine congrArg (fun k ↦ StableClasses.map (sphereSumInv hk₀ φ hφ) k _) ?_
  refine Smash.map_ext fun a w ↦ ?_
  induction w using smash₂_induction with
  | h v e x =>
    refine (congrArg (sphereSumMap hx₀ μ' hμ').1
      (sphereSumHomeomorph_mk (suspBase E hx₀) ψ a v (Smash.mk e x))).trans ?_
    refine (sphereSumHomeomorph_mk hx₀ μ' _ e x).trans ?_
    refine Eq.trans ?_ (congrArg (fun y ↦ (sphereSumMap hx₀ χ hχ).1 (Smash.mk a y))
      (sphereSumHomeomorph_mk hx₀ μ v e x)).symm
    refine Eq.trans ?_ (sphereSumHomeomorph_mk hx₀ χ a _ x).symm
    refine congrArg (Smash.mk · x) ?_
    cases a with
    | infty => rfl
    | coe a =>
      cases v with
      | infty => rfl
      | coe v =>
        cases e with
        | infty => rfl
        | coe e => exact congrArg OnePoint.some (h a v e).symm

end StableClasses

end Rep

end TopComb
