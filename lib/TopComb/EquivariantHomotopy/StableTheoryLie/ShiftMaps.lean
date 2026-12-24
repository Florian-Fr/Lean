module

public import TopComb.EquivariantHomotopy.StableTheories.ShiftMaps
public import TopComb.EquivariantHomotopy.AdmissibleStable.SuspensionMaps

/-!
# Shift maps for the stable groups over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. For equivariant isomorphisms `φ : A ⊕ U ≅ U'` and
`ψ : A ⊕ V ≅ V'` of real representations the suspension with `S^A` gives the shift map

`ω₀ᴳ(S^U ∧ K; S^V ∧ X) → ω₀ᴳ(S^{U'} ∧ K; S^{V'} ∧ X)`

of the groups over `𝒜` (`TopComb.StableClassesOver.shift`). It is bijective if `A` belongs to the
class (`TopComb.StableClassesOver.bijective_shift`). The shift maps are used for the definition of
the groups `ω_aᴳ(K; X)` for virtual representations `a = U - V`; see T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 144. On representatives they are the maps `TopComb.repShiftMap`, so
that the relations between them follow from the relations for `TopComb.insShift`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G]

namespace AdmissibleReps

/-- The condition for real representations is closed under direct sums. -/
theorem MemReal.prod {𝒜 : AdmissibleReps G} {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B] [DistribMulAction G B] :
    MemReal 𝒜 A → MemReal 𝒜 B → MemReal 𝒜 (A × B) := by
  rintro ⟨C, hC, k, hk⟩ ⟨D, hD, l, hl⟩
  exact ⟨C.prod D, prod_mem hC hD, (LinearEquiv.prodProdProdComm ℝ A B A B).trans (k.prodCongr l),
    fun g p ↦ Prod.ext (hk g (p.1.1, p.2.1)) (hl g (p.1.2, p.2.2))⟩

end AdmissibleReps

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

variable {hk₀ hx₀} {φ : (A × U) ≃ₗ[ℝ] U'} {hφ : ∀ (g : G) p, φ (g • p) = g • φ p}
  {ψ : (A × V) ≃ₗ[ℝ] V'} {hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p}
  {𝒜 : AdmissibleReps G}

namespace StableClassesOver

/-- **The shift map** `ω₀ᴳ(S^U ∧ K; S^V ∧ X) → ω₀ᴳ(S^{U'} ∧ K; S^{V'} ∧ X)` of isomorphisms
`A ⊕ U ≅ U'` and `A ⊕ V ≅ V'`: suspension with `S^A`. -/
def shift (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (A × V) ≃ₗ[ℝ] V') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p) :
    StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀) →+
      StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀) :=
  (mapHom (sphereSumInv hk₀ φ hφ) (sphereSumMap hx₀ ψ hψ)).comp (suspendHom A)

variable (φ hφ ψ hψ) in
theorem shift_apply (z : StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ z : StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) =
      StableClassesOver.mapHom (sphereSumInv hk₀ φ hφ) (sphereSumMap hx₀ ψ hψ)
          (suspendHom A z) := rfl

/-- Shift maps of representations `A` for which `A ⊕ A` belongs to the class are bijective. -/
theorem bijective_shift (hA : AdmissibleReps.MemReal 𝒜 A) : Function.Bijective (shift φ hφ ψ hψ :
    StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀) →
      StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) :=
  (homeoEquiv (sphereSumInv hk₀ φ hφ) (sphereSumMap hx₀ ψ hψ) (sphereSumMap hk₀ φ hφ)
    (sphereSumInv hx₀ ψ hψ) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
    (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)).bijective.comp
      (bijective_suspendHom hA)

theorem shift_stableClassOver {W : ComplexRep G} (hW : W ∈ 𝒜)
    (f : PointedEquivariantMap G (RepSuspension G W (suspBase U hk₀))
      (RepSuspension G W (suspBase V hx₀)) Smash.base Smash.base) :
    (shift φ hφ ψ hψ (stableClassOver hW (.mk f)) :
      StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) =
        stableClassOver hW (.mk (repShiftMap φ hφ ψ hψ f)) := by
  rw [shift_apply, suspendHom_stableClassOver, mapHom_stableClassOver]
  rfl

/-- **Composites of shift maps are shift maps.** -/
theorem shift_shift [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V']
    {φ' : (B × U') ≃ₗ[ℝ] U''} {hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p}
    {ψ' : (B × V') ≃ₗ[ℝ] V''} {hψ' : ∀ (g : G) p, ψ' (g • p) = g • ψ' p}
    (φ'' : (E × U) ≃ₗ[ℝ] U'') (hφ'' : ∀ (g : G) p, φ'' (g • p) = g • φ'' p)
    (ψ'' : (E × V) ≃ₗ[ℝ] V'') (hψ'' : ∀ (g : G) p, ψ'' (g • p) = g • ψ'' p)
    (h : ∀ e, ∃ b a, (∀ u, φ'' (e, u) = φ' (b, φ (a, u))) ∧ ∀ v, ψ'' (e, v) = ψ' (b, ψ (a, v)))
    (z : StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ' hφ' ψ' hψ' (shift φ hφ ψ hψ z :
      StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) :
        StableClassesOver 𝒜 (suspBase U'' hk₀) (suspBase V'' hx₀)) = shift φ'' hφ'' ψ'' hψ'' z := by
  induction z using stableClassOver_induction with | _ W hW c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (shift_stableClassOver hW f)).trans ((shift_stableClassOver hW _).trans
    (Eq.trans ?_ (shift_stableClassOver hW f).symm))
  refine congrArg (fun f ↦ stableClassOver hW (.mk f)) (eq_repShiftMap f fun e w ↦ ?_)
  obtain ⟨b, a, h1, h2⟩ := h e
  rw [← insShift_insShift hk₀ φ hφ φ' hφ' φ'' hφ'' h1,
    ← insShift_insShift hx₀ ψ hψ ψ' hψ' ψ'' hψ'' h2, repShiftMap_insShift, repShiftMap_insShift]

/-- **The shift map depends on `A` only up to isomorphism.** -/
theorem shift_congr (φ' : (B × U) ≃ₗ[ℝ] U') (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (ψ' : (B × V) ≃ₗ[ℝ] V') (hψ' : ∀ (g : G) p, ψ' (g • p) = g • ψ' p)
    (h : ∀ b, ∃ a, (∀ u, φ' (b, u) = φ (a, u)) ∧ ∀ v, ψ' (b, v) = ψ (a, v))
    (z : StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ z : StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) =
      shift φ' hφ' ψ' hψ' z := by
  induction z using stableClassOver_induction with | _ W hW c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (shift_stableClassOver hW f).trans (Eq.trans ?_ (shift_stableClassOver hW f).symm)
  refine congrArg (fun f ↦ stableClassOver hW (.mk f)) (eq_repShiftMap f fun b w ↦ ?_)
  obtain ⟨a, h1, h2⟩ := h b
  rw [insShift_congr hk₀ φ hφ φ' hφ' h1, insShift_congr hx₀ ψ hψ ψ' hψ' h2, repShiftMap_insShift]

/-- **Isomorphisms which induce homotopic maps of spheres have the same shift map.** -/
theorem shift_eq_of_homotopic (φ' : (A × U) ≃ₗ[ℝ] U') (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (ψ' : (A × V) ≃ₗ[ℝ] V') (hψ' : ∀ (g : G) p, ψ' (g • p) = g • ψ' p)
    (h : PointedEquivariantHomotopic (sphereSumInv hk₀ φ hφ) (sphereSumInv hk₀ φ' hφ'))
    (h' : PointedEquivariantHomotopic (sphereSumMap hx₀ ψ hψ) (sphereSumMap hx₀ ψ' hψ'))
    (z : StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ z : StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) =
      shift φ' hφ' ψ' hψ' z :=
  DFunLike.congr_fun (mapHom_congr h h') _

variable {K' X' : Type*} [TopologicalSpace K'] [MulAction G K'] {k₀' : K'}
  {hk₀' : ∀ g : G, g • k₀' = k₀'} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'}

variable (φ hφ ψ hψ) in
/-- **Naturality of the shift maps.** -/
theorem shift_mapHom (α : PointedEquivariantMap G K' K k₀' k₀)
    (β : PointedEquivariantMap G X X' x₀ x₀')
    (z : StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V hx₀)) :
    (shift φ hφ ψ hψ (StableClassesOver.mapHom (repSmashMap hk₀' hk₀ U α)
        (repSmashMap hx₀ hx₀' V β) z :
      StableClassesOver 𝒜 (suspBase U hk₀') (suspBase V hx₀')) :
        StableClassesOver 𝒜 (suspBase U' hk₀') (suspBase V' hx₀')) =
      StableClassesOver.mapHom (repSmashMap hk₀' hk₀ U' α) (repSmashMap hx₀ hx₀' V' β)
        (shift φ hφ ψ hψ z : StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' hx₀)) := by
  rw [shift_apply, shift_apply, suspendHom_mapHom]
  refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
  rw [← sphereSumInv_naturality, sphereSumMap_naturality]

variable (φ hφ ψ hψ) in
/-- **The shift maps are compatible with the homeomorphisms** `S^V ∧ S^E ∧ X ≅ S^N ∧ X` of
isomorphisms `V ⊕ E ≅ N`. -/
theorem mapHom_sphereSumMap_shift [FiniteDimensional ℝ V'] {μ : (V × E) ≃ₗ[ℝ] N}
    {hμ : ∀ (g : G) p, μ (g • p) = g • μ p} [FiniteDimensional ℝ N] {μ' : (V' × E) ≃ₗ[ℝ] N'}
    {hμ' : ∀ (g : G) p, μ' (g • p) = g • μ' p} (χ : (A × N) ≃ₗ[ℝ] N')
    (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (h : ∀ a v e, χ (a, μ (v, e)) = μ' (ψ (a, v), e))
    (z : StableClassesOver 𝒜 (suspBase U hk₀) (suspBase V (suspBase E hx₀))) :
    (StableClassesOver.mapHom (.id G Smash.base) (sphereSumMap hx₀ μ' hμ')
      (shift φ hφ ψ hψ z : StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase V' (suspBase E hx₀))) :
        StableClassesOver 𝒜 (suspBase U' hk₀) (suspBase N' hx₀)) =
      shift φ hφ χ hχ (StableClassesOver.mapHom (.id G Smash.base) (sphereSumMap hx₀ μ hμ) z :
        StableClassesOver 𝒜 (suspBase U hk₀) (suspBase N hx₀)) := by
  rw [shift_apply, shift_apply, suspendHom_mapHom, repSmashMap_id]
  refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
  refine congrArg (fun k ↦ StableClassesOver.mapHom (sphereSumInv hk₀ φ hφ) k _) ?_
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

end StableClassesOver

end Rep

end TopComb
