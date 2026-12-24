module

public import TopComb.AlexanderSpanier.BorelTautness

/-!
# Relative Alexander–Spanier cohomology and tautness for pairs

* `AlexanderSpanier.RelCohomology R i M n`: the Alexander–Spanier cohomology `H̄ⁿ(X, A; M)` of a
  pair, given by a continuous map `i : A → X`; the cochains are the functions on `X^{n+1}` whose
  pullback to `A` vanishes near the diagonal of `A`;
* `AlexanderSpanier.relMap`: the map `H̄ⁿ(X, V; M) → H̄ⁿ(X, A; M)` for `A ⊆ V ⊆ X`;
* `AlexanderSpanier.IsRelTaut`, `AlexanderSpanier.IsTaut.isRelTaut`: if the
  invariant subset `A` of the `G`-space `X` is taut with respect to equivariant
  Alexander–Spanier cohomology, then the canonical map
  `colim_V H_Gⁿ(X, V; M) → H_Gⁿ(X, A; M)` over the open invariant neighbourhoods `V` of `A` is
  bijective. This is the form of the definition in T. tom Dieck, *Transformation Groups*, III.(3.5).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction Filter

namespace TopComb.AlexanderSpanier

section Pairs

variable {A V X : Type*} [TopologicalSpace A] [TopologicalSpace V] [TopologicalSpace X]
  {M : Type*} [AddCommGroup M]

/-- The pullback of a function to `A` vanishes near the diagonal of `A`. -/
def VanishesNear (i : A → X) {n : ℕ} (φ : (Fin n → X) → M) : Prop :=
  ∀ a, pull i φ =ᶠ[𝓝 fun _ => a] 0

omit [TopologicalSpace X] in
theorem VanishesNear.add {i : A → X} {n : ℕ} {φ ψ : (Fin n → X) → M} (hφ : VanishesNear i φ)
    (hψ : VanishesNear i ψ) : VanishesNear i (φ + ψ) := fun a => by
  filter_upwards [hφ a, hψ a] with v h₁ h₂
  rw [pull_add, Pi.add_apply, h₁, h₂]
  exact add_zero _

omit [TopologicalSpace X] in
theorem VanishesNear.coboundary {i : A → X} {n : ℕ} {φ : (Fin n → X) → M}
    (hφ : VanishesNear i φ) : VanishesNear i (coboundary φ) := fun a => by
  rw [← coboundary_pull]
  have := coboundary_eventuallyEq (hφ a)
  rwa [coboundary_zero] at this

variable (R : Type*) [CommRing R] [Module R M] (i : C(A, X))

variable (M) in
/-- The cocycles of `X` that vanish near the diagonal of `A`. -/
def relCocycles (n : ℕ) : Submodule R ((Fin (n + 1) → X) → M) where
  carrier := {φ | IsCocycle φ ∧ VanishesNear i φ}
  add_mem' h h' := ⟨(cocycles X M R n).add_mem h.1 h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨(cocycles X M R n).zero_mem, fun _ => EventuallyEq.rfl⟩
  smul_mem' r φ h := ⟨(cocycles X M R n).smul_mem r h.1, fun a => by
    filter_upwards [h.2 a] with v hv
    change r • pull i φ v = 0
    rw [hv]
    exact smul_zero r⟩

/-- The relative coboundaries: functions that agree near the diagonal with `δψ`, where `ψ` vanishes
near the diagonal of `A`. -/
def IsRelCoboundary {n : ℕ} (φ : (Fin (n + 1) → X) → M) : Prop :=
  ∃ ψ : (Fin n → X) → M, (n = 0 → ψ = 0) ∧ (∀ x, φ =ᶠ[𝓝 fun _ => x] coboundary ψ) ∧
    VanishesNear i ψ

variable (M) in
/-- The module of the relative coboundaries. -/
def relCoboundaries (n : ℕ) : Submodule R ((Fin (n + 1) → X) → M) where
  carrier := {φ | IsRelCoboundary i φ}
  add_mem' := by
    rintro φ φ' ⟨ψ, h₀, h, hA⟩ ⟨ψ', h₀', h', hA'⟩
    refine ⟨ψ + ψ', fun hn => by rw [h₀ hn, h₀' hn, add_zero], fun x => ?_, hA.add hA'⟩
    rw [coboundary_add]
    exact (h x).add (h' x)
  zero_mem' := ⟨0, fun _ => rfl, fun _ => by rw [coboundary_zero], fun _ => EventuallyEq.rfl⟩
  smul_mem' := by
    rintro r φ ⟨ψ, h₀, h, hA⟩
    refine ⟨r • ψ, fun hn => by rw [h₀ hn, smul_zero], fun x => ?_, fun a => ?_⟩
    · rw [coboundary_smul]
      exact (h x).const_smul r
    · filter_upwards [hA a] with v hv
      change r • pull i ψ v = 0
      rw [hv]
      exact smul_zero r

variable (M) in
/-- **Relative Alexander–Spanier cohomology** `H̄ⁿ(X, A; M)` of a map `i : A → X`: the cohomology of
the complex of the cochains of `X` whose restriction to `A` is zero. -/
def RelCohomology (n : ℕ) : Type _ :=
  relCocycles M R i n ⧸ (relCoboundaries M R i n).comap (relCocycles M R i n).subtype

instance (n : ℕ) : AddCommGroup (RelCohomology M R i n) :=
  inferInstanceAs (AddCommGroup
    (relCocycles M R i n ⧸ (relCoboundaries M R i n).comap (relCocycles M R i n).subtype))

instance (n : ℕ) : Module R (RelCohomology M R i n) :=
  inferInstanceAs (Module R
    (relCocycles M R i n ⧸ (relCoboundaries M R i n).comap (relCocycles M R i n).subtype))

variable {i} {n : ℕ}

/-- The class of a relative cocycle. -/
def relCls (φ : (Fin (n + 1) → X) → M) (h : IsCocycle φ) (hA : VanishesNear i φ) :
    RelCohomology M R i n := Submodule.Quotient.mk ⟨φ, h, hA⟩

theorem exists_relCls (c : RelCohomology M R i n) :
    ∃ (φ : (Fin (n + 1) → X) → M) (h : IsCocycle φ) (hA : VanishesNear i φ),
      relCls R φ h hA = c := by
  obtain ⟨⟨φ, h, hA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨φ, h, hA, rfl⟩

theorem relCls_eq_iff {φ ψ : (Fin (n + 1) → X) → M} {hφ hφ'} {hψ hψ'} :
    relCls (i := i) R φ hφ hφ' = relCls R ψ hψ hψ' ↔ IsRelCoboundary i (φ - ψ) :=
  Submodule.Quotient.eq _

theorem relCls_eq_zero_iff {φ : (Fin (n + 1) → X) → M} {hφ hφ'} :
    relCls (i := i) R φ hφ hφ' = 0 ↔ IsRelCoboundary i φ :=
  Submodule.Quotient.mk_eq_zero _

theorem VanishesNear.comp {i : C(A, X)} {j : C(V, X)} {k : C(A, V)} (e : j.comp k = i)
    {φ : (Fin n → X) → M} (h : VanishesNear j φ) : VanishesNear i φ := fun a => by
  subst e
  exact (tendsto_comp_diagonal k.continuous a).eventually (h (k a))

/-- The map `H̄ⁿ(X, V; M) → H̄ⁿ(X, A; M)` for maps `A → V → X` with composite `i`. -/
def relMap {i : C(A, X)} {j : C(V, X)} {k : C(A, V)} (e : j.comp k = i) :
    RelCohomology M R j n →ₗ[R] RelCohomology M R i n :=
  Submodule.mapQ _ _
    { toFun := fun φ => ⟨φ.1, φ.2.1, φ.2.2.comp e⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun φ (h : IsRelCoboundary j φ.1) =>
      (⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.comp e⟩ :
        IsRelCoboundary i φ.1)

@[simp] theorem relMap_relCls {i : C(A, X)} {j : C(V, X)} {k : C(A, V)} (e : j.comp k = i)
    (φ : (Fin (n + 1) → X) → M) (h h') :
    relMap R e (relCls R φ h h') = relCls R φ h (h'.comp e) := rfl

end Pairs

section Borel

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {M : Type*} [AddCommGroup M]
  (R : Type*) [CommRing R] [Module R M] {A : SubMulAction G X}

variable (M) in
/-- Equivariant Alexander–Spanier cohomology `H_Gⁿ(X, A; M)` of a pair. -/
abbrev RelBorelCohomology (A : SubMulAction G X) (n : ℕ) : Type _ :=
  RelCohomology M R (borelInduced (coeIncl A)) n

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem borelInduced_coeIncl_comp {A V : SubMulAction G X} (h : A ≤ V) :
    (borelInduced (coeIncl V)).comp (borelInduced (subsetIncl h)) = borelInduced (coeIncl A) :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem borelInduced_subsetIncl_comp {A V W : SubMulAction G X} (h : A ≤ V) (h' : V ≤ W) :
    (borelInduced (subsetIncl h')).comp (borelInduced (subsetIncl h)) =
      borelInduced (subsetIncl (h.trans h')) :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

/-- The map `H_Gⁿ(X, V; M) → H_Gⁿ(X, A; M)` for invariant subsets `A ⊆ V`. -/
abbrev relBorelMap {A V : SubMulAction G X} (h : A ≤ V) {n : ℕ} :
    RelBorelCohomology M R V n →ₗ[R] RelBorelCohomology M R A n :=
  relMap R (borelInduced_coeIncl_comp h)

theorem isOpenEmbedding_borelInduced {V : SubMulAction G X} (hV : IsOpen (V : Set X)) :
    IsOpenEmbedding (borelInduced (coeIncl V)) :=
  JoinStages.isOpenEmbedding_onOrbits _ _ (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal)

/-- **Tautness for pairs, surjectivity** (T. tom Dieck, *Transformation Groups*, III.(3.5)): if `A`
is taut, then every class of `H_Gⁿ(X, A; M)` comes from `H_Gⁿ(X, V; M)` for some open invariant
neighbourhood `V` of `A`. -/
theorem IsTaut.exists_relative (hA : IsTaut M R A) {n : ℕ} (c : RelBorelCohomology M R A n) :
    ∃ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) ∧
      ∃ d : RelBorelCohomology M R V n, relBorelMap R hAV d = c := by
  obtain ⟨φ, hφ, hφA, rfl⟩ := exists_relCls R c
  -- `φ` is a coboundary on some neighbourhood `V`
  have h₁ : borelMap R (subsetIncl (le_top : A ≤ ⊤))
      (borelMap R (coeIncl (⊤ : SubMulAction G X)) (cls R φ hφ)) = 0 := by
    rw [borelMap_borelMap]
    exact (cls_eq_zero_iff R).2 (isCoboundary_of_eventuallyEq_zero hφA)
  obtain ⟨V, hAV, hVT, hV, h₂⟩ := hA.2 ⊤ le_top isOpen_univ n _ h₁
  rw [borelMap_borelMap] at h₂
  obtain ⟨ψ, hψ₀, hψ⟩ := (cls_eq_zero_iff R).1 h₂
  change ∀ x, pull (borelInduced (coeIncl V)) φ =ᶠ[𝓝 fun _ => x] coboundary ψ at hψ
  cases n with
  | zero =>
    have hφV : VanishesNear (borelInduced (coeIncl V)) φ := fun x => by
      have := hψ x
      rwa [hψ₀ rfl, coboundary_zero] at this
    exact ⟨V, hAV, hV, relCls R φ hφ hφV, relMap_relCls R _ φ hφ hφV⟩
  | succ n =>
    -- the restriction of `ψ` to `A` is a cocycle, which extends to a neighbourhood `V'`
    let i := borelInduced (subsetIncl hAV)
    have hiA : ∀ x, coboundary (pull i ψ) =ᶠ[𝓝 fun _ => x] 0 := fun x => by
      have h₃ := (tendsto_comp_diagonal i.continuous x).eventually (hψ (i x))
      have e : pull i (pull (borelInduced (coeIncl V)) φ) = pull (borelInduced (coeIncl A)) φ := by
        rw [pull_pull, ← ContinuousMap.coe_comp, borelInduced_coeIncl_comp]
      filter_upwards [h₃, hφA x] with v h₄ h₅
      rw [coboundary_pull, pull_apply, ← h₄]
      exact (congrFun e v).trans h₅
    obtain ⟨V', hAV', hV', z, hz⟩ := hA.1 n (cls R (pull i ψ) hiA)
    obtain ⟨ζ, hζ, rfl⟩ := exists_cls R z
    obtain ⟨η, -, hη⟩ := (cls_eq_cls_iff R).1 hz
    let W : SubMulAction G X := V ⊓ V'
    have hAW : A ≤ W := le_inf hAV hAV'
    have hW : IsOpen (W : Set X) := hV.inter hV'
    let a := borelInduced (coeIncl A)
    have ha : Injective a :=
      (JoinStages.isEmbedding_onOrbits _ _
        (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).injective
    -- the corrected function
    let ψ' : (Fin (n + 1) → BorelSpace G X) → M :=
      extendZero (borelInduced (coeIncl V)) ψ - extendZero (borelInduced (coeIncl V')) ζ +
        coboundary (extendZero a η)
    have e₁ : pull (borelInduced (coeIncl V)) (extendZero (borelInduced (coeIncl V)) ψ) = ψ :=
      pull_extendZero (isOpenEmbedding_borelInduced hV).injective ψ
    have e₂ : pull (borelInduced (coeIncl V')) (extendZero (borelInduced (coeIncl V')) ζ) = ζ :=
      pull_extendZero (isOpenEmbedding_borelInduced hV').injective ζ
    have hψ'A : VanishesNear a ψ' := fun x => by
      have e₃ : pull a ψ' = pull i ψ - pull (borelInduced (subsetIncl hAV')) ζ +
          coboundary η := by
        have hi := (borelInduced_coeIncl_comp hAV).symm
        have hi' := (borelInduced_coeIncl_comp hAV').symm
        have f₁ : pull a (extendZero (borelInduced (coeIncl V)) ψ) = pull i ψ := by
          change pull (borelInduced (coeIncl A)) _ = _
          rw [hi, ContinuousMap.coe_comp, ← pull_pull, e₁]
        have f₂ : pull a (extendZero (borelInduced (coeIncl V')) ζ) =
            pull (borelInduced (subsetIncl hAV')) ζ := by
          change pull (borelInduced (coeIncl A)) _ = _
          rw [hi', ContinuousMap.coe_comp, ← pull_pull, e₂]
        rw [pull_add, pull_sub, f₁, f₂, ← coboundary_pull, pull_extendZero ha]
      rw [e₃]
      filter_upwards [hη x] with v hv
      rw [Pi.add_apply, ← hv, Pi.sub_apply, Pi.sub_apply]
      simp
    have hcW : VanishesNear (borelInduced (coeIncl W)) (φ - coboundary ψ') := fun x => by
      let p := borelInduced (subsetIncl (inf_le_left : W ≤ V))
      let p' := borelInduced (subsetIncl (inf_le_right : W ≤ V'))
      have hp := (borelInduced_coeIncl_comp (inf_le_left : W ≤ V)).symm
      have hp' := (borelInduced_coeIncl_comp (inf_le_right : W ≤ V')).symm
      have g₁ : pull (borelInduced (coeIncl W)) (extendZero (borelInduced (coeIncl V)) ψ) =
          pull p ψ := by
        rw [hp, ContinuousMap.coe_comp, ← pull_pull, e₁]
      have g₂ : pull (borelInduced (coeIncl W)) (extendZero (borelInduced (coeIncl V')) ζ) =
          pull p' ζ := by
        rw [hp', ContinuousMap.coe_comp, ← pull_pull, e₂]
      have g₃ : pull (borelInduced (coeIncl W)) (coboundary ψ') =
          pull p (coboundary ψ) - pull p' (coboundary ζ) := by
        rw [coboundary_add, coboundary_coboundary, add_zero, coboundary_sub, pull_sub,
          ← coboundary_pull, ← coboundary_pull, g₁, g₂, coboundary_pull, coboundary_pull]
      have g₄ : pull (borelInduced (coeIncl W)) φ = pull p (pull (borelInduced (coeIncl V)) φ) := by
        rw [hp, ContinuousMap.coe_comp, ← pull_pull]
      filter_upwards [(tendsto_comp_diagonal p.continuous x).eventually (hψ (p x)),
        (tendsto_comp_diagonal p'.continuous x).eventually (hζ (p' x))] with v h₃ h₄
      rw [pull_sub, g₃, g₄, Pi.sub_apply, Pi.sub_apply, pull_apply p, pull_apply p, pull_apply p',
        h₃, h₄, sub_zero, sub_self]
      rfl
    have hc : IsCocycle (φ - coboundary ψ') := fun x => by
      rw [coboundary_sub, coboundary_coboundary, sub_zero]
      exact hφ x
    refine ⟨W, hAW, hW, relCls R (φ - coboundary ψ') hc hcW, ?_⟩
    rw [relMap_relCls]
    refine (relCls_eq_iff R).2 ⟨-ψ', fun h => absurd h n.succ_ne_zero, fun x => ?_, fun x => ?_⟩
    · rw [coboundary_neg, sub_sub_cancel_left]
    · filter_upwards [hψ'A x] with v hv
      change -pull a ψ' v = 0
      rw [hv]
      exact neg_zero

/-- **Tautness for pairs, injectivity** (T. tom Dieck, *Transformation Groups*, III.(3.5)): if `A`
is taut, then a class of `H_Gⁿ(X, V; M)` that maps to zero in `H_Gⁿ(X, A; M)` maps to zero in
`H_Gⁿ(X, V'; M)` for some smaller open invariant neighbourhood `V'` of `A`. -/
theorem IsTaut.relative_eq_zero (hA : IsTaut M R A) {n : ℕ} {V : SubMulAction G X} (hAV : A ≤ V)
    (hV : IsOpen (V : Set X)) (c : RelBorelCohomology M R V n) (hc : relBorelMap R hAV c = 0) :
    ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
      relBorelMap R hV'V c = 0 := by
  obtain ⟨φ, hφ, hφV, rfl⟩ := exists_relCls R c
  rw [relMap_relCls] at hc
  obtain ⟨ψ, hψ₀, hψ, hψA⟩ := (relCls_eq_zero_iff R).1 hc
  cases n with
  | zero =>
    refine ⟨V, hAV, le_rfl, hV, ?_⟩
    rw [relMap_relCls]
    refine (relCls_eq_zero_iff R).2 ⟨ψ, hψ₀, hψ, fun x => ?_⟩
    rw [hψ₀ rfl]
    exact EventuallyEq.rfl
  | succ n =>
    let j := borelInduced (coeIncl V)
    -- the restriction of `ψ` to `V` is a cocycle
    have hc' : IsCocycle (pull j ψ) := fun x => by
      filter_upwards [(tendsto_comp_diagonal j.continuous x).eventually (hψ (j x)), hφV x]
        with v h₁ h₂
      rw [coboundary_pull, pull_apply, ← h₁]
      exact h₂
    have h₀ : borelMap R (subsetIncl hAV) (cls R (pull j ψ) hc') = 0 := by
      refine (cls_eq_zero_iff R).2 (isCoboundary_of_eventuallyEq_zero fun x => ?_)
      rw [pull_pull, ← ContinuousMap.coe_comp, borelInduced_coeIncl_comp]
      exact hψA x
    obtain ⟨V', hAV', hV'V, hV', h₁⟩ := hA.2 V hAV hV n _ h₀
    obtain ⟨η, -, hη⟩ := (cls_eq_zero_iff R).1 h₁
    refine ⟨V', hAV', hV'V, hV', ?_⟩
    rw [relMap_relCls]
    refine (relCls_eq_zero_iff R).2 ⟨ψ - coboundary (extendZero (borelInduced (coeIncl V')) η),
      fun h => absurd h n.succ_ne_zero, fun x => ?_, fun x => ?_⟩
    · rw [coboundary_sub, coboundary_coboundary, sub_zero]
      exact hψ x
    · have e : pull (borelInduced (coeIncl V')) (extendZero (borelInduced (coeIncl V')) η) = η :=
        pull_extendZero (isOpenEmbedding_borelInduced hV').injective η
      have e' : pull (borelInduced (coeIncl V')) ψ =
          pull (borelInduced (subsetIncl hV'V)) (pull j ψ) := by
        rw [pull_pull, ← ContinuousMap.coe_comp, borelInduced_coeIncl_comp]
      have h₂ : pull (borelInduced (coeIncl V'))
          (ψ - coboundary (extendZero (borelInduced (coeIncl V')) η)) =
            pull (borelInduced (subsetIncl hV'V)) (pull j ψ) - coboundary η := by
        rw [pull_sub, ← coboundary_pull, e, e']
      change pull (borelInduced (coeIncl V')) _ =ᶠ[_] 0
      rw [h₂]
      filter_upwards [hη x] with v hv
      rw [Pi.sub_apply, hv]
      exact sub_self _

variable (M) in
/-- **Tautness for pairs** (T. tom Dieck, *Transformation Groups*, III.(3.5)): the canonical map
`colim_V H_G^*(X, V; M) → H_G^*(X, A; M)` over the open invariant neighbourhoods `V` of `A` is
bijective. Elementwise: every class of `(X, A)` comes from some `(X, V)`, and a class of `(X, V)`
that vanishes on `(X, A)` vanishes on `(X, V')` for some smaller `V'`. -/
def IsRelTaut (A : SubMulAction G X) : Prop :=
  (∀ n (c : RelBorelCohomology M R A n), ∃ (V : SubMulAction G X) (hAV : A ≤ V),
    IsOpen (V : Set X) ∧ ∃ d : RelBorelCohomology M R V n, relBorelMap R hAV d = c) ∧
  ∀ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) →
    ∀ n (c : RelBorelCohomology M R V n), relBorelMap R hAV c = 0 →
      ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
        relBorelMap R hV'V c = 0

/-- Tautness in the absolute form implies tautness for pairs. -/
theorem IsTaut.isRelTaut (hA : IsTaut M R A) : IsRelTaut M R A :=
  ⟨fun _ c => hA.exists_relative R c, fun _ hAV hV _ c hc => hA.relative_eq_zero R hAV hV c hc⟩

end Borel

end TopComb.AlexanderSpanier
