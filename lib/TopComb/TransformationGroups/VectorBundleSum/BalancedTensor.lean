module

public import TopComb.TransformationGroups.VectorBundle.IsotypicSum
public import TopComb.TransformationGroups.VectorBundleSum.RepresentationEmbedding

/-!
# The isotypic decomposition over a field which is not algebraically closed

Let `V` be an irreducible representation of `G` over the field `𝕜`, with endomorphism algebra
`D(V) = Hom_G(V, V)`, and let `W` be a representation of `G`. The space `Hom_G(V, W)` is a right
module over `D(V)`, by composition, and `V` is a left module. Their tensor product over `D(V)` is

`Hom_G(V, W) ⊗_{D(V)} V = (Hom_G(V, W) ⊗ V) / ⟨(f ∘ d) ⊗ v - f ⊗ d v⟩`

(`Representation.BalancedTensor`; Mathlib has tensor products over commutative rings only).

* `Representation.injective_balancedEval`: evaluation `Hom_G(V, W) ⊗_{D(V)} V → W`, `f ⊗ v ↦ f v`,
  is injective.
* `Representation.bijective_balancedSum`: for a compact group `G`, a skeleton `V_j` of its
  irreducible representations over `𝕜 = ℝ, ℂ` and a finite-dimensional continuous representation
  `W`, evaluation is an isomorphism `⨁_j Hom_G(V_j, W) ⊗_{D(V_j)} V_j ≅ W` (T. Bröcker and
  T. tom Dieck, *Representations of Compact Lie Groups*, II (6.9)).
-/

@[expose] public section

noncomputable section

open Function TauCeti
open scoped TensorProduct MonoidAlgebra

namespace Representation

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {V W W' : Type*} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup W'] [Module 𝕜 W']

/-! ### A linear relation between maps from a simple module -/

/-- If `f_i : S → M` are maps from a simple module and `∑ᵢ f_i (v_i) = 0` with `v ≠ 0`, then one of
the maps `f_i` is a combination of the others with coefficients in the endomorphism ring of `S`. -/
theorem exists_eq_sum_comp_of_sum_eq_zero {A S M : Type*} [Ring A] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] [AddCommGroup M] [Module A M] {n : ℕ} (f : Fin (n + 1) → S →ₗ[A] M)
    (v : Fin (n + 1) → S) (hv : v ≠ 0) (h : ∑ i, f i (v i) = 0) :
    ∃ (i : Fin (n + 1)) (c : Fin n → S →ₗ[A] S), ∀ w, f i w = ∑ j, f (i.succAbove j) (c j w) := by
  let F : (Fin (n + 1) → S) →ₗ[A] M := ∑ i, f i ∘ₗ LinearMap.proj i
  have hF : ∀ w, F w = ∑ i, f i (w i) := fun w => by simp [F]
  have hK : LinearMap.ker F ≠ ⊥ := fun h0 => hv (by
    rw [← Submodule.mem_bot A, ← h0, LinearMap.mem_ker, hF, h])
  obtain ⟨T, hT, hTK⟩ := (eq_bot_or_exists_atom_le (LinearMap.ker F)).resolve_left hK
  have hTs : IsSimpleModule A T := isSimpleModule_iff_isAtom.2 hT
  obtain ⟨i, hi⟩ : ∃ i, LinearMap.proj i ∘ₗ T.subtype ≠ (0 : T →ₗ[A] S) := by
    by_contra! h0
    refine hT.1 ((Submodule.eq_bot_iff _).2 fun w hw => funext fun i => ?_)
    exact LinearMap.congr_fun (h0 i) ⟨w, hw⟩
  let e : T ≃ₗ[A] S := .ofBijective _ ((LinearMap.bijective_or_eq_zero _).resolve_right hi)
  have he : ∀ t : T, e t = (t : Fin (n + 1) → S) i := fun _ => rfl
  refine ⟨i, fun j => -(LinearMap.proj (i.succAbove j) ∘ₗ T.subtype ∘ₗ e.symm.toLinearMap),
    fun w => ?_⟩
  have h1 : F (e.symm w) = 0 := hTK (e.symm w).2
  rw [hF, Fin.sum_univ_succAbove _ i, ← he, LinearEquiv.apply_symm_apply, add_eq_zero_iff_eq_neg]
    at h1
  simpa using h1

/-- `exists_eq_sum_comp_of_sum_eq_zero` for an irreducible representation. -/
theorem exists_eq_sum_comp_intertwining {σ : Representation 𝕜 G V} (hσ : σ.IsIrreducible)
    {ρ : Representation 𝕜 G W} {n : ℕ} (f : Fin (n + 1) → IntertwiningMap σ ρ)
    (v : Fin (n + 1) → V) (hv : v ≠ 0) (h : ∑ i, f i (v i) = 0) :
    ∃ (i : Fin (n + 1)) (c : Fin n → IntertwiningMap σ σ),
      ∀ w, f i w = ∑ j, f (i.succAbove j) (c j w) := by
  have : IsSimpleModule 𝕜[G] σ.asModule := (irreducible_iff_isSimpleModule_asModule _).1 hσ
  obtain ⟨i, c, hc⟩ := exists_eq_sum_comp_of_sum_eq_zero (A := 𝕜[G]) (S := σ.asModule)
    (M := ρ.asModule) (fun i => IntertwiningMap.equivLinearMapAsModule σ ρ (f i)) v hv h
  exact ⟨i, fun j => (IntertwiningMap.equivLinearMapAsModule σ σ).symm (c j), hc⟩

/-! ### The tensor product over the endomorphism algebra -/

section Balanced

variable (σ : Representation 𝕜 G V) (ρ : Representation 𝕜 G W)

/-- The relations `(f ∘ d) ⊗ v - f ⊗ d v` for `f ∈ Hom_G(V, W)`, `d ∈ Hom_G(V, V)`, `v ∈ V`. -/
def balancedRelations : Submodule 𝕜 (IntertwiningMap σ ρ ⊗[𝕜] V) :=
  Submodule.span 𝕜 (Set.range fun p : IntertwiningMap σ ρ × IntertwiningMap σ σ × V =>
    p.1.comp p.2.1 ⊗ₜ[𝕜] p.2.2 - p.1 ⊗ₜ[𝕜] p.2.1 p.2.2)

/-- **The tensor product `Hom_G(V, W) ⊗_{D(V)} V`** over the endomorphism algebra
`D(V) = Hom_G(V, V)`: the quotient of `Hom_G(V, W) ⊗ V` by the relations
`(f ∘ d) ⊗ v = f ⊗ d v`. -/
def BalancedTensor : Type _ :=
  (IntertwiningMap σ ρ ⊗[𝕜] V) ⧸ balancedRelations σ ρ

instance : AddCommGroup (BalancedTensor σ ρ) :=
  inferInstanceAs (AddCommGroup ((IntertwiningMap σ ρ ⊗[𝕜] V) ⧸ balancedRelations σ ρ))

instance : Module 𝕜 (BalancedTensor σ ρ) :=
  inferInstanceAs (Module 𝕜 ((IntertwiningMap σ ρ ⊗[𝕜] V) ⧸ balancedRelations σ ρ))

/-- The projection `Hom_G(V, W) ⊗ V → Hom_G(V, W) ⊗_{D(V)} V`. -/
def balancedMk : IntertwiningMap σ ρ ⊗[𝕜] V →ₗ[𝕜] BalancedTensor σ ρ :=
  (balancedRelations σ ρ).mkQ

theorem surjective_balancedMk : Surjective (balancedMk σ ρ) :=
  Submodule.mkQ_surjective _

/-- The defining relation `(f ∘ d) ⊗ v = f ⊗ d v`. -/
theorem balancedMk_comp_tmul (f : IntertwiningMap σ ρ) (d : IntertwiningMap σ σ) (v : V) :
    balancedMk σ ρ (f.comp d ⊗ₜ v) = balancedMk σ ρ (f ⊗ₜ d v) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(f, d, v), rfl⟩)

/-- **The universal property** of `Hom_G(V, W) ⊗_{D(V)} V`: a linear map from `Hom_G(V, W) ⊗ V`
with `β((f ∘ d) ⊗ v) = β(f ⊗ d v)` factors through it. -/
theorem existsUnique_balanced_lift {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (β : IntertwiningMap σ ρ ⊗[𝕜] V →ₗ[𝕜] U)
    (hβ : ∀ f (d : IntertwiningMap σ σ) v, β (f.comp d ⊗ₜ v) = β (f ⊗ₜ d v)) :
    ∃! γ : BalancedTensor σ ρ →ₗ[𝕜] U, γ ∘ₗ balancedMk σ ρ = β := by
  refine ⟨(balancedRelations σ ρ).liftQ β (Submodule.span_le.2 ?_), Submodule.liftQ_mkQ _ _ _,
    fun γ hγ => ?_⟩
  · rintro _ ⟨⟨f, d, v⟩, rfl⟩
    exact LinearMap.mem_ker.2 (by rw [map_sub, hβ, sub_self])
  · refine LinearMap.ext fun t => ?_
    obtain ⟨t, rfl⟩ := surjective_balancedMk σ ρ t
    exact LinearMap.congr_fun hγ t

theorem balancedRelations_le_ker : balancedRelations σ ρ ≤ LinearMap.ker (homEval σ ρ) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨f, d, v⟩, rfl⟩
  refine LinearMap.mem_ker.2 ?_
  rw [map_sub, homEval_tmul, homEval_tmul]
  exact sub_self _

/-- Evaluation `Hom_G(V, W) ⊗_{D(V)} V → W`, `f ⊗ v ↦ f v`. -/
def balancedEval : BalancedTensor σ ρ →ₗ[𝕜] W :=
  (balancedRelations σ ρ).liftQ (homEval σ ρ) (balancedRelations_le_ker σ ρ)

@[simp]
theorem balancedEval_mk (t : IntertwiningMap σ ρ ⊗[𝕜] V) :
    balancedEval σ ρ (balancedMk σ ρ t) = homEval σ ρ t :=
  Submodule.liftQ_apply _ _ _

theorem range_balancedEval :
    LinearMap.range (balancedEval σ ρ) = LinearMap.range (homEval σ ρ) :=
  Submodule.range_liftQ _ _ _

variable {σ}

theorem mem_balancedRelations_of_sum_eq_zero (hσ : σ.IsIrreducible) (n : ℕ) :
    ∀ (f : Fin n → IntertwiningMap σ ρ) (v : Fin n → V), ∑ i, f i (v i) = 0 →
      ∑ i, f i ⊗ₜ[𝕜] v i ∈ balancedRelations σ ρ := by
  induction n with
  | zero => exact fun f v _ => by simp
  | succ n ih =>
    intro f v h
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨i, c, hc⟩ := exists_eq_sum_comp_intertwining hσ f v hv h
    have hfi : f i = ∑ j, (f (i.succAbove j)).comp (c j) :=
      IntertwiningMap.ext (LinearMap.ext fun w => by
        let L : IntertwiningMap σ ρ →ₗ[𝕜] V →ₗ[𝕜] W :=
          ⟨⟨fun f => f.toLinearMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        have h1 : L (∑ j, (f (i.succAbove j)).comp (c j)) w =
            ∑ j, L ((f (i.succAbove j)).comp (c j)) w := by
          rw [map_sum, LinearMap.sum_apply]
        exact (hc w).trans h1.symm)
    have hsum : ∑ i, f i ⊗ₜ[𝕜] v i =
        ∑ j, ((f (i.succAbove j)).comp (c j) ⊗ₜ[𝕜] v i - f (i.succAbove j) ⊗ₜ[𝕜] c j (v i)) +
          ∑ j, f (i.succAbove j) ⊗ₜ[𝕜] (v (i.succAbove j) + c j (v i)) := by
      rw [Fin.sum_univ_succAbove _ i, ← Finset.sum_add_distrib]
      conv_lhs => rw [hfi]
      rw [TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_add]
      abel
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
      Submodule.subset_span ⟨(_, _, _), rfl⟩) (ih _ _ ?_)
    simp only [map_add, Finset.sum_add_distrib]
    rw [← hc, add_comm, ← Fin.sum_univ_succAbove (fun i => f i (v i)) i, h]

/-- **Evaluation is injective**: for an irreducible representation `V`, the map
`Hom_G(V, W) ⊗_{D(V)} V → W`, `f ⊗ v ↦ f v`, is injective. -/
theorem injective_balancedEval (hσ : σ.IsIrreducible) : Injective (balancedEval σ ρ) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := surjective_balancedMk σ ρ t
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  rw [balancedEval_mk, map_sum] at ht
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have h1 := mem_balancedRelations_of_sum_eq_zero ρ hσ s.card
    (fun i => (s.equivFin.symm i).1.1) (fun i => (s.equivFin.symm i).1.2) (by
      rw [s.equivFin.symm.sum_comp (fun p : s => p.1.1 p.1.2),
        Finset.sum_coe_sort s fun p => p.1 p.2]
      exact ht)
  rwa [s.equivFin.symm.sum_comp (fun p : s => p.1.1 ⊗ₜ[𝕜] p.1.2),
    Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[𝕜] p.2] at h1

variable (σ) {ρ}

/-- The map `Hom_G(V, W) ⊗_{D(V)} V → Hom_G(V, W') ⊗_{D(V)} V` defined by an equivariant linear map
`W → W'`. -/
def balancedMap {ρ' : Representation 𝕜 G W'} (T : IntertwiningMap ρ ρ') :
    BalancedTensor σ ρ →ₗ[𝕜] BalancedTensor σ ρ' :=
  Submodule.mapQ _ _ (LinearMap.rTensor V
    (⟨⟨fun f => T.comp f, fun f f' => IntertwiningMap.ext (LinearMap.ext fun v =>
        map_add T (f v) (f' v))⟩,
      fun a f => IntertwiningMap.ext (LinearMap.ext fun v => map_smul T a (f v))⟩ :
        IntertwiningMap σ ρ →ₗ[𝕜] IntertwiningMap σ ρ')) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨f, d, v⟩, rfl⟩
      exact Submodule.subset_span ⟨(T.comp f, d, v), by rw [map_sub]; rfl⟩)

theorem balancedMap_mk {ρ' : Representation 𝕜 G W'} (T : IntertwiningMap ρ ρ')
    (f : IntertwiningMap σ ρ) (v : V) :
    balancedMap σ T (balancedMk σ ρ (f ⊗ₜ v)) = balancedMk σ ρ' (T.comp f ⊗ₜ v) :=
  rfl

/-- Two linear maps on `Hom_G(V, W) ⊗_{D(V)} V` are equal if they agree on the elements
`f ⊗ v`. -/
theorem balanced_hom_ext {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    {a b : BalancedTensor σ ρ →ₗ[𝕜] U}
    (h : ∀ f v, a (balancedMk σ ρ (f ⊗ₜ v)) = b (balancedMk σ ρ (f ⊗ₜ v))) : a = b :=
  Submodule.linearMap_qext _ (TensorProduct.ext' h)

theorem balancedEval_balancedMap {ρ' : Representation 𝕜 G W'} (T : IntertwiningMap ρ ρ')
    (t : BalancedTensor σ ρ) :
    balancedEval σ ρ' (balancedMap σ T t) = T (balancedEval σ ρ t) := by
  have h : balancedEval σ ρ' ∘ₗ balancedMap σ T = T.toLinearMap ∘ₗ balancedEval σ ρ :=
    balanced_hom_ext σ fun _ _ => rfl
  exact LinearMap.congr_fun h t

/-- Isomorphic representations `W ≅ W'` give isomorphic spaces
`Hom_G(V, W) ⊗_{D(V)} V ≅ Hom_G(V, W') ⊗_{D(V)} V`. -/
def balancedCongr {ρ' : Representation 𝕜 G W'} (e : W ≃ₗ[𝕜] W')
    (he : ∀ g w, e (ρ g w) = ρ' g (e w)) : BalancedTensor σ ρ ≃ₗ[𝕜] BalancedTensor σ ρ' :=
  let T : IntertwiningMap ρ ρ' := ⟨e.toLinearMap, fun g => LinearMap.ext (he g)⟩
  let T' : IntertwiningMap ρ' ρ := ⟨e.symm.toLinearMap, fun g => LinearMap.ext fun w => by
    change e.symm (ρ' g w) = ρ g (e.symm w)
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]⟩
  .ofLinearMap (balancedMap σ T) (balancedMap σ T')
    (balanced_hom_ext σ fun f v => congrArg (fun f => balancedMk σ ρ' (f ⊗ₜ v))
      (IntertwiningMap.ext (LinearMap.ext fun w => e.apply_symm_apply (f w))))
    (balanced_hom_ext σ fun f v => congrArg (fun f => balancedMk σ ρ (f ⊗ₜ v))
      (IntertwiningMap.ext (LinearMap.ext fun w => e.symm_apply_apply (f w))))

theorem balancedEval_balancedCongr {ρ' : Representation 𝕜 G W'} (e : W ≃ₗ[𝕜] W')
    (he : ∀ g w, e (ρ g w) = ρ' g (e w)) (t : BalancedTensor σ ρ) :
    balancedEval σ ρ' (balancedCongr σ e he t) = e (balancedEval σ ρ t) :=
  balancedEval_balancedMap σ _ t

variable (ρ)

/-- The representation of `G` on `Hom_G(V, W) ⊗_{D(V)} V`: `g (f ⊗ v) = f ⊗ g v`. -/
def balancedRep : Representation 𝕜 G (BalancedTensor σ ρ) where
  toFun g := Submodule.mapQ _ _ (LinearMap.lTensor _ (σ g)) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨f, d, v⟩, rfl⟩
    refine Submodule.subset_span ⟨(f, d, σ g v), ?_⟩
    beta_reduce
    rw [map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, d.isIntertwining])
  map_one' := balanced_hom_ext σ fun f v => by
    refine congrArg (fun v => balancedMk σ ρ (f ⊗ₜ v)) ?_
    rw [map_one]
    rfl
  map_mul' g h := balanced_hom_ext σ fun f v => by
    refine congrArg (fun v => balancedMk σ ρ (f ⊗ₜ v)) ?_
    rw [map_mul]
    rfl

theorem balancedRep_mk (g : G) (f : IntertwiningMap σ ρ) (v : V) :
    balancedRep σ ρ g (balancedMk σ ρ (f ⊗ₜ v)) = balancedMk σ ρ (f ⊗ₜ σ g v) :=
  rfl

/-- Evaluation is equivariant. -/
theorem balancedEval_balancedRep (g : G) (t : BalancedTensor σ ρ) :
    balancedEval σ ρ (balancedRep σ ρ g t) = ρ g (balancedEval σ ρ t) := by
  have h : balancedEval σ ρ ∘ₗ balancedRep σ ρ g = ρ g ∘ₗ balancedEval σ ρ :=
    balanced_hom_ext σ fun f v => f.isIntertwining _ _ g v
  exact LinearMap.congr_fun h t

end Balanced

/-! ### The isotypic sum -/

section Sum

variable {J : Type*} [DecidableEq J] {S : J → Type*} [∀ j, AddCommGroup (S j)]
  [∀ j, Module 𝕜 (S j)] (σ : ∀ j, Representation 𝕜 G (S j)) (ρ : Representation 𝕜 G W)

/-- The sum of the evaluation maps `⨁_j Hom_G(V_j, W) ⊗_{D(V_j)} V_j → W`. -/
def balancedSum : (Π₀ j, BalancedTensor (σ j) ρ) →ₗ[𝕜] W :=
  DFinsupp.lsum ℕ fun j => balancedEval (σ j) ρ

theorem balancedSum_single (j : J) (t : BalancedTensor (σ j) ρ) :
    balancedSum σ ρ (DFinsupp.single j t) = balancedEval (σ j) ρ t := by
  simp [balancedSum]

/-- The sum of the evaluation maps over a finite set containing the support. -/
theorem balancedSum_eq_sum (a : Π₀ j, BalancedTensor (σ j) ρ) (s : Finset J)
    (hs : ∀ j ∉ s, a j = 0) : balancedSum σ ρ a = ∑ j ∈ s, balancedEval (σ j) ρ (a j) := by
  classical
  have h : a = ∑ j ∈ s, DFinsupp.single j (a j) := by
    ext1 i
    rw [DFinsupp.finsetSum_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => DFinsupp.single_eq_of_ne hj.symm,
        DFinsupp.single_eq_same]
    · rw [hs i hi, Finset.sum_eq_zero fun j hj =>
        DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => balancedSum_single σ ρ j _

/-- The sum of the evaluation maps is equivariant. -/
theorem balancedSum_mapRange (g : G) (a : Π₀ j, BalancedTensor (σ j) ρ) :
    balancedSum σ ρ (DFinsupp.mapRange.linearMap (fun j => balancedRep (σ j) ρ g) a) =
      ρ g (balancedSum σ ρ a) := by
  classical
  have h : ∀ j ∉ a.support, a j = 0 := fun j hj => DFinsupp.notMem_support_iff.1 hj
  rw [balancedSum_eq_sum σ ρ a a.support h, balancedSum_eq_sum σ ρ _ a.support fun j hj => by
    rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply, h j hj, map_zero], map_sum]
  exact Finset.sum_congr rfl fun j _ => balancedEval_balancedRep (σ j) ρ g (a j)

/-- The image of evaluation `Hom_G(V, W) ⊗ V → W` is the isotypic component of `V` in `W`. -/
theorem mem_range_homEval_iff {V : Type*} [AddCommGroup V] [Module 𝕜 V] (σ : Representation 𝕜 G V)
    (hσ : σ.IsIrreducible) (w : W) : w ∈ LinearMap.range (homEval σ ρ) ↔
      ρ.asModuleEquiv.symm w ∈ isotypicComponent 𝕜[G] ρ.asModule σ.asModule := by
  have : IsSimpleModule 𝕜[G] σ.asModule := (irreducible_iff_isSimpleModule_asModule _).1 hσ
  rw [← range_isotypicEval 𝕜]
  let θ : IntertwiningMap σ ρ ⊗[𝕜] V ≃ₗ[𝕜]
      σ.asModule ⊗[𝕜] (σ.asModule →ₗ[𝕜[G]] ρ.asModule) :=
    (_root_.TensorProduct.congr (IntertwiningMap.equivLinearMapAsModule σ ρ)
      σ.asModuleEquiv.symm).trans (_root_.TensorProduct.comm 𝕜 _ _)
  have hθ : ∀ t, isotypicEval 𝕜 (A := 𝕜[G]) (S := σ.asModule) (M := ρ.asModule) (θ t) =
      ρ.asModuleEquiv.symm (homEval σ ρ t) := fun t => by
    have h : (isotypicEval 𝕜 (A := 𝕜[G]) (S := σ.asModule)
        (M := ρ.asModule)).restrictScalars 𝕜 ∘ₗ θ.toLinearMap =
          ρ.asModuleEquiv.symm.toLinearMap ∘ₗ homEval σ ρ := TensorProduct.ext' fun f v =>
      isotypicEval_tmul 𝕜 (A := 𝕜[G]) (S := σ.asModule) (M := ρ.asModule) v
        (IntertwiningMap.equivLinearMapAsModule σ ρ f)
    exact LinearMap.congr_fun h t
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨θ t, hθ t⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := θ.surjective s
    exact ⟨t, ρ.asModuleEquiv.symm.injective ((hθ t).symm.trans hs)⟩

variable {σ} (hσ : ∀ j, (σ j).IsIrreducible)
  (hne : ∀ i j, Nonempty ((σ i).asModule ≃ₗ[𝕜[G]] (σ j).asModule) → i = j)

include hσ hne in
omit [DecidableEq J] in
/-- The images of the evaluation maps of pairwise nonisomorphic irreducible representations are
independent. -/
theorem iSupIndep_range_balancedEval :
    iSupIndep fun j => LinearMap.range (balancedEval (σ j) ρ) := by
  have hs : ∀ j, IsSimpleModule 𝕜[G] (σ j).asModule := fun j =>
    (irreducible_iff_isSimpleModule_asModule _).1 (hσ j)
  have h1 := iSupIndep_isotypicComponent 𝕜[G] ρ.asModule (fun j => (σ j).asModule) hne
  let e : W ≃ₗ[𝕜] ρ.asModule := ρ.asModuleEquiv.symm
  have hmem : ∀ j w, w ∈ LinearMap.range (balancedEval (σ j) ρ) ↔
      e w ∈ isotypicComponent 𝕜[G] ρ.asModule (σ j).asModule := fun j w => by
    rw [range_balancedEval]
    exact mem_range_homEval_iff ρ (σ j) (hσ j) w
  intro j
  refine Submodule.disjoint_def.2 fun w hw hw' => e.injective ?_
  rw [map_zero]
  refine Submodule.disjoint_def.1 (h1 j) _ ((hmem j w).1 hw) ?_
  have h2 : ⨆ i, ⨆ (_ : i ≠ j), LinearMap.range (balancedEval (σ i) ρ) ≤
      ((⨆ i, ⨆ (_ : i ≠ j), isotypicComponent 𝕜[G] ρ.asModule (σ i).asModule).restrictScalars
        𝕜).comap e.toLinearMap := by
    refine iSup₂_le fun i hi w hw => ?_
    exact (le_iSup₂ (f := fun i (_ : i ≠ j) =>
      isotypicComponent 𝕜[G] ρ.asModule (σ i).asModule) i hi) ((hmem i w).1 hw)
  exact h2 hw'

include hσ hne in
/-- For pairwise nonisomorphic irreducible representations `V_j`, evaluation
`⨁_j Hom_G(V_j, W) ⊗_{D(V_j)} V_j → W` is injective. -/
theorem injective_balancedSum : Injective (balancedSum σ ρ) := by
  have h1 := (iSupIndep_range_balancedEval ρ hσ hne).dfinsupp_lsum_injective
  have h2 : balancedSum σ ρ =
      (DFinsupp.lsum ℕ fun j => (LinearMap.range (balancedEval (σ j) ρ)).subtype) ∘ₗ
        DFinsupp.mapRange.linearMap fun j => (balancedEval (σ j) ρ).rangeRestrict := by
    refine DFinsupp.lhom_ext fun j t => ?_
    simp [balancedSum]
  rw [h2]
  exact h1.comp ((DFinsupp.mapRange_injective _ fun _ => map_zero _).2 fun j =>
    (LinearMap.injective_rangeRestrict_iff _).2 (injective_balancedEval ρ (hσ j)))

/-- If `W` is semisimple and each of its irreducible subrepresentations is isomorphic to one of the
`V_j`, evaluation `⨁_j Hom_G(V_j, W) ⊗_{D(V_j)} V_j → W` is surjective. -/
theorem surjective_balancedSum [IsSemisimpleModule 𝕜[G] ρ.asModule]
    (hcover : ∀ m : Submodule 𝕜[G] ρ.asModule, IsSimpleModule 𝕜[G] m →
      ∃ j, Nonempty ((σ j).asModule ≃ₗ[𝕜[G]] m)) : Surjective (balancedSum σ ρ) := by
  intro w
  obtain ⟨Θ, hΘ⟩ := isotypicSum_eq_directSumIsotypicEval σ ρ
  obtain ⟨c, hc⟩ := directSumIsotypicEval_surjective 𝕜 (A := 𝕜[G])
    (fun j => (σ j).asModule) (M := ρ.asModule) hcover w
  obtain ⟨a, rfl⟩ := Θ.surjective c
  rw [← hΘ] at hc
  refine ⟨DFinsupp.mapRange.linearMap (fun j => balancedMk (σ j) ρ) a, ?_⟩
  have h2 : balancedSum σ ρ ∘ₗ DFinsupp.mapRange.linearMap (fun j => balancedMk (σ j) ρ) =
      isotypicSum σ ρ := by
    refine DFinsupp.lhom_ext fun j t => ?_
    simp [balancedSum, isotypicSum]
  exact (LinearMap.congr_fun h2 a).trans hc

end Sum

end Representation
