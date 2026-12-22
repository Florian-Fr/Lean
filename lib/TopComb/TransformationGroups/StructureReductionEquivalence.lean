module

public import TopComb.TransformationGroups.BundleMaps
public import TopComb.TransformationGroups.OrbitTypeBundle
import Mathlib.Tactic.Group

/-!
# `T`-equivalences and `S`-equivalences of associated bundles

The `T`- and `S`-equivalences of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), Chapter V, Section 3 (pp. 236–237).

Let `T` be a topological group acting on a space `A` (the book's effective right action of
`T ⊆ Map(A, A)`, read as a left action through inverses), `S` a subgroup of `T`, and
`p_X : X → B`, `p_{X'} : X' → B` principal `S`-bundles. A map `φ : A ×_S X → A ×_S X'` over `B`
corresponds (Theorem II.2.7, `TopComb.mapOverEquivSection`) to a cross section of
`Map(A, A) ×_{S × S} Δ → B`, equivalently to the `S × S`-equivariant family
`Φ = TopComb.familyOfMap : Δ → Map(A, A)` with `φ[a, x] = [Φ(x, x')(a), x']`. The cross section
lies in the subbundle `L ×_{S × S} Δ` for a subgroup `L ⊆ T` exactly when `Φ` takes its values
in the maps `a ↦ t a` with `t ∈ L`.

* `TopComb.IsGroupEquivalence L φ`: `φ` is an `L`-equivalence (a `T`-equivalence for `L = ⊤`, an
  `S`-equivalence for `L = S`).
* `TopComb.isGroupEquivalence_iff_exists_equivariantMap`: the remark on pp. 236–237, `S`-part:
  `φ` is an `S`-equivalence exactly when `φ[a, x] = [a, f x]` for an `S`-equivariant map
  `f : X → X'` over `B`.
* `TopComb.isGroupEquivalence_top_iff`: the remark, `T`-part: `φ` is a `T`-equivalence exactly
  when it is induced from a `T`-equivariant map `T ×_S X → T ×_S X'` over `B`.
* `TopComb.exists_inverse_isGroupEquivalence`: a `T`- (or `S`-) equivalence has an inverse which
  is a `T`- (or `S`-) equivalence.

For the converse directions, `T` carries the topology of a subspace of `Map(A, A)` with the
compact-open topology, as in Theorem V.3.3(b) of the book: `t ↦ (a ↦ t a)` is an embedding
`T → C(A, A)`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

namespace TopComb

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {A : Type*} [TopologicalSpace A] [MulAction T A] [ContinuousSMul T A]
  {X X' B : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace B]
  [MulAction S X] [MulAction S X'] {pX : X → B} {pX' : X' → B}
  (hX : HasEquivariantCharts S pX) (hX' : HasEquivariantCharts S pX')

variable (A) in
/-- The map `T → Map(A, A)`, `t ↦ (a ↦ t a)`. -/
def actionMap (t : T) : C(A, A) :=
  ⟨(t • ·), continuous_const_smul t⟩

omit [IsTopologicalGroup T] in
theorem actionMap_apply (t : T) (a : A) : actionMap A t a = t • a :=
  rfl

/-- **`T`-equivalences and `S`-equivalences** (Bredon, *Introduction to Compact Transformation
Groups*, Section V.3 (p. 236)). For a subgroup `L` of `T`, a map `φ : A ×_S X → A ×_S X'` over
`B` is an `L`-equivalence if its cross section of `Map(A, A) ×_{S × S} Δ → B` (Theorem II.2.7)
lies in the subbundle `L ×_{S × S} Δ`: the family `Φ : Δ → Map(A, A)` with
`φ[a, x] = [Φ(x, x')(a), x']` takes its values in the maps `a ↦ t a` with `t ∈ L`. The book's
`T`-equivalences are the case `L = ⊤`, its `S`-equivalences the case `L = S`. -/
def IsGroupEquivalence (L : Subgroup T)
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}) : Prop :=
  ∀ δ : FiberProd hX hX', ∃ t ∈ L, ∀ a, (familyOfMap hX hX' φ δ).toMap a = t • a

/-- For an `L`-equivalence and `T` with the compact-open topology, the family is
`Φ(δ) = (a ↦ τ(δ) a)` for a map `τ : Δ → T` with values in `L` and
`τ((s, s') δ) = s' τ(δ) s⁻¹`. -/
theorem IsGroupEquivalence.exists_continuous {L : Subgroup T}
    (hT : IsEmbedding (actionMap (T := T) A))
    {φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}}
    (hφ : IsGroupEquivalence hX hX' L φ) :
    ∃ τ : C(FiberProd hX hX', T), (∀ δ, τ δ ∈ L) ∧
      (∀ δ a, (familyOfMap hX hX' φ δ).toMap a = τ δ • a) ∧
      ∀ (st : S × S) δ, τ (st • δ) = (st.2 : T) * τ δ * (st.1 : T)⁻¹ := by
  have hu : Continuous fun δ => (familyOfMap hX hX' φ δ).toMap :=
    MapST.continuous_toMap.comp (familyOfMap hX hX' φ).continuous
  have hr : ∀ δ, (familyOfMap hX hX' φ δ).toMap ∈ range (actionMap (T := T) A) := fun δ => by
    obtain ⟨t, -, ht⟩ := hφ δ
    exact ⟨t, ContinuousMap.ext fun a => (ht a).symm⟩
  obtain ⟨τ, hτ⟩ := exists_continuous_lift_of_isEmbedding hT hu hr
  have hτa : ∀ δ a, (familyOfMap hX hX' φ δ).toMap a = τ δ • a := fun δ a =>
    (DFunLike.congr_fun (hτ δ) a).symm
  refine ⟨τ, fun δ => ?_, hτa, fun st δ => hT.injective (ContinuousMap.ext fun a => ?_)⟩
  · obtain ⟨t, htL, ht⟩ := hφ δ
    have : actionMap A t = actionMap A (τ δ) := ContinuousMap.ext fun a => by
      rw [actionMap_apply, actionMap_apply, ← ht, hτa]
    rw [← hT.injective this]
    exact htL
  · rw [actionMap_apply, ← hτa, familyOfMap_smul, MapST.smul_toMap_apply, hτa, actionMap_apply]
    show (st.2 : T) • (τ δ • ((st.1⁻¹ : S) : T) • a) = _
    rw [smul_smul, smul_smul, InvMemClass.coe_inv, mul_assoc]

/-! ### `S`-equivalences and equivariant maps -/

/-- A map `φ[a, x] = [a, f x]` induced from an `S`-equivariant map `f : X → X'` over `B` is an
`S`-equivalence. -/
theorem isGroupEquivalence_of_equivariantMap
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z})
    (f : X → X') (hfp : ∀ x, pX' (f x) = pX x)
    (hφf : ∀ a x, φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S a (f x)) :
    IsGroupEquivalence hX hX' S φ := fun δ => by
  obtain ⟨s, hs⟩ := hX'.exists_smul_eq (x := δ.snd) (y := f δ.fst)
    (by rw [hfp, δ.proj_eq])
  refine ⟨((s⁻¹ : S) : T), (s⁻¹).2, fun a => hX'.eq_of_mk_eq (x := δ.snd) ?_⟩
  rw [mk_familyOfMap, hφf, ← hs, balancedProduct_mk_smul_right]
  rfl

/-- An `S`-equivalence for `T` with the compact-open topology is induced from an `S`-equivariant
map `f : X → X'` over `B`: `φ[a, x] = [a, f x]`. -/
theorem exists_equivariantMap_of_isGroupEquivalence (hT : IsEmbedding (actionMap (T := T) A))
    {φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}}
    (hφ : IsGroupEquivalence hX hX' S φ) :
    ∃ f : C(X, X'), (∀ (s : S) x, f (s • x) = s • f x) ∧ (∀ x, pX' (f x) = pX x) ∧
      ∀ a x, φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S a (f x) := by
  obtain ⟨τ, hτS, hτa, hτsmul⟩ := hφ.exists_continuous hX hX' hT
  let σ : FiberProd hX hX' → S := fun δ => ⟨τ δ, hτS δ⟩
  have hσ : Continuous σ := τ.continuous.subtype_mk _
  have hσsmul : ∀ (st : S × S) δ, σ (st • δ) = st.2 * σ δ * st.1⁻¹ := fun st δ =>
    Subtype.ext (by
      show τ (st • δ) = _
      rw [hτsmul]
      simp [σ])
  let g : X → X' := fun x =>
    (σ (FiberProd.ofFst hX hX' x))⁻¹ • (FiberProd.ofFst hX hX' x).snd
  -- `g` does not depend on the choice of the point over `x`
  have hg : ∀ δ : FiberProd hX hX', g δ.fst = (σ δ)⁻¹ • δ.snd := fun δ => by
    let δ₀ := FiberProd.ofFst hX hX' δ.fst
    obtain ⟨s', hs'⟩ := hX'.exists_smul_eq (x := δ₀.snd) (y := δ.snd)
      (by rw [← δ₀.proj_eq, ← δ.proj_eq]; rfl)
    have hδ : δ = ((1 : S), s') • δ₀ := FiberProd.ext (one_smul S δ.fst).symm hs'.symm
    have h1 : σ δ = s' * σ δ₀ := by rw [hδ, hσsmul, inv_one, mul_one]
    show (σ δ₀)⁻¹ • δ₀.snd = (σ δ)⁻¹ • δ.snd
    rw [h1, ← hs', mul_inv_rev, mul_smul, inv_smul_smul]
  have hgc : Continuous g := by
    have := hX'.continuousSMul
    refine continuous_of_forall_isOpen fun x₀ => ?_
    obtain ⟨ψ, -, hψ⟩ := hX'.exists_chart (pX x₀)
    let W : Set X := pX ⁻¹' ψ.base
    refine ⟨W, ψ.isOpen_base.preimage hX.continuous_proj, hψ, ?_⟩
    let δ : W → FiberProd hX hX' := fun x =>
      ⟨x, ψ (1, ⟨pX x, x.2⟩), (ψ.proj_apply (1, ⟨pX x, x.2⟩)).symm⟩
    have hδ : Continuous δ := FiberProd.continuous_to continuous_subtype_val
      (ψ.continuous_apply.comp (continuous_const.prodMk
        ((hX.continuous_proj.comp continuous_subtype_val).subtype_mk _)))
    refine Continuous.congr ((((hσ.comp hδ)).inv.smul
      (FiberProd.continuous_snd.comp hδ)).congr fun x => ?_) fun x => rfl
    show ((σ (δ x))⁻¹ : S) • (δ x).snd = g x
    exact (hg (δ x)).symm
  refine ⟨⟨g, hgc⟩, fun s x => ?_, fun x => ?_, fun a x => ?_⟩
  · let δ₀ := FiberProd.ofFst hX hX' x
    show g (s • x) = s • g x
    rw [show s • x = ((s, (1 : S)) • δ₀).fst from rfl, hg, hσsmul]
    show (1 * σ δ₀ * s⁻¹)⁻¹ • (1 : S) • δ₀.snd = s • ((σ δ₀)⁻¹ • δ₀.snd)
    rw [one_mul, one_smul, mul_inv_rev, inv_inv, mul_smul]
  · show pX' ((σ _)⁻¹ • _) = pX x
    rw [hX'.proj_smul, ← (FiberProd.ofFst hX hX' x).proj_eq]
    rfl
  · let δ₀ := FiberProd.ofFst hX hX' x
    show φ.1 (BalancedProduct.mk S a δ₀.fst) = BalancedProduct.mk S a (g δ₀.fst)
    rw [← mk_familyOfMap, hτa, hg, balancedProduct_mk_smul_right, inv_inv]
    rfl

/-- **`S`-equivalences** (Bredon, *Introduction to Compact Transformation Groups*, the remark on
pp. 236–237, second sentence). For `T` with the compact-open topology, a map
`φ : A ×_S X → A ×_S X'` over `B` is an `S`-equivalence exactly when it comes from an
`S`-equivariant map `f : X → X'` over `B`: `φ[a, x] = [a, f x]`. -/
theorem isGroupEquivalence_iff_exists_equivariantMap (hT : IsEmbedding (actionMap (T := T) A))
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}) :
    IsGroupEquivalence hX hX' S φ ↔
      ∃ f : C(X, X'), (∀ (s : S) x, f (s • x) = s • f x) ∧ (∀ x, pX' (f x) = pX x) ∧
        ∀ a x, φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S a (f x) :=
  ⟨exists_equivariantMap_of_isGroupEquivalence hX hX' hT,
    fun ⟨f, _, hfp, hφf⟩ => isGroupEquivalence_of_equivariantMap hX hX' φ f hfp hφf⟩

/-! ### `T`-equivalences and maps of the extended bundles -/

variable (S X) in
/-- The right action `[t, x] t' = [t t', x]` of `T` on the extended bundle `T ×_S X`. -/
def balancedRightMul (t' : T) : BalancedProduct S T X → BalancedProduct S T X :=
  Quotient.map' (fun z : T × X => (z.1 * t', z.2)) fun a b h => by
    obtain ⟨s, rfl⟩ := h
    refine ⟨s, Prod.ext ?_ rfl⟩
    show (s : T) * (b.1 * t') = (s : T) * b.1 * t'
    rw [mul_assoc]

omit [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace X] in
theorem balancedRightMul_mk (t' t : T) (x : X) :
    balancedRightMul S X t' (BalancedProduct.mk S t x) = BalancedProduct.mk S (t * t') x :=
  rfl

/-- A map `φ` over `B` induced from a map `ψ : T ×_S X → T ×_S X'` over `B` (with
`ψ[e, x] = [t, x']` giving `φ[a, x] = [t a, x']`) is a `T`-equivalence. -/
theorem isGroupEquivalence_top_of_induced
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z})
    (ψ : BalancedProduct S T X → BalancedProduct S T X')
    (hψp : ∀ z, balancedProj S T pX' (ψ z) = balancedProj S T pX z)
    (hφψ : ∀ a x t x', ψ (BalancedProduct.mk S 1 x) = BalancedProduct.mk S t x' →
      φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S (t • a) x') :
    IsGroupEquivalence hX hX' ⊤ φ := fun δ => by
  obtain ⟨⟨t₂, y'⟩, hy⟩ := Quotient.exists_rep (ψ (BalancedProduct.mk S 1 δ.fst))
  have hpy : pX' δ.snd = pX' y' := by
    have := hψp (BalancedProduct.mk S 1 δ.fst)
    rw [← hy, hX'.proj_balancedProj_mk, hX.proj_balancedProj_mk] at this
    rw [this, δ.proj_eq]
  obtain ⟨s, rfl⟩ := hX'.exists_smul_eq hpy
  have hy' : ψ (BalancedProduct.mk S 1 δ.fst) = BalancedProduct.mk S (s⁻¹ • t₂) δ.snd := by
    rw [← balancedProduct_mk_smul_right]
    exact hy.symm
  refine ⟨s⁻¹ • t₂, Subgroup.mem_top _, fun a => hX'.eq_of_mk_eq (x := δ.snd) ?_⟩
  rw [mk_familyOfMap, hφψ a δ.fst _ δ.snd hy']

omit [ContinuousSMul T A] [IsTopologicalGroup T] in
/-- For a family `τ : Δ → T` with `τ((s, s') δ) = s' τ(δ) s⁻¹`, the class `[τ(x, x') t, x']`
depends only on `[t, x]`. -/
theorem mk_mul_eq_of_smul (τ : FiberProd hX hX' → T)
    (hτ : ∀ (st : S × S) δ, τ (st • δ) = (st.2 : T) * τ δ * (st.1 : T)⁻¹)
    {δ δ' : FiberProd hX hX'} {t t' : T}
    (h : BalancedProduct.mk S t δ.fst = BalancedProduct.mk S t' δ'.fst) :
    BalancedProduct.mk S (τ δ * t) δ.snd = BalancedProduct.mk S (τ δ' * t') δ'.snd := by
  obtain ⟨s, hs₁, hs₂⟩ := BalancedProduct.mk_eq_mk_iff.1 h
  obtain ⟨s', hs'⟩ := hX'.exists_smul_eq (x := δ'.snd) (y := δ.snd) (by
    rw [← δ'.proj_eq, ← δ.proj_eq, ← hs₂, hX.proj_smul])
  have hδ : δ = (s, s') • δ' := FiberProd.ext hs₂.symm hs'.symm
  subst hδ hs₁
  rw [hτ, FiberProd.smul_snd]
  show BalancedProduct.mk S ((s' : T) * τ δ' * (s : T)⁻¹ * ((s : T) * t')) (s' • δ'.snd) = _
  rw [show (s' : T) * τ δ' * (s : T)⁻¹ * ((s : T) * t') = s' • (τ δ' * t') by
    rw [Subgroup.smul_def, smul_eq_mul]; group, BalancedProduct.mk_smul_left, inv_smul_smul]

/-- A `T`-equivalence, for `T` with the compact-open topology, is induced from a map
`ψ : T ×_S X → T ×_S X'` over `B` commuting with the right action of `T`. -/
theorem exists_induced_of_isGroupEquivalence_top (hT : IsEmbedding (actionMap (T := T) A))
    {φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}}
    (hφ : IsGroupEquivalence hX hX' ⊤ φ) :
    ∃ ψ : C(BalancedProduct S T X, BalancedProduct S T X'),
      (∀ z, balancedProj S T pX' (ψ z) = balancedProj S T pX z) ∧
      (∀ t z, ψ (balancedRightMul S X t z) = balancedRightMul S X' t (ψ z)) ∧
      ∀ a x t x', ψ (BalancedProduct.mk S 1 x) = BalancedProduct.mk S t x' →
        φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S (t • a) x' := by
  obtain ⟨τ, -, hτa, hτsmul⟩ := hφ.exists_continuous hX hX' hT
  let F : T × X → BalancedProduct S T X' := fun q =>
    BalancedProduct.mk S (τ (FiberProd.ofFst hX hX' q.2) * q.1) (FiberProd.ofFst hX hX' q.2).snd
  have hF : ∀ (δ : FiberProd hX hX') t, F (t, δ.fst) = BalancedProduct.mk S (τ δ * t) δ.snd :=
    fun δ t => mk_mul_eq_of_smul hX hX' τ hτsmul rfl
  have hFq : ∀ q q' : T × X, BalancedProduct.mk S q.1 q.2 = BalancedProduct.mk S q'.1 q'.2 →
      F q = F q' := fun q q' h => mk_mul_eq_of_smul hX hX' τ hτsmul h
  have hFc : Continuous F := by
    have := hX'.continuousSMul
    refine continuous_of_forall_isOpen fun q₀ => ?_
    obtain ⟨χ, -, hχ⟩ := hX'.exists_chart (pX q₀.2)
    let W : Set (T × X) := {q | pX q.2 ∈ χ.base}
    refine ⟨W, χ.isOpen_base.preimage (hX.continuous_proj.comp continuous_snd), hχ, ?_⟩
    let δ : W → FiberProd hX hX' := fun q =>
      ⟨q.1.2, χ (1, ⟨pX q.1.2, q.2⟩), (χ.proj_apply (1, ⟨pX q.1.2, q.2⟩)).symm⟩
    have hδ : Continuous δ := FiberProd.continuous_to (continuous_snd.comp continuous_subtype_val)
      (χ.continuous_apply.comp (continuous_const.prodMk
        ((hX.continuous_proj.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
    refine Continuous.congr (continuous_quotient_mk'.comp (((τ.continuous.comp hδ).mul
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (FiberProd.continuous_snd.comp hδ))) fun q => ?_
    exact (hF (δ q) q.1.1).symm
  let ψ : C(BalancedProduct S T X, BalancedProduct S T X') :=
    ⟨Quotient.lift F fun q q' h => hFq q q' (Quotient.sound h), continuous_quot_lift _ hFc⟩
  have hψ : ∀ (δ : FiberProd hX hX') t,
      ψ (BalancedProduct.mk S t δ.fst) = BalancedProduct.mk S (τ δ * t) δ.snd := hF
  refine ⟨ψ, fun z => ?_, fun t z => ?_, fun a x t x' h => ?_⟩
  · obtain ⟨⟨t, x⟩, rfl⟩ := Quotient.exists_rep z
    show balancedProj S T pX' (ψ (BalancedProduct.mk S t (FiberProd.ofFst hX hX' x).fst)) = _
    rw [hψ, hX'.proj_balancedProj_mk, hX.proj_balancedProj_mk,
      ← (FiberProd.ofFst hX hX' x).proj_eq]
    rfl
  · obtain ⟨⟨t', x⟩, rfl⟩ := Quotient.exists_rep z
    let δ₀ := FiberProd.ofFst hX hX' x
    show ψ (balancedRightMul S X t (BalancedProduct.mk S t' δ₀.fst)) =
      balancedRightMul S X' t (ψ (BalancedProduct.mk S t' δ₀.fst))
    rw [balancedRightMul_mk, hψ, hψ, balancedRightMul_mk, mul_assoc]
  · let δ₀ := FiberProd.ofFst hX hX' x
    have h1 : ψ (BalancedProduct.mk S 1 δ₀.fst) = BalancedProduct.mk S t x' := h
    rw [hψ, mul_one] at h1
    obtain ⟨s, hs₁, hs₂⟩ := BalancedProduct.mk_eq_mk_iff.1 h1
    show φ.1 (BalancedProduct.mk S a δ₀.fst) = _
    rw [← mk_familyOfMap, hτa, ← hs₁, ← hs₂, Subgroup.smul_def, smul_eq_mul, mul_smul,
      show (s : T) • t • a = s • (t • a) from rfl, BalancedProduct.mk_smul_left, inv_smul_smul]

/-- **`T`-equivalences** (Bredon, *Introduction to Compact Transformation Groups*, the remark on
pp. 236–237, first sentence). For `T` with the compact-open topology, a map
`φ : A ×_S X → A ×_S X'` over `B` is a `T`-equivalence exactly when it is induced from a map
`ψ : T ×_S X → T ×_S X'` over `B` which is equivariant for the right action
`[t, x] t' = [t t', x]` of `T`: through `A ×_S X ≅ A ×_T (T ×_S X)`, `[a, x] ↔ [a, [e, x]]`, the
map `φ` is `1 ×_T ψ`, that is `ψ[e, x] = [t, x']` gives `φ[a, x] = [t a, x']`. -/
theorem isGroupEquivalence_top_iff (hT : IsEmbedding (actionMap (T := T) A))
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}) :
    IsGroupEquivalence hX hX' ⊤ φ ↔
      ∃ ψ : C(BalancedProduct S T X, BalancedProduct S T X'),
        (∀ z, balancedProj S T pX' (ψ z) = balancedProj S T pX z) ∧
        (∀ t z, ψ (balancedRightMul S X t z) = balancedRightMul S X' t (ψ z)) ∧
        ∀ a x t x', ψ (BalancedProduct.mk S 1 x) = BalancedProduct.mk S t x' →
          φ.1 (BalancedProduct.mk S a x) = BalancedProduct.mk S (t • a) x' :=
  ⟨exists_induced_of_isGroupEquivalence_top hX hX' hT,
    fun ⟨ψ, hψp, _, hφψ⟩ => isGroupEquivalence_top_of_induced hX hX' φ ψ hψp hφψ⟩

/-! ### Inverses -/

/-- The point `(x', x)` of `X' ×_B X` for a point `(x, x')` of `X ×_B X'`. -/
def FiberProd.swap (δ : FiberProd hX hX') : FiberProd hX' hX :=
  ⟨δ.snd, δ.fst, δ.proj_eq.symm⟩

omit [IsTopologicalGroup T] in
theorem FiberProd.continuous_swap : Continuous (FiberProd.swap hX hX') :=
  FiberProd.continuous_to FiberProd.continuous_snd FiberProd.continuous_fst

omit [IsTopologicalGroup T] in
theorem continuous_actionMap : Continuous (actionMap (T := T) A) := by
  have : actionMap (T := T) A = ContinuousMap.curry ⟨fun p : T × A => p.1 • p.2, continuous_smul⟩ :=
    rfl
  rw [this]
  exact (ContinuousMap.curry _).continuous

/-- **Inverses of `T`- and `S`-equivalences** (Bredon, *Introduction to Compact Transformation
Groups*, the remark on pp. 236–237, last sentence). For a locally compact `A` and `T` with the
compact-open topology, an `L`-equivalence `φ : A ×_S X → A ×_S X'` is invertible, with inverse an
`L`-equivalence `A ×_S X' → A ×_S X` over `B`. -/
theorem exists_inverse_isGroupEquivalence [LocallyCompactSpace A] {L : Subgroup T}
    (hT : IsEmbedding (actionMap (T := T) A))
    {φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z}}
    (hφ : IsGroupEquivalence hX hX' L φ) :
    ∃ φ' : {φ' : C(BalancedProduct S A X', BalancedProduct S A X) //
        ∀ z, balancedProj S A pX (φ' z) = balancedProj S A pX' z},
      IsGroupEquivalence hX' hX L φ' ∧ (∀ z, φ'.1 (φ.1 z) = z) ∧ ∀ z, φ.1 (φ'.1 z) = z := by
  obtain ⟨τ, hτL, hτa, hτsmul⟩ := hφ.exists_continuous hX hX' hT
  let Φ' : C(FiberProd hX' hX, MapST S S A A) :=
    ⟨fun δ' => ⟨actionMap A (τ (FiberProd.swap hX' hX δ'))⁻¹⟩, MapST.continuous_mk.comp
      (continuous_actionMap.comp ((τ.continuous.comp (FiberProd.continuous_swap hX' hX)).inv))⟩
  have hΦ' : ∀ (st : S × S) δ', Φ' (st • δ') = st • Φ' δ' := fun st δ' => by
    have hsw : FiberProd.swap hX' hX (st • δ') = (st.2, st.1) • FiberProd.swap hX' hX δ' := rfl
    refine MapST.ext (ContinuousMap.ext fun a => ?_)
    show (τ (FiberProd.swap hX' hX (st • δ')))⁻¹ • a =
      (st.2 : T) • ((τ (FiberProd.swap hX' hX δ'))⁻¹ • ((st.1⁻¹ : S) : T) • a)
    rw [hsw, hτsmul, smul_smul, smul_smul, InvMemClass.coe_inv]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  let φ' := mapOfFamily hX' hX ⟨Φ', hΦ'⟩
  have hφ'mk : ∀ (δ : FiberProd hX hX') a, φ'.1 (BalancedProduct.mk S a δ.snd) =
      BalancedProduct.mk S ((τ δ)⁻¹ • a) δ.fst := fun δ a =>
    mapOfFamily_mk hX' hX ⟨Φ', hΦ'⟩ (FiberProd.swap hX hX' δ) a
  have hφmk : ∀ (δ : FiberProd hX hX') a, φ.1 (BalancedProduct.mk S a δ.fst) =
      BalancedProduct.mk S (τ δ • a) δ.snd := fun δ a => by
    rw [← mk_familyOfMap, hτa]
  refine ⟨φ', fun δ' => ⟨(τ (FiberProd.swap hX' hX δ'))⁻¹, L.inv_mem (hτL _), fun a => ?_⟩,
    fun z => ?_, fun z => ?_⟩
  · rw [familyOfMap_mapOfFamily]
    rfl
  · obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
    let δ := FiberProd.ofFst hX hX' x
    show φ'.1 (φ.1 (BalancedProduct.mk S a δ.fst)) = BalancedProduct.mk S a δ.fst
    rw [hφmk, hφ'mk, inv_smul_smul]
  · obtain ⟨⟨a, x'⟩, rfl⟩ := Quotient.exists_rep z
    let δ := FiberProd.swap hX' hX (FiberProd.ofFst hX' hX x')
    show φ.1 (φ'.1 (BalancedProduct.mk S a δ.snd)) = BalancedProduct.mk S a δ.snd
    rw [hφ'mk, hφmk, smul_inv_smul]

end TopComb
