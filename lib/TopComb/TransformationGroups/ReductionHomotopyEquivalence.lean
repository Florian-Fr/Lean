module

public import TopComb.TransformationGroups.NumerableCharts
public import TopComb.TransformationGroups.StructureReductionEquivalence
import Mathlib.Tactic.Group

/-!
# Homotopies of `T`-equivalences to `S`-equivalences

Theorem V.3.3(b) of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 237, read with "`S ↪ T` is a homotopy equivalence" in place of "weak homotopy
equivalence" and with a paracompact Hausdorff base (no CW hypotheses).

Let `T` act on `A` with `t ↦ (a ↦ t a)` an embedding into `C(A, A)`, let `S` be a subgroup of
`T` and `X, X'` principal `S`-bundles over `B`. A `T`-equivalence `φ : A ×_S X → A ×_S X'`
(`TopComb.IsGroupEquivalence` with `L = ⊤`) is `φ[a, x] = [τ(x, x') a, x']` for a map
`τ : Δ → T` on the fibered product with `τ((s, s') δ) = s' τ(δ) s⁻¹`
(`TopComb.IsGroupEquivalence.exists_continuous`), that is, an `S × S`-equivariant map for the
action `(s, s') t = s' t s⁻¹` of `S × S` on `T`. The inclusion `S ↪ T` is equivariant for these
actions, and Dold's construction of equivariant homotopy inverses over a numerable principal space
(`TopComb.Dold.family`, tom Dieck, *Transformation Groups*, I (8.16)) deforms `τ`
equivariantly into a map with values in `S`.

* `TopComb.twoSidedAction`, `TopComb.twoSidedActionSubgroup`: the action `(s, s') t = s' t s⁻¹`
  of `S × S` on `T` and on `S`.
* `TopComb.familyHomotopy`: Theorem II.2.7 with a parameter. A family `τ : Δ × I → T` with
  `τ((s, s') δ, u) = s' τ(δ, u) s⁻¹` defines a map `Φ : (A ×_S X) × I → A ×_S X'` over `B`,
  `Φ([a, x], u) = [τ((x, x'), u) a, x']`, each `Φ_u` a `T`-equivalence, and an
  `S`-equivalence when `τ_u` takes values in `S`.
* `TopComb.exists_equivariantHomotopy_mem_subgroup`: the equivariant deformation of `τ` into `S`.
* `TopComb.exists_homotopy_isGroupEquivalence`: Theorem V.3.3(b).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti
open scoped unitInterval

namespace TopComb

section Action

variable {T : Type*} [Group T] (S : Subgroup T)

/-- The action `(s, s') t = s' t s⁻¹` of `S × S` on `T` by two-sided translation. -/
abbrev twoSidedAction : MulAction (S × S) T where
  smul st t := (st.2 : T) * t * (st.1 : T)⁻¹
  one_smul t := by
    show ((1 : S) : T) * t * ((1 : S) : T)⁻¹ = t
    simp
  mul_smul st st' t := by
    show ((st.2 * st'.2 : S) : T) * t * ((st.1 * st'.1 : S) : T)⁻¹ =
      (st.2 : T) * ((st'.2 : T) * t * (st'.1 : T)⁻¹) * (st.1 : T)⁻¹
    simp only [Subgroup.coe_mul, mul_inv_rev]
    group

/-- The action `(s, s') s₀ = s' s₀ s⁻¹` of `S × S` on `S` by two-sided translation. -/
abbrev twoSidedActionSubgroup : MulAction (S × S) S where
  smul st s := st.2 * s * st.1⁻¹
  one_smul s := by
    show (1 : S) * s * 1⁻¹ = s
    simp
  mul_smul st st' s := by
    show st.2 * st'.2 * s * (st.1 * st'.1)⁻¹ = st.2 * (st'.2 * s * st'.1⁻¹) * st.1⁻¹
    group

variable [TopologicalSpace T] [IsTopologicalGroup T]

theorem continuousSMul_twoSidedAction :
    letI := twoSidedAction S
    ContinuousSMul (S × S) T :=
  letI := twoSidedAction S
  ⟨((continuous_subtype_val.comp continuous_fst.snd).mul continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst.fst).inv⟩

theorem continuousSMul_twoSidedActionSubgroup :
    letI := twoSidedActionSubgroup S
    ContinuousSMul (S × S) S :=
  letI := twoSidedActionSubgroup S
  ⟨((continuous_fst.snd).mul continuous_snd).mul continuous_fst.fst.inv⟩

end Action

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {A : Type*} [TopologicalSpace A] [MulAction T A] [ContinuousSMul T A]
  {X X' B : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace B]
  [MulAction S X] [MulAction S X'] {pX : X → B} {pX' : X' → B}
  (hX : HasEquivariantCharts S pX) (hX' : HasEquivariantCharts S pX')

/-! ### Theorem II.2.7 with a parameter -/

/-- The value `[τ((x, x'), u) a, x']` at `([a, x], u)`, through chosen representatives. -/
def familyHomotopyFun (τ : C(FiberProd hX hX' × I, T)) (w : BalancedProduct S A X × I) :
    BalancedProduct S A X' :=
  BalancedProduct.mk S (τ (FiberProd.ofFst hX hX' w.1.out.2, w.2) • w.1.out.1)
    (FiberProd.ofFst hX hX' w.1.out.2).snd

omit [IsTopologicalGroup T] [ContinuousSMul T A] [TopologicalSpace A] in
/-- The class `[τ(δ, u) a, x']` depends only on `[a, x]` and `u`. -/
theorem mk_family_eq_of_smul (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    {δ δ' : FiberProd hX hX'} {a a' : A} (u : I)
    (h : BalancedProduct.mk S a δ.fst = BalancedProduct.mk S a' δ'.fst) :
    BalancedProduct.mk S (τ (δ, u) • a) δ.snd = BalancedProduct.mk S (τ (δ', u) • a') δ'.snd := by
  obtain ⟨s, hs₁, hs₂⟩ := BalancedProduct.mk_eq_mk_iff.1 h
  obtain ⟨s', hs'⟩ := hX'.exists_smul_eq (x := δ'.snd) (y := δ.snd) (by
    rw [← δ'.proj_eq, ← δ.proj_eq, ← hs₂, hX.proj_smul])
  have hδ : δ = (s, s') • δ' := FiberProd.ext hs₂.symm hs'.symm
  subst hδ hs₁
  rw [hτ, FiberProd.smul_snd]
  show BalancedProduct.mk S (((s' : T) * τ (δ', u) * (s : T)⁻¹) • ((s : T) • a')) (s' • δ'.snd) = _
  rw [show ((s' : T) * τ (δ', u) * (s : T)⁻¹) • ((s : T) • a') = s' • (τ (δ', u) • a') by
    rw [Subgroup.smul_def, smul_smul, smul_smul, inv_mul_cancel_right],
    BalancedProduct.mk_smul_left, inv_smul_smul]

omit [IsTopologicalGroup T] [ContinuousSMul T A] [TopologicalSpace A] in
theorem familyHomotopyFun_mk (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    (δ : FiberProd hX hX') (a : A) (u : I) :
    familyHomotopyFun hX hX' τ (BalancedProduct.mk S a δ.fst, u) =
      BalancedProduct.mk S (τ (δ, u) • a) δ.snd :=
  mk_family_eq_of_smul hX hX' τ hτ u (Quotient.out_eq _)

theorem continuous_familyHomotopyFun (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹) :
    Continuous (familyHomotopyFun (A := A) hX hX' τ) := by
  have := hX.continuousSMul
  have hq : IsQuotientMap (Prod.map (Quotient.mk (orbitRel S (A × X))) (id : I → I)) :=
    ((MulAction.isOpenQuotientMap_quotientMk (Γ := S) (T := A × X)).prodMap
      IsOpenQuotientMap.id).isQuotientMap
  refine hq.continuous_iff.2 (continuous_of_forall_isOpen fun q₀ => ?_)
  obtain ⟨ψ, -, hψ⟩ := hX'.exists_chart (pX q₀.1.2)
  let W : Set ((A × X) × I) := {q | pX q.1.2 ∈ ψ.base}
  refine ⟨W, ψ.isOpen_base.preimage (hX.continuous_proj.comp continuous_fst.snd), hψ, ?_⟩
  let δ : W → FiberProd hX hX' := fun q =>
    ⟨q.1.1.2, ψ (1, ⟨pX q.1.1.2, q.2⟩), (ψ.proj_apply (1, ⟨pX q.1.1.2, q.2⟩)).symm⟩
  have hδ : Continuous δ := FiberProd.continuous_to (continuous_subtype_val.fst.snd)
    (ψ.continuous_apply.comp (continuous_const.prodMk
      ((hX.continuous_proj.comp continuous_subtype_val.fst.snd).subtype_mk _)))
  have hform : ∀ q : W,
      W.domRestrict (familyHomotopyFun hX hX' τ ∘
        Prod.map (Quotient.mk (orbitRel S (A × X))) (id : I → I)) q =
      BalancedProduct.mk S (τ (δ q, q.1.2) • q.1.1.1) (δ q).snd := fun q =>
    familyHomotopyFun_mk hX hX' τ hτ (δ q) q.1.1.1 q.1.2
  refine Continuous.congr ?_ fun q => (hform q).symm
  exact continuous_quotient_mk'.comp
    (((τ.continuous.comp (hδ.prodMk continuous_subtype_val.snd)).smul
      continuous_subtype_val.fst.fst).prodMk (FiberProd.continuous_snd.comp hδ))

/-- **Maps of associated bundles from a family with a parameter** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem II.2.7 (p. 77), with a parameter). A map
`τ : Δ × I → T` with `τ((s, s') δ, u) = s' τ(δ, u) s⁻¹` defines the map
`Φ : (A ×_S X) × I → A ×_S X'`, `Φ([a, x], u) = [τ((x, x'), u) a, x']`. -/
def familyHomotopy (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹) :
    C(BalancedProduct S A X × I, BalancedProduct S A X') :=
  ⟨familyHomotopyFun hX hX' τ, continuous_familyHomotopyFun hX hX' τ hτ⟩

theorem familyHomotopy_mk (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    (δ : FiberProd hX hX') (a : A) (u : I) :
    familyHomotopy hX hX' τ hτ (BalancedProduct.mk S a δ.fst, u) =
      BalancedProduct.mk S (τ (δ, u) • a) δ.snd :=
  familyHomotopyFun_mk hX hX' τ hτ δ a u

/-- The map `Φ_u` lies over `B`. -/
theorem balancedProj_familyHomotopy (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    (z : BalancedProduct S A X) (u : I) :
    balancedProj S A pX' (familyHomotopy hX hX' τ hτ (z, u)) = balancedProj S A pX z := by
  obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
  let δ := FiberProd.ofFst hX hX' x
  show balancedProj S A pX' (familyHomotopy hX hX' τ hτ (BalancedProduct.mk S a δ.fst, u)) =
    balancedProj S A pX (BalancedProduct.mk S a δ.fst)
  rw [familyHomotopy_mk, hX'.proj_balancedProj_mk, hX.proj_balancedProj_mk]
  exact δ.proj_eq.symm

/-- The map `Φ_u : A ×_S X → A ×_S X'` at time `u` of `familyHomotopy`, as a map over `B`. -/
def familyHomotopyAt (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹) (u : I) :
    {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z} :=
  ⟨(familyHomotopy hX hX' τ hτ).comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ u)),
    fun z => balancedProj_familyHomotopy hX hX' τ hτ z u⟩

theorem familyHomotopyAt_apply (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    (u : I) (z : BalancedProduct S A X) :
    (familyHomotopyAt hX hX' τ hτ u).1 z = familyHomotopy hX hX' τ hτ (z, u) :=
  rfl

/-- The family of `Φ_u` at `δ` is `a ↦ τ(δ, u) a`. -/
theorem familyOfMap_familyHomotopyAt (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    (u : I) (δ : FiberProd hX hX') (a : A) :
    (familyOfMap hX hX' (familyHomotopyAt (A := A) hX hX' τ hτ u) δ).toMap a = τ (δ, u) • a := by
  apply hX'.eq_of_mk_eq (x := δ.snd)
  rw [mk_familyOfMap, familyHomotopyAt_apply, familyHomotopy_mk]

/-- **Each `Φ_u` is a `T`-equivalence**, and an `L`-equivalence when `τ_u` takes its values in a
subgroup `L`. -/
theorem isGroupEquivalence_familyHomotopyAt (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ u, τ (st • δ, u) = (st.2 : T) * τ (δ, u) * (st.1 : T)⁻¹)
    {L : Subgroup T} (u : I) (hL : ∀ δ, τ (δ, u) ∈ L) :
    IsGroupEquivalence hX hX' L (familyHomotopyAt (A := A) hX hX' τ hτ u) := fun δ =>
  ⟨τ (δ, u), hL δ, familyOfMap_familyHomotopyAt hX hX' τ hτ u δ⟩

/-! ### Theorem V.3.3(b) -/

/-- **Equivariant deformation into `S`.** Let `S ↪ T` be a homotopy equivalence and let the base
be paracompact Hausdorff. Every map `τ : Δ → T` with `τ((s, s') δ) = s' τ(δ) s⁻¹` is homotopic,
through maps with the same equivariance, to a map with values in `S`. -/
theorem exists_equivariantHomotopy_mem_subgroup [T2Space B] [ParacompactSpace B]
    (e : ContinuousMap.HomotopyEquiv S T) (he : ∀ s, e s = (s : T))
    (τ : C(FiberProd hX hX', T))
    (hτ : ∀ (st : S × S) δ, τ (st • δ) = (st.2 : T) * τ δ * (st.1 : T)⁻¹) :
    ∃ τ' : C(FiberProd hX hX' × I, T),
      (∀ (st : S × S) δ u, τ' (st • δ, u) = (st.2 : T) * τ' (δ, u) * (st.1 : T)⁻¹) ∧
      (∀ δ, τ' (δ, 0) = τ δ) ∧ ∀ δ, τ' (δ, 1) ∈ S := by
  let := twoSidedAction S
  let := twoSidedActionSubgroup S
  have := continuousSMul_twoSidedAction S
  have := continuousSMul_twoSidedActionSubgroup S
  have hΔ := FiberProd.hasEquivariantCharts hX hX'
  obtain ⟨π, hi, hs⟩ := Dold.exists_partition_of_paracompact hΔ
  have hef : ∀ (g : S × S) (s : S), e (g • s) = g • e s := fun g s => by
    rw [he, he]
    show ((g.2 * s * g.1⁻¹ : S) : T) = (g.2 : T) * (s : T) * (g.1 : T)⁻¹
    simp
  obtain ⟨L, -, K, hL, -, hK, -, -, k0, k1⟩ := Dold.family π hi hs e hef
  refine ⟨⟨fun w => K (w.2, w.1, τ w.1), K.continuous.comp (continuous_snd.prodMk
    (continuous_fst.prodMk (τ.continuous.comp continuous_fst)))⟩, fun st δ u => ?_,
    fun δ => k0 δ (τ δ), fun δ => ?_⟩
  · show K (u, st • δ, τ (st • δ)) = (st.2 : T) * K (u, δ, τ δ) * (st.1 : T)⁻¹
    rw [show τ (st • δ) = st • τ δ from hτ st δ, hK]
    rfl
  · show K (1, δ, τ δ) ∈ S
    rw [k1, he]
    exact (L (δ, τ δ)).2

/-- **Homotopies of `T`-equivalences to `S`-equivalences** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.3.3(b) (p. 237)). Let `T` act on `A` such that
`t ↦ (a ↦ t a)` is an embedding `T → C(A, A)` (`T` has the compact-open topology), let `S ⊆ T`
be a subgroup whose inclusion is a homotopy equivalence, and let `X, X'` be principal `S`-bundles
over a paracompact Hausdorff space. Every `T`-equivalence `φ : A ×_S X → A ×_S X'` is homotopic
through `T`-equivalences to an `S`-equivalence: there are maps `Φ_u` over `B`, continuous in
`([a, x], u)`, with `Φ_0 = φ`, every `Φ_u` a `T`-equivalence and `Φ_1` an `S`-equivalence. -/
theorem exists_homotopy_isGroupEquivalence [T2Space B] [ParacompactSpace B]
    (hT : IsEmbedding (actionMap (T := T) A))
    (e : ContinuousMap.HomotopyEquiv S T) (he : ∀ s, e s = (s : T))
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
      ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z})
    (hφ : IsGroupEquivalence hX hX' ⊤ φ) :
    ∃ Φ : I → {φ : C(BalancedProduct S A X, BalancedProduct S A X') //
        ∀ z, balancedProj S A pX' (φ z) = balancedProj S A pX z},
      Continuous (fun w : BalancedProduct S A X × I => (Φ w.2).1 w.1) ∧ Φ 0 = φ ∧
      (∀ u, IsGroupEquivalence hX hX' ⊤ (Φ u)) ∧ IsGroupEquivalence hX hX' S (Φ 1) := by
  obtain ⟨τ, -, hτa, hτs⟩ := hφ.exists_continuous hX hX' hT
  obtain ⟨τ', hτ's, hτ'0, hτ'1⟩ := exists_equivariantHomotopy_mem_subgroup hX hX' e he τ hτs
  refine ⟨familyHomotopyAt hX hX' τ' hτ's, (familyHomotopy hX hX' τ' hτ's).continuous,
    Subtype.ext (ContinuousMap.ext fun z => ?_),
    fun u => isGroupEquivalence_familyHomotopyAt hX hX' τ' hτ's u fun _ => Subgroup.mem_top _,
    isGroupEquivalence_familyHomotopyAt hX hX' τ' hτ's 1 hτ'1⟩
  obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
  let δ := FiberProd.ofFst hX hX' x
  show familyHomotopy hX hX' τ' hτ's (BalancedProduct.mk S a δ.fst, 0) =
    φ.1 (BalancedProduct.mk S a δ.fst)
  rw [familyHomotopy_mk, hτ'0, ← hτa, mk_familyOfMap]

end TopComb
