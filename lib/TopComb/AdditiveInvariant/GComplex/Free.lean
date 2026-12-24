module

public import TopComb.AdditiveInvariant.GComplex.Invariant
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler

/-!
# `U(G)` is a free abelian group

Let `G` be a compact Hausdorff group such that `NH` has finitely many orbits on `(G/K)^H`, for all
closed subgroups `H` and `K` (`TopComb.FiniteFixedOrbits G`), for example a compact Lie group or a
finite group.

* `TopComb.orbitEulerInvariant H hH`: the additive invariant `χ_H(X) = χ(X^H/NH) - 1` of pointed
  finite `G`-complexes, for a closed subgroup `H` (T. tom Dieck, *Transformation Groups*, IV(1.6)),
  and `orbitEulerHom H hH : U(G) → ℤ`, the homomorphism (1.7).
* `TopComb.UniversalAdditiveGroup.basis`: `U(G)` is a free abelian group on the classes `u(G/H⁺)`,
  where `H` runs through the conjugacy classes of closed subgroups (IV(1.8)).
* `TopComb.UniversalAdditiveGroup.orbitEulerPi_injective`: the homomorphisms `χ_H` define an
  injective homomorphism from `U(G)` into a product of copies of `ℤ` (IV(1.9)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory
open scoped unitInterval Pointwise

namespace TopComb

universe u v

/-! ### Induced maps of the spaces `X^H/NH` -/

section Induced

variable {G : Type u} [Group G] (H : Subgroup G) {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- The class in `X^H/NH` of a point of `X^H`. -/
def FixedOrbitSpace.mk {X : Type u} [MulAction G X] (x : fixedSubMulAction H X) :
    FixedOrbitSpace H X :=
  Quotient.mk _ x

theorem FixedOrbitSpace.continuous_mk : Continuous (FixedOrbitSpace.mk H (X := X)) :=
  continuous_quotient_mk'

/-- A `G`-homotopy induces a homotopy of the spaces `X^H/NH`. -/
theorem exists_fixedOrbitSpace_homotopy [TopologicalSpace G] [ContinuousSMul G X] (h : C(I × X, Y))
    (hG : ∀ t (g : G) x, h (t, g • x) = g • h (t, x)) :
    ∃ h' : C(I × FixedOrbitSpace H X, FixedOrbitSpace H Y), ∀ t (x : fixedSubMulAction H X),
      ∃ hx : h (t, x) ∈ fixedSubMulAction H Y,
        h' (t, FixedOrbitSpace.mk H x) = FixedOrbitSpace.mk H ⟨h (t, x), hx⟩ := by
  have hmem : ∀ t (x : fixedSubMulAction H X), h (t, x) ∈ fixedSubMulAction H Y := by
    intro t x k hk
    rw [← hG, x.2 k hk]
  let f : I × FixedOrbitSpace H X → FixedOrbitSpace H Y := fun p ↦
    Quotient.lift (s := orbitRel (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X))
      (fun x : fixedSubMulAction H X ↦ FixedOrbitSpace.mk H ⟨h (p.1, x), hmem p.1 x⟩) (by
      rintro _ b ⟨n, rfl⟩
      exact Quotient.sound (s := orbitRel _ _) ⟨n, Subtype.ext (hG p.1 n b).symm⟩) p.2
  have hq : IsQuotientMap (Prod.map id (FixedOrbitSpace.mk H) :
      I × fixedSubMulAction H X → I × FixedOrbitSpace H X) :=
    (IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
  have hf : Continuous f := by
    rw [hq.continuous_iff]
    exact (FixedOrbitSpace.continuous_mk H).comp
      ((h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        continuous_snd))).subtype_mk _)
  exact ⟨⟨f, hf⟩, fun t x ↦ ⟨hmem t x, rfl⟩⟩

/-- A `G`-map induces a map of the spaces `X^H/NH`. -/
theorem exists_fixedOrbitSpace_map [TopologicalSpace G] [ContinuousSMul G X] (f : C(X, Y))
    (hG : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ f' : C(FixedOrbitSpace H X, FixedOrbitSpace H Y), ∀ x : fixedSubMulAction H X,
      ∃ hx : f x ∈ fixedSubMulAction H Y,
        f' (FixedOrbitSpace.mk H x) = FixedOrbitSpace.mk H ⟨f x, hx⟩ := by
  obtain ⟨h, hh⟩ := exists_fixedOrbitSpace_homotopy H (f.comp ContinuousMap.snd)
    fun _ g x ↦ hG g x
  exact ⟨h.comp ((ContinuousMap.const _ 0).prodMk (.id _)), fun x ↦ hh 0 x⟩

/-- `G`-homotopy equivalent spaces have homotopy equivalent spaces `X^H/NH`. -/
theorem nonempty_fixedOrbitSpace_homotopyEquiv [TopologicalSpace G] {X Y : GSpaceCat G}
    {f : X ⟶ Y} (hf : GSpaceCat.IsGHomotopyEquiv f) :
    Nonempty (ContinuousMap.HomotopyEquiv (FixedOrbitSpace H X) (FixedOrbitSpace H Y)) := by
  obtain ⟨k, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ := hf
  obtain ⟨f', hf'⟩ := exists_fixedOrbitSpace_map H f.toFun f.map_smul
  obtain ⟨k', hk'⟩ := exists_fixedOrbitSpace_map H k.toFun k.map_smul
  have key : ∀ {X Y : GSpaceCat G} (f : X ⟶ Y) (k : Y ⟶ X)
      (h : ContinuousMap.Homotopy (f ≫ k).toFun (𝟙 X : X ⟶ X).toFun)
      (f' : C(FixedOrbitSpace H X, FixedOrbitSpace H Y))
      (k' : C(FixedOrbitSpace H Y, FixedOrbitSpace H X)),
      (∀ t (g : G) x, h (t, g • x) = g • h (t, x)) →
      (∀ x : fixedSubMulAction H X, ∃ hx : f.toFun x ∈ fixedSubMulAction H Y,
        f' (FixedOrbitSpace.mk H x) = FixedOrbitSpace.mk H ⟨f.toFun x, hx⟩) →
      (∀ x : fixedSubMulAction H Y, ∃ hx : k.toFun x ∈ fixedSubMulAction H X,
        k' (FixedOrbitSpace.mk H x) = FixedOrbitSpace.mk H ⟨k.toFun x, hx⟩) →
      (k'.comp f').Homotopic (.id _) := by
    intro X Y f k h f' k' hG hf' hk'
    obtain ⟨h', hh'⟩ := exists_fixedOrbitSpace_homotopy H h.toContinuousMap hG
    refine ⟨⟨h', fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · induction z using Quotient.inductionOn with
      | _ x =>
        obtain ⟨h1, h2⟩ := hh' 0 x
        obtain ⟨h3, h4⟩ := hf' x
        obtain ⟨h5, h6⟩ := hk' ⟨_, h3⟩
        refine h2.trans (Eq.trans ?_ ((congrArg k' h4).trans h6).symm)
        exact congrArg _ (Subtype.ext (h.apply_zero _))
    · induction z using Quotient.inductionOn with
      | _ x =>
        obtain ⟨h1, h2⟩ := hh' 1 x
        exact h2.trans (congrArg _ (Subtype.ext (h.apply_one _)))
  exact ⟨⟨f', k', key f k h₁ f' k' hh₁ hf' hk', key k f h₂ k' f' hh₂ hk' hf'⟩⟩

end Induced

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem PointedFiniteGComplex.HomotopyEquivalent.exists_isGHomotopyEquiv
    {X Y : PointedFiniteGComplex G} (h : HomotopyEquivalent X Y) :
    ∃ f : X.space ⟶ Y.space, GSpaceCat.IsGHomotopyEquiv f := by
  obtain ⟨f, k, -, -, ⟨h₁, hh₁, -⟩, ⟨h₂, hh₂, -⟩⟩ := h
  exact ⟨f, k, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩

/-! ### The invariants `χ_H` -/

omit [TopologicalSpace G] in
theorem fixedOrbitNumber_top (H : Subgroup G) : fixedOrbitNumber H (OrbitType.mk ⊤) = 1 := by
  rw [fixedOrbitNumber_mk, Nat.card_eq_one_iff_unique]
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : Subsingleton (fixedPointsNormalizer H (⊤ : Subgroup G)) := inferInstance
  exact ⟨⟨fun a b ↦ Quotient.inductionOn₂ a b fun a b ↦ congrArg _ (Subsingleton.elim a b)⟩,
    ⟨Quotient.mk _ ⟨((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ _ ↦ Subsingleton.elim _ _⟩⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

/-- The number `χ(X^H/NH) - 1`, for a closed subgroup `H` and a pointed finite `G`-complex `X`. -/
def PointedFiniteGComplex.orbitEuler {H : Subgroup G} (hH : IsClosed (H : Set G))
    (X : PointedFiniteGComplex G) : ℤ :=
  have : TauCeti.FiniteCWType (FixedOrbitSpace H X.space) :=
    X.forget.finiteCWType_fixedOrbitSpace hH
  TauCeti.eulerChar (FixedOrbitSpace H X.space) - 1

theorem PointedFiniteGComplex.orbitEuler_eq {H : Subgroup G} (hH : IsClosed (H : Set G))
    (X : PointedFiniteGComplex G) [TauCeti.FiniteCWType (FixedOrbitSpace H X.space)] :
    X.orbitEuler hH = TauCeti.eulerChar (FixedOrbitSpace H X.space) - 1 :=
  rfl

/-- `χ_H(X)` is the sum of `(-1)ⁿ |NH \ (G/K)^H|` over the cells `G/K × Dⁿ` outside the base
point. -/
theorem PointedFiniteGComplex.orbitEuler_eq_cellSum {H : Subgroup G} (hH : IsClosed (H : Set G))
    (X : PointedFiniteGComplex G) :
    X.orbitEuler hH = X.cellSum fun o ↦ (fixedOrbitNumber H o : ℤ) := by
  have : TauCeti.FiniteCWType (FixedOrbitSpace H X.forget.space) :=
    X.forget.finiteCWType_fixedOrbitSpace hH
  have h := X.forget.eulerChar_fixedOrbitSpace hH
  rw [X.cellSum_forget, fixedOrbitNumber_top, Nat.cast_one] at h
  exact sub_eq_iff_eq_add'.2 h

/-- **The additive invariants `χ_H`** (tom Dieck IV(1.6)): `χ_H(X) = χ(X^H/NH) - 1`. -/
@[simps]
def orbitEulerInvariant {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    PointedAdditiveInvariant G ℤ where
  toFun X := X.orbitEuler hH
  congr' {X Y} h := by
    obtain ⟨f, hf⟩ := h.exists_isGHomotopyEquiv
    obtain ⟨e⟩ := nonempty_fixedOrbitSpace_homotopyEquiv H hf
    have : TauCeti.FiniteCWType (FixedOrbitSpace H X.space) :=
      X.forget.finiteCWType_fixedOrbitSpace hH
    have : TauCeti.FiniteCWType (FixedOrbitSpace H Y.space) :=
      Y.forget.finiteCWType_fixedOrbitSpace hH
    rw [X.orbitEuler_eq, Y.orbitEuler_eq, e.eulerChar_eq]
  additive' {X A} hA := by
    simp only [PointedFiniteGComplex.orbitEuler_eq_cellSum]
    rw [PointedFiniteGComplex.cellSum_eq_sub_add_quot hA]
    ring

/-- The homomorphism `χ_H : U(G) → ℤ` of tom Dieck IV(1.7). -/
def orbitEulerHom {H : Subgroup G} (hH : IsClosed (H : Set G)) : UniversalAdditiveGroup G →+ ℤ :=
  UniversalAdditiveGroup.lift (orbitEulerInvariant hH)

theorem orbitEulerHom_of {H : Subgroup G} (hH : IsClosed (H : Set G))
    (X : PointedFiniteGComplex G) :
    orbitEulerHom hH (UniversalAdditiveGroup.of G X) = X.orbitEuler hH :=
  UniversalAdditiveGroup.lift_of _ _

/-- `χ_H(G/K⁺) = |NH \ (G/K)^H|`. -/
theorem orbitEuler_orbit {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : (FiniteGComplex.orbit K hK).plus.orbitEuler hH =
      fixedOrbitNumber H (OrbitType.mk K) := by
  rw [PointedFiniteGComplex.orbitEuler_eq_cellSum,
    (PointedFiniteGComplex.hasSingleCell_plus_orbit K hK).cellSum_eq, pow_zero, one_smul]

/-! ### Linear independence -/

omit [FiniteFixedOrbits G] [T2Space G] in
/-- In a compact group, closed subgroups which are subconjugate to each other are conjugate. -/
theorem ClosedOrbitType.antisymm {o p : ClosedOrbitType G} (h₁ : o.1 ≤ p.1) (h₂ : p.1 ≤ o.1) :
    o = p := by
  obtain ⟨o, ho⟩ := o
  obtain ⟨p, hp⟩ := p
  have hle : ∀ {o p : OrbitType G}, o ≤ p → ∃ g : G, MulAut.conj g • o.out ≤ p.out := by
    intro o p h
    rwa [← OrbitType.mk_le_mk_iff, show OrbitType.mk o.out = o from Quotient.out_eq _,
      show OrbitType.mk p.out = p from Quotient.out_eq _]
  obtain ⟨a, ha⟩ := hle h₁
  obtain ⟨b, hb⟩ := hle h₂
  -- `c = a b` maps `p.out` into itself
  have hc : ∀ x ∈ p.out, (a * b) * x * (a * b)⁻¹ ∈ p.out := fun x hx ↦ by
    have := ha ⟨_, hb ⟨x, hx, rfl⟩, rfl⟩
    simpa [MulAut.smul_def, mul_assoc] using this
  have hN := (mem_normalizer_iff_forall_conj_mem hp).2 hc
  refine Subtype.ext ((Quotient.out_eq o).symm.trans (Eq.trans ?_ (Quotient.out_eq p)))
  refine OrbitType.mk_eq_mk_iff.2 ⟨a, le_antisymm ha fun x hx ↦ ?_⟩
  -- `x = (a b) y (a b)⁻¹` with `y ∈ p.out`, and `b y b⁻¹ ∈ o.out`
  have hy : (a * b)⁻¹ * x * (a * b) ∈ p.out := (Subgroup.mem_normalizer_iff''.1 hN x).1 hx
  refine ⟨b * ((a * b)⁻¹ * x * (a * b)) * b⁻¹, hb ⟨_, hy, rfl⟩, ?_⟩
  simp [MulAut.smul_def, mul_assoc]

omit [FiniteFixedOrbits G] [T2Space G] in
/-- A finite combination of the numbers `|NK \ (G/H)^K|` which vanishes for all `K` is trivial:
consider a class `(K)` which is maximal among those with a nonzero coefficient. -/
theorem eq_zero_of_sum_fixedOrbitNumber (c : ClosedOrbitType G →₀ ℤ)
    (h : ∀ p : ClosedOrbitType G, c.sum (fun o a ↦ a * fixedOrbitNumber p.1.out o.1) = 0) :
    c = 0 := by
  by_contra hc
  obtain ⟨p, hp⟩ := Finset.exists_maximalFor (fun o : ClosedOrbitType G ↦ o.1) c.support
    (Finsupp.support_nonempty_iff.2 hc)
  have h1 := h p
  rw [Finsupp.sum, Finset.sum_eq_single p] at h1
  · have h2 : fixedOrbitNumber p.1.out (OrbitType.mk p.1.out) = 1 :=
      fixedOrbitNumber_self _ fun g hg ↦ by
        have := (mem_normalizer_iff_forall_conj_mem p.2 (g := g⁻¹)).2 fun k hk ↦ by
          simpa using hg k hk
        simpa using inv_mem this
    rw [show OrbitType.mk p.1.out = p.1 from Quotient.out_eq _] at h2
    rw [h2, Nat.cast_one, mul_one] at h1
    exact Finsupp.mem_support_iff.1 hp.1 h1
  · intro o ho hop
    rw [show o.1 = OrbitType.mk o.1.out from (Quotient.out_eq _).symm,
      fixedOrbitNumber_eq_zero _ fun hsub ↦ hop ?_, Nat.cast_zero, mul_zero]
    have hle : p.1 ≤ o.1 := by
      rw [show p.1 = OrbitType.mk p.1.out from (Quotient.out_eq _).symm,
        show o.1 = OrbitType.mk o.1.out from (Quotient.out_eq _).symm, OrbitType.mk_le_mk_iff]
      exact hsub
    exact ClosedOrbitType.antisymm (hp.2 ho hle) hle
  · exact fun hp' ↦ (hp' hp.1).elim

namespace UniversalAdditiveGroup

omit [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
/-- The class `u(G/H⁺)` in `U(G)`, for a conjugacy class `(H)` of closed subgroups. -/
def orbitClass [LocallyCompactSpace G] (o : ClosedOrbitType G) : UniversalAdditiveGroup G :=
  of G (FiniteGComplex.orbit o.1.out o.2).plus

omit [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
/-- The class `u(G/H⁺)` depends only on the conjugacy class of `H`. -/
theorem of_orbit [LocallyCompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    of G (FiniteGComplex.orbit H hH).plus = orbitClass (.mk H hH) := by
  rw [← (of G).orbitValue_mk H hH, orbitClass, PointedAdditiveInvariant.orbitValue]
  exact dite_eq_left (ClosedOrbitType.mk H hH).2

theorem orbitEulerHom_orbitClass {H : Subgroup G} (hH : IsClosed (H : Set G))
    (o : ClosedOrbitType G) : orbitEulerHom hH (orbitClass o) = fixedOrbitNumber H o.1 := by
  rw [orbitClass, orbitEulerHom_of, orbitEuler_orbit,
    show OrbitType.mk o.1.out = o.1 from Quotient.out_eq _]

theorem orbitEulerHom_linearCombination {H : Subgroup G} (hH : IsClosed (H : Set G))
    (c : ClosedOrbitType G →₀ ℤ) :
    orbitEulerHom hH (Finsupp.linearCombination ℤ orbitClass c) =
      c.sum fun o a ↦ a * fixedOrbitNumber H o.1 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun o _ ↦ by
    rw [map_zsmul, orbitEulerHom_orbitClass, smul_eq_mul]

variable (G) in
theorem linearIndependent_orbitClass :
    LinearIndependent ℤ (orbitClass : ClosedOrbitType G → UniversalAdditiveGroup G) := by
  rw [linearIndependent_iff]
  intro c hc
  refine eq_zero_of_sum_fixedOrbitNumber c fun p ↦ ?_
  rw [← orbitEulerHom_linearCombination p.2, hc, map_zero]

omit [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
variable (G) in
/-- The classes `u(G/H⁺)` generate `U(G)`, for every locally compact group. -/
theorem span_orbitClass [LocallyCompactSpace G] :
    Submodule.span ℤ (range (orbitClass : ClosedOrbitType G → UniversalAdditiveGroup G)) = ⊤ := by
  have h : AddSubgroup.closure (range (orbitClass : ClosedOrbitType G → _)) = ⊤ := by
    refine top_le_iff.1 (closure_orbit.symm.le.trans (AddSubgroup.closure_mono ?_))
    rintro _ ⟨H, hH, rfl⟩
    exact ⟨_, (of_orbit hH).symm⟩
  rw [← Submodule.toAddSubgroup_inj, Submodule.span_int_eq_addSubgroupClosure, h]
  rfl

variable (G) in
/-- **`U(G)` is a free abelian group on the elements `u(G/H⁺)`**, where `H` runs through the
conjugacy classes of closed subgroups of `G` (tom Dieck IV(1.8)). -/
def basis : Module.Basis (ClosedOrbitType G) ℤ (UniversalAdditiveGroup G) :=
  .mk (linearIndependent_orbitClass G) (span_orbitClass G).ge

@[simp]
theorem basis_apply (o : ClosedOrbitType G) : basis G o = orbitClass o := by
  rw [basis, Module.Basis.mk_apply]

theorem basis_mk {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    basis G (.mk H hH) = of G (FiniteGComplex.orbit H hH).plus := by
  rw [basis_apply, of_orbit]

variable (G) in
/-- The homomorphism `χ = (χ_H) : U(G) → ∏ ℤ`, the product over the conjugacy classes of closed
subgroups. -/
def orbitEulerPi : UniversalAdditiveGroup G →+ ClosedOrbitType G → ℤ :=
  AddMonoidHom.pi fun p ↦ orbitEulerHom p.2

variable (G) in
/-- **The homomorphisms `χ_H` detect the elements of `U(G)`** (tom Dieck IV(1.9)). -/
theorem orbitEulerPi_injective : Function.Injective (orbitEulerPi G) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← (basis G).linearCombination_repr x] at hx ⊢
  rw [show ⇑(basis G) = orbitClass from funext basis_apply] at hx ⊢
  rw [eq_zero_of_sum_fixedOrbitNumber ((basis G).repr x) fun p ↦ by
    rw [← orbitEulerHom_linearCombination p.2]
    exact congrFun hx p, map_zero]

end UniversalAdditiveGroup

end TopComb
