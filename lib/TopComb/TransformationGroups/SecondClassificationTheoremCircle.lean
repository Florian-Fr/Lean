module

public import TopComb.TransformationGroups.SecondClassificationTheoremContractible
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop

/-!
# Example V.6.3: the invariant `[S¹, S¹]/π₀(O(2)) = ℤ₊`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example
V.6.3 (p. 257). For `G = O(n)`, `K = O(n - 1)` and `H = O(n - 2)` one has `N = O(2)` and
`N ⧸ S ≅ S¹`, on which `N` acts by rotations and reflections, the reflections reversing the
degree. Hence `[S¹, N ⧸ S]/π₀(N) = ℤ/± = ℤ₊`.

* `ContinuousMap.homotopic_iff_circleDegree_eq`: maps `S¹ → S¹` are homotopic exactly when they
  have the same degree.
* `TopComb.circleOrbitClassesEquiv`: if `N` acts on a space `Y ≅ S¹` by rotations and
  reflections and some element acts by a reflection, then `[S¹, Y]/N ≃ ℕ`, by the absolute value
  of the degree.
* `TopComb.secondClassification_circle`: in the situation of Corollary V.6.2 with `B ≅ S¹` and
  `N ⧸ S ≅ S¹` as above, the proper `G`-spaces over `X` correspond to `ℕ`, the class of
  `Y(ρ, (Q, f))` going to the absolute value of the degree of the map `S¹ → N ⧸ S` of `f`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace ContinuousMap

/-- **Maps of the circle are homotopic exactly when they have the same degree.** -/
theorem homotopic_iff_circleDegree_eq {f g : C(Circle, Circle)} :
    f.Homotopic g ↔ f.circleDegree = g.circleDegree := by
  refine ⟨Homotopic.circleDegree_eq, fun h => ?_⟩
  obtain ⟨γ⟩ := Circle.joined_iff_circleDegree_eq.2 h
  exact ⟨{
    toFun := fun p => γ p.1 p.2
    continuous_toFun := continuous_eval.comp ((γ.continuous.comp continuous_fst).prodMk
      continuous_snd)
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp }⟩

/-- The degree of `z ↦ a f(z)` is the degree of `f`. -/
theorem circleDegree_mul_left (a : Circle) (f : C(Circle, Circle)) :
    (⟨fun z => a * f z, continuous_const.mul f.continuous⟩ : C(Circle, Circle)).circleDegree =
      f.circleDegree := by
  have γ := PathConnectedSpace.somePath (1 : Circle) a
  refine (Homotopic.circleDegree_eq ⟨{
    toFun := fun p => γ p.1 * f p.2
    continuous_toFun := (γ.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩).symm
  · simp
  · simp

/-- The degree of `z ↦ f(z)⁻¹` is minus the degree of `f`. -/
theorem circleDegree_inv (f : C(Circle, Circle)) :
    (⟨fun z => (f z)⁻¹, f.continuous.inv⟩ : C(Circle, Circle)).circleDegree =
      -f.circleDegree := by
  rw [circleDegree_eq_degree _ f.toBasedLoop.inv fun t => by simp [toBasedLoop_apply],
    Circle.degree_inv, Circle.degree_toBasedLoop]

end ContinuousMap

namespace TopComb

section Circle

variable {N : Type*} [Group N] {Y : Type*} [TopologicalSpace Y] [MulAction N Y]
  [ContinuousConstSMul N Y] (ψ : Y ≃ₜ Circle)

/-- The degree of `ψ ∘ f` for a map `f : S¹ → Y`. -/
def circleMapDegree (f : C(Circle, Y)) : ℤ :=
  (ContinuousMap.comp ⟨ψ, ψ.continuous⟩ f).circleDegree

theorem circleMapDegree_eq_iff (f g : C(Circle, Y)) :
    circleMapDegree ψ f = circleMapDegree ψ g ↔ f.Homotopic g := by
  rw [circleMapDegree, circleMapDegree, ← ContinuousMap.homotopic_iff_circleDegree_eq]
  refine ⟨fun h => ?_, fun h => (ContinuousMap.Homotopic.refl _).comp h⟩
  have h' := (ContinuousMap.Homotopic.refl ⟨ψ.symm, ψ.symm.continuous⟩).comp h
  convert h' using 1 <;> ext z <;> simp

variable {ψ}

theorem circleMapDegree_translateMap
    (hN : ∀ n : N, ∃ a : Circle, (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (n : N) (f : C(Circle, Y)) :
    (circleMapDegree ψ (translateMap n f)).natAbs = (circleMapDegree ψ f).natAbs := by
  obtain ⟨a, ha | ha⟩ := hN n
  · have he : ContinuousMap.comp ⟨ψ, ψ.continuous⟩ (translateMap n f) =
        ⟨fun z => a * (ContinuousMap.comp ⟨ψ, ψ.continuous⟩ f) z,
          continuous_const.mul (ContinuousMap.continuous _)⟩ :=
      ContinuousMap.ext fun z => ha (f z)
    rw [circleMapDegree, he, ContinuousMap.circleDegree_mul_left]
    rfl
  · have he : ContinuousMap.comp ⟨ψ, ψ.continuous⟩ (translateMap n f) =
        ⟨fun z => a * (⟨fun z => ((ContinuousMap.comp ⟨ψ, ψ.continuous⟩ f) z)⁻¹,
          (ContinuousMap.continuous _).inv⟩ : C(Circle, Circle)) z,
          continuous_const.mul (ContinuousMap.continuous _)⟩ :=
      ContinuousMap.ext fun z => ha (f z)
    rw [circleMapDegree, he, ContinuousMap.circleDegree_mul_left,
      ContinuousMap.circleDegree_inv, Int.natAbs_neg]
    rfl

theorem circleMapDegree_translateMap_of_reflection {n : N} {a : Circle}
    (ha : ∀ y, ψ (n • y) = a * (ψ y)⁻¹) (f : C(Circle, Y)) :
    circleMapDegree ψ (translateMap n f) = -circleMapDegree ψ f := by
  have he : ContinuousMap.comp ⟨ψ, ψ.continuous⟩ (translateMap n f) =
      ⟨fun z => a * (⟨fun z => ((ContinuousMap.comp ⟨ψ, ψ.continuous⟩ f) z)⁻¹,
        (ContinuousMap.continuous _).inv⟩ : C(Circle, Circle)) z,
        continuous_const.mul (ContinuousMap.continuous _)⟩ :=
    ContinuousMap.ext fun z => ha (f z)
  rw [circleMapDegree, he, ContinuousMap.circleDegree_mul_left, ContinuousMap.circleDegree_inv]
  rfl

/-- The absolute value of the degree, on `[S¹, Y]/N`. -/
def circleOrbitDegree
    (hN : ∀ n : N, ∃ a : Circle, (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹) :
    Quotient (orbitRel N (MapClasses Circle Y)) → ℕ :=
  Quotient.lift (Quotient.lift (fun f => (circleMapDegree ψ f).natAbs) fun f g h =>
      congrArg Int.natAbs ((circleMapDegree_eq_iff ψ f g).2 h)) fun x y hxy => by
    obtain ⟨n, rfl⟩ := hxy
    induction y using Quotient.inductionOn with
    | h f => exact circleMapDegree_translateMap hN n f

theorem circleOrbitDegree_mk
    (hN : ∀ n : N, ∃ a : Circle, (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (f : C(Circle, Y)) :
    circleOrbitDegree hN (Quotient.mk _ (Quotient.mk _ f)) = (circleMapDegree ψ f).natAbs :=
  rfl

theorem bijective_circleOrbitDegree
    (hN : ∀ n : N, ∃ a : Circle, (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (hr : ∃ n : N, ∃ a : Circle, ∀ y, ψ (n • y) = a * (ψ y)⁻¹) :
    Bijective (circleOrbitDegree hN) := by
  refine ⟨fun x y hxy => ?_, fun m => ?_⟩
  · induction x using Quotient.inductionOn with
    | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
    induction x using Quotient.inductionOn with
    | h f =>
    induction y using Quotient.inductionOn with
    | h g =>
    rw [circleOrbitDegree_mk, circleOrbitDegree_mk] at hxy
    apply Quotient.sound
    rcases Int.natAbs_eq_natAbs_iff.1 hxy with h | h
    · refine ⟨1, Quotient.sound ?_⟩
      have he : translateMap (1 : N) g = g := ContinuousMap.ext fun z => one_smul N (g z)
      change (translateMap (1 : N) g).Homotopic f
      rw [he]
      exact (circleMapDegree_eq_iff ψ _ _).1 h.symm
    · obtain ⟨n, a, ha⟩ := hr
      refine ⟨n, ?_⟩
      change Quotient.mk _ (translateMap n g) = Quotient.mk _ f
      exact Quotient.sound ((circleMapDegree_eq_iff ψ _ _).1
        ((circleMapDegree_translateMap_of_reflection ha g).trans (by rw [h])))
  · refine ⟨Quotient.mk _ (Quotient.mk _ (ContinuousMap.comp ⟨ψ.symm, ψ.symm.continuous⟩
      ⟨(· ^ (m : ℤ)), continuous_zpow (m : ℤ)⟩)), ?_⟩
    rw [circleOrbitDegree_mk, circleMapDegree]
    have he : ContinuousMap.comp ⟨ψ, ψ.continuous⟩ (ContinuousMap.comp
        ⟨ψ.symm, ψ.symm.continuous⟩ ⟨(· ^ (m : ℤ)), continuous_zpow (m : ℤ)⟩) =
        ⟨(· ^ (m : ℤ)), continuous_zpow (m : ℤ)⟩ :=
      ContinuousMap.ext fun z => ψ.apply_symm_apply _
    rw [he, ContinuousMap.circleDegree_zpow, Int.natAbs_natCast]

variable (ψ) in
/-- **`[S¹, Y]/N = ℤ₊`** (Bredon, *Introduction to Compact Transformation Groups*, Example V.6.3
(p. 257)). Let `N` act on a space `Y` with a homeomorphism `ψ : Y ≃ S¹` such that each element
acts by a rotation `z ↦ a z` or a reflection `z ↦ a z⁻¹`, and some element acts by a reflection.
Then the homotopy classes of maps `S¹ → Y` modulo translations by `N` correspond to `ℕ`, the class
of `f` going to the absolute value of the degree of `ψ ∘ f` (`TopComb.circleOrbitDegree_mk`). -/
def circleOrbitClassesEquiv
    (hN : ∀ n : N, ∃ a : Circle, (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (hr : ∃ n : N, ∃ a : Circle, ∀ y, ψ (n • y) = a * (ψ y)⁻¹) :
    Quotient (orbitRel N (MapClasses Circle Y)) ≃ ℕ :=
  Equiv.ofBijective _ (bijective_circleOrbitDegree hN hr)

end Circle

/-! ### The classification over a disk -/

section Classification

universe u

attribute [local instance] balancedProductSMulLeft

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  (h : B ≃ₜ Circle) {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

/-- **`[B, N ⧸ S]/π₀(N) ≅ [S¹, N ⧸ S]/π₀(N)`** for a homeomorphism `B ≅ S¹`. -/
def regularMapInvariantsCongr :
    RegularMapInvariants hHK B ≃ Quotient (orbitRel (NormalizerQuotient H)
      (MapClasses Circle (NormalizerQuotient H ⧸ normalizerInfQuotient hHK))) :=
  Quotient.congr (Quotient.congr
      { toFun := fun f => f.comp ⟨h.symm, h.symm.continuous⟩
        invFun := fun g => g.comp ⟨h, h.continuous⟩
        left_inv := fun f => ContinuousMap.ext fun b => congrArg f (h.symm_apply_apply b)
        right_inv := fun g => ContinuousMap.ext fun z => congrArg g (h.apply_symm_apply z) }
      fun f g => by
        constructor
        · exact fun k => k.comp (ContinuousMap.Homotopic.refl _)
        · intro k
          have k' := k.comp (ContinuousMap.Homotopic.refl ⟨h, h.continuous⟩)
          have he : ∀ f : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK),
              (f.comp ⟨h.symm, h.symm.continuous⟩).comp ⟨h, h.continuous⟩ = f :=
            fun f => ContinuousMap.ext fun b => congrArg f (h.symm_apply_apply b)
          exact he f ▸ he g ▸ k') fun x y => by
    induction x using Quotient.inductionOn with
    | h f =>
    induction y using Quotient.inductionOn with
    | h g =>
    constructor
    · rintro ⟨n, k⟩
      refine ⟨n, Quotient.sound ?_⟩
      exact (Quotient.exact k).comp (ContinuousMap.Homotopic.refl ⟨h.symm, h.symm.continuous⟩)
    · rintro ⟨n, k⟩
      refine ⟨n, Quotient.sound ?_⟩
      have k' := (Quotient.exact k).comp (ContinuousMap.Homotopic.refl ⟨h, h.continuous⟩)
      have he : ∀ f : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK),
          (f.comp ⟨h.symm, h.symm.continuous⟩).comp ⟨h, h.continuous⟩ = f :=
        fun f => ContinuousMap.ext fun b => congrArg f (h.symm_apply_apply b)
      exact he (translateMap n g) ▸ he f ▸ k'

/-- **Example V.6.3, first half** (Bredon, *Introduction to Compact Transformation Groups*,
p. 257). Let `X` be contractible with boundary `B ≅ S¹` (for instance `X = D²`), and suppose that
`N ⧸ S` is a circle, `ψ : N ⧸ S ≅ S¹`, on which each element of `N` acts by a rotation or a
reflection, some element by a reflection (as for `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)`,
`N = O(2)`). Then the proper `G`-spaces over `X` with orbit types `G/K` over the boundary and `G/H`
elsewhere and regular bundle `ρ` correspond to `ℤ₊ = ℕ`. The bijection `Ψ` sends the class of
`Y(ρ, (Q, f))` to `|deg(ψ ∘ g)|`, for any trivialization `e : N × X₁ ≅ P` and the map
`g : B ≅ S¹ → N ⧸ S` of the section of `f`: `g(p_Q(q)) = n⁻¹ S` for `f(q) = e(n, c(p_Q(q), 1))`. -/
theorem secondClassification_circle [CompactSpace G] [T2Space P] [T2Space X]
    [ContractibleSpace X] (hX : HereditarilyParacompact X)
    (ψ : NormalizerQuotient H ⧸ normalizerInfQuotient hHK ≃ₜ Circle)
    (hN : ∀ n : NormalizerQuotient H, ∃ a : Circle,
      (∀ y, ψ (n • y) = a * ψ y) ∨ ∀ y, ψ (n • y) = a * (ψ y)⁻¹)
    (hr : ∃ n : NormalizerQuotient H, ∃ a : Circle, ∀ y, ψ (n • y) = a * (ψ y)⁻¹) :
    ∃ Ψ : ProperSpaceClasses hHK c hP hτH ≃ ℕ,
      ∀ (e : NormalizerQuotient H × c.regular ≃ₜ P),
        (∀ n n' x, e (n * n', x) = n • e (n', x)) → (∀ n x, pP (e (n, x)) = x) →
        ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
          {pQ : Q → B} {f : Q → regularTop c hP}
          (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
          (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
            NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) →
          Ψ (Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf)) =
            (circleMapDegree ψ (g.comp ⟨h.symm, h.symm.continuous⟩)).natAbs := by
  obtain ⟨Ψ, hΨ⟩ := secondClassification_contractible hHK c hP hG hH hK hτK hτH hX
  refine ⟨Ψ.symm.trans ((regularMapInvariantsCongr hHK h).trans (circleOrbitClassesEquiv ψ hN hr)),
    fun e he hep Q _ _ _ pQ f hf g hg => ?_⟩
  rw [← hΨ e he hep hf g hg, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Classification

end TopComb
