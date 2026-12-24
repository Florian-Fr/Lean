module

public import TopComb.ClassifyingSpaces.OrbitDimension.CyclicTwist
public import TopComb.ClassifyingSpaces.OrbitDimension.PowerRanks
public import TopComb.ClassifyingSpaces.OrbitDimension.WangSequence

/-!
# The cohomology of `(X × S¹)/(ℤ/p)` and the invariants

Let `G = ℤ/p` act on `X`, let `A ⊆ X` be invariant and let `Y = (X × S¹)/G`. The Wang sequence of
the mapping torus `Y` shows that `Hⁿ⁺¹(Y, Y_A; K)` is an extension of the invariants of
`Hⁿ⁺¹(X, A; K)` by the coinvariants of `Hⁿ(X, A; K)`. For finite dimensional cohomology this gives

`dim Hⁿ⁺¹(Y, Y_A) = dim Hⁿ⁺¹(X, A)^G + dim Hⁿ(X, A)^G`.

This is the form in which the invariants in (6.4) of T. tom Dieck, *Transformation Groups* (de
Gruyter 1987), III.6, p. 219, occur for `p ≠ 0`.

* `TopComb.OrbitDimension.invariants`: the invariants `Hⁿ(X, A; M)^G`;
* `TopComb.OrbitDimension.rankENat_twist_succ`: the formula for the dimensions;
* `TopComb.OrbitDimension.rankENat_twist_succ_of_trivial`: the case of a trivial action.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction Set Topology TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair)

namespace TopComb.OrbitDimension

open Volovikov.Periodicity (Cg)

/-! ### Invariants -/

section Invariants

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {G X : Type} [Group G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] (A : SubMulAction G X)

/-- The translation `x ↦ g x` as a map of the pair `(X, A)`. -/
def translation (g : G) : pair (A : Set X) ⟶ pair (A : Set X) :=
  TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X)
    (TopCat.ofHom ⟨fun x ↦ g • x, continuous_const_smul g⟩) fun _ h ↦ A.smul_mem g h

/-- The translation on points. -/
theorem translation_apply (g : G) (x : (pair (A : Set X)).fst) :
    TopPair.Hom.fst (translation A g) x = (g • (show X from x) : X) :=
  TopPair.ofSubsetMap_fst_apply _ _ x

/-- The translation by the unit. -/
theorem translation_one : translation A 1 = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    (TopPair.ofSubsetMap_fst_apply _ _ x).trans (one_smul G (show X from x)))

/-- The translation by a product. -/
theorem translation_mul (g h : G) : translation A (g * h) = translation A h ≫ translation A g := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
  refine (translation_apply A (g * h) x).trans ((mul_smul g h (show X from x)).trans ?_)
  exact ((translation_apply A g _).trans (congrArg (g • ·) (translation_apply A h x))).symm

/-- **The invariants** `Hⁿ(X, A; M)^G`: the classes fixed by the maps of all translations. -/
def invariants (n : ℕ) : Submodule K (R M (pair (A : Set X)) n) where
  carrier := {x | ∀ g : G, rel M (translation A g) n x = x}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' _ := map_zero _
  smul_mem' c x hx g := by rw [map_smul, hx g]

/-- The classes fixed by a generator are invariant. -/
theorem mem_invariants_of_generator {n : ℕ} {x : R M (pair (A : Set X)) n} {g : G}
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) (hx : rel M (translation A g) n x = x) :
    x ∈ invariants M A n := by
  let S : Subgroup G :=
    { carrier := {h | rel M (translation A h) n x = x}
      one_mem' := by
        change rel M (translation A 1) n x = x
        rw [translation_one]
        exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ n) x
      mul_mem' {a b} ha hb := by
        change rel M (translation A (a * b)) n x = x
        rw [translation_mul]
        refine (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp _ _ n) x).trans ?_
        exact (congrArg (rel M (translation A b) n) ha).trans hb
      inv_mem' {a} ha := by
        have h : rel M (translation A (a * a⁻¹)) n x = x := by
          rw [mul_inv_cancel, translation_one]
          exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ n) x
        rw [translation_mul] at h
        have h' := (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp
          (translation A a⁻¹) (translation A a) n) x).symm.trans h
        exact (congrArg (rel M (translation A a⁻¹) n) ha).symm.trans h' }
  exact fun h ↦ (Subgroup.zpowers_le (H := S)).2 hx (hg h)

/-- If the action on `X` is trivial, all classes are invariant. -/
theorem invariants_eq_top (ht : ∀ (g : G) (x : X), g • x = x) (n : ℕ) : invariants M A n = ⊤ := by
  refine eq_top_iff.2 fun x _ g ↦ ?_
  have h : translation A g = 𝟙 _ := TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    (TopPair.ofSubsetMap_fst_apply _ _ x).trans (ht g x))
  rw [h]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ n) x

end Invariants

/-! ### The dimensions -/

section Ranks

variable {K : Type} [Field K]

/-- The dimension of the middle term of a Wang sequence. -/
theorem rankENat_of_wang {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {D : Module.End K V} {D' : Module.End K W} {β : V →ₗ[K] Z}
    {α : Z →ₗ[K] W} (h₁ : Function.Exact D β) (h₂ : Function.Exact β α)
    (h₃ : Function.Exact α D') :
    rankENat K Z = rankENat K (V ⧸ LinearMap.range D) + rankENat K (LinearMap.ker D') := by
  rw [rankENat_eq_range_add_range h₂, h₃.linearMap_ker_eq, ← h₁.linearMap_ker_eq,
    rankENat_congr β.quotKerEquivRange]

/-- The kernel and the cokernel of an endomorphism of a finite dimensional space have the same
dimension. -/
theorem rankENat_coker_eq_ker {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (D : Module.End K V) :
    rankENat K (V ⧸ LinearMap.range D) = rankENat K (LinearMap.ker D) := by
  have h₁ := (LinearMap.range D).finrank_quotient_add_finrank
  have h₂ := D.finrank_range_add_finrank_ker
  rw [rankENat_eq_finrank, rankENat_eq_finrank]
  exact congrArg _ (by omega)

variable (p : ℕ) [NeZero p] {X : Type} [TopologicalSpace X] [MulAction (Cg p) X]
  [ContinuousConstSMul (Cg p) X] (A : SubMulAction (Cg p) X) (M : ModuleCat.{0} K)

/-- The pair `(Y, B)` is the pair of the part over all of `Y`. -/
theorem bijective_pairOn_univ {Y : Type} [TopologicalSpace Y] (B : Set Y) (n : ℕ) :
    ∃ f : MappingTorus.pairOn B univ ⟶ pair B, Function.Bijective (rel M f n) := by
  let e : ↥(univ ∩ B) ≃ₜ B := Homeomorph.setCongr (univ_inter B)
  let f : MappingTorus.pairOn B univ ⟶ pair B :=
    TopPair.ofHom (TopCat.ofHom (Homeomorph.Set.univ Y).toHomotopyEquiv.toFun)
      (TopCat.ofHom e.toHomotopyEquiv.toFun) rfl
  have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) f n) :=
    TopPair.isIso_singularCohomologyMap_of_forall_isIso f
      (fun m ↦ (Homeomorph.Set.univ Y).toHomotopyEquiv.isIso_singularCohomologyMap _ K M m)
      (fun m ↦ e.toHomotopyEquiv.isIso_singularCohomologyMap _ K M m) n
  exact ⟨f, (ConcreteCategory.isIso_iff_bijective _).1 this⟩

/-- The rotation by `-1`. -/
abbrev backward : Cg p := Multiplicative.ofAdd ((-1 : ℤ) : ZMod p)

omit [NeZero p] in
/-- The rotation by `-1` generates the group. -/
theorem mem_zpowers_backward (g : Cg p) : g ∈ Subgroup.zpowers (backward p) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective g.toAdd
  refine ⟨-k, Multiplicative.toAdd.injective ?_⟩
  change (-k) • ((-1 : ℤ) : ZMod p) = g.toAdd
  rw [← hk]
  simp

/-- The monodromy of the mapping torus `(X × S¹)/G` is the rotation by `-1`. -/
theorem proj_backward (x : X) (t : ℝ) :
    (RotationCircle.presentation p X).proj (backward p • x, t - 1) =
      (RotationCircle.presentation p X).proj (x, t) := by
  refine Quotient.sound ⟨backward p, Prod.ext rfl ?_⟩
  refine (RotationCircle.wind_shift p t (-1)).trans ?_
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]

/-- **The Wang formula**: `dim Hⁿ⁺¹(Y, Y_A)` is the sum of the dimensions of the coinvariants of
`Hⁿ(X, A)` and of the invariants of `Hⁿ⁺¹(X, A)`. -/
theorem rankENat_twist_wang (n : ℕ) :
    rankENat K (R M (pair (twistSub p A : Set (Twist p X))) (n + 1)) =
      rankENat K (R M (pair (A : Set X)) n ⧸
        LinearMap.range ((rel M (translation A (backward p)) n : Module.End K _) - 1)) +
      rankENat K (invariants M A (n + 1)) := by
  let P := RotationCircle.presentation p X
  let θ : C(X, X) := ⟨fun x ↦ backward p • x, continuous_const_smul _⟩
  obtain ⟨h₃, -, h₀⟩ := P.exists_wang_sequence M (A := (A : Set X))
    (B := orbitPart (RotationCircle p) A) (fun _ _ ↦ mk_mem_orbitPart) θ (proj_backward p)
    (fun x hx ↦ A.smul_mem _ hx)
  obtain ⟨β, h₁, h₂⟩ := h₀ n
  obtain ⟨f, hf⟩ := bijective_pairOn_univ M (orbitPart (RotationCircle p) A) (n + 1)
  have h : LinearMap.ker (MappingTorus.Presentation.deviation M θ
      (fun x hx ↦ A.smul_mem _ hx : ∀ x ∈ (A : Set X), θ x ∈ (A : Set X)) (n + 1)) =
        invariants M A (n + 1) := by
    ext x
    refine LinearMap.mem_ker.trans (Iff.trans sub_eq_zero ⟨fun hx ↦ ?_, fun hx ↦ hx _⟩)
    exact mem_invariants_of_generator M A (mem_zpowers_backward p) hx
  refine (rankENat_congr (LinearEquiv.ofBijective _ hf)).trans
    ((rankENat_of_wang h₁ h₂ (h₃ _)).trans ?_)
  rw [h]
  rfl

/-- The dimension in degree zero, `dim H⁰(Y, Y_A) = dim H⁰(X, A)^G`. -/
theorem rankENat_twist_zero :
    rankENat K (R M (pair (twistSub p A : Set (Twist p X))) 0) =
      rankENat K (invariants M A 0) := by
  let P := RotationCircle.presentation p X
  let θ : C(X, X) := ⟨fun x ↦ backward p • x, continuous_const_smul _⟩
  obtain ⟨h₃, h₀, -⟩ := P.exists_wang_sequence M (A := (A : Set X))
    (B := orbitPart (RotationCircle p) A) (fun _ _ ↦ mk_mem_orbitPart) θ (proj_backward p)
    (fun x hx ↦ A.smul_mem _ hx)
  obtain ⟨f, hf⟩ := bijective_pairOn_univ M (orbitPart (RotationCircle p) A) 0
  refine (rankENat_congr (LinearEquiv.ofBijective _ hf)).trans
    ((rankENat_congr (LinearEquiv.ofInjective _ h₀)).trans ?_)
  rw [← (h₃ 0).linearMap_ker_eq]
  have h : LinearMap.ker (MappingTorus.Presentation.deviation M θ
      (fun x hx ↦ A.smul_mem _ hx : ∀ x ∈ (A : Set X), θ x ∈ (A : Set X)) 0) =
        invariants M A 0 := by
    ext x
    refine LinearMap.mem_ker.trans (Iff.trans sub_eq_zero ⟨fun hx ↦ ?_, fun hx ↦ hx _⟩)
    exact mem_invariants_of_generator M A (mem_zpowers_backward p) hx
  rw [h]

/-- **The dimensions of the cohomology of** `Y = (X × S¹)/G`, `G = ℤ/p`: if `Hⁿ(X, A)` is finite
dimensional, then `dim Hⁿ⁺¹(Y, Y_A) = dim Hⁿ⁺¹(X, A)^G + dim Hⁿ(X, A)^G`. -/
theorem rankENat_twist_succ (n : ℕ) [Module.Finite K (R M (pair (A : Set X)) n)] :
    rankENat K (R M (pair (twistSub p A : Set (Twist p X))) (n + 1)) =
      rankENat K (invariants M A (n + 1)) + rankENat K (invariants M A n) := by
  have h : LinearMap.ker ((rel M (translation A (backward p)) n : Module.End K _) - 1) =
      invariants M A n := by
    ext x
    refine LinearMap.mem_ker.trans (Iff.trans sub_eq_zero ⟨fun hx ↦ ?_, fun hx ↦ hx _⟩)
    exact mem_invariants_of_generator M A (mem_zpowers_backward p) hx
  rw [rankENat_twist_wang, rankENat_coker_eq_ker, h, add_comm]

/-- The dimensions for a trivial action, `Y = X × S¹/G`:
`dim Hⁿ⁺¹(Y, Y_A) = dim Hⁿ⁺¹(X, A) + dim Hⁿ(X, A)`. -/
theorem rankENat_twist_succ_of_trivial (ht : ∀ (g : Cg p) (x : X), g • x = x) (n : ℕ) :
    rankENat K (R M (pair (twistSub p A : Set (Twist p X))) (n + 1)) =
      rankENat K (R M (pair (A : Set X)) (n + 1)) + rankENat K (R M (pair (A : Set X)) n) := by
  have h : ((rel M (translation A (backward p)) n : Module.End K _) - 1) = 0 := by
    refine LinearMap.ext fun x ↦ sub_eq_zero.2 ?_
    have hx : x ∈ invariants M A n := invariants_eq_top M A ht n ▸ Submodule.mem_top
    exact hx _
  rw [rankENat_twist_wang, h, invariants_eq_top M A ht, LinearMap.range_zero, add_comm,
    rankENat_congr Submodule.topEquiv, rankENat_congr (Submodule.quotEquivOfEqBot _ rfl)]

end Ranks

end TopComb.OrbitDimension
