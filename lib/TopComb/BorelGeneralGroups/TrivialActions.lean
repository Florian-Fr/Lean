module

public import TopComb.BorelGeneralGroups.FibreExtensions
public import TopComb.Volovikov.Kunneth

/-!
# The Künneth formula for trivial actions of topological groups

Let `G` be a topological group that acts trivially on `X`. Then `EG ×_G X ≅ BG × X`, and the
pullback along the projection to `X` is a cohomology extension of the fibre. The Leray–Hirsch
theorem gives the Künneth formula `H*(BG; k) ⊗ H*(X, A; k) ≅ H*_G(X, A; k)` for every commutative
ring `k` if `H*(X, A; k)` is free and finitely generated in every degree. For fields `k` and spaces
`BG` of finite type the formula holds for every space `X`. This is T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, III.1, p. 180.

* `TopComb.JoinBorel.trivialHomeomorph`: the homeomorphism `EG ×_G X ≅ BG × X`;
* `TopComb.JoinBorel.bijective_trivialKunneth`, `TopComb.JoinBorel.exists_trivialKunnethEquiv`: the
  Künneth formula for pairs;
* `TopComb.JoinBorel.exists_absoluteExtensionEquiv`: the Leray–Hirsch theorem for the cohomology
  rings of single spaces;
* `TopComb.JoinBorel.exists_kunnethAlgebraEquiv`: the Künneth formula as an isomorphism of graded
  algebras over `H*(BG; k)`;
* `TopComb.JoinBorel.bijective_kunnethCup_trivial`: arbitrary spaces `X`, fields of coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti TopCat Module
open scoped DirectSum TensorProduct

namespace TopComb

/-! ### Pairs with an empty subspace -/

section Empty

open PairCohomology

variable (k : Type) [CommRing k] (P : TopPair.{0}) [IsEmpty P.snd]

/-- The isomorphism `Hⁿ(X, ∅; k) ≅ Hⁿ(X; k)`. -/
def forgetEquiv (n : ℕ) : PairCohomology.Group k P n ≃ₗ[k] CohomologyGroup k P.fst n :=
  (asIso (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n)).toLinearEquiv

/-- The isomorphism `Hⁿ(X, ∅; k) ≅ Hⁿ(X; k)` is the canonical map. -/
theorem forgetEquiv_apply (n : ℕ) (x : PairCohomology.Group k P n) :
    forgetEquiv k P n x = PairLocalization.forget (ModuleCat.of k k) P n x := rfl

/-- The canonical map `H*(X, ∅; k) → H*(X; k)` is bijective. -/
theorem bijective_forget_of_isEmpty : Function.Bijective (PairCohomology.forget k P) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ ?_
    refine (forgetEquiv k P n).injective (((forget_apply x n).symm.trans ?_).trans
      (map_zero _).symm)
    exact congrArg (fun y : CohomologyRing k P.fst ↦ y n) hx
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of n b =>
      obtain ⟨a, rfl⟩ := (forgetEquiv k P n).surjective b
      exact ⟨of n a, forget_of n a⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩

/-- Let `g : X → Y` be a map of a pair `(X, ∅)` and `t q : V q → H^q(X; k)` linear maps. If the
classes `t(b q i)` for bases `b q` of the modules `V q` form a basis of `H*(X, ∅; k)` over
`H*(Y; k)`, then `u ⊗ v ↦ g^*(u) t(v)` is an isomorphism `H*(Y; k) ⊗ (⨁ V q) ≅ H*(X; k)`. -/
theorem exists_absoluteTensorEquiv_of_basis {k : Type} [CommRing k] {P : TopPair.{0}}
    [IsEmpty P.snd] {Y : TopCat.{0}} (g : P.fst ⟶ Y) {V : ℕ → Type} [∀ q, AddCommGroup (V q)]
    [∀ q, Module k (V q)] (t : ∀ q, V q →ₗ[k] CohomologyGroup k P.fst q) {ι : ℕ → Type}
    (b : ∀ q, Basis (ι q) k (V q)) (h : letI := SerrePages.pairPullbackModule (K := k) g
      ∃ B : Basis (Σ q, ι q) (CohomologyRing k Y) (Total k P),
        ∀ s, B s = of s.1 ((forgetEquiv k P s.1).symm (t s.1 (b s.1 s.2)))) :
    ∃ φ : (CohomologyRing k Y ⊗[k] ⨁ q, V q) ≃ₗ[k] CohomologyRing k P.fst,
      (∀ (u : CohomologyRing k Y) (q : ℕ) (v : V q),
        φ (u ⊗ₜ DirectSum.lof k ℕ V q v) = cohomologyRingMap g u * cohomologyOf q (t q v)) ∧
      ∀ (a : CohomologyRing k Y) z, φ (a • z) = cohomologyRingMap g a * φ z := by
  let t' (q : ℕ) : V q →ₗ[k] PairCohomology.Group k P q :=
    (forgetEquiv k P q).symm.toLinearMap ∘ₗ t q
  obtain ⟨φ₀, hφ₀⟩ := exists_tensorEquiv_of_basis g t' b h
  let _ := SerrePages.pairPullbackModule (K := k) g
  have hdef (a : CohomologyRing k Y) (x : Total k P) : a • x = cohomologyRingMap g a • x := rfl
  have : IsScalarTower k (CohomologyRing k Y) (Total k P) := ⟨fun r a x ↦ by
    rw [hdef, hdef, map_smul, smul_assoc]⟩
  let φ : (CohomologyRing k Y ⊗[k] ⨁ q, V q) ≃ₗ[k] CohomologyRing k P.fst :=
    (φ₀.restrictScalars k).trans
      (LinearEquiv.ofBijective (PairCohomology.forget k P) (bijective_forget_of_isEmpty k P))
  have hφ z : φ z = PairCohomology.forget k P (φ₀ z) := rfl
  have hsmul (a : CohomologyRing k Y) z : φ (a • z) = cohomologyRingMap g a * φ z := by
    rw [hφ, map_smul, hdef, forget_smul, ← hφ]
  refine ⟨φ, fun u q v ↦ ?_, hsmul⟩
  have h₁ : φ ((1 : CohomologyRing k Y) ⊗ₜ DirectSum.lof k ℕ V q v) = cohomologyOf q (t q v) := by
    rw [hφ, ← cohomologyOf_one, hφ₀ 0 q q (zero_add q), cohomologyMap_one, cup_one, forget_of]
    exact congrArg _ ((forgetEquiv k P q).apply_symm_apply (t q v))
  rw [← h₁, ← hsmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Empty

namespace JoinBorel

open MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-! ### The Leray–Hirsch theorem for single spaces -/

section Absolute

variable {k : Type} [CommRing k]

omit [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] in
/-- The space `EG` is not empty. -/
theorem nonempty_milnorJoin : Nonempty (MilnorJoin G) :=
  have := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := G))).2
  inferInstance

/-- The inclusion `X → X_G`, `x ↦ [e, x]`, of a fibre. -/
def fiberIncl (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    (e : MilnorJoin G) : of X ⟶ of (Space G X) :=
  ofHom ⟨fun x ↦ Quotient.mk _ (e, x), continuous_quotient_mk'.comp (by fun_prop)⟩

/-- **The Leray–Hirsch theorem for single spaces** (T. tom Dieck, *Transformation Groups*,
III.(1.14)): let `H*(X; k)` be free and finitely generated in every degree and let
`t : Hⁿ(X; k) → Hⁿ_G(X; k)` be linear maps with `j^* t = id` for the inclusion `j` of a fibre. Then
`u ⊗ v ↦ p_X^*(u) t(v)` is an isomorphism `H*(BG; k) ⊗ H*(X; k) ≅ H*_G(X; k)` of modules over
`H*(BG; k)`. -/
theorem exists_absoluteExtensionEquiv {e : MilnorJoin G}
    (t : ∀ n, CohomologyGroup k (of X) n →ₗ[k] CohomologyGroup k (of (Space G X)) n)
    (ht : ∀ n v, cohomologyMap (fiberIncl G X e) n (t n v) = v)
    (hfree : ∀ q, Module.Free k (CohomologyGroup k (of X) q))
    (hfin : ∀ q, Module.Finite k (CohomologyGroup k (of X) q)) :
    ∃ φ : (CohomologyRing k (of (MilnorJoin.Base G)) ⊗[k] CohomologyRing k (of X)) ≃ₗ[k]
        CohomologyRing k (of (Space G X)),
      (∀ (u : CohomologyRing k (of (MilnorJoin.Base G))) (q : ℕ) (v : CohomologyGroup k (of X) q),
        φ (u ⊗ₜ cohomologyOf q v) = cohomologyRingMap (projHom G X) u * cohomologyOf q (t q v)) ∧
      ∀ (a : CohomologyRing k (of (MilnorJoin.Base G))) z,
        φ (a • z) = cohomologyRingMap (projHom G X) a * φ z := by
  let A : SubMulAction G X := ⊥
  have h₁ : IsEmpty (pair A).snd := ⟨fun z ↦ Quotient.inductionOn z fun z ↦ z.2.2⟩
  have h₂ : IsEmpty (TopPair.ofSubset (X := of X) (A : Set X)).snd := ⟨fun x ↦ x.2⟩
  let b (q : ℕ) := Module.Free.chooseBasis k (CohomologyGroup k (of X) q)
  let E (q : ℕ) := forgetEquiv k (TopPair.ofSubset (X := of X) (A : Set X)) q
  let b' (q : ℕ) : Basis _ k (pairCohomology A k q) := (b q).map (E q).symm
  let c (q : ℕ) (i : Module.Free.ChooseBasisIndex k (CohomologyGroup k (of X) q)) :
    PairCohomology.Group k (pair A) q := (forgetEquiv k (pair A) q).symm (t q (b q i))
  have hc (q : ℕ) (i : Module.Free.ChooseBasisIndex k (CohomologyGroup k (of X) q)) :
      b' q i = PairLocalization.rel (ModuleCat.of k k) (fiberAt A e) q (c q i) := by
    refine (E q).injective ?_
    refine ((congrArg (E q) ((b q).map_apply (E q).symm i)).trans
      ((E q).apply_symm_apply (b q i))).trans ?_
    refine Eq.trans ?_ (PairLocalization.pull_forget (fiberAt A e) (c q i))
    refine (ht q (b q i)).symm.trans ?_
    exact congrArg (cohomologyMap (fiberIncl G X e) q)
      ((forgetEquiv k (pair A) q).apply_symm_apply (t q (b q i))).symm
  have hB := exists_basis_fiberAt A b' c e hc
  have h := exists_absoluteTensorEquiv_of_basis (P := pair A) (projHom G X) t b hB
  exact h

end Absolute

/-! ### Trivial actions -/

variable (hX : ∀ (g : G) (x : X), g • x = x)
include hX

/-- For a trivial action the projection `[e, x] ↦ x` of `EG ×_G X` to `X`. -/
def trivialProj : C(Space G X, X) :=
  ⟨Quotient.lift Prod.snd fun _ _ h ↦ by
    obtain ⟨g, rfl⟩ := h
    exact hX g _, continuous_quot_lift _ continuous_snd⟩

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The formula for the projection to `X`. -/
theorem trivialProj_mk (e : MilnorJoin G) (x : X) : trivialProj hX (Quotient.mk _ (e, x)) = x := rfl

/-- **Trivial actions** (T. tom Dieck, *Transformation Groups*, III.1, p. 180): the homeomorphism
`EG ×_G X ≅ BG × X`, `[e, x] ↦ ([e], x)`. -/
def trivialHomeomorph : Space G X ≃ₜ MilnorJoin.Base G × X :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (fun z ↦ (proj G X z, trivialProj hX z)) (by
      constructor
      · intro z w h
        induction z using Quotient.inductionOn with | _ z
        induction w using Quotient.inductionOn with | _ w
        obtain ⟨g, hg⟩ := Quotient.exact (congrArg Prod.fst h)
        exact Quotient.sound ⟨g, Prod.ext hg ((hX g _).trans (congrArg Prod.snd h).symm)⟩
      · rintro ⟨b, x⟩
        induction b using Quotient.inductionOn with | _ e
        exact ⟨Quotient.mk _ (e, x), rfl⟩))
    ((proj G X).continuous.prodMk (trivialProj hX).continuous) fun U hU ↦ by
      have h₁ := (isOpenQuotientMap_quotientMk (Γ := G) (T := MilnorJoin G)).prodMap
        (IsOpenQuotientMap.id (X := X))
      have h₂ := h₁.isOpenMap _ (hU.preimage (continuous_quotient_mk' (s := orbitRel G _)))
      refine (congrArg IsOpen ?_).mp h₂
      refine (image_image (fun z ↦ (proj G X z, trivialProj hX z)) (Quotient.mk (orbitRel G _))
        _).symm.trans ?_
      exact congrArg _ (image_preimage_eq U Quotient.mk_surjective)

/-- The projection `(X_G, A_G) → (X, A)` for a trivial action. -/
def trivialPair (A : SubMulAction G X) : pair A ⟶ TopPair.ofSubset (X := of X) (A : Set X) :=
  TopPair.ofHom (X := pair A) (Y := TopPair.ofSubset (X := of X) (A : Set X))
    (ofHom (trivialProj hX)) (ofHom (trivialProj (X := A) fun g x ↦ Subtype.ext (hX g x)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The fibre is a section of the projection. -/
theorem fiberAt_trivialPair (A : SubMulAction G X) (e : MilnorJoin G) :
    fiberAt A e ≫ trivialPair hX A = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

variable {k : Type} [CommRing k]

/-- For a trivial action the pullback along the projection `(X_G, A_G) → (X, A)` is a cohomology
extension of the fibre. -/
theorem isFiberExtension_trivialPair (A : SubMulAction G X) (e : MilnorJoin G) :
    IsFiberExtension A e fun n ↦ PairLocalization.rel (ModuleCat.of k k) (trivialPair hX A) n :=
  fun n v ↦ by
    have h₁ := TopPair.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (fiberAt A e) (trivialPair hX A) n
    rw [fiberAt_trivialPair] at h₁
    exact (ConcreteCategory.congr_hom h₁ v).symm.trans
      (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id _ n) v)

/-- **The Künneth formula for trivial actions** (T. tom Dieck, *Transformation Groups*, III.1,
p. 180) in degree `n`: if `H*(X, A; k)` is free and finitely generated in every degree, then
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X, A; k) → Hⁿ_G(X, A; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ pr^*(v)`, is
bijective. -/
theorem bijective_trivialKunneth (A : SubMulAction G X)
    (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) (n : ℕ) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} _ fun pq ↦
      extensionMap A (fun n ↦ PairLocalization.rel (ModuleCat.of k k) (trivialPair hX A) n)
        pq.1.1 pq.1.2 n pq.2) :=
  bijective_extensionMap (isFiberExtension_trivialPair hX A nonempty_milnorJoin.some) hfree hfin n

/-- **The Künneth formula for trivial actions** for the total cohomology (T. tom Dieck,
*Transformation Groups*, III.1, p. 180): if `H*(X, A; k)` is free and finitely generated in every
degree, `H*(BG; k) ⊗ H*(X, A; k) ≅ H*_G(X, A; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ pr^*(v)`, as modules over
`H*(BG; k)`. -/
theorem exists_trivialKunnethEquiv (A : SubMulAction G X)
    (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) :
    letI := SerrePages.pairPullbackModule (K := k) (P := pair A)
      (Y := of (MilnorJoin.Base G)) (projHom G X)
    ∃ φ : (CohomologyRing k (of (MilnorJoin.Base G)) ⊗[k] ⨁ q, pairCohomology A k q)
        ≃ₗ[CohomologyRing k (of (MilnorJoin.Base G))] PairCohomology.Total k (pair A),
      ∀ (p q n : ℕ) (h : p + q = n) (u : CohomologyGroup k (of (MilnorJoin.Base G)) p)
        (v : pairCohomology A k q),
        φ (cohomologyOf p u ⊗ₜ DirectSum.lof k ℕ (fun q ↦ pairCohomology A k q) q v) =
          PairCohomology.of n
            (baseAct A h u (PairLocalization.rel (ModuleCat.of k k) (trivialPair hX A) q v)) :=
  exists_extensionEquiv (isFiberExtension_trivialPair hX A nonempty_milnorJoin.some) hfree hfin

/-- **The Künneth formula for trivial actions as an isomorphism of algebras** (T. tom Dieck,
*Transformation Groups*, III.1, p. 180). Let `G` act trivially on `X` and let `H*(X; k)` be free and
finitely generated in every degree. The isomorphism `φ : H*(BG; k) ⊗ H*(X; k) ≅ H*_G(X; k)`,
`u ⊗ v ↦ p_X^*(u) pr^*(v)`, is linear over `H*(BG; k)`, preserves the unit, and is multiplicative
for the product `(u ⊗ v)(u' ⊗ v') = (-1)^{|v| |u'|} u u' ⊗ v v'` of graded algebras. -/
theorem exists_kunnethAlgebraEquiv (hfree : ∀ q, Module.Free k (CohomologyGroup k (of X) q))
    (hfin : ∀ q, Module.Finite k (CohomologyGroup k (of X) q)) :
    ∃ φ : (CohomologyRing k (of (MilnorJoin.Base G)) ⊗[k] CohomologyRing k (of X)) ≃ₗ[k]
        CohomologyRing k (of (Space G X)),
      (∀ u v, φ (u ⊗ₜ v) = cohomologyRingMap (projHom G X) u *
        cohomologyRingMap (ofHom (trivialProj hX)) v) ∧
      φ (1 ⊗ₜ 1) = 1 ∧
      (∀ (a : CohomologyRing k (of (MilnorJoin.Base G))) z,
        φ (a • z) = cohomologyRingMap (projHom G X) a * φ z) ∧
      ∀ (q p : ℕ) (u : CohomologyRing k (of (MilnorJoin.Base G))) (v : CohomologyGroup k (of X) q)
        (u' : CohomologyGroup k (of (MilnorJoin.Base G)) p) (v' : CohomologyRing k (of X)),
        φ (u ⊗ₜ cohomologyOf q v) * φ (cohomologyOf p u' ⊗ₜ v') =
          (-1 : ℤ) ^ (p * q) • φ ((u * cohomologyOf p u') ⊗ₜ (cohomologyOf q v * v')) := by
  let e : MilnorJoin G := nonempty_milnorJoin.some
  have h₀ : fiberIncl G X e ≫ ofHom (trivialProj hX) = 𝟙 _ := TopCat.ext fun _ ↦ rfl
  obtain ⟨φ, hφ, hφ'⟩ := exists_absoluteExtensionEquiv (e := e)
    (fun q ↦ cohomologyMap (K := k) (ofHom (trivialProj hX)) q)
    (fun n v ↦ by rw [← cohomologyMap_comp, h₀, cohomologyMap_id]) hfree hfin
  have h₁ u v : φ (u ⊗ₜ v) = cohomologyRingMap (projHom G X) u *
      cohomologyRingMap (ofHom (trivialProj hX)) v := by
    induction v using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add, mul_add]
    | of q v => exact (hφ u q v).trans (congrArg _ (cohomologyRingMap_of _ q v).symm)
  refine ⟨φ, h₁, ?_, hφ', fun q p u v u' v' ↦ ?_⟩
  · rw [h₁, map_one, map_one, one_mul]
  · rw [h₁, h₁, h₁, map_mul, map_mul, cohomologyRingMap_of, cohomologyRingMap_of]
    set a := cohomologyRingMap (projHom G X) u
    set b := cohomologyRingMap (ofHom (trivialProj hX)) v'
    set x := cohomologyMap (projHom G X) p u'
    set y := cohomologyMap (ofHom (trivialProj hX)) q v
    rw [mul_assoc a, ← mul_assoc (cohomologyOf q y), of_mul_of_comm x y, smul_mul_assoc,
      mul_smul_comm, mul_assoc a, ← mul_assoc (cohomologyOf p x)]

end JoinBorel

/-! ### Fields of coefficients -/

namespace JoinBorel

open MilnorJoin CartesianMonoidalCategory

/-- For a trivial action the isomorphism `EG ×_G X ≅ BG × X` of topological spaces. -/
def trivialIso {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
    [TopologicalSpace X] [MulAction G X]
    (hX : ∀ (g : G) (x : X), g • x = x) : of (Space G X) ≅ of (MilnorJoin.Base G) ⊗ of X :=
  TopCat.isoOfHomeo (X := of (Space G X)) (Y := of (MilnorJoin.Base G × X)) (trivialHomeomorph hX)

/-- **The Künneth formula for trivial actions, arbitrary spaces** (T. tom Dieck, *Transformation
Groups*, III.1, p. 180): let `k` be a field and let `H_p(BG; k)` be finite dimensional for all `p`.
For every space `X` with trivial action
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, the pullback of `u ⊗ v ↦ pr₁^*(u) ⌣ pr₂^*(v)`
along `EG ×_G X ≅ BG × X`, is bijective. -/
theorem bijective_kunnethCup_trivial {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type} [TopologicalSpace X] [MulAction G X]
    (hX : ∀ (g : G) (x : X), g • x = x) (k : Type) [Field k]
    (hG : ∀ p, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj (of (MilnorJoin.Base G)))) (n : ℕ) :
    Function.Bijective ((TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{0} k)) (trivialIso hX).hom n).hom ∘ₗ
      Volovikov.kunnethCup k (of (MilnorJoin.Base G)) (of X) n) := by
  let i := trivialIso hX
  have hiso : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) i.hom n) := by
    refine ⟨TopCat.singularCohomologyMap i.inv n, ?_, ?_⟩
    · rw [← TopCat.singularCohomologyMap_comp, Iso.inv_hom_id, TopCat.singularCohomologyMap_id]
    · rw [← TopCat.singularCohomologyMap_comp, Iso.hom_inv_id, TopCat.singularCohomologyMap_id]
  exact (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
    (R := 𝟙_ (ModuleCat.{0} k)) (k := k) (M := 𝟙_ (ModuleCat.{0} k)) i.hom n)).comp
      (Volovikov.bijective_kunnethCup k _ _ hG n)

end JoinBorel

end TopComb
