module

public import TopComb.Cohomology.ModTwo.CrossSquare
public import TopComb.Cohomology.ModTwo.HomogeneousBasis
public import TopComb.Cohomology.ModTwo.ProductDegrees
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker

@[expose] public section

/-!
# The pairing of the total cohomology and the total homology with coefficients in `𝔽₂`

Let `HomologySum X = ⨁ₙ Hₙ(X; 𝔽₂)` be the total singular homology of `X`. The evaluation of
cohomology classes on homology classes gives the pairing

`evalRing : H*(X; 𝔽₂) × H_*(X; 𝔽₂) → 𝔽₂`, `⟨x, w⟩ = ∑ₙ ⟨xₙ, wₙ⟩`,

which separates the elements on both sides (`evalRing_injective`, `evalRing_flip_injective`).

* `pushSum g`, the map induced by `g : X → Y`: `⟨x, g_* w⟩ = ⟨g^* x, w⟩` (`evalRing_pushSum`);
* `crossSum`, the cross product: `⟨a × b, u × v⟩ = ⟨a, u⟩ ⟨b, v⟩` (`evalRing_crossSum`);
* `capSum a`, the cap product with a class `a ∈ Hᵖ(X; 𝔽₂)`: `⟨y, w ∩ a⟩ = ⟨a y, w⟩`
  (`evalRing_capSum`);
* `basisOfPairing`: a family that is dual to a basis on the other side is a basis, if every element
  is orthogonal to all but finitely many elements of the given basis;
* `dualCohomologyBasis`, `homologyBasisOfDual`: dual bases of the total homology and the total
  cohomology of a space with finite dimensional cohomology groups;
* `exists_homologySum_of_dual`: the linear forms on the total cohomology that are evaluations;
* `surjective_pushHomology_iff_injective_pull`: the map `g_* : Hₙ(X) → Hₙ(Y)` is surjective if and
  only if `g^* : Hⁿ(Y) → Hⁿ(X)` is injective, for arbitrary spaces.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicTopology TauCeti Module Topology
open HomologicalComplex TopCat

namespace TopComb

/-! ### Dual families -/

section Algebra

variable {K M N I : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- **A family that is dual to a basis is a basis**: let `B : M × N → K` be a bilinear form such
that `B x y = 0` for all `y` implies `x = 0`, and let `n` be a basis of `N` such that for every
`x ∈ M` only finitely many of the values `B x (n i)` are nonzero. Then every family `m` in `M` with
`B (m i) (n j) = δ_{ij}` is a basis of `M`. -/
def basisOfPairing (B : M →ₗ[K] N →ₗ[K] K) (hB : Function.Injective B) (n : Basis I K N)
    (hfin : ∀ x, {i | B x (n i) ≠ 0}.Finite) (m : I → M) (hm : ∀ i, B (m i) (n i) = 1)
    (hm' : ∀ i j, i ≠ j → B (m i) (n j) = 0) : Basis I K M := by
  classical
  have key (l : I →₀ K) (j : I) : B (Finsupp.linearCombination K m l) (n j) = l j := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single j]
    · rw [map_smul, LinearMap.smul_apply, hm, smul_eq_mul, mul_one]
    · intro i _ hij
      rw [map_smul, LinearMap.smul_apply, hm' i j hij, smul_zero]
    · intro hj
      rw [Finsupp.notMem_support_iff.1 hj, zero_smul, map_zero, LinearMap.zero_apply]
  refine Basis.mk (v := m) ?_ ?_
  · rw [linearIndependent_iff]
    intro l hl
    ext j
    rw [← key l j, hl, map_zero, LinearMap.zero_apply, Finsupp.zero_apply]
  · intro x _
    let l : I →₀ K := Finsupp.onFinset (hfin x).toFinset (fun i ↦ B x (n i)) fun i hi ↦
      (hfin x).mem_toFinset.2 hi
    have h : Finsupp.linearCombination K m l = x := hB (n.ext fun j ↦ key l j)
    rw [← h, ← Finsupp.range_linearCombination]
    exact ⟨l, rfl⟩

@[simp] theorem basisOfPairing_apply (B : M →ₗ[K] N →ₗ[K] K) (hB : Function.Injective B)
    (n : Basis I K N) (hfin : ∀ x, {i | B x (n i) ≠ 0}.Finite) (m : I → M)
    (hm : ∀ i, B (m i) (n i) = 1) (hm' : ∀ i j, i ≠ j → B (m i) (n j) = 0) (i : I) :
    basisOfPairing B hB n hfin m hm hm' i = m i := by
  rw [basisOfPairing, Basis.mk_apply]

/-- The pairing of two direct sums that is given by a pairing in every degree. -/
def sumPairing {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] (e : ∀ n, A n →ₗ[K] Dual K (B n)) :
    (DirectSum ℕ A) →ₗ[K] (DirectSum ℕ B) →ₗ[K] K :=
  DirectSum.toModule K ℕ _ fun n ↦ (DirectSum.component K ℕ B n).dualMap ∘ₗ e n

theorem sumPairing_lof {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] (e : ∀ n, A n →ₗ[K] Dual K (B n)) (n : ℕ)
    (a : A n) (w : DirectSum ℕ B) : sumPairing e (DirectSum.lof K ℕ A n a) w = e n a (w n) := by
  rw [sumPairing, DirectSum.toModule_lof]
  rfl

/-- The bilinear map of two direct sums that is given by bilinear maps of the summands. -/
def sumBilinear {A B : ℕ → Type*} {C : Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [AddCommGroup C] [Module K C]
    (e : ∀ p q, A p →ₗ[K] B q →ₗ[K] C) : DirectSum ℕ A →ₗ[K] DirectSum ℕ B →ₗ[K] C :=
  DirectSum.toModule K ℕ _ fun p ↦ (DirectSum.toModule K ℕ _ fun q ↦ (e p q).flip).flip

theorem sumBilinear_lof {A B : ℕ → Type*} {C : Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module K (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [AddCommGroup C]
    [Module K C] (e : ∀ p q, A p →ₗ[K] B q →ₗ[K] C) (p q : ℕ) (a : A p) (b : B q) :
    sumBilinear e (DirectSum.lof K ℕ A p a) (DirectSum.lof K ℕ B q b) = e p q a b := by
  rw [sumBilinear, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof,
    LinearMap.flip_apply]

end Algebra

namespace Height

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### The total homology and the pairing -/

/-- The total singular homology `⨁ₙ Hₙ(X; 𝔽₂)`. -/
abbrev HomologySum (X : Type) [TopologicalSpace X] : Type := DirectSum ℕ fun n ↦ HomologyGroup X n

/-- A homology class of degree `n`, as an element of the total homology. -/
def hcls (n : ℕ) : HomologyGroup X n →ₗ[F] HomologySum X :=
  DirectSum.lof F ℕ (fun n ↦ HomologyGroup X n) n

@[simp] theorem hcls_apply_same (n : ℕ) (u : HomologyGroup X n) :
    (hcls n u : HomologySum X) n = u :=
  DirectSum.of_eq_same _ _

theorem hcls_apply_ne {n m : ℕ} (h : m ≠ n) (u : HomologyGroup X n) :
    (hcls n u : HomologySum X) m = 0 := DirectSum.of_eq_of_ne _ _ _ h

/-- Linear maps from the total homology that agree on homogeneous classes are equal. -/
theorem homologySum_hom_ext {M : Type*} [AddCommMonoid M] [Module F M]
    {φ ψ : HomologySum X →ₗ[F] M} (h : ∀ n u, φ (hcls n u) = ψ (hcls n u)) : φ = ψ :=
  DirectSum.linearMap_ext F fun n ↦ LinearMap.ext (h n)

/-- Linear maps from the total cohomology that agree on homogeneous classes are equal. -/
theorem hRing_hom_ext {M : Type*} [AddCommMonoid M] [Module F M]
    {φ ψ : HRing X →ₗ[F] M} (h : ∀ n a, φ (cls n a) = ψ (cls n a)) : φ = ψ :=
  DirectSum.linearMap_ext F fun n ↦ LinearMap.ext (h n)

/-- The isomorphism `dualEquiv` is given by the evaluation of cohomology on homology. -/
theorem dualEquiv_apply (n : ℕ) (a : H X n) (u : HomologyGroup X n) :
    dualEquiv X n a u = (TopCat.of X).singularKronecker F n a u :=
  ConcreteCategory.congr_hom
    ((TopCat.of X).singularKroneckerEquivOfProjectiveHomology_apply R R n a) u

/-- **The pairing `⟨x, w⟩ = ∑ₙ ⟨xₙ, wₙ⟩`** of the total cohomology with the total homology. -/
def evalRing : HRing X →ₗ[F] HomologySum X →ₗ[F] F :=
  sumPairing fun n ↦ (dualEquiv X n).toLinearMap

theorem evalRing_cls (n : ℕ) (a : H X n) (w : HomologySum X) :
    evalRing (cls n a) w = dualEquiv X n a (w n) :=
  sumPairing_lof (fun n ↦ (dualEquiv X n).toLinearMap) n a w

@[simp] theorem evalRing_cls_hcls (n : ℕ) (a : H X n) (u : HomologyGroup X n) :
    evalRing (cls n a) (hcls n u) = dualEquiv X n a u := by
  rw [evalRing_cls, hcls_apply_same]

theorem evalRing_cls_hcls_ne {n m : ℕ} (h : n ≠ m) (a : H X n) (u : HomologyGroup X m) :
    evalRing (cls n a) (hcls m u) = 0 := by
  rw [evalRing_cls, hcls_apply_ne h, map_zero]

theorem evalRing_hcls (m : ℕ) (x : HRing X) (u : HomologyGroup X m) :
    evalRing x (hcls m u) = dualEquiv X m (x m) u := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, DirectSum.add_apply, map_add,
      LinearMap.add_apply]
  | of n a =>
    change evalRing (cls n a) (hcls m u) = dualEquiv X m ((cls n a : HRing X) m) u
    by_cases h : m = n
    · subst h
      rw [evalRing_cls_hcls, cls_apply_same]
    · rw [evalRing_cls_hcls_ne (Ne.symm h), cls_apply_ne h, map_zero, LinearMap.zero_apply]

/-- A cohomology class is determined by its values on homology classes. -/
theorem evalRing_injective : Function.Injective (evalRing (X := X)) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦
    (dualEquiv X n).map_eq_zero_iff.1 (LinearMap.ext fun u ↦ by
      rw [← evalRing_hcls, hx, LinearMap.zero_apply, LinearMap.zero_apply])

/-- A homology class is determined by the values of the cohomology classes on it. -/
theorem evalRing_flip_injective : Function.Injective (evalRing (X := X)).flip :=
  (injective_iff_map_eq_zero _).2 fun w hw ↦ DFinsupp.ext fun n ↦
    (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ ↦ by
      obtain ⟨a, rfl⟩ := (dualEquiv X n).surjective φ
      rw [← evalRing_cls]
      exact LinearMap.congr_fun hw (cls n a)

theorem eq_of_evalRing {w w' : HomologySum X} (h : ∀ n a, evalRing (cls n a) w =
    evalRing (cls n a) w') : w = w' :=
  evalRing_flip_injective (hRing_hom_ext h)

/-! ### Induced maps -/

/-- The map `g_*` of the homology groups. -/
def pushHomology (g : C(X, Y)) (n : ℕ) : HomologyGroup X n →ₗ[F] HomologyGroup Y n :=
  (((singularHomologyFunctor (ModuleCat.{0} F) n).obj R).map (TopCat.ofHom g)).hom

/-- `⟨g^* a, u⟩ = ⟨a, g_* u⟩`. -/
theorem dualEquiv_pull (g : C(X, Y)) (n : ℕ) (a : H Y n) (u : HomologyGroup X n) :
    dualEquiv X n (Postnikov.pull g R n a) u = dualEquiv Y n a (pushHomology g n u) := by
  rw [dualEquiv_apply, dualEquiv_apply]
  exact ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality (TopCat.ofHom g) F n a) u

/-- The map `g_*` of the total homology. -/
def pushSum (g : C(X, Y)) : HomologySum X →ₗ[F] HomologySum Y := DirectSum.lmap (pushHomology g)

@[simp] theorem pushSum_apply (g : C(X, Y)) (w : HomologySum X) (n : ℕ) :
    pushSum g w n = pushHomology g n (w n) := rfl

@[simp] theorem pushSum_hcls (g : C(X, Y)) (n : ℕ) (u : HomologyGroup X n) :
    pushSum g (hcls n u) = hcls n (pushHomology g n u) := DirectSum.lmap_lof _ _ _

/-- **Adjunction**: `⟨x, g_* w⟩ = ⟨g^* x, w⟩`. -/
theorem evalRing_pushSum (g : C(X, Y)) (x : HRing Y) (w : HomologySum X) :
    evalRing x (pushSum g w) = evalRing (pullRing g x) w := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  | of n a =>
    change evalRing (cls n a) _ = evalRing (pullRing g (cls n a)) w
    rw [pullRing_cls, evalRing_cls, evalRing_cls, dualEquiv_pull, pushSum_apply]

/-- **The map `g_* : Hₙ(X; 𝔽₂) → Hₙ(Y; 𝔽₂)` is surjective if and only if
`g^* : Hⁿ(Y; 𝔽₂) → Hⁿ(X; 𝔽₂)` is injective.** -/
theorem surjective_pushHomology_iff_injective_pull (g : C(X, Y)) (n : ℕ) :
    Function.Surjective (pushHomology g n) ↔ Function.Injective (Postnikov.pull g R n) := by
  have h : (pushHomology g n).dualMap ∘ dualEquiv Y n = dualEquiv X n ∘ Postnikov.pull g R n :=
    funext fun a ↦ LinearMap.ext fun u ↦ (dualEquiv_pull g n a u).symm
  rw [← LinearMap.dualMap_injective_iff,
    ← Function.Injective.of_comp_iff' _ (dualEquiv Y n).bijective,
    h, Function.Injective.of_comp_iff (dualEquiv X n).injective]

/-! ### Cross products -/

/-- The homology cross product `u × v ∈ H_{p+q}(X × Y; 𝔽₂)` of homogeneous classes. -/
def homologyCross (p q : ℕ) : HomologyGroup X p →ₗ[F] HomologyGroup Y q →ₗ[F]
    HomologyGroup (X × Y) (p + q) :=
  singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of Y) p q (p + q) rfl

/-- The evaluation of an external product on a homology cross product of classes of different
degrees is zero. -/
theorem kronecker_cross_of_ne {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    (a : H X p') (b : H Y q') (x : ((singularChains F).obj (TopCat.of X)).homology p)
    (y : ((singularChains F).obj (TopCat.of Y)).homology q) :
    (TopCat.of (X × Y)).singularKronecker F n (cross h' a b)
        (singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of Y) p q n h x y) = 0 := by
  let Z := TopCat.of X ⊗ TopCat.of Y
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} F)).map (λ_ (𝟙_ (ModuleCat.{0} F))).inv).app
    (toSSet.obj Z)
  have hD : e ≫ Z.alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{0} F) ⊗ 𝟙_ _)) =
      Z.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} F))).inv := by
    simp [e, TauCeti.alexanderWhitneyDiagonal_def]
  let w := singularHomologyCross (TopCat.of X) (TopCat.of Y)
    (𝟙_ (ModuleCat.{0} F)) (𝟙_ _) p q n h (x ⊗ₜ y)
  let z := singularHomologyCrossBilinear F (TopCat.of X) (TopCat.of Y) p q n h x y
  have hz : HomologicalComplex.homologyMap e n z = w := by
    have h1 : z = ((singularHomologyFunctor (ModuleCat.{0} F) n).map (λ_ (𝟙_ _)).hom).app Z w :=
      singularHomologyCrossBilinear_apply F (TopCat.of X) (TopCat.of Y) p q n h x y
    rw [h1]
    change (((singularHomologyFunctor (ModuleCat.{0} F) n).map (λ_ (𝟙_ _)).hom).app Z ≫
      ((singularHomologyFunctor (ModuleCat.{0} F) n).map (λ_ (𝟙_ _)).inv).app Z) w = w
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  have hcup := TauCeti.ChainComplex.cup_precomp (k := F)
    (Z.alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{0} F) ⊗ 𝟙_ _))) (λ_ (𝟙_ _)).hom e p' q' n h'
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y)) p' a)
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y)) q' b)
  rw [hD, ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
    ← TauCeti.singularCross_eq_singularCup] at hcup
  have hxy := ConcreteCategory.congr_hom
    (singularHomologyCross_comp_singularKronecker_singularCross_of_ne
      (μ := (λ_ (𝟙_ (ModuleCat.{0} F))).hom) (k := F) (TopCat.of X) (TopCat.of Y) p q h h' hp a b)
    (x ⊗ₜ y)
  change (Z.singularKronecker F n (cross h' a b)) z = _
  rw [show cross h' a b = _ from hcup, singularKronecker_def]
  refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) _).trans ?_
  let K := Z.singularKronecker F n
    (TauCeti.singularCross F (TopCat.of X) (TopCat.of Y) (λ_ (𝟙_ (ModuleCat.{0} F))).hom
      p' q' n h' a b)
  have hK := LinearMap.congr_fun (Z.singularKronecker_def (R := 𝟙_ (ModuleCat.{0} F) ⊗ 𝟙_ _) F n)
    (TauCeti.singularCross F (TopCat.of X) (TopCat.of Y) (λ_ (𝟙_ (ModuleCat.{0} F))).hom
      p' q' n h' a b)
  refine Eq.trans ?_ ((congrArg (ConcreteCategory.hom K) hz).trans hxy)
  rw [show K = _ from hK]
  rfl

/-- **The cross product of the total homology groups.** -/
def crossSum : HomologySum X →ₗ[F] HomologySum Y →ₗ[F] HomologySum (X × Y) :=
  sumBilinear fun p q ↦ (homologyCross p q).compr₂ (hcls (p + q))

theorem crossSum_hcls (p q : ℕ) (u : HomologyGroup X p) (v : HomologyGroup Y q) :
    crossSum (hcls p u) (hcls q v) = hcls (p + q) (homologyCross p q u v) :=
  sumBilinear_lof (fun p q ↦ (homologyCross p q).compr₂ (hcls (p + q))) p q u v

private theorem evalRing_crossSum_hcls {p q p' q' : ℕ} (a : H X p') (b : H Y q')
    (u : HomologyGroup X p) (v : HomologyGroup Y q) :
    evalRing (pullRing (.fst : C(X × Y, X)) (cls p' a) * pullRing (.snd : C(X × Y, Y)) (cls q' b))
      (crossSum (hcls p u) (hcls q v)) =
        evalRing (cls p' a) (hcls p u) * evalRing (cls q' b) (hcls q v) := by
  rw [crossSum_hcls, pullRing_cls, pullRing_cls]
  by_cases h : p' + q' = p + q
  · rw [cls_mul h, evalRing_cls_hcls, dualEquiv_apply]
    by_cases hp : p = p'
    · obtain rfl := hp
      obtain rfl : q = q' := by omega
      rw [evalRing_cls_hcls, evalRing_cls_hcls, dualEquiv_apply, dualEquiv_apply]
      exact kronecker_cross rfl a b u v
    · rw [evalRing_cls_hcls_ne (Ne.symm hp), zero_mul]
      exact kronecker_cross_of_ne rfl h hp a b u v
  · rw [cls_mul rfl, evalRing_cls_hcls_ne h]
    by_cases hp : p' = p
    · rw [evalRing_cls_hcls_ne (n := q') (by omega), mul_zero]
    · rw [evalRing_cls_hcls_ne hp, zero_mul]

/-- **The evaluation of an external product on a cross product**:
`⟨pr₁^* x · pr₂^* y, u × v⟩ = ⟨x, u⟩ ⟨y, v⟩`. -/
theorem evalRing_crossSum (x : HRing X) (y : HRing Y) (u : HomologySum X) (v : HomologySum Y) :
    evalRing (pullRing (.fst : C(X × Y, X)) x * pullRing (.snd : C(X × Y, Y)) y) (crossSum u v) =
      evalRing x u * evalRing y v := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, zero_mul, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, add_mul, LinearMap.add_apply, hx, hx']
  | of p' a =>
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, mul_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, mul_add, LinearMap.add_apply, hx, hx']
  | of q' b =>
  induction u using DirectSum.induction_on with
  | zero => simp only [map_zero, zero_mul, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, add_mul, LinearMap.add_apply, hx, hx']
  | of p u =>
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | add x x' hx hx' => simp only [map_add, mul_add, hx, hx']
  | of q v => exact evalRing_crossSum_hcls a b u v

/-! ### Cap products -/

/-- The cap product `Hₙ(X; 𝔽₂) → H_{n-p}(X; 𝔽₂)`, `u ↦ u ∩ a` with a class `a ∈ Hᵖ(X; 𝔽₂)`. -/
def homologyCap {p q n : ℕ} (h : p + q = n) (a : H X p) :
    HomologyGroup X n →ₗ[F] HomologyGroup X q :=
  ((TopCat.of X).singularCap F (λ_ (𝟙_ (ModuleCat.{0} F))).inv
    (λ_ (𝟙_ (ModuleCat.{0} F))).hom p q n h a).hom

/-- `⟨b, u ∩ a⟩ = ⟨a ⌣ b, u⟩`. -/
theorem dualEquiv_homologyCap {p q n : ℕ} (h : p + q = n) (a : H X p) (b : H X q)
    (u : HomologyGroup X n) :
    dualEquiv X q b (homologyCap h a u) = dualEquiv X n (cup h a b) u := by
  rw [dualEquiv_apply, dualEquiv_apply]
  exact ConcreteCategory.congr_hom ((TopCat.of X).singularCap_comp_singularKronecker F
    (λ_ (𝟙_ (ModuleCat.{0} F))).inv p q n h a b) u

/-- The cap product `w ↦ w ∩ a` with a class `a ∈ Hᵖ(X; 𝔽₂)` on the total homology. It is zero on
the classes of degree less than `p`. -/
def capSum {p : ℕ} (a : H X p) : HomologySum X →ₗ[F] HomologySum X :=
  DirectSum.toModule F ℕ _ fun n ↦ if h : p ≤ n then
    hcls (n - p) ∘ₗ homologyCap (Nat.add_sub_cancel' h) a else 0

theorem capSum_hcls {p q n : ℕ} (h : p + q = n) (a : H X p) (u : HomologyGroup X n) :
    capSum a (hcls n u) = hcls q (homologyCap h a u) := by
  obtain rfl : q = n - p := by omega
  refine (DirectSum.toModule_lof F (M := fun n ↦ HomologyGroup X n) n u).trans ?_
  rw [dite_eq_left (Nat.le.intro h)]
  rfl

theorem capSum_hcls_of_lt {p n : ℕ} (h : n < p) (a : H X p) (u : HomologyGroup X n) :
    capSum a (hcls n u) = 0 := by
  refine (DirectSum.toModule_lof F (M := fun n ↦ HomologyGroup X n) n u).trans ?_
  rw [dite_eq_right h.not_ge, LinearMap.zero_apply]

/-- **The cap product is adjoint to the multiplication**: `⟨y, w ∩ a⟩ = ⟨a y, w⟩`. -/
theorem evalRing_capSum {p : ℕ} (a : H X p) (y : HRing X) (w : HomologySum X) :
    evalRing y (capSum a w) = evalRing (cls p a * y) w := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, mul_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, mul_add, LinearMap.add_apply, hx, hx']
  | of q b =>
  induction w using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | of n u =>
    change evalRing (cls q b) (capSum a (hcls n u)) = evalRing (cls p a * cls q b) (hcls n u)
    by_cases h : p + q = n
    · rw [capSum_hcls h, evalRing_cls_hcls, cls_mul h, evalRing_cls_hcls, dualEquiv_homologyCap]
    · rw [cls_mul rfl, evalRing_cls_hcls_ne h]
      rcases lt_or_ge n p with hn | hn
      · rw [capSum_hcls_of_lt hn, map_zero]
      · rw [capSum_hcls (Nat.add_sub_cancel' hn), evalRing_cls_hcls_ne (by omega)]

/-! ### Dual bases -/

section DualBasis

variable {I : Type*} {d : I → ℕ}

/-- The elements of a homogeneous basis of the total homology of degree `n`: there are finitely many
if `Hⁿ(X; 𝔽₂)` is finite dimensional. -/
theorem finite_homology_degree (hX : ∀ p, Module.Finite F (H X p)) {u : ∀ i, HomologyGroup X (d i)}
    (hu : LinearIndependent F fun i ↦ (hcls (d i) (u i) : HomologySum X)) (n : ℕ) :
    {i | d i = n}.Finite := by
  have := (finite_iff_homology n).1 (hX n)
  let u' (i : {i | d i = n}) : HomologyGroup X n := (hcls (d i) (u i) : HomologySum X) n
  have h : LinearIndependent F u' := by
    refine LinearIndependent.of_comp (hcls n) ?_
    have : hcls n ∘ u' = (fun i ↦ (hcls (d i) (u i) : HomologySum X)) ∘ Subtype.val :=
      funext fun ⟨i, hi⟩ ↦ by
        obtain rfl := hi
        simp [u']
    rw [this]
    exact hu.comp _ Subtype.val_injective
  exact Set.finite_coe_iff.1 h.finite

private theorem component_basis {b : Basis I F (HomologySum X)} {u : ∀ i, HomologyGroup X (d i)}
    (hb : ∀ i, b i = hcls (d i) (u i)) (n : ℕ) (j : I) [Decidable (d j = n)] :
    hcls n ((b j) n) = if d j = n then b j else 0 := by
  split_ifs with h
  · obtain rfl := h
    rw [hb, hcls_apply_same]
  · rw [hb, hcls_apply_ne (Ne.symm h), map_zero]

/-- **The basis of the total cohomology that is dual to a homogeneous basis of the total homology**,
for a space with finite dimensional cohomology groups. -/
theorem exists_dual_cohomologyBasis (hX : ∀ p, Module.Finite F (H X p))
    (b : Basis I F (HomologySum X)) {u : ∀ i, HomologyGroup X (d i)}
    (hb : ∀ i, b i = hcls (d i) (u i)) :
    ∃ (v : ∀ i, H X (d i)) (B : Basis I F (HRing X)), (∀ i, B i = cls (d i) (v i)) ∧
      (∀ i, evalRing (B i) (b i) = 1) ∧ ∀ i j, i ≠ j → evalRing (B i) (b j) = 0 := by
  classical
  let v (i : I) : H X (d i) := (dualEquiv X (d i)).symm
    (Finsupp.lapply i ∘ₗ b.repr.toLinearMap ∘ₗ hcls (d i))
  have hv (i j : I) : evalRing (cls (d i) (v i)) (b j) =
      b.repr (if d j = d i then b j else 0) i := by
    rw [evalRing_cls, LinearEquiv.apply_symm_apply, ← component_basis hb]
    rfl
  have h1 (i : I) : evalRing (cls (d i) (v i)) (b i) = 1 := by
    rw [hv, ite_eq_left rfl, b.repr_self, Finsupp.single_eq_same]
  have h2 (i j : I) (hij : i ≠ j) : evalRing (cls (d i) (v i)) (b j) = 0 := by
    rw [hv]
    split_ifs
    · rw [b.repr_self, Finsupp.single_eq_of_ne hij]
    · rw [map_zero, Finsupp.zero_apply]
  have hu : LinearIndependent F fun i ↦ (hcls (d i) (u i) : HomologySum X) := by
    simpa only [← hb] using b.linearIndependent
  have hfin (x : HRing X) : {i | evalRing x (b i) ≠ 0}.Finite := by
    refine ((DFinsupp.support x).finite_toSet.biUnion fun n _ ↦
      finite_homology_degree hX hu n).subset fun i hi ↦ ?_
    refine Set.mem_biUnion (x := d i) ?_ rfl
    refine DFinsupp.mem_support_iff.2 fun h ↦ hi ?_
    rw [hb, evalRing_hcls]
    exact (congrArg (fun a ↦ dualEquiv X (d i) a (u i)) h).trans (by
      rw [map_zero, LinearMap.zero_apply])
  refine ⟨v, basisOfPairing evalRing evalRing_injective b hfin _ h1 h2, fun i ↦
    basisOfPairing_apply _ _ _ _ _ _ _ i, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [basisOfPairing_apply, h1]
  · rw [basisOfPairing_apply, h2 i j hij]

/-- The classes of the basis of the total cohomology that is dual to a homogeneous basis of the
total homology. -/
def dualCohomologyClass (hX : ∀ p, Module.Finite F (H X p)) (b : Basis I F (HomologySum X))
    {u : ∀ i, HomologyGroup X (d i)} (hb : ∀ i, b i = hcls (d i) (u i)) (i : I) : H X (d i) :=
  (exists_dual_cohomologyBasis hX b hb).choose i

/-- The basis of the total cohomology that is dual to a homogeneous basis of the total homology. -/
def dualCohomologyBasis (hX : ∀ p, Module.Finite F (H X p)) (b : Basis I F (HomologySum X))
    {u : ∀ i, HomologyGroup X (d i)} (hb : ∀ i, b i = hcls (d i) (u i)) : Basis I F (HRing X) :=
  (exists_dual_cohomologyBasis hX b hb).choose_spec.choose

theorem dualCohomologyBasis_apply (hX : ∀ p, Module.Finite F (H X p))
    (b : Basis I F (HomologySum X)) {u : ∀ i, HomologyGroup X (d i)}
    (hb : ∀ i, b i = hcls (d i) (u i)) (i : I) :
    dualCohomologyBasis hX b hb i = cls (d i) (dualCohomologyClass hX b hb i) :=
  (exists_dual_cohomologyBasis hX b hb).choose_spec.choose_spec.1 i

theorem evalRing_dualCohomologyBasis [DecidableEq I] (hX : ∀ p, Module.Finite F (H X p))
    (b : Basis I F (HomologySum X)) {u : ∀ i, HomologyGroup X (d i)}
    (hb : ∀ i, b i = hcls (d i) (u i)) (i j : I) :
    evalRing (dualCohomologyBasis hX b hb i) (b j) = if i = j then 1 else 0 := by
  have h := (exists_dual_cohomologyBasis hX b hb).choose_spec.choose_spec.2
  split_ifs with hij
  · subst hij
    exact h.1 i
  · exact h.2 i j hij

/-- An element of the total homology is orthogonal to all but finitely many elements of a
homogeneous basis of the total cohomology. -/
theorem finite_evalRing_ne_zero (hX : ∀ p, Module.Finite F (H X p)) (B : Basis I F (HRing X))
    (hB : ∀ i, ∃ a, B i = cls (d i) a) (w : HomologySum X) :
    {i | evalRing (B i) w ≠ 0}.Finite := by
  classical
  have h (n : ℕ) : {i | d i = n}.Finite := by
    have := hX n
    exact Set.finite_coe_iff.1 (Module.Finite.finite_basis (degreeBasis B hB n))
  refine ((DFinsupp.support w).finite_toSet.biUnion fun n _ ↦ h n).subset fun i hi ↦ ?_
  refine Set.mem_biUnion (x := d i) ?_ rfl
  refine DFinsupp.mem_support_iff.2 fun h ↦ hi ?_
  obtain ⟨a, ha⟩ := hB i
  rw [ha, evalRing_cls]
  exact (congrArg _ h).trans (map_zero _)

/-- **A family of homology classes that is dual to a homogeneous basis of the total cohomology is a
basis of the total homology**, for a space with finite dimensional cohomology groups. -/
def homologyBasisOfDual (hX : ∀ p, Module.Finite F (H X p)) (B : Basis I F (HRing X))
    (hB : ∀ i, ∃ a, B i = cls (d i) a) (w : I → HomologySum X)
    (h1 : ∀ i, evalRing (B i) (w i) = 1) (h2 : ∀ i j, i ≠ j → evalRing (B j) (w i) = 0) :
    Basis I F (HomologySum X) :=
  basisOfPairing evalRing.flip evalRing_flip_injective B (finite_evalRing_ne_zero hX B hB) w h1 h2

@[simp] theorem homologyBasisOfDual_apply (hX : ∀ p, Module.Finite F (H X p))
    (B : Basis I F (HRing X)) (hB : ∀ i, ∃ a, B i = cls (d i) a) (w : I → HomologySum X)
    (h1 : ∀ i, evalRing (B i) (w i) = 1) (h2 : ∀ i j, i ≠ j → evalRing (B j) (w i) = 0) (i : I) :
    homologyBasisOfDual hX B hB w h1 h2 i = w i := basisOfPairing_apply _ _ _ _ _ _ _ i

/-- Every linear form on a finite dimensional cohomology group is the evaluation on a homology
class. -/
theorem exists_homology_of_dual {n : ℕ} [Module.Finite F (H X n)] (φ : Dual F (H X n)) :
    ∃ u : HomologyGroup X n, ∀ a, dualEquiv X n a u = φ a := by
  have := (finite_iff_homology (X := X) n).1 inferInstance
  refine ⟨(evalEquiv F (HomologyGroup X n)).symm (φ ∘ₗ (dualEquiv X n).symm.toLinearMap),
    fun a ↦ ?_⟩
  rw [apply_evalEquiv_symm_apply]
  exact congrArg φ ((dualEquiv X n).symm_apply_apply a)

/-- Every linear form on the total cohomology that is nonzero on finitely many elements of a
homogeneous basis is the evaluation on an element of the total homology. -/
theorem exists_homologySum_of_dual (hX : ∀ p, Module.Finite F (H X p)) (B : Basis I F (HRing X))
    (hB : ∀ i, ∃ a, B i = cls (d i) a) (φ : HRing X →ₗ[F] F) (hφ : {i | φ (B i) ≠ 0}.Finite) :
    ∃ w : HomologySum X, ∀ x, evalRing x w = φ x := by
  classical
  have h (i : I) : ∃ u : HomologyGroup X (d i), ∀ a, dualEquiv X (d i) a u =
      B.repr (cls (d i) a) i := by
    have := hX (d i)
    exact exists_homology_of_dual (Finsupp.lapply i ∘ₗ B.repr.toLinearMap ∘ₗ cls (d i))
  choose u hu using h
  have h1 (i j : I) : evalRing (B j) (hcls (d i) (u i)) = if i = j then 1 else 0 := by
    rw [evalRing_hcls, hu]
    obtain ⟨a, ha⟩ := hB j
    by_cases hij : d j = d i
    · rw [← hij, ha, cls_apply_same, ← ha, B.repr_self, Finsupp.single_apply]
      simp only [eq_comm]
    · rw [ha, cls_apply_ne (Ne.symm hij), map_zero, map_zero, Finsupp.zero_apply,
        ite_eq_right fun h ↦ hij (congrArg d h.symm)]
  refine ⟨∑ i ∈ hφ.toFinset, φ (B i) • hcls (d i) (u i), fun x ↦ ?_⟩
  refine LinearMap.congr_fun (f := evalRing.flip _) (B.ext fun j ↦ ?_) x
  rw [LinearMap.flip_apply, map_sum, Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero], Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · by_contra h
    exact hj (hφ.mem_toFinset.2 (Ne.symm h))

end DualBasis

end Height

end TopComb
