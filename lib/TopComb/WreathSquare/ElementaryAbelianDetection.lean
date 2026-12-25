module

public import TopComb.WreathSquare.InfiniteTower
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.Volovikov.Kunneth
public import TauCeti.Algebra.GroupAction.Prod
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

/-!
# Detection of mod-2 cohomology by elementary abelian subgroups

A group `G` is *detected by its elementary abelian 2-subgroups*
(`GroupCohomologyTwo.DetectedByElementaryAbelian`) if a class of `Hⁿ(BG; 𝔽₂)`, `n ≥ 0`, is zero as
soon as its restrictions to all subgroups `A` with `a² = 1` for all `a ∈ A` are zero.

* `eq_zero_of_groupRes_wreath`: for a finite group `G`, **a class of the wreath product
  `(G × G) ⋊ ℤ/2` that restricts to zero on `G × G` and on `G × ℤ/2` is zero.** This is Lemma 7.19
  of arXiv:2004.12350 for `p = 2`, which goes back to D. Quillen, *The Adams conjecture* (1971).
* `DetectedByElementaryAbelian.prod`, `DetectedByElementaryAbelian.wreath`,
  `DetectedByElementaryAbelian.of_odd_index_range`: products, wreath products with `ℤ/2`, and groups
  with a detected subgroup of odd index are detected.
* `detected_iteratedWreath`: **the iterated wreath products `𝒮_m` of `ℤ/2` are detected by their
  elementary abelian 2-subgroups.**
* `detected_perm`: **the symmetric groups are detected by their elementary abelian 2-subgroups.**
  This is Theorem 7.21 of arXiv:2004.12350 for `p = 2`.

The reference is Section 7.4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open TauCeti MulAction Module
open scoped TauCeti.IndependentProd
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

open Height

/-! ### Coefficients in the cohomology of a product -/

namespace Height

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {J : Type*} [DecidableEq J]

/-- The external product with a fixed class of `Y`, as a linear map. -/
def crossRight (y : HRing Y) : HRing X →ₗ[F] HRing (X × Y) :=
  (LinearMap.mulRight F (pullRing (.snd : C(X × Y, Y)) y)).comp
    (pullLinear (.fst : C(X × Y, X)))

theorem crossRight_apply (x : HRing X) (y : HRing Y) : crossRight y x = crossRing x y := rfl

/-- For a basis `c_j` of `H*(Y; 𝔽₂)` every class of `X × Y` is a sum of products `a_j × c_j` with
classes `a_j` of `X`. This is the linear map that sends the class to `a_j`. -/
def crossCoefficient (hY : ∀ p, Module.Finite F (H Y p)) (c : Basis J F (HRing Y)) (j : J) :
    HRing (X × Y) →ₗ[F] HRing X :=
  (crossBasis hY (Basis.ofVectorSpace F (HRing X)) c).constr F fun q ↦
    if q.2 = j then Basis.ofVectorSpace F (HRing X) q.1 else 0

variable (hY : ∀ p, Module.Finite F (H Y p)) (c : Basis J F (HRing Y))

@[simp] theorem crossCoefficient_crossRing (j j' : J) (x : HRing X) :
    crossCoefficient hY c j (crossRing x (c j')) = if j' = j then x else 0 := by
  let b := Basis.ofVectorSpace F (HRing X)
  have h : (crossCoefficient hY c j).comp (crossRight (c j')) =
      if j' = j then LinearMap.id else (0 : HRing X →ₗ[F] HRing X) := by
    refine b.ext fun i ↦ ?_
    change crossCoefficient hY c j (crossRing (b i) (c j')) = _
    rw [← crossBasis_apply hY, crossCoefficient, Basis.constr_basis]
    split_ifs <;> rfl
  have h1 := LinearMap.congr_fun h x
  refine h1.trans ?_
  split_ifs <;> rfl

/-- The coefficients are natural in `X`. -/
theorem crossCoefficient_pullRing (f : C(Z, X)) (j : J) (z : HRing (X × Y)) :
    crossCoefficient hY c j (pullRing (f.prodMap (.id Y)) z) =
      pullRing f (crossCoefficient hY c j z) := by
  let b := Basis.ofVectorSpace F (HRing X)
  have h : (crossCoefficient hY c j).comp (pullLinear (f.prodMap (.id Y))) =
      (pullLinear f).comp (crossCoefficient hY c j) := by
    refine (crossBasis hY b c).ext fun ⟨i, j'⟩ ↦ ?_
    change crossCoefficient hY c j (pullRing _ (crossBasis hY b c (i, j'))) =
      pullRing f (crossCoefficient hY c j (crossBasis hY b c (i, j')))
    rw [crossBasis_apply, pullRing_prodMap_crossRing, pullRing_id, crossCoefficient_crossRing,
      crossCoefficient_crossRing]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  exact LinearMap.congr_fun h z

/-- A class of `X × Y` is zero if all its coefficients are. -/
theorem eq_zero_of_crossCoefficient {z : HRing (X × Y)}
    (h : ∀ j, crossCoefficient hY c j z = 0) : z = 0 := by
  let b := Basis.ofVectorSpace F (HRing X)
  let B := crossBasis hY b c
  have h1 (i j) : B.repr z (i, j) = b.repr (crossCoefficient hY c j z) i := by
    have h2 : (Finsupp.lapply (i, j)).comp B.repr.toLinearMap =
        ((Finsupp.lapply i).comp b.repr.toLinearMap).comp (crossCoefficient hY c j) := by
      refine B.ext fun ⟨i', j'⟩ ↦ ?_
      change B.repr (B (i', j')) (i, j) = b.repr (crossCoefficient hY c j (B (i', j'))) i
      rw [Basis.repr_self, crossBasis_apply, crossCoefficient_crossRing]
      by_cases hj : j' = j
      · subst hj
        rw [ite_eq_left rfl, Basis.repr_self]
        by_cases hi : i' = i
        · rw [hi, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne fun h ↦ hi (Prod.mk_inj.mp h).1.symm,
            Finsupp.single_eq_of_ne fun h ↦ hi h.symm]
      · rw [ite_eq_right hj, map_zero, Finsupp.zero_apply,
          Finsupp.single_eq_of_ne fun h ↦ hj (Prod.mk_inj.mp h).2.symm]
    exact LinearMap.congr_fun h2 z
  refine B.repr.map_eq_zero_iff.mp (Finsupp.ext fun ⟨i, j⟩ ↦ ?_)
  rw [h1, h, map_zero, Finsupp.zero_apply, Finsupp.zero_apply]

omit [DecidableEq J] in
include hY in
/-- **The Künneth formula and families of maps.** Let `f_i : Z_i → X` be maps such that a class of
`X` is zero if all its pullbacks along the maps `f_i` are zero. Then the maps `f_i × id_Y` have the
same property, if the groups `Hᵖ(Y; 𝔽₂)` are finite dimensional. -/
theorem eq_zero_of_pull_prodMap_id {I : Type*} {Z : I → Type} [∀ i, TopologicalSpace (Z i)]
    (f : ∀ i, C(Z i, X)) (hf : ∀ n (x : H X n), (∀ i, pull (f i) R n x = 0) → x = 0) {n : ℕ}
    {x : H (X × Y) n} (hx : ∀ i, pull ((f i).prodMap (.id Y)) R n x = 0) : x = 0 := by
  classical
  let c := Basis.ofVectorSpace F (HRing Y)
  refine cls_injective n ((eq_zero_of_crossCoefficient hY c fun j ↦ ?_).trans (map_zero _).symm)
  refine DFunLike.ext _ _ fun m ↦ hf m _ fun i ↦ ?_
  have h : pullRing (f i) (crossCoefficient hY c j (cls n x)) = 0 := by
    rw [← crossCoefficient_pullRing, pullRing_cls, hx, map_zero, map_zero]
  rw [← pullRing_apply, h]
  rfl

end Height

namespace GroupCohomologyTwo

open WreathSquare (Wreath swapAut)

variable {G K : Type} [Group G] [Group K]

/-- The cohomology groups of a finite group are finite. -/
theorem finite_cohomology_classifyingSpace [Finite G] (n : ℕ) :
    Module.Finite F (H (classifyingSpace G) n) := by
  have := Volovikov.finite_singularHomology_classifyingSpace F G n
  exact Module.Finite.equiv
    (singularCohomologyDualEquiv F (TopCat.of (classifyingSpace G)) n).symm

/-! ### Products and wreath products as groups of covering space actions -/

section Covering

variable {X B X' B' : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X']
  [TopologicalSpace B'] [MulAction G X] [MulAction K X']

/-- The product of two covering space actions is a covering space action. -/
theorem isQuotientCoveringMap_prodMap {q : X → B} {q' : X' → B'} (hq : IsQuotientCoveringMap q G)
    (hq' : IsQuotientCoveringMap q' K) : IsQuotientCoveringMap (Prod.map q q') (G × K) where
  toIsQuotientMap := by
    have h : IsOpenQuotientMap q :=
      ⟨hq.surjective, hq.continuous, hq.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
    have h' : IsOpenQuotientMap q' :=
      ⟨hq'.surjective, hq'.continuous, hq'.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
    exact (h.prodMap h').isQuotientMap
  continuous_const_smul g := (hq.continuous_const_smul g.1).prodMap (hq'.continuous_const_smul g.2)
  apply_eq_iff_mem_orbit {x y} := by
    refine Prod.ext_iff.trans ((and_congr hq.apply_eq_iff_mem_orbit
      hq'.apply_eq_iff_mem_orbit).trans ⟨?_, ?_⟩)
    · rintro ⟨⟨g, hg⟩, ⟨k, hk⟩⟩
      exact ⟨(g, k), Prod.ext hg hk⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, rfl⟩, ⟨g.2, rfl⟩⟩
  disjoint x := by
    obtain ⟨U, hU, h⟩ := hq.disjoint x.1
    obtain ⟨V, hV, h'⟩ := hq'.disjoint x.2
    refine ⟨U ×ˢ V, prod_mem_nhds hU hV, ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hg⟩
    exact Prod.ext (h _ ⟨_, ⟨y.1, hy.1, rfl⟩, hg.1⟩) (h' _ ⟨_, ⟨y.2, hy.2, rfl⟩, hg.2⟩)

end Covering

/-- The homomorphism `G × ℤ/2 → (G × G) ⋊ ℤ/2`, `(g, u) ↦ (g, g) u`. -/
def wreathDiagonal (G : Type) [Group G] : G × ℤˣ →* Wreath G where
  toFun p := ⟨(p.1, p.1), p.2⟩
  map_one' := rfl
  map_mul' p p' := by
    refine SemidirectProduct.ext ?_ rfl
    change (p.1 * p'.1, p.1 * p'.1) = (p.1, p.1) * swapAut G p.2 (p'.1, p'.1)
    rcases Int.units_eq_one_or p.2 with h | h <;> rw [h]
    · rw [map_one]
      rfl
    · rfl

theorem wreathDiagonal_injective : Function.Injective (wreathDiagonal G) := fun _ _ h ↦
  Prod.ext (congrArg (fun w : Wreath G ↦ w.left.1) h) (congrArg (fun w : Wreath G ↦ w.right) h)

/-- **Detection for the wreath product with `ℤ/2`.** Let `G` be a finite group. A class of
`(G × G) ⋊ ℤ/2` that restricts to zero on the subgroups `G × G` and `G × ℤ/2` is zero. This is Lemma
7.19 of arXiv:2004.12350 for `p = 2`. -/
theorem eq_zero_of_groupRes_wreath [Finite G] {n : ℕ} {x : H (classifyingSpace (Wreath G)) n}
    (h₁ : groupRes (SemidirectProduct.inl : G × G →* Wreath G) n x = 0)
    (h₂ : groupRes (wreathDiagonal G) n x = 0) : x = 0 := by
  let q : C(universalGSpace G, classifyingSpace G) :=
    ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  have hq : IsQuotientCoveringMap q G := isQuotientCoveringMap_classifyingSpaceProj G
  have hw := InfiniteWreathSquare.isQuotientCoveringMap_wreath hq
  obtain ⟨s⟩ : Nonempty InfiniteSphere := inferInstance
  refine (freeModelEquiv hw n).injective ?_
  rw [map_zero]
  refine InfiniteWreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal
    finite_cohomology_classifyingSpace s ?_ ?_
  · refine (pull_freeModelEquiv hw (isQuotientCoveringMap_prodMap hq hq) SemidirectProduct.inl
      (InfiniteWreathSquare.Cover.slice _ s) (fun g p ↦ ?_) _ (fun _ ↦ rfl) n x).trans ?_
    · exact congrArg (InfiniteWreathSquare.pairAct g) (one_smul ℤˣ
        (InfiniteWreathSquare.Cover.slice _ s p)).symm
    · rw [h₁, map_zero]
  · refine (pull_freeModelEquiv hw
      (isQuotientCoveringMap_prodMap hq InfiniteSphere.isQuotientCoveringMap_projection)
      (wreathDiagonal G) (InfiniteWreathSquare.Cover.diagonal _) (fun g p ↦ ?_) _
      (fun p ↦ InfiniteWreathSquare.diagonal_projection (q p.1) p.2) n x).trans ?_
    · obtain ⟨g, u⟩ := g
      rcases Int.units_eq_one_or u with rfl | rfl
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        exact (InfiniteWreathSquare.toSphere_wreath_smul (wreathDiagonal G (g, 1))
          (InfiniteWreathSquare.Cover.diagonal _ p)).symm
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        exact (InfiniteWreathSquare.toSphere_wreath_smul (wreathDiagonal G (g, -1))
          (InfiniteWreathSquare.Cover.diagonal _ p)).symm
    · rw [h₂, map_zero]

/-- **Detection for products.** Let `φ_i : A_i → G` be homomorphisms such that a class of `G` is
zero if all its restrictions along them are zero. Then the homomorphisms `φ_i × id : A_i × K →
G × K` have the same property, for a finite group `K`. -/
theorem eq_zero_of_groupRes_prodMap_of_family [Finite K] {I : Type*} {A : I → Type}
    [∀ i, Group (A i)] (φ : ∀ i, A i →* G)
    (hφ : ∀ (n : ℕ) (x : H (classifyingSpace G) n), (∀ i, groupRes (φ i) n x = 0) → x = 0) {n : ℕ}
    {x : H (classifyingSpace (G × K)) n}
    (hx : ∀ i, groupRes ((φ i).prodMap (.id K)) n x = 0) : x = 0 := by
  have hq := isQuotientCoveringMap_classifyingSpaceProj G
  have hq' := isQuotientCoveringMap_classifyingSpaceProj K
  refine (freeModelEquiv (isQuotientCoveringMap_prodMap hq hq') n).injective ?_
  rw [map_zero]
  refine eq_zero_of_pull_prodMap_id finite_cohomology_classifyingSpace
    (fun i ↦ (φ i).classifyingSpaceMap) hφ fun i ↦ ?_
  refine (pull_freeModelEquiv (isQuotientCoveringMap_prodMap hq hq')
    (isQuotientCoveringMap_prodMap (isQuotientCoveringMap_classifyingSpaceProj (A i)) hq')
    ((φ i).prodMap (.id K)) ((φ i).universalGSpaceMap.prodMap (.id _))
    (fun g p ↦ Prod.ext ((φ i).universalGSpaceMap_smul g.1 p.1) rfl) _
    (fun p ↦ Prod.ext ((φ i).classifyingSpaceMap_proj p.1) rfl) n x).trans ?_
  rw [hx i, map_zero]

/-! ### Groups that are detected by their elementary abelian subgroups -/

/-- **Detection by elementary abelian 2-subgroups**: a class of `Hⁿ(BG; 𝔽₂)` is zero if its
restrictions to all subgroups `A` of `G` with `a² = 1` for all `a ∈ A` are zero. -/
def DetectedByElementaryAbelian (G : Type) [Group G] : Prop :=
  ∀ (n : ℕ) (x : H (classifyingSpace G) n),
    (∀ A : Subgroup G, (∀ a ∈ A, a * a = 1) → groupRes A.subtype n x = 0) → x = 0

/-- If the restrictions of a class to the elementary abelian 2-subgroups are zero, then so are the
restrictions along all homomorphisms of groups with `a² = 1` for all elements `a`. -/
theorem groupRes_eq_zero_of_elementary {n : ℕ} {x : H (classifyingSpace G) n}
    (hx : ∀ A : Subgroup G, (∀ a ∈ A, a * a = 1) → groupRes A.subtype n x = 0)
    (hK : ∀ a : K, a * a = 1) (φ : K →* G) : groupRes φ n x = 0 := by
  rw [show φ = φ.range.subtype.comp φ.rangeRestrict from MonoidHom.ext fun _ ↦ rfl, groupRes_comp,
    hx, map_zero]
  rintro _ ⟨a, rfl⟩
  rw [← map_mul, hK, map_one]

namespace DetectedByElementaryAbelian

/-- A group with `a² = 1` for all elements `a` is detected by its elementary abelian subgroups. -/
theorem of_elementary (h : ∀ a : G, a * a = 1) : DetectedByElementaryAbelian G := fun n x hx ↦
  (groupRes_id n x).symm.trans (groupRes_eq_zero_of_elementary hx h _)

/-- **Subgroups of odd index.** If there is an injective homomorphism `φ : K → G` with image of odd
index, and `K` is detected by its elementary abelian 2-subgroups, then so is `G`. -/
theorem of_odd_index_range (hK : DetectedByElementaryAbelian K) (φ : K →* G)
    (hφ : Function.Injective φ) (h : Odd φ.range.index) : DetectedByElementaryAbelian G :=
  fun n x hx ↦ groupRes_injective_of_odd_index_range φ hφ h n <|
    (hK n _ fun A hA ↦ by
      rw [← groupRes_comp]
      exact groupRes_eq_zero_of_elementary hx (fun a ↦ Subtype.ext (hA a a.2)) _).trans
    (map_zero _).symm

theorem of_mulEquiv (hK : DetectedByElementaryAbelian K) (e : K ≃* G) :
    DetectedByElementaryAbelian G :=
  hK.of_odd_index_range (e : K →* G) e.injective (by
    rw [MonoidHom.range_eq_top.mpr e.surjective, Subgroup.index_top]
    exact odd_one)

/-- A class of `G × K` is zero if its restrictions to the products `A × K` are zero, for the
elementary abelian 2-subgroups `A` of `G`. -/
theorem eq_zero_of_groupRes_prodMap_id [Finite K] (hG : DetectedByElementaryAbelian G) {n : ℕ}
    {x : H (classifyingSpace (G × K)) n}
    (hx : ∀ A : Subgroup G, (∀ a ∈ A, a * a = 1) →
      groupRes (A.subtype.prodMap (.id K)) n x = 0) : x = 0 :=
  eq_zero_of_groupRes_prodMap_of_family
    (fun A : {A : Subgroup G // ∀ a ∈ A, a * a = 1} ↦ A.1.subtype)
    (fun n x h ↦ hG n x fun A hA ↦ h ⟨A, hA⟩) fun A ↦ hx A.1 A.2

/-- **Products** of finite groups that are detected by their elementary abelian 2-subgroups are
detected by their elementary abelian 2-subgroups. -/
theorem prod [Finite G] [Finite K] (hG : DetectedByElementaryAbelian G)
    (hK : DetectedByElementaryAbelian K) : DetectedByElementaryAbelian (G × K) := fun n x hx ↦ by
  refine hG.eq_zero_of_groupRes_prodMap_id fun A hA ↦ ?_
  let e : K × A ≃* A × K := MulEquiv.prodComm
  refine groupRes_injective_of_mulEquiv e n ?_
  rw [map_zero]
  refine hK.eq_zero_of_groupRes_prodMap_id fun B hB ↦ ?_
  rw [← groupRes_comp, ← groupRes_comp]
  refine groupRes_eq_zero_of_elementary hx (K := B × A) (fun p ↦ ?_) _
  exact Prod.ext (Subtype.ext (hB _ p.1.2)) (Subtype.ext (hA _ p.2.2))

/-- **Wreath products with `ℤ/2`** of finite groups that are detected by their elementary abelian
2-subgroups are detected by their elementary abelian 2-subgroups. -/
theorem wreath [Finite G] (hG : DetectedByElementaryAbelian G) :
    DetectedByElementaryAbelian (Wreath G) := fun n x hx ↦ by
  have hu : ∀ u : ℤˣ, u * u = 1 := fun u ↦ Int.units_mul_self u
  refine eq_zero_of_groupRes_wreath (hG.prod hG n _ fun A hA ↦ ?_)
    ((hG.prod (of_elementary hu)) n _ fun A hA ↦ ?_)
  all_goals
    rw [← groupRes_comp]
    exact groupRes_eq_zero_of_elementary hx (fun a ↦ Subtype.ext (hA a a.2)) _

end DetectedByElementaryAbelian

open WreathTower

/-- **The iterated wreath products `𝒮_m` of `ℤ/2` are detected by their elementary abelian
2-subgroups.** -/
theorem detected_iteratedWreath (m : ℕ) : DetectedByElementaryAbelian (IteratedWreath m) := by
  induction m with
  | zero => exact .of_elementary fun _ ↦ rfl
  | succ m ih => exact ih.wreath

/-! ### Symmetric groups -/

/-- The binomial coefficient of `2^t + e` over `2^t` is odd for `e < 2^t`. -/
theorem odd_choose_two_pow_add (t e : ℕ) (he : e < 2 ^ t) : Odd ((2 ^ t + e).choose (2 ^ t)) := by
  induction t generalizing e with
  | zero =>
    obtain rfl : e = 0 := by simpa using he
    exact ⟨0, rfl⟩
  | succ t ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 ^ (t + 1) + e)
      (k := 2 ^ (t + 1))
    rw [show 2 ^ (t + 1) % 2 = 0 by omega, Nat.choose_zero_right, one_mul,
      show (2 ^ (t + 1) + e) / 2 = 2 ^ t + e / 2 by omega,
      show 2 ^ (t + 1) / 2 = 2 ^ t by omega] at h
    have h1 : (2 ^ t + e / 2).choose (2 ^ t) % 2 = 1 := Nat.odd_iff.mp (ih (e / 2) (by omega))
    exact Nat.odd_iff.mpr (Eq.trans h h1)

/-- The embedding `Sym(a) × Sym(b) → Sym(a + b)`. -/
def permProdHom (a b : ℕ) :
    Equiv.Perm (Fin a) × Equiv.Perm (Fin b) →* Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom (Fin a) (Fin b))

theorem permProdHom_injective (a b : ℕ) : Function.Injective (permProdHom a b) :=
  finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective

/-- The index of `Sym(a) × Sym(b)` in `Sym(a + b)` is a binomial coefficient. -/
theorem index_range_permProdHom (a b : ℕ) : (permProdHom a b).range.index = (a + b).choose a := by
  have h := (permProdHom a b).range.card_mul_index
  rw [← Nat.card_congr (MonoidHom.ofInjective (permProdHom_injective a b)).toEquiv, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin, Nat.card_fin] at h
  refine Nat.eq_of_mul_eq_mul_left (mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
    (h.trans ?_)
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  ring

/-- The symmetric group on `2^m` letters is detected by its elementary abelian 2-subgroups. -/
theorem detected_perm_two_pow (m : ℕ) : DetectedByElementaryAbelian (Equiv.Perm (Fin (2 ^ m))) :=
  (detected_iteratedWreath m).of_odd_index_range (sylowHom m) (sylowHom_injective m)
    (odd_index_range_sylowHom m)

/-- **The symmetric groups are detected by their elementary abelian 2-subgroups.** This is Theorem
7.21 of arXiv:2004.12350 for `p = 2`. The proof there uses Theorem 7.20; here it is by induction,
since `Sym(2^t) × Sym(e)` has odd index in `Sym(2^t + e)` for `e < 2^t`. -/
theorem detected_perm (n : ℕ) : DetectedByElementaryAbelian (Equiv.Perm (Fin n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact .of_elementary fun _ ↦ Subsingleton.elim _ _
    have h1 := Nat.pow_log_le_self 2 hn.ne'
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    generalize Nat.log 2 n = t at h1 h2
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h3 : 0 < 2 ^ t := by positivity
    refine ((detected_perm_two_pow t).prod (ih e (by omega))).of_odd_index_range
      (permProdHom _ _) (permProdHom_injective _ _) ?_
    rw [index_range_permProdHom]
    exact odd_choose_two_pow_add t e (by rw [pow_succ] at h2; omega)

/-- The version for the permutations of a finite set. -/
theorem detected_perm_of_finite (α : Type) [Finite α] :
    DetectedByElementaryAbelian (Equiv.Perm α) :=
  (detected_perm (Nat.card α)).of_mulEquiv (Finite.equivFin α).symm.permCongrHom

end GroupCohomologyTwo

end TopComb
