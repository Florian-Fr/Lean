module

public import TopComb.WreathSquare.ElementaryAbelianRegular

@[expose] public section

/-!
# A class of the iterated wreath product that vanishes on two subgroups

Let `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2` be the iterated wreath products of `ℤ/2`, and let `E_m ⊆ 𝒮_m` be
the regular elementary abelian subgroups, `E_{m+1} = E_m × ℤ/2`.

* `exists_firstClass_mul_power`: let `G` be a finite group and `v ∈ H¹(G; 𝔽₂)`, `v ≠ 0`. The class
  `f · P(v)` of `H³((G × G) ⋊ ℤ/2; 𝔽₂)` is not zero, restricts to zero on `G × G`, and restricts to
  zero on `(K × K) ⋊ ℤ/2` for every subgroup `K` of `G` with `v|_K = 0`.
* `exists_ne_zero_of_groupRes_eq_zero`: **for `m ≥ 2` there is a class `x ≠ 0` in
  `H³(𝒮_{m+1}; 𝔽₂)` that restricts to zero on `𝒮_m × 𝒮_m` and on `E_{m+1}`.** Here `v` is the class
  of a homomorphism `𝒮_m → ℤ/2` that is trivial on `E_m`.

So for `p = 2` the statement of Theorem 7.20 (2) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück, G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350, on the detection of the Sylow subgroup `𝒮_{m+1}` by `E_{m+1}` and `𝒮_m × 𝒮_m`
holds for `m + 1 ≤ 2` (`eq_zero_of_groupRes_elementaryHom_of_le`). For all `m` the group `𝒮_{m+1}`
is detected by `𝒮_m × 𝒮_m` and `𝒮_m × ℤ/2` (`WreathTower.eq_zero_of_groupRes_iteratedWreath`), and
by its elementary abelian subgroups (`GroupCohomologyTwo.detected_iteratedWreath`). The statement on
the symmetric groups in Theorem 7.20 (1) is `WreathTower.eq_zero_of_groupRes_perm_two_pow`.
-/

noncomputable section

open TauCeti Module
open scoped TauCeti.IndependentProd
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

open Height

/-! ### Functoriality of the infinite wreath square -/

namespace InfiniteWreathSquare

open WreathSquare (Wreath swapAut wreathMap)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem factorsThrough_map (g : C(X, Y)) :
    Function.FactorsThrough (mk.comp (Cover.map g)) (mk (X := X)) := fun p q h ↦ by
  rcases mk_eq_mk_iff_smul.mp h with rfl | rfl
  · rfl
  · exact mk_eq_mk_iff_smul.mpr (.inr rfl)

/-- The map `[x, y, s] ↦ [g x, g y, s]` induced by a map `g : X → Y`. -/
def map (g : C(X, Y)) : C(InfiniteWreathSquare X, InfiniteWreathSquare Y) :=
  isOpenQuotientMap_mk.isQuotientMap.lift _ (factorsThrough_map g)

@[simp] theorem map_mk (g : C(X, Y)) (p : Cover X) : map g (mk p) = mk (Cover.map g p) :=
  DFunLike.congr_fun (isOpenQuotientMap_mk.isQuotientMap.lift_comp _ (factorsThrough_map g)) p

theorem map_comp_ofFinite (g : C(X, Y)) (k : ℕ) :
    (map g).comp (ofFinite X k) = (ofFinite Y k).comp (WreathSquare.map g) :=
  WreathSquare.hom_ext fun x y s ↦
    ((congrArg (map g) (ofFinite_mk x y s)).trans (map_mk g _)).trans
      ((congrArg (ofFinite Y k) (WreathSquare.map_mk g x y s)).trans (ofFinite_mk _ _ s)).symm

/-- The map `X × X × S^∞ → Y × Y × S^∞` is equivariant along the homomorphism of the wreath
products. -/
theorem Cover.map_wreath_smul {G K : Type} [Group G] [Group K] [MulAction K X] [MulAction G Y]
    (φ : K →* G) (g : C(X, Y)) (hg : ∀ (k : K) x, g (k • x) = φ k • g x) (w : Wreath K)
    (p : Cover X) : Cover.map g (w • p) = wreathMap φ w • Cover.map g p := by
  obtain ⟨h, u⟩ := w
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h1 : (⟨h, 1⟩ : Wreath K) • p = pairAct h p := congrArg (pairAct h) (one_smul _ p)
    have h2 : wreathMap φ ⟨h, 1⟩ • Cover.map g p = pairAct (φ h.1, φ h.2) (Cover.map g p) :=
      congrArg (pairAct (φ h.1, φ h.2)) (one_smul _ (Cover.map g p))
    rw [h1, h2]
    exact Prod.ext (hg _ _) (Prod.ext (hg _ _) rfl)
  · exact Prod.ext (hg _ _) (Prod.ext (hg _ _) rfl)

end InfiniteWreathSquare

namespace WreathSquare

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- The class `f · P(v)` of `(X × X × S^k)/±` for a class `v` of degree one. -/
def firstClassMulPower (k : ℕ) (v : H X 1) : H (WreathSquare X k) 3 :=
  cup (show 1 + 2 * 1 = 3 by norm_num) (firstClass X k) (powerOp k v)

theorem cls_firstClassMulPower (v : H X 1) : cls 3 (firstClassMulPower k v) =
    cls (2 * 1) (powerOp k v) * cls 1 (firstClass X k) ^ 1 := by
  rw [pow_one, mul_comm, cls_mul (show 1 + 2 * 1 = 3 by norm_num)]
  rfl

theorem pull_map_firstClassMulPower {Y : Type} [TopologicalSpace Y] (g : C(X, Y)) (v : H Y 1) :
    pull (map g) R 3 (firstClassMulPower k v) = firstClassMulPower k (pull g R 1 v) := by
  rw [firstClassMulPower, pull_cup, pull_map_firstClass, pull_map_powerOp]
  rfl

theorem firstClassMulPower_zero : firstClassMulPower k (0 : H X 1) = 0 :=
  cls_injective 3 (by
    rw [cls_firstClassMulPower, powerOp_zero, map_zero, map_zero, zero_mul])

theorem pull_fibre_firstClassMulPower (s : Examples.Sphere k) (v : H X 1) :
    pull (fibre X s) R 3 (firstClassMulPower k v) = 0 :=
  cls_injective 3 (by
    rw [← pullRing_cls, cls_firstClassMulPower, map_mul, map_pow, pullRing_cls _ 1,
      pull_fibre_firstClass, map_zero, map_zero, pow_one, mul_zero])

/-- The class `f · P(v)` is not zero for `v ≠ 0` and `k ≥ 2`: its restriction to the diagonal is
`v × t² + v² × t`. -/
theorem firstClassMulPower_ne_zero (hk : 2 ≤ k) {v : H X 1} (hv : v ≠ 0) :
    firstClassMulPower k v ≠ 0 := fun h ↦ by
  classical
  let b := Basis.ofVectorSpace F (HRing X)
  have hv' : b.repr (cls 1 v) ≠ 0 := fun h ↦ hv (cls_injective 1 (by
    rw [b.repr.map_eq_zero_iff.mp h, map_zero]))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hv'
  obtain ⟨l, hl⟩ := exists_coefficient (finite_cohomology_projective k) b
    (linearIndependent_antipodalClass_pow k) i ⟨2, by omega⟩
  have h1 := congrArg l (pullRing_diagonal_powerOp_mul_pow (k := k) v 1)
  rw [← cls_firstClassMulPower, h, map_zero, map_zero, map_zero, Finset.sum_range_succ,
    Finset.sum_range_one, map_add] at h1
  have h2 := hl (cls (1 + 0) (sq 0 v)) ⟨2, by omega⟩
  have h3 := hl (cls (1 + 1) (sq 1 v)) ⟨1, by omega⟩
  rw [ite_eq_left rfl] at h2
  rw [ite_eq_right (by simp)] at h3
  have h4 : (cls (1 + 0) (sq 0 v) : HRing X) = cls 1 v := congrArg (cls 1) (sq_zero_eq v)
  have h5 : (0 : F) = b.repr (cls 1 v) i + 0 := h1.trans
    (congrArg₂ (· + ·) (h2.trans (by rw [h4])) h3)
  exact hi ((add_zero _).symm.trans h5.symm)

end WreathSquare

namespace GroupCohomologyTwo

open WreathSquare

/-- **The class `f · P(v)` of the wreath product.** Let `G` be a finite group and let `v ≠ 0` be a
class of `H¹(G; 𝔽₂)`. There is a class `x ≠ 0` of `H³((G × G) ⋊ ℤ/2; 𝔽₂)` that restricts to zero on
`G × G`, and on `(K × K) ⋊ ℤ/2` for all homomorphisms `φ : K → G` of finite groups with
`φ^* v = 0`. -/
theorem exists_firstClass_mul_power {G : Type} [Group G] [Finite G] {v : H (classifyingSpace G) 1}
    (hv : v ≠ 0) : ∃ x : H (classifyingSpace (Wreath G)) 3, x ≠ 0 ∧
      groupRes (SemidirectProduct.inl : G × G →* Wreath G) 3 x = 0 ∧
      ∀ (K : Type) [Group K] [Finite K] (φ : K →* G), groupRes φ 1 v = 0 →
        groupRes (wreathMap φ) 3 x = 0 := by
  have hq {G : Type} [Group G] := InfiniteWreathSquare.isQuotientCoveringMap_wreath (G := G)
    (q := ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G)
  obtain ⟨y, hy⟩ := (InfiniteWreathSquare.bijective_pull_ofFinite (X := classifyingSpace G)
    finite_cohomology_classifyingSpace (show 3 < 4 by norm_num)).surjective
      (firstClassMulPower 4 v)
  obtain ⟨x, rfl⟩ := (freeModelEquiv (hq (G := G)) 3).surjective y
  refine ⟨x, ?_, ?_, fun K _ _ φ hφ ↦ ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at hy
    exact firstClassMulPower_ne_zero (by norm_num) hv hy.symm
  · obtain ⟨t⟩ := TopComb.sphere_nonempty 4
    have hB := isQuotientCoveringMap_classifyingSpaceProj G
    refine (freeModelEquiv (isQuotientCoveringMap_prodMap hB hB) 3).injective ?_
    rw [map_zero, ← pull_freeModelEquiv hq (isQuotientCoveringMap_prodMap hB hB)
      SemidirectProduct.inl (InfiniteWreathSquare.Cover.slice _ (InfiniteSphere.ofSphere 4 t))
      (fun g p ↦ congrArg (InfiniteWreathSquare.pairAct g) (one_smul ℤˣ
        (InfiniteWreathSquare.Cover.slice _ (InfiniteSphere.ofSphere 4 t) p)).symm)
      (InfiniteWreathSquare.fibre _ (InfiniteSphere.ofSphere 4 t)) (fun _ ↦ rfl),
      ← InfiniteWreathSquare.ofFinite_comp_fibre, pull_comp, hy, pull_fibre_firstClassMulPower]
  · refine (freeModelEquiv (hq (G := K)) 3).injective ?_
    rw [map_zero, ← pull_freeModelEquiv (hq (G := G)) (hq (G := K)) (wreathMap φ)
      (InfiniteWreathSquare.Cover.map φ.universalGSpaceMap)
      (InfiniteWreathSquare.Cover.map_wreath_smul φ _ φ.universalGSpaceMap_smul)
      (InfiniteWreathSquare.map φ.classifyingSpaceMap) (fun p ↦ ?_)]
    · refine (InfiniteWreathSquare.bijective_pull_ofFinite
        finite_cohomology_classifyingSpace (show 3 < 4 by norm_num)).injective ?_
      rw [map_zero, ← pull_comp, InfiniteWreathSquare.map_comp_ofFinite, pull_comp, hy,
        pull_map_firstClassMulPower]
      exact (congrArg _ hφ).trans firstClassMulPower_zero
    · refine (InfiniteWreathSquare.map_mk _ _).trans (congrArg InfiniteWreathSquare.mk ?_)
      exact Prod.ext (φ.classifyingSpaceMap_proj _) (Prod.ext (φ.classifyingSpaceMap_proj _) rfl)

/-! ### Classes of degree one -/

/-- The restriction along the trivial homomorphism is zero in degree one. -/
theorem groupRes_one {G K : Type} [Group G] [Group K] (x : H (classifyingSpace G) 1) :
    groupRes (1 : K →* G) 1 x = 0 := by
  have : ContractibleSpace (WreathTower.InfiniteWreathTower 0) :=
    inferInstanceAs (ContractibleSpace PUnit)
  have h0 : Subsingleton (H (WreathTower.InfiniteWreathTower 0) 1) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ (by omega))
  have h : Subsingleton (H (classifyingSpace (WreathTower.IteratedWreath 0)) 1) :=
    (freeModelEquiv (WreathTower.isQuotientCoveringMap_infiniteOrbitProj 0) 1).subsingleton
  rw [show (1 : K →* G) = (1 : WreathTower.IteratedWreath 0 →* G).comp 1 from
    MonoidHom.ext fun _ ↦ rfl, groupRes_comp, Subsingleton.elim (groupRes _ 1 x) 0, map_zero]

/-- There is a class `t ≠ 0` in `H¹(ℤ/2; 𝔽₂)`. -/
theorem exists_ne_zero_units : ∃ t : H (classifyingSpace ℤˣ) 1, t ≠ 0 := by
  have hq := InfiniteSphere.isQuotientCoveringMap_projection
  refine ⟨(freeModelEquiv hq 1).symm (DoubleCover.w₁ hq), fun h ↦ ?_⟩
  rw [(freeModelEquiv hq 1).symm.map_eq_zero_iff] at h
  have h1 := DoubleCover.w₁_natural (Geometry.antipodal_principal 1) hq (InfiniteSphere.ofSphere 1)
    (InfiniteSphere.ofProjective 1) (fun s ↦ (InfiniteSphere.ofProjective_projection s).symm)
    fun s ↦ ?_
  · rw [h, map_zero] at h1
    have h2 := (linearIndependent_antipodalClass_pow 1).ne_zero 1
    refine h2 ?_
    change (cls 1 (Geometry.antipodalClass 1) : HRing (Examples.RP 1)) ^ 1 = 0
    rw [pow_one]
    exact (congrArg (cls 1) h1.symm).trans (map_zero _)
  · rw [InfiniteSphere.neg_one_smul, TauCeti.Sphere.neg_one_smul]
    exact InfiniteSphere.ofSphere_neg s

/-- The character `((a, b), u) ↦ ρ(a) ρ(b)` of the wreath product, for a character `ρ` of `G`. -/
def wreathCharacter {G : Type} [Group G] (ρ : G →* ℤˣ) : Wreath G →* ℤˣ :=
  SemidirectProduct.lift (ρ.coprod ρ) 1 fun u ↦ by
    refine MonoidHom.ext fun h ↦ ?_
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simpa [swapAut_neg_one] using mul_comm _ _

theorem wreathCharacter_wreathDiagonal {G : Type} [Group G] (ρ : G →* ℤˣ) (p : G × ℤˣ) :
    wreathCharacter ρ (wreathDiagonal G p) = 1 := by
  change ρ p.1 * ρ p.1 * 1 = 1
  rw [mul_one, Int.units_mul_self]

end GroupCohomologyTwo

namespace WreathTower

open WreathSquare GroupCohomologyTwo

/-- A character of `𝒮_{m+1}`: the projection to `ℤ/2` for `m = 0`, and then
`((a, b), u) ↦ χ_m(a) χ_m(b)`. -/
def blockCharacter : ∀ m, IteratedWreath (m + 1) →* ℤˣ
  | 0 => (SemidirectProduct.rightHom : Wreath (IteratedWreath 0) →* ℤˣ)
  | m + 1 => wreathCharacter (blockCharacter m)

/-- The character `χ_m` has a section. -/
theorem exists_blockCharacter_comp_eq_id (m : ℕ) :
    ∃ s : ℤˣ →* IteratedWreath (m + 1), (blockCharacter m).comp s = .id ℤˣ := by
  induction m with
  | zero => exact ⟨(SemidirectProduct.inr : ℤˣ →* Wreath (IteratedWreath 0)), rfl⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨(SemidirectProduct.inl : _ →* Wreath (IteratedWreath (m + 1))).comp
      ((MonoidHom.inl _ _).comp s), MonoidHom.ext fun u ↦ ?_⟩
    change blockCharacter m (s u) * blockCharacter m 1 * 1 = u
    rw [map_one, mul_one, mul_one]
    exact DFunLike.congr_fun hs u

/-- For `m ≥ 2` there is a class `v ≠ 0` in `H¹(𝒮_m; 𝔽₂)` that restricts to zero on the regular
elementary abelian subgroup `E_m`: the class of the character `χ_{m-1}`. -/
theorem exists_ne_zero_of_groupRes_elementaryHom_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ v : H (classifyingSpace (IteratedWreath m)) 1, v ≠ 0 ∧
      groupRes (elementaryHom m) 1 v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨t, ht⟩ := exists_ne_zero_units
  obtain ⟨s, hs⟩ := exists_blockCharacter_comp_eq_id (m + 1)
  refine ⟨groupRes (blockCharacter (m + 1)) 1 t, fun h ↦ ht ?_, ?_⟩
  · rw [← groupRes_id 1 t, ← hs, groupRes_comp, h, map_zero]
  · rw [← groupRes_comp, show (blockCharacter (m + 1)).comp (elementaryHom (m + 2)) = 1 from
      MonoidHom.ext fun a ↦ wreathCharacter_wreathDiagonal (blockCharacter m)
        ((elementaryHom (m + 1)).prodMap (.id ℤˣ) a), groupRes_one]

/-- **The first cases.** For `m ≤ 1` a class of `𝒮_{m+1}` that restricts to zero on `𝒮_m × 𝒮_m` and
on `E_{m+1}` is zero, since `E_m = 𝒮_m`. This is Theorem 7.20 (2) of arXiv:2004.12350 for `p = 2`
and the groups `𝒮_2` and `𝒮_4`. -/
theorem eq_zero_of_groupRes_elementaryHom_of_le {m n : ℕ} (hm : m ≤ 1)
    {x : H (classifyingSpace (IteratedWreath (m + 1))) n}
    (h₁ : groupRes (SemidirectProduct.inl :
      IteratedWreath m × IteratedWreath m →* Wreath (IteratedWreath m)) n x = 0)
    (h₂ : groupRes (elementaryHom (m + 1)) n x = 0) : x = 0 := by
  have h : Function.Bijective (elementaryHom m) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨elementaryHom_injective m, ?_⟩
    rw [card_elementaryGroup, card_iteratedWreath]
    interval_cases m <;> rfl
  refine eq_zero_of_groupRes_iteratedWreath h₁ ?_
  have hφ : Function.Bijective ((elementaryHom m).prodMap (.id ℤˣ)) :=
    h.prodMap Function.bijective_id
  refine groupRes_injective_of_odd_index_range _ hφ.injective (by
    rw [MonoidHom.range_eq_top.mpr hφ.surjective, Subgroup.index_top]
    exact odd_one) n (Eq.trans ?_ (map_zero _).symm)
  exact (groupRes_comp (wreathDiagonal (IteratedWreath m)) _ n x).symm.trans h₂

/-- **A class that vanishes on `𝒮_m × 𝒮_m` and on `E_{m+1}`.** For `m ≥ 2` there is a class `x ≠ 0`
in `H³(𝒮_{m+1}; 𝔽₂)` that restricts to zero on the subgroup `𝒮_m × 𝒮_m` and on the regular
elementary abelian subgroup `E_{m+1}`. Compare Theorem 7.20 (2) of arXiv:2004.12350. -/
theorem exists_ne_zero_of_groupRes_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : H (classifyingSpace (IteratedWreath (m + 1))) 3, x ≠ 0 ∧
      groupRes (SemidirectProduct.inl :
        IteratedWreath m × IteratedWreath m →* Wreath (IteratedWreath m)) 3 x = 0 ∧
      groupRes (elementaryHom (m + 1)) 3 x = 0 := by
  obtain ⟨v, hv, hE⟩ := exists_ne_zero_of_groupRes_elementaryHom_eq_zero hm
  obtain ⟨x, hx, h₁, h₂⟩ := exists_firstClass_mul_power (G := IteratedWreath m) hv
  refine ⟨x, hx, h₁, ?_⟩
  -- the embedding of `E_{m+1}` is the composition of the homomorphisms to `(K × K) ⋊ ℤ/2`,
  -- `K = E_m`, and to `𝒮_{m+1}`
  refine (groupRes_comp (wreathMap (elementaryHom m))
    (wreathDiagonal (ElementaryGroup m)) 3 x).trans ?_
  exact (congrArg _ (h₂ _ _ hE)).trans (map_zero _)

end WreathTower

end TopComb
