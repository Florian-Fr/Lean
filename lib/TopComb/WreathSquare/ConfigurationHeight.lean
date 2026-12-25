module

public import TopComb.WreathSquare.CharacterCovers
public import TopComb.WreathSquare.SylowWreath
public import TopComb.WreathSquare.SylowRestriction
public import TopComb.ConfigurationBundle.Basic

/-!
# Configuration spaces and iterated wreath products

Let `𝒮_m ⊆ 𝔖_{2^m}` be the iterated wreath product, and let `F(ℝ^d, 2^m)/𝒮_m` be the orbit space of
the configuration space of `2^m` points. The last factor `ℤ/2` of `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2`
defines a double cover of `F(ℝ^d, 2^{m+1})/𝒮_{m+1}`, with a class `f` of degree one.

* `Configuration.PermConf φ d`, `Configuration.PermQuot φ d`: the configuration space with the
  action of a group through a homomorphism `φ` to a symmetric group, and its orbit space;
* `Configuration.pull_toUnordered_injective`: the cohomology of `F(ℝ^d, n)/𝔖_n` is mapped
  injectively to that of `F(ℝ^d, n)/G`, for a subgroup `G` of odd index;
* `Configuration.cls_lastClass_pow_eq_zero`: `f^{2^{a+m}} = 0` for `d ≤ 2^a`.

The last statement is a bound for the height of one class of degree one. It is used in the study of
the bundles over configuration spaces in Section 5 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology MulAction
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.WreathSquare TopComb.WreathTower

namespace TopComb.Configuration

/-! ### Groups of permutations -/

section Perm

variable {G : Type} [Group G] {n : ℕ}

/-- The configuration space `F(ℝ^d, n)` with the action of a group `G` through a homomorphism to the
symmetric group. -/
def PermConf (_φ : G →* Equiv.Perm (Fin n)) (d : ℕ) : Type := Conf d n

variable {φ : G →* Equiv.Perm (Fin n)} {d : ℕ}

instance : TopologicalSpace (PermConf φ d) := inferInstanceAs (TopologicalSpace (Conf d n))

instance : MulAction G (PermConf φ d) := MulAction.compHom (Conf d n) φ

/-- The points of a configuration. -/
def PermConf.point (x : PermConf φ d) : Fin n → Vec d := x.1

/-- The underlying configuration. -/
def PermConf.toConf (φ : G →* Equiv.Perm (Fin n)) (d : ℕ) : C(PermConf φ d, Conf d n) := .id _

theorem PermConf.ext {x y : PermConf φ d} (h : ∀ i, x.point i = y.point i) : x = y :=
  Subtype.ext (funext h)

theorem PermConf.smul_point (g : G) (x : PermConf φ d) (i : Fin n) :
    (g • x).point (φ g i) = x.point i := congrArg x.point ((φ g).symm_apply_apply i)

theorem continuous_smul_conf (σ : Equiv.Perm (Fin n)) : Continuous fun x : Conf d n ↦ σ • x := by
  have h : Continuous fun x : Conf d n ↦ x.1 ∘ σ.symm :=
    continuous_pi fun i ↦ (continuous_apply (σ.symm i)).comp continuous_subtype_val
  exact h.subtype_mk fun x ↦ x.2.comp σ.symm.injective

instance : ContinuousConstSMul G (PermConf φ d) := ⟨fun g ↦ continuous_smul_conf (φ g)⟩

/-- The orbit space `F(ℝ^d, n)/G`. -/
def PermQuot (φ : G →* Equiv.Perm (Fin n)) (d : ℕ) : Type := orbitRel.Quotient G (PermConf φ d)

instance : TopologicalSpace (PermQuot φ d) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient G (PermConf φ d)))

/-- The projection `F(ℝ^d, n) → F(ℝ^d, n)/G`. -/
def permProj (φ : G →* Equiv.Perm (Fin n)) (d : ℕ) : C(PermConf φ d, PermQuot φ d) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem permProj_eq_iff {x y : PermConf φ d} :
    permProj φ d x = permProj φ d y ↔ ∃ g : G, g • y = x :=
  Quotient.eq (r := orbitRel G (PermConf φ d))

theorem isOpenQuotientMap_permProj : IsOpenQuotientMap (permProj φ d) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- An action with an equivariant map to a configuration space is a covering space action. -/
theorem isQuotientCoveringMap_of_conf {K P Q : Type} [Group K] [TopologicalSpace P]
    [TopologicalSpace Q] [MulAction K P] [ContinuousConstSMul K P] {q : P → Q}
    (h : IsQuotientMap q) (h' : ∀ x y, q x = q y ↔ ∃ k : K, k • y = x)
    (ψ : K →* Equiv.Perm (Fin n)) (hψ : Function.Injective ψ) (f : C(P, Conf d n))
    (hf : ∀ k x, f (k • x) = ψ k • f x) : IsQuotientCoveringMap q K where
  toIsQuotientMap := h
  apply_eq_iff_mem_orbit := h' _ _
  disjoint x := by
    obtain ⟨U, hU, hd⟩ := (Geometry.configuration_cover d n).disjoint (f x)
    refine ⟨f ⁻¹' U, f.continuous.continuousAt hU, ?_⟩
    rintro k ⟨_, ⟨y, hy, rfl⟩, hz⟩
    refine (map_eq_one_iff ψ hψ).1 (hd _ ⟨ψ k • f y, ⟨f y, hy, rfl⟩, ?_⟩)
    rw [← hf]
    exact hz

/-- The projection `F(ℝ^d, n) → F(ℝ^d, n)/G` is a covering. -/
theorem isQuotientCoveringMap_permProj (hφ : Function.Injective φ) (d : ℕ) :
    IsQuotientCoveringMap (permProj φ d) G :=
  isQuotientCoveringMap_of_conf isOpenQuotientMap_permProj.isQuotientMap
    (fun _ _ ↦ permProj_eq_iff) φ hφ (.id (Conf d n)) fun _ _ ↦ rfl

theorem factorsThrough_permProj : Function.FactorsThrough
    ((proj d n).comp (PermConf.toConf φ d)) (permProj φ d) := fun x y h ↦ by
  obtain ⟨g, rfl⟩ := permProj_eq_iff.1 h
  exact (Geometry.configuration_cover d n).map_smul (φ g)

/-- The projection `F(ℝ^d, n)/G → F(ℝ^d, n)/𝔖_n`. -/
def toUnordered (φ : G →* Equiv.Perm (Fin n)) (d : ℕ) : C(PermQuot φ d, UnorderedEuclidean d n) :=
  isOpenQuotientMap_permProj.isQuotientMap.lift _ factorsThrough_permProj

theorem toUnordered_permProj (x : PermConf φ d) :
    toUnordered φ d (permProj φ d x) = proj d n (PermConf.toConf φ d x) :=
  DFunLike.congr_fun (isOpenQuotientMap_permProj.isQuotientMap.lift_comp _
    factorsThrough_permProj) x

/-- **Subgroups of odd index.** If the image of `G` in the symmetric group has odd index, then the
cohomology of `F(ℝ^d, n)/𝔖_n` is mapped injectively to the cohomology of `F(ℝ^d, n)/G`. -/
theorem pull_toUnordered_injective (hodd : Odd φ.range.index) (d k : ℕ) :
    Function.Injective (pull (toUnordered φ d) R k) := by
  have : ContinuousConstSMul φ.range (Conf d n) := ⟨fun σ ↦ continuous_smul_conf σ.1⟩
  let q : Conf d n → PermQuot φ d := permProj φ d
  have h : IsQuotientCoveringMap q φ.range := by
    refine isQuotientCoveringMap_of_conf (P := Conf d n)
      (isOpenQuotientMap_permProj (φ := φ) (d := d)).isQuotientMap (fun x y ↦ ?_)
      φ.range.subtype φ.range.subtype_injective (.id _) fun _ _ ↦ rfl
    refine (permProj_eq_iff (φ := φ) (d := d)).trans ⟨fun ⟨g, hg⟩ ↦ ⟨⟨φ g, g, rfl⟩, hg⟩, ?_⟩
    rintro ⟨⟨_, g, rfl⟩, hg⟩
    exact ⟨g, hg⟩
  exact GroupCohomologyTwo.pull_injective_of_odd_index (Geometry.configuration_cover d n) φ.range
    hodd h (toUnordered φ d) toUnordered_permProj k

/-- The points of a configuration with indices in the image of an injective map. -/
def restrictConf {n' : ℕ} {G' : Type} [Group G'] {φ' : G' →* Equiv.Perm (Fin n')}
    (ι : Fin n' → Fin n) (hι : Function.Injective ι) : C(PermConf φ d, PermConf φ' d) where
  toFun x := ⟨x.point ∘ ι, x.2.comp hι⟩
  continuous_toFun := by
    have h : Continuous fun x : PermConf φ d ↦ x.point ∘ ι :=
      continuous_pi fun i ↦ (continuous_apply (ι i)).comp continuous_subtype_val
    exact h.subtype_mk fun x ↦ x.2.comp hι

theorem restrictConf_smul {n' : ℕ} {G' : Type} [Group G'] {φ' : G' →* Equiv.Perm (Fin n')}
    {ι : Fin n' → Fin n} (hι : Function.Injective ι) {g : G} {h : G'}
    (hgh : ∀ i, φ g (ι i) = ι (φ' h i)) (x : PermConf φ d) :
    restrictConf (φ' := φ') ι hι (g • x) = h • restrictConf ι hι x := by
  refine PermConf.ext fun i ↦ ?_
  obtain ⟨j, rfl⟩ := (φ' h).surjective i
  rw [PermConf.smul_point]
  change (g • x).point (ι (φ' h j)) = x.point (ι j)
  rw [← hgh, PermConf.smul_point]

end Perm

/-! ### The iterated wreath products -/

section Tower

variable {m d : ℕ}

/-- The configuration space `F(ℝ^d, 2^m)` with the action of the iterated wreath product `𝒮_m`. -/
abbrev TowerConf (m d : ℕ) : Type := PermConf (sylowHom m) d

/-- The orbit space `F(ℝ^d, 2^m)/𝒮_m`. -/
abbrev TowerQuot (m d : ℕ) : Type := PermQuot (sylowHom m) d

theorem isQuotientCoveringMap_towerProj (m d : ℕ) :
    IsQuotientCoveringMap (permProj (sylowHom m) d) (IteratedWreath m) :=
  isQuotientCoveringMap_permProj (sylowHom_injective m) d

/-- The character of `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2` given by the projection to `ℤ/2`. -/
def lastSign (m : ℕ) : IteratedWreath (m + 1) →* ℤˣ :=
  (SemidirectProduct.rightHom : Wreath (IteratedWreath m) →* ℤˣ)

@[simp] theorem lastSign_pair (h₁ h₂ : IteratedWreath m) : lastSign m (pair h₁ h₂) = 1 := rfl

@[simp] theorem lastSign_swap (m : ℕ) : lastSign m (swap m) = -1 := rfl

theorem swap_mul_swap (m : ℕ) : swap m * swap m = 1 :=
  (map_mul (SemidirectProduct.inr : ℤˣ →* Wreath (IteratedWreath m)) (-1) (-1)).symm

theorem swap_mul_pair (h₁ h₂ : IteratedWreath m) : swap m * pair h₁ h₂ = pair h₂ h₁ * swap m := by
  refine SemidirectProduct.ext (Prod.ext ?_ ?_) rfl
  · exact (one_mul h₂).trans (mul_one h₂).symm
  · exact (one_mul h₁).trans (mul_one h₁).symm

theorem pair_mul_pair (h₁ h₂ k₁ k₂ : IteratedWreath m) :
    pair h₁ h₂ * pair k₁ k₂ = pair (h₁ * k₁) (h₂ * k₂) :=
  (map_mul (SemidirectProduct.inl : _ →* Wreath (IteratedWreath m)) (h₁, h₂) (k₁, k₂)).symm

theorem blocks_inl_injective (m : ℕ) : Function.Injective fun i ↦ blocks m (.inl i) :=
  (blocks m).injective.comp Sum.inl_injective

theorem blocks_inr_injective (m : ℕ) : Function.Injective fun i ↦ blocks m (.inr i) :=
  (blocks m).injective.comp Sum.inr_injective

/-- The first `2^m` points of a configuration of `2^{m+1}` points. -/
def leftBlock (m d : ℕ) : C(TowerConf (m + 1) d, TowerConf m d) :=
  restrictConf _ (blocks_inl_injective m)

/-- The last `2^m` points of a configuration of `2^{m+1}` points. -/
def rightBlock (m d : ℕ) : C(TowerConf (m + 1) d, TowerConf m d) :=
  restrictConf _ (blocks_inr_injective m)

theorem leftBlock_pair (h₁ h₂ : IteratedWreath m) (x : TowerConf (m + 1) d) :
    leftBlock m d (pair h₁ h₂ • x) = h₁ • leftBlock m d x :=
  restrictConf_smul _ (sylowHom_pair_inl h₁ h₂) x

theorem rightBlock_pair (h₁ h₂ : IteratedWreath m) (x : TowerConf (m + 1) d) :
    rightBlock m d (pair h₁ h₂ • x) = h₂ • rightBlock m d x :=
  restrictConf_smul _ (sylowHom_pair_inr h₁ h₂) x

theorem leftBlock_swap (x : TowerConf (m + 1) d) :
    leftBlock m d (swap m • x) = rightBlock m d x := PermConf.ext fun i ↦ by
  change (swap m • x).point (blocks m (.inl i)) = x.point (blocks m (.inr i))
  rw [← sylowHom_swap_inr, PermConf.smul_point]

theorem rightBlock_swap (x : TowerConf (m + 1) d) :
    rightBlock m d (swap m • x) = leftBlock m d x := PermConf.ext fun i ↦ by
  change (swap m • x).point (blocks m (.inr i)) = x.point (blocks m (.inl i))
  rw [← sylowHom_swap_inl, PermConf.smul_point]

/-- **The class `f`** of degree one of `F(ℝ^d, 2^{m+1})/𝒮_{m+1}`: the class of the double cover of
the character `𝒮_{m+1} → ℤ/2`. -/
def lastClass (m d : ℕ) : H (TowerQuot (m + 1) d) 1 :=
  w₁ (CharacterCover.isQuotientCoveringMap_proj (χ := lastSign m)
    (isQuotientCoveringMap_towerProj (m + 1) d))

/-! ### Maps to spheres -/

section Sphere

variable {k : ℕ} (ψ : C(TowerConf m d, EuclideanSpace ℝ (Fin (k + 1))))
  (hψ : ∀ (g : IteratedWreath m) x, ψ (g • x) = ψ x)
  (hne : ∀ x, ψ (leftBlock m d x) ≠ ψ (rightBlock m d x))

/-- The difference of the values of an invariant map on the two blocks. -/
def blockDiff : C(TowerConf (m + 1) d, EuclideanSpace ℝ (Fin (k + 1))) :=
  ψ.comp (leftBlock m d) - ψ.comp (rightBlock m d)

include hψ in
theorem blockDiff_smul (g : IteratedWreath (m + 1)) (x : TowerConf (m + 1) d) :
    blockDiff ψ (g • x) = lastSign m g • blockDiff ψ x := by
  have h1 (h₁ h₂ : IteratedWreath m) (x : TowerConf (m + 1) d) :
      blockDiff ψ (pair h₁ h₂ • x) = blockDiff ψ x := by
    change ψ (leftBlock m d _) - ψ (rightBlock m d _) = _
    rw [leftBlock_pair, rightBlock_pair, hψ, hψ]
    rfl
  obtain ⟨h₁, h₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap g
  · rw [h1, lastSign_pair, one_smul]
  · rw [mul_smul, h1, map_mul, lastSign_pair, lastSign_swap, one_mul]
    change ψ (leftBlock m d _) - ψ (rightBlock m d _) = (-1 : ℤˣ) • (ψ _ - ψ _)
    rw [leftBlock_swap, rightBlock_swap, Units.neg_smul, one_smul, neg_sub]

/-- The normalized difference of the values of an invariant map on the two blocks. -/
def blockSphere : C(TowerConf (m + 1) d, Sphere k) where
  toFun x := ⟨‖blockDiff ψ x‖⁻¹ • blockDiff ψ x, mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 (hne x)))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (.smul (.inv₀ (blockDiff ψ).continuous.norm fun x ↦ ?_)
      (blockDiff ψ).continuous) _
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hne x))

include hψ in
theorem blockSphere_smul (g : IteratedWreath (m + 1)) (x : TowerConf (m + 1) d) :
    blockSphere ψ hne (g • x) = lastSign m g • blockSphere ψ hne x := by
  refine Subtype.ext ?_
  change ‖blockDiff ψ (g • x)‖⁻¹ • blockDiff ψ (g • x) = _
  rw [blockDiff_smul ψ hψ]
  rcases Int.units_eq_one_or (lastSign m g) with h | h
  · rw [h, one_smul, one_smul]
    rfl
  · rw [h, Units.neg_smul, one_smul, norm_neg, smul_neg, TauCeti.Sphere.neg_one_smul]
    rfl

end Sphere

/-! ### The height of the class -/

/-- The class `f` for two points of `ℝ^{k+1}` satisfies `f^{k+1} = 0`. -/
theorem cls_lastClass_zero_pow (k : ℕ) : cls 1 (lastClass 0 (k + 1)) ^ (k + 1) = 0 := by
  let ψ : C(TowerConf 0 (k + 1), EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨fun x ↦ x.point 0, (continuous_apply _).comp continuous_subtype_val⟩
  have hψ (g : IteratedWreath 0) (x : TowerConf 0 (k + 1)) : ψ (g • x) = ψ x :=
    congrArg ψ (one_smul (IteratedWreath 0) x)
  have hne (x : TowerConf 1 (k + 1)) : ψ (leftBlock 0 _ x) ≠ ψ (rightBlock 0 _ x) := fun h ↦
    Sum.inl_ne_inr ((blocks 0).injective (x.2 h))
  let q := permProj (sylowHom 1) (k + 1)
  have hq := isQuotientCoveringMap_towerProj 1 (k + 1)
  let c : C(TowerConf 1 (k + 1), RP k) :=
    (projection k).comp (blockSphere ψ hne)
  have hc : Function.FactorsThrough c q := fun x y h ↦ by
    obtain ⟨g, rfl⟩ := permProj_eq_iff.1 h
    change projection k _ = _
    rw [blockSphere_smul ψ hψ]
    exact (Geometry.antipodal_principal k).map_smul _
  let v := hq.toIsQuotientMap.lift c hc
  have h1 : pull v R 1 (Geometry.antipodalClass k) = lastClass 0 (k + 1) :=
    pull_w₁_of_character hq _ (Geometry.antipodal_principal k) (lastSign 0)
      (CharacterCover.section' _ _) (fun _ ↦ rfl) CharacterCover.section_smul (blockSphere ψ hne) v
      (fun x ↦ (DFunLike.congr_fun (hq.toIsQuotientMap.lift_comp c hc) x).symm)
      (blockSphere_smul ψ hψ hne)
  have h2 : mono (Geometry.antipodalClass k) (k + 1) = 0 := by
    have := TauCeti.RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := k)
      (k := Height.F) (.inl (by decide)) Height.R (show k < k + 1 by omega)
    exact Subsingleton.elim _ _
  rw [← h1, ← pullRing_cls, ← map_pow, ← cls_mono, h2, map_zero, map_zero]

/-- The first component of an element of `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2`. -/
def firstPart (g : IteratedWreath (m + 1)) : IteratedWreath m :=
  (show Wreath (IteratedWreath m) from g).left.1

@[simp] theorem firstPart_pair (h₁ h₂ : IteratedWreath m) : firstPart (pair h₁ h₂) = h₁ := rfl

@[simp] theorem firstPart_pair_mul_swap (h₁ h₂ : IteratedWreath m) :
    firstPart (pair h₁ h₂ * swap m) = h₁ := mul_one h₁

/-- The character `((α, β), u) ↦ t(α) t(β)` of `𝒮_{m+2}`, for the last character `t` of
`𝒮_{m+1}`. -/
def blockSign (m : ℕ) : IteratedWreath (m + 2) →* ℤˣ :=
  SemidirectProduct.lift (φ := swapAut (IteratedWreath (m + 1)))
    ((lastSign m).comp (.fst _ _) * (lastSign m).comp (.snd _ _)) 1 fun u ↦ by
      refine MonoidHom.ext fun h ↦ ?_
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact (congrArg _ (DFunLike.congr_fun (map_one (swapAut _)) h)).trans
          (mul_inv_cancel_comm _ _).symm
      · exact (mul_comm (lastSign m h.2) (lastSign m h.1)).trans (mul_inv_cancel_comm _ _).symm

theorem blockSign_pair (α β : IteratedWreath (m + 1)) :
    blockSign m (pair α β) = lastSign m α * lastSign m β :=
  SemidirectProduct.lift_inl _ _ _ (α, β)

theorem blockSign_swap (m : ℕ) : blockSign m (swap (m + 1)) = 1 :=
  SemidirectProduct.lift_inr (φ := swapAut (IteratedWreath (m + 1))) _ _ _ (-1)

theorem blockSign_pair_mul_swap (α β : IteratedWreath (m + 1)) :
    blockSign m (pair α β * swap (m + 1)) = lastSign m α * lastSign m β := by
  rw [map_mul, blockSign_pair, blockSign_swap, mul_one]

theorem lastSign_eq_of_mul_eq_one : ∀ {u v : ℤˣ}, u * v = 1 → v = u := by decide

/-- The character `((α, β), u) ↦ t(α) u` of the kernel of `blockSign`. -/
def kernelSign (m : ℕ) : (blockSign m).ker →* ℤˣ where
  toFun k := lastSign m (firstPart (k : IteratedWreath (m + 2))) * lastSign (m + 1) k
  map_one' := rfl
  map_mul' := by
    rintro ⟨k, hk⟩ ⟨k', hk'⟩
    change lastSign m (firstPart (k * k')) * lastSign (m + 1) (k * k') =
      lastSign m (firstPart k) * lastSign (m + 1) k *
        (lastSign m (firstPart k') * lastSign (m + 1) k')
    obtain ⟨α, β, rfl | rfl⟩ := exists_pair_or_pair_mul_swap k <;>
      obtain ⟨α', β', rfl | rfl⟩ := exists_pair_or_pair_mul_swap k'
    · rw [pair_mul_pair, firstPart_pair, firstPart_pair, firstPart_pair, map_mul]
      simp only [lastSign_pair, mul_one]
    · rw [← mul_assoc, pair_mul_pair, firstPart_pair_mul_swap, firstPart_pair,
        firstPart_pair_mul_swap, map_mul]
      simp only [map_mul, lastSign_pair, lastSign_swap, mul_one, one_mul, mul_assoc]
    · have h : lastSign m β' = lastSign m α' := lastSign_eq_of_mul_eq_one
        ((blockSign_pair α' β').symm.trans hk')
      rw [mul_assoc (pair α β), swap_mul_pair, ← mul_assoc, pair_mul_pair, firstPart_pair_mul_swap,
        firstPart_pair, firstPart_pair_mul_swap]
      simp only [map_mul, lastSign_pair, lastSign_swap, mul_one, one_mul, h]
      exact mul_right_comm _ _ _
    · have h : lastSign m β' = lastSign m α' := lastSign_eq_of_mul_eq_one
        ((blockSign_pair_mul_swap α' β').symm.trans hk')
      have h2 : pair α β * swap (m + 1) * (pair α' β' * swap (m + 1)) =
          pair (α * β') (β * α') := by
        rw [mul_assoc, ← mul_assoc (swap (m + 1)), swap_mul_pair, mul_assoc, swap_mul_swap, mul_one,
          pair_mul_pair]
      rw [h2, firstPart_pair, firstPart_pair_mul_swap, firstPart_pair_mul_swap]
      simp only [map_mul, lastSign_pair, lastSign_swap, mul_one, one_mul, h]
      rw [mul_mul_mul_comm, Int.units_mul_self (-1), mul_one]

theorem firstPart_swap (m : ℕ) : firstPart (swap m) = 1 := rfl

theorem kernelSign_apply (k : (blockSign m).ker) : kernelSign m k =
    lastSign m (firstPart (k : IteratedWreath (m + 2))) * lastSign (m + 1) k := rfl

/-- The involution `((ω, 1), 1)` of `𝒮_{m+2}`, for the generator `ω` of the last factor of
`𝒮_{m+1}`. -/
def blockSwap (m : ℕ) : IteratedWreath (m + 2) := pair (swap m) 1

theorem blockSwap_mul_self (m : ℕ) : blockSwap m * blockSwap m = 1 := by
  rw [blockSwap, pair_mul_pair, swap_mul_swap, one_mul]
  rfl

theorem blockSign_blockSwap (m : ℕ) : blockSign m (blockSwap m) = -1 := by
  rw [blockSwap, blockSign_pair, map_one, mul_one, lastSign_swap]

/-- The last character of `𝒮_{m+2}` is the product of `kernelSign` and its conjugate, on the kernel
of `blockSign`. -/
theorem lastSign_eq_kernelSign_mul (k k' : (blockSign m).ker)
    (h : (k' : IteratedWreath (m + 2)) = blockSwap m * k * blockSwap m) :
    lastSign (m + 1) k = kernelSign m k * kernelSign m k' := by
  rw [kernelSign_apply, kernelSign_apply, h]
  obtain ⟨k, hk⟩ := k
  obtain ⟨α, β, rfl | rfl⟩ := exists_pair_or_pair_mul_swap k
  · simp only [blockSwap, pair_mul_pair, firstPart_pair, lastSign_pair, map_mul, lastSign_swap,
      mul_one, one_mul, neg_mul, mul_neg, neg_neg]
    exact (Int.units_mul_self _).symm
  · simp only [blockSwap, ← mul_assoc, pair_mul_pair]
    simp only [mul_assoc, swap_mul_pair]
    simp only [← mul_assoc, pair_mul_pair, firstPart_pair_mul_swap, map_mul, lastSign_pair,
      lastSign_swap, mul_one, one_mul, neg_mul, mul_neg, neg_neg, Int.units_mul_self]

/-- The inclusion of the letters of the first and of the last of four blocks of `2^m` letters. -/
def outerLetters (m : ℕ) (i : Fin (2 ^ (m + 1))) : Fin (2 ^ (m + 2)) :=
  blocks (m + 1) (Sum.map (fun i ↦ blocks m (.inl i)) (fun i ↦ blocks m (.inr i))
    ((blocks m).symm i))

theorem outerLetters_injective (m : ℕ) : Function.Injective (outerLetters m) :=
  (blocks (m + 1)).injective.comp ((Sum.map_injective.2
    ⟨blocks_inl_injective m, blocks_inr_injective m⟩).comp (blocks m).symm.injective)

theorem outerLetters_inl (i : Fin (2 ^ m)) :
    outerLetters m (blocks m (.inl i)) = blocks (m + 1) (.inl (blocks m (.inl i))) := by
  rw [outerLetters, Equiv.symm_apply_apply]
  rfl

theorem outerLetters_inr (i : Fin (2 ^ m)) :
    outerLetters m (blocks m (.inr i)) = blocks (m + 1) (.inr (blocks m (.inr i))) := by
  rw [outerLetters, Equiv.symm_apply_apply]
  rfl

theorem forall_blocks {p : Fin (2 ^ (m + 1)) → Prop} (h₁ : ∀ i, p (blocks m (.inl i)))
    (h₂ : ∀ i, p (blocks m (.inr i))) (i : Fin (2 ^ (m + 1))) : p i := by
  obtain ⟨i | i, rfl⟩ := (blocks m).surjective i
  · exact h₁ i
  · exact h₂ i

/-- The elements of the kernel of `kernelSign` act on the first and the last of the four blocks
through `𝒮_{m+1}`, compatibly with the last characters. -/
theorem exists_outerLetters (k : (blockSign m).ker) (hk : kernelSign m k = 1) :
    ∃ h : IteratedWreath (m + 1), lastSign m h = lastSign (m + 1) k ∧
      ∀ i, sylowHom (m + 2) k (outerLetters m i) = outerLetters m (sylowHom (m + 1) h i) := by
  rw [kernelSign_apply] at hk
  obtain ⟨k, hk'⟩ := k
  dsimp only at hk ⊢
  obtain ⟨α, β, rfl | rfl⟩ := exists_pair_or_pair_mul_swap k
  · have h1 : lastSign m α = 1 := by
      simpa only [firstPart_pair, lastSign_pair, mul_one] using hk
    have h2 : lastSign m β = 1 := (lastSign_eq_of_mul_eq_one
      ((blockSign_pair α β).symm.trans hk')).trans h1
    obtain ⟨α₁, α₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap α
    · obtain ⟨β₁, β₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap β
      · refine ⟨pair α₁ β₂, rfl, forall_blocks (fun i ↦ ?_) fun i ↦ ?_⟩
        · rw [outerLetters_inl, sylowHom_pair_inl, sylowHom_pair_inl, sylowHom_pair_inl,
            outerLetters_inl]
        · rw [outerLetters_inr, sylowHom_pair_inr, sylowHom_pair_inr, sylowHom_pair_inr,
            outerLetters_inr]
      · exact absurd h2 (by rw [map_mul, lastSign_pair, lastSign_swap]; decide)
    · exact absurd h1 (by rw [map_mul, lastSign_pair, lastSign_swap]; decide)
  · have h1 : lastSign m α = -1 := by
      rw [firstPart_pair_mul_swap, map_mul, lastSign_pair, lastSign_swap, one_mul] at hk
      exact (lastSign_eq_of_mul_eq_one hk).symm
    have h2 : lastSign m β = -1 := (lastSign_eq_of_mul_eq_one
      ((blockSign_pair_mul_swap α β).symm.trans hk')).trans h1
    obtain ⟨α₁, α₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap α
    · exact absurd h1 (by rw [lastSign_pair]; decide)
    · obtain ⟨β₁, β₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap β
      · exact absurd h2 (by rw [lastSign_pair]; decide)
      · refine ⟨pair α₁ β₂ * swap m, rfl, forall_blocks (fun i ↦ ?_) fun i ↦ ?_⟩
        · rw [outerLetters_inl, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            sylowHom_swap_inl, sylowHom_swap_inl, sylowHom_pair_inr, sylowHom_pair_inr,
            outerLetters_inr, map_mul, Equiv.Perm.mul_apply, sylowHom_swap_inl, sylowHom_pair_inr]
        · rw [outerLetters_inr, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            sylowHom_swap_inr, sylowHom_swap_inr, sylowHom_pair_inl, sylowHom_pair_inl,
            outerLetters_inl, map_mul, Equiv.Perm.mul_apply, sylowHom_swap_inr, sylowHom_pair_inl]

/-- The step of the induction for the height of the class `f`. -/
theorem cls_lastClass_succ_pow {b : ℕ} (h : cls 1 (lastClass m d) ^ 2 ^ b = 0) :
    cls 1 (lastClass (m + 1) d) ^ (2 ^ b * 2) = 0 := by
  let P := TowerConf (m + 2) d
  have hq := isQuotientCoveringMap_towerProj (m + 2) d
  -- The double cover `E` of `blockSign`, and the double cover `W` of `E`.
  have hE := CharacterCover.isQuotientCoveringMap_section hq (blockSign_blockSwap m)
  let k₀ : (blockSign m).ker := ⟨swap (m + 1), blockSign_swap m⟩
  have hk₀ : kernelSign m k₀ = -1 := by
    rw [kernelSign_apply, firstPart_swap, map_one, one_mul]
    exact lastSign_swap (m + 1)
  have hW := CharacterCover.isQuotientCoveringMap_section hE hk₀
  let p := CharacterCover.proj (blockSign m) hq
  let r := CharacterCover.proj (kernelSign m) hE
  refine pow_w₁_eq_zero_of_character hq (CharacterCover.isQuotientCoveringMap_proj hq)
    (blockSwap_mul_self m) (blockSign_blockSwap m) (lastSign_pair _ _)
    lastSign_eq_kernelSign_mul (CharacterCover.section' _ P) (fun _ ↦ rfl)
    CharacterCover.section_smul (CharacterCover.isQuotientCoveringMap_proj hE)
    (CharacterCover.section' _ P) (fun _ ↦ rfl) CharacterCover.section_smul
    (CharacterCover.isQuotientCoveringMap_proj hq) (CharacterCover.section' _ P) (fun _ ↦ rfl)
    CharacterCover.section_smul ?_
  -- On `W` the class is a pullback from `F(ℝ^d, 2^{m+1})/𝒮_{m+1}`.
  let χ₀ : (kernelSign m).ker →* ℤˣ :=
    (lastSign (m + 1)).comp ((blockSign m).ker.subtype.comp (kernelSign m).ker.subtype)
  have h₀ := CharacterCover.isQuotientCoveringMap_proj (χ := χ₀) hW
  let ρ : C(P, TowerConf (m + 1) d) := restrictConf _ (outerLetters_injective m)
  have hρ (k : (kernelSign m).ker) : ∃ h : IteratedWreath (m + 1), lastSign m h = χ₀ k ∧
      ∀ x, ρ (k • x) = h • ρ x := by
    obtain ⟨h, h1, h2⟩ := exists_outerLetters k.1 k.2
    exact ⟨h, h1, restrictConf_smul (outerLetters_injective m) h2⟩
  let w := CharacterCover.section' (kernelSign m) P
  have hw : IsQuotientMap w := hW.toIsQuotientMap
  have hc : Function.FactorsThrough ((permProj (sylowHom (m + 1)) d).comp ρ) w := fun x y hxy ↦ by
    obtain ⟨k, rfl⟩ := hW.apply_eq_iff_mem_orbit.1 hxy
    obtain ⟨h, -, h2⟩ := hρ k
    exact permProj_eq_iff.2 ⟨h, (h2 y).symm⟩
  let v := hw.lift _ hc
  have h1 : pull v R 1 (lastClass m d) = w₁ h₀ :=
    pull_w₁_of_character (q := w) hW h₀ _ χ₀ (CharacterCover.section' _ P) (fun _ ↦ rfl)
      CharacterCover.section_smul ((CharacterCover.section' (lastSign m) _).comp ρ) v
      (fun x ↦ (DFunLike.congr_fun (hw.lift_comp _ hc) x).symm) fun k x ↦ by
        obtain ⟨h, h2, h3⟩ := hρ k
        rw [ContinuousMap.comp_apply, h3, CharacterCover.section_smul, h2]
        rfl
  have h2 : pull (p.comp r) R 1 (lastClass (m + 1) d) = w₁ h₀ :=
    pull_w₁_of_character (q := w) hW h₀ _ χ₀ (CharacterCover.section' _ P) (fun _ ↦ rfl)
      CharacterCover.section_smul (CharacterCover.section' (lastSign (m + 1)) P) (p.comp r)
      (fun _ ↦ rfl) fun k x ↦ CharacterCover.section_smul (k : IteratedWreath (m + 2)) x
  change pullRing (p.comp r) (cls 1 (lastClass (m + 1) d)) ^ 2 ^ b = 0
  rw [pullRing_cls, h2, ← h1, ← pullRing_cls, ← map_pow, h, map_zero]

/-- **The height of the class `f`.** Let `d ≥ 1` and `d ≤ 2^a`. The class `f` of degree one of
`F(ℝ^d, 2^{m+1})/𝒮_{m+1}` satisfies `f^{2^{a+m}} = 0`. -/
theorem cls_lastClass_pow_eq_zero (hd : 0 < d) {a : ℕ} (ha : d ≤ 2 ^ a) :
    ∀ m, cls 1 (lastClass m d) ^ 2 ^ (a + m) = 0
  | 0 => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact pow_eq_zero_of_le ha (cls_lastClass_zero_pow k)
  | m + 1 => (congrArg (cls 1 (lastClass (m + 1) d) ^ ·) (pow_succ 2 (a + m))).trans
      (cls_lastClass_succ_pow (cls_lastClass_pow_eq_zero hd ha m))

end Tower

end TopComb.Configuration
