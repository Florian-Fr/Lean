module

public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.WreathSquare.Bundle
public import TopComb.WreathSquare.InfiniteTower

/-!
# The Ptolemaic epicycles embedding

Let `1 ≤ d ≤ ∞` and `0 < ε < 1/3`. The map `ecy : Pe(ℝ^d, 2^m) → F(ℝ^d, 2^m)` from a product of
`2^m - 1` spheres to the configuration space is defined by recursion on `m`: for `m = 0` the
configuration is the origin, and the points of `ecy(y₁, y₂, x)` are the points `x + ε ecyᵢ(y₁)` and
`-x + ε ecyᵢ(y₂)`. For `d = ∞` this is `WreathTower.epicycles`.

* `WreathTower.sphereEpicyclePoint`, `WreathTower.sphereEpicycles`: the map `ecy` for the finite
  dimension `d = k + 1`; it is equivariant along the embedding `𝒮_m → 𝔖_{2^m}`
  (`sphereEpicycles_smul`);
* `WreathTower.sum_sphereEpicyclePoint`, `WreathTower.sum_epicyclePoint`: **the sum of the points of
  `ecy(y)` is zero**, that is, the image of `ecy` is contained in `W_{2^m}^{⊕d}`;
* `WreathTower.isEmbedding_sphereEpicycles`, `WreathTower.isEmbedding_epicycles`: **the map `ecy` is
  an embedding**. In a step of the recursion the point `x` is the mean value of the first `2^m`
  points, so `x`, `ecy(y₁)` and `ecy(y₂)` are continuous functions of the configuration.

This is Definition 2.1 with Propositions 2.4 and 2.5 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.Examples

namespace TopComb

/-! ### One step of the recursion -/

section Step

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The points `x + ε aᵢ` and `-x + ε bᵢ`. -/
def epicycleStep (ε : ℝ) (x : V) (a b : ι → V) : ι ⊕ ι → V :=
  Sum.elim (fun i ↦ x + ε • a i) fun i ↦ -x + ε • b i

theorem sum_epicycleStep [Fintype ι] (ε : ℝ) (x : V) {a b : ι → V} (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) : ∑ i, epicycleStep ε x a b i = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [epicycleStep, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← Finset.smul_sum,
    ha, hb, smul_zero, add_zero, Finset.sum_neg_distrib, add_neg_cancel]

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V]

/-- If `a`, `b` and `x` depend on parameters by embeddings, and the sum of the `aᵢ` is zero, then
the points `x + ε aᵢ` and `-x + ε bᵢ` depend on the parameters by an embedding: `x` is the mean
value of the points `x + ε aᵢ`. -/
theorem isEmbedding_epicycleStep [Fintype ι] [Nonempty ι] {P Q S : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace S] {ε : ℝ} (hε : ε ≠ 0) {a : P → ι → V} {b : Q → ι → V}
    {s : S → V} (ha : IsEmbedding a) (hb : IsEmbedding b) (hs : IsEmbedding s)
    (h0 : ∀ p, ∑ i, a p i = 0) :
    IsEmbedding fun z : P × Q × S ↦ epicycleStep ε (s z.2.2) (a z.1) (b z.2.1) := by
  have ha' (i) := (continuous_apply i).comp ha.continuous
  have hb' (i) := (continuous_apply i).comp hb.continuous
  have hs' := hs.continuous
  simp only [Function.comp_def] at ha' hb'
  -- the mean value of the first points
  let c (w : ι ⊕ ι → V) : V := (Fintype.card ι : ℝ)⁻¹ • ∑ i, w (.inl i)
  have hc : Continuous c := by fun_prop
  have hc' (z : P × Q × S) : c (epicycleStep ε (s z.2.2) (a z.1) (b z.2.1)) = s z.2.2 := by
    simp only [c, epicycleStep, Sum.elim_inl, Finset.sum_add_distrib, ← Finset.smul_sum, h0,
      smul_zero, add_zero, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _
  let g (w : ι ⊕ ι → V) : (ι → V) × (ι → V) × V :=
    (fun i ↦ ε⁻¹ • (w (.inl i) - c w), fun i ↦ ε⁻¹ • (w (.inr i) + c w), c w)
  have hg : Continuous g := by fun_prop
  refine .of_comp ?_ hg ?_
  · refine continuous_pi fun i ↦ ?_
    rcases i with i | i
    · exact (hs'.comp (continuous_snd.comp continuous_snd)).add
        (((ha' i).comp continuous_fst).const_smul ε)
    · exact (hs'.comp (continuous_snd.comp continuous_snd)).neg.add
        (((hb' i).comp (continuous_fst.comp continuous_snd)).const_smul ε)
  · have h : (g ∘ fun z : P × Q × S ↦ epicycleStep ε (s z.2.2) (a z.1) (b z.2.1)) =
        Prod.map a (Prod.map b s) := funext fun z ↦ by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (hc' z))
      · change ε⁻¹ • (s z.2.2 + ε • a z.1 i - c _) = a z.1 i
        rw [hc', add_sub_cancel_left, inv_smul_smul₀ hε]
      · change ε⁻¹ • (-s z.2.2 + ε • b z.2.1 i + c _) = b z.2.1 i
        rw [hc', neg_add_cancel_comm, inv_smul_smul₀ hε]
    rw [h]
    exact ha.prodMap (hb.prodMap hs)

omit [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] in
/-- A bijection of the index sets gives a homeomorphism of the products. -/
theorem isEmbedding_comp_symm {κ : Type*} (e : ι ≃ κ) :
    IsEmbedding fun (w : ι → V) (i : κ) ↦ w (e.symm i) :=
  Homeomorph.isEmbedding
    { toEquiv := e.arrowCongr (.refl V)
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (e.symm i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i) }

end Step

namespace WreathTower

open WreathSquare InverseBundle ProjectionBundle

variable {ε : ℝ} {k m : ℕ}

/-! ### Infinite dimension -/

theorem epicyclePoint_eq_step (y : InfiniteSphereProduct (m + 1)) (i : Fin (2 ^ (m + 1))) :
    epicyclePoint ε (m + 1) y i =
      epicycleStep ε y.2.2.val (epicyclePoint ε m y.1) (epicyclePoint ε m y.2.1)
        ((blocks m).symm i) := rfl

/-- **Proposition 2.4 of arXiv:2004.12350 for `d = ∞`**: the sum of the points of `ecy(y)` is
zero. -/
theorem sum_epicyclePoint (ε : ℝ) (m : ℕ) (y : InfiniteSphereProduct m) :
    ∑ i, epicyclePoint ε m y i = 0 := by
  induction m with
  | zero => exact Finset.sum_const_zero
  | succ m ih =>
    simp only [epicyclePoint_eq_step]
    rw [(blocks m).symm.sum_comp]
    exact sum_epicycleStep ε _ (ih _) (ih _)

theorem isEmbedding_epicyclePoint (hε : ε ≠ 0) (m : ℕ) :
    IsEmbedding (epicyclePoint ε m) := by
  induction m with
  | zero =>
    have : Subsingleton (InfiniteSphereProduct 0) := inferInstanceAs (Subsingleton PUnit)
    exact .of_subsingleton _
  | succ m ih =>
    exact (isEmbedding_comp_symm (blocks m)).comp
      (isEmbedding_epicycleStep hε ih ih
        (IsEmbedding.subtypeVal : IsEmbedding InfiniteSphere.val) (sum_epicyclePoint ε m))

/-- **Proposition 2.5 of arXiv:2004.12350 for `d = ∞`**: for `0 < ε < 1/3` the map
`ecy : Pe(ℝ^∞, 2^m) → F(ℝ^∞, 2^m)` is an embedding. -/
theorem isEmbedding_epicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    IsEmbedding (epicycles h0 h1 m) :=
  .of_comp (epicycles h0 h1 m).continuous continuous_subtype_val
    (isEmbedding_epicyclePoint h0.ne' m)

/-! ### Finite dimension -/

/-- The points of the configuration `ecy(y)` in `ℝ^{k+1}`: for `m = 0` the origin, and then the
points `x + ε ecyᵢ(y₁)` and `-x + ε ecyᵢ(y₂)` for `y = (y₁, y₂, x)`. -/
def sphereEpicyclePoint (ε : ℝ) (k : ℕ) :
    ∀ m, SphereProduct k m → Fin (2 ^ m) → EuclideanSpace ℝ (Fin (k + 1))
  | 0, _, _ => 0
  | m + 1, y, i => epicycleStep ε (sphereVec k y.2.2) (sphereEpicyclePoint ε k m y.1)
      (sphereEpicyclePoint ε k m y.2.1) ((blocks m).symm i)

theorem exists_join_eq (y : SphereProduct k (m + 1)) : ∃ y₁ y₂ x, y = join y₁ y₂ x :=
  ⟨y.1, y.2.1, y.2.2, rfl⟩

/-- The first `2^m` points of `ecy(y₁, y₂, x)` are `x + ε ecyᵢ(y₁)`. -/
theorem sphereEpicyclePoint_inl (y₁ y₂ : SphereProduct k m) (x : Sphere k) (j : Fin (2 ^ m)) :
    sphereEpicyclePoint ε k (m + 1) (join y₁ y₂ x) (blocks m (.inl j)) =
      sphereVec k x + ε • sphereEpicyclePoint ε k m y₁ j := by
  rw [sphereEpicyclePoint, Equiv.symm_apply_apply]
  rfl

/-- The last `2^m` points of `ecy(y₁, y₂, x)` are `-x + ε ecyᵢ(y₂)`. -/
theorem sphereEpicyclePoint_inr (y₁ y₂ : SphereProduct k m) (x : Sphere k) (j : Fin (2 ^ m)) :
    sphereEpicyclePoint ε k (m + 1) (join y₁ y₂ x) (blocks m (.inr j)) =
      -sphereVec k x + ε • sphereEpicyclePoint ε k m y₂ j := by
  rw [sphereEpicyclePoint, Equiv.symm_apply_apply]
  rfl

/-- **Proposition 2.4 of arXiv:2004.12350**, `d = k + 1`: the sum of the points of `ecy(y)` is
zero. -/
theorem sum_sphereEpicyclePoint (ε : ℝ) (k m : ℕ) (y : SphereProduct k m) :
    ∑ i, sphereEpicyclePoint ε k m y i = 0 := by
  induction m with
  | zero => exact Finset.sum_const_zero
  | succ m ih =>
    simp only [sphereEpicyclePoint]
    rw [(blocks m).symm.sum_comp]
    exact sum_epicycleStep ε _ (ih _) (ih _)

theorem isEmbedding_sphereEpicyclePoint (hε : ε ≠ 0) (k m : ℕ) :
    IsEmbedding (sphereEpicyclePoint ε k m) := by
  induction m with
  | zero =>
    have : Subsingleton (SphereProduct k 0) := inferInstanceAs (Subsingleton PUnit)
    exact .of_subsingleton _
  | succ m ih =>
    exact (isEmbedding_comp_symm (blocks m)).comp
      (isEmbedding_epicycleStep hε ih ih
        (IsEmbedding.subtypeVal : IsEmbedding (sphereVec k)) (sum_sphereEpicyclePoint ε k m))

/-- For `0 < ε < 1/3` the points of the configuration have norm at most `3/2`. -/
theorem norm_sphereEpicyclePoint_le (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) (y : SphereProduct k m)
    (i : Fin (2 ^ m)) : ‖sphereEpicyclePoint ε k m y i‖ ≤ 3 / 2 := by
  induction m with
  | zero =>
    rw [sphereEpicyclePoint, norm_zero]
    norm_num
  | succ m ih =>
    have key (v w : EuclideanSpace ℝ (Fin (k + 1))) (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ 3 / 2) :
        ‖v + ε • w‖ ≤ 3 / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [hv, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [norm_nonneg w]
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_join_eq y
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · rw [sphereEpicyclePoint_inl]
      exact key _ _ (norm_sphereVec x) (ih _ _)
    · rw [sphereEpicyclePoint_inr]
      exact key _ _ (by rw [norm_neg, norm_sphereVec]) (ih _ _)

/-- For `0 < ε < 1/3` the points of the configuration are different. -/
theorem sphereEpicyclePoint_injective (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (y : SphereProduct k m) : Function.Injective (sphereEpicyclePoint ε k m y) := by
  induction m with
  | zero =>
    have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
    exact Function.injective_of_subsingleton _
  | succ m ih =>
    have key (x : Sphere k) (v w : EuclideanSpace ℝ (Fin (k + 1))) (hv : ‖v‖ ≤ 3 / 2)
        (hw : ‖w‖ ≤ 3 / 2) : sphereVec k x + ε • v ≠ -sphereVec k x + ε • w := fun h ↦ by
      have h2 : (2 : ℝ) • sphereVec k x = ε • w - ε • v := by
        rw [two_smul, eq_sub_iff_add_eq, add_assoc, h, add_neg_cancel_left]
      have h3 := congrArg norm h2
      have h4 := norm_sub_le (ε • w) (ε • v)
      rw [← h3, norm_smul, norm_smul, norm_smul, norm_sphereVec, Real.norm_of_nonneg h0.le,
        Real.norm_two] at h4
      nlinarith
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_join_eq y
    have hn := norm_sphereEpicyclePoint_le (k := k) h0 h1 m
    intro i i' h
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i <;>
      obtain ⟨j' | j', rfl⟩ := (blocks m).surjective i' <;>
      simp only [sphereEpicyclePoint_inl, sphereEpicyclePoint_inr] at h
    · rw [ih y₁ (smul_right_injective _ h0.ne' (add_left_cancel h))]
    · exact absurd h (key x _ _ (hn _ _) (hn _ _))
    · exact absurd h.symm (key x _ _ (hn _ _) (hn _ _))
    · rw [ih y₂ (smul_right_injective _ h0.ne' (add_left_cancel h))]

/-- The points of `ecy(g y)` are those of `ecy(y)` in the order given by `ι_m(g)`. -/
theorem sphereEpicyclePoint_smul (ε : ℝ) (m : ℕ) (g : IteratedWreath m) (y : SphereProduct k m)
    (i : Fin (2 ^ m)) :
    sphereEpicyclePoint ε k m (g • y) (sylowHom m g i) = sphereEpicyclePoint ε k m y i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpair (h₁ h₂ : IteratedWreath m) (y i) : sphereEpicyclePoint ε k (m + 1) (pair h₁ h₂ • y)
        (sylowHom (m + 1) (pair h₁ h₂) i) = sphereEpicyclePoint ε k (m + 1) y i := by
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_join_eq y
      rw [pair_smul]
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [sylowHom_pair_inl, sphereEpicyclePoint_inl, sphereEpicyclePoint_inl, ih]
      · rw [sylowHom_pair_inr, sphereEpicyclePoint_inr, sphereEpicyclePoint_inr, ih]
    have hswap (y i) : sphereEpicyclePoint ε k (m + 1) (swap m • y)
        (sylowHom (m + 1) (swap m) i) = sphereEpicyclePoint ε k (m + 1) y i := by
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_join_eq y
      have h : swap m • join y₁ y₂ x = join y₂ y₁ (-x) := by
        have h := swap_mul_pair_smul 1 1 y₁ y₂ x
        rwa [mul_smul, pair_smul, one_smul, one_smul] at h
      have hx : sphereVec k (-x) = -sphereVec k x := rfl
      rw [h]
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [sylowHom_swap_inl, sphereEpicyclePoint_inr, sphereEpicyclePoint_inl, hx, neg_neg]
      · rw [sylowHom_swap_inr, sphereEpicyclePoint_inl, sphereEpicyclePoint_inr, hx]
    obtain ⟨h₁, h₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap g
    · exact hpair _ _ _ _
    · rw [mul_smul, map_mul, Equiv.Perm.mul_apply, hpair, hswap]

/-- **The Ptolemaic epicycles** `ecy : Pe(ℝ^d, 2^m) → F(ℝ^d, 2^m)`, for `d = k + 1` and
`0 < ε < 1/3`: Definition 2.1 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
def sphereEpicycles (k : ℕ) (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    C(SphereProduct k m, OrderedConfiguration (EuclideanSpace ℝ (Fin (k + 1))) (2 ^ m)) :=
  ⟨fun y ↦ ⟨sphereEpicyclePoint ε k m y, sphereEpicyclePoint_injective h0 h1 m y⟩,
    (isEmbedding_sphereEpicyclePoint h0.ne' k m).continuous.subtype_mk _⟩

theorem point_sphereEpicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (y : SphereProduct k m)
    (i : Fin (2 ^ m)) : (sphereEpicycles k h0 h1 m y).point i = sphereEpicyclePoint ε k m y i := rfl

/-- The map `ecy` is equivariant along the embedding `ι_m : 𝒮_m → 𝔖_{2^m}`. -/
theorem sphereEpicycles_smul (h0 : 0 < ε) (h1 : ε < 1 / 3) (g : IteratedWreath m)
    (y : SphereProduct k m) :
    sphereEpicycles k h0 h1 m (g • y) = sylowHom m g • sphereEpicycles k h0 h1 m y :=
  Subtype.ext (funext fun i ↦ by
    obtain ⟨j, rfl⟩ := (sylowHom m g).surjective i
    exact (sphereEpicyclePoint_smul ε m g y j).trans
      (OrderedConfiguration.point_smul_apply _ (sphereEpicycles k h0 h1 m y) j).symm)

/-- **Proposition 2.5 of arXiv:2004.12350**, `d = k + 1`: for `0 < ε < 1/3` the map
`ecy : Pe(ℝ^d, 2^m) → F(ℝ^d, 2^m)` is an embedding. -/
theorem isEmbedding_sphereEpicycles (k : ℕ) (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    IsEmbedding (sphereEpicycles k h0 h1 m) :=
  .of_comp (sphereEpicycles k h0 h1 m).continuous continuous_subtype_val
    (isEmbedding_sphereEpicyclePoint h0.ne' k m)

end WreathTower

end TopComb
