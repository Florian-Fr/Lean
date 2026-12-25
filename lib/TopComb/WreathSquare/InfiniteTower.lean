module

public import TopComb.WreathSquare.InfiniteSquare
public import TopComb.WreathSquare.SylowWreath
public import TopComb.WreathSquare.SylowRestriction

@[expose] public section

/-!
# The Ptolemaic epicycles of `ℝ^∞`

Let `P_0` be a point and `P_{m+1} = P_m × P_m × S^∞`, for the sphere `S^∞` of `ℝ^∞`. The iterated
wreath product `𝒮_m` of `ℤ/2` acts on `P_m` as in the case of the spheres of finite dimension
(`TopComb.WreathSquare.TowerQuotient`). This is the space `Pe(ℝ^∞, 2^m)` with the action of the
group `𝒮_{2^m}` in Section 2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.

* `InfiniteSphereProduct m`: the space `Pe(ℝ^∞, 2^m)`; it is contractible (Proposition 2.6 there),
  and `𝒮_m` acts on it by a covering space action (`isQuotientCoveringMap_infiniteOrbitProj`) with
  the orbit space `InfiniteWreathTower m`, where `InfiniteWreathTower (m + 1)` is
  `(X × X × S^∞)/±` for `X = InfiniteWreathTower m`.
* `epicycles ε`: the map `ecy : Pe(ℝ^∞, 2^m) → F(ℝ^∞, 2^m)`, `0 < ε < 1/3`; it is equivariant along
  the embedding `ι_m : 𝒮_m → Sym(2^m)` (`epicycles_smul`).
* `pull_orbitEpicycles_injective`: **Theorem 4.1 of arXiv:2004.12350 for `d = ∞`**, the map
  `Pe(ℝ^∞, 2^m)/𝒮_m → F(ℝ^∞, 2^m)/Sym(2^m)` induces an injective map in mod-2 cohomology.
-/

noncomputable section

open Topology MulAction
open TopComb.Postnikov (pull)

namespace TopComb

namespace WreathTower

open WreathSquare InfiniteEuclidean

/-! ### The spaces -/

/-- The products of infinite dimensional spheres together with their topology. -/
def infiniteSphereProductTop : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | m + 1 => TopCat.of (InfiniteWreathSquare.Cover (infiniteSphereProductTop m))

/-- **The space `Pe(ℝ^∞, 2^m)`**: a point for `m = 0`, and `P_{m+1} = P_m × P_m × S^∞`. -/
def InfiniteSphereProduct (m : ℕ) : Type := infiniteSphereProductTop m

instance (m : ℕ) : TopologicalSpace (InfiniteSphereProduct m) :=
  inferInstanceAs (TopologicalSpace (infiniteSphereProductTop m))

/-- The space `P_{m+1}` is `P_m × P_m × S^∞`. -/
theorem infiniteSphereProduct_succ (m : ℕ) : InfiniteSphereProduct (m + 1) =
    (InfiniteSphereProduct m × InfiniteSphereProduct m × InfiniteSphere) := rfl

instance (m : ℕ) : T2Space (InfiniteSphereProduct m) := by
  induction m with
  | zero => exact inferInstanceAs (T2Space PUnit)
  | succ m ih =>
    exact inferInstanceAs (T2Space (InfiniteWreathSquare.Cover (InfiniteSphereProduct m)))

/-- **The space `Pe(ℝ^∞, 2^m)` is contractible**: Proposition 2.6 of arXiv:2004.12350. -/
instance contractibleSpace_infiniteSphereProduct (m : ℕ) :
    ContractibleSpace (InfiniteSphereProduct m) := by
  induction m with
  | zero => exact inferInstanceAs (ContractibleSpace PUnit)
  | succ m ih =>
    exact inferInstanceAs (ContractibleSpace (InfiniteWreathSquare.Cover (InfiniteSphereProduct m)))

/-- The action of `𝒮_m` on `Pe(ℝ^∞, 2^m)`, by recursion on `m`. -/
@[instance_reducible]
def infiniteAction : ∀ m, MulAction (IteratedWreath m) (InfiniteSphereProduct m)
  | 0 => { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  | m + 1 =>
    letI := infiniteAction m
    inferInstanceAs (MulAction (Wreath (IteratedWreath m))
      (InfiniteWreathSquare.Cover (InfiniteSphereProduct m)))

instance (m : ℕ) : MulAction (IteratedWreath m) (InfiniteSphereProduct m) := infiniteAction m

/-- The point `(y₁, y₂, x)` of `P_{m+1} = P_m × P_m × S^∞`. -/
def infiniteJoin {m : ℕ} (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) :
    InfiniteSphereProduct (m + 1) :=
  ((y₁, y₂, x) : InfiniteWreathSquare.Cover (InfiniteSphereProduct m))

theorem exists_infiniteJoin {m : ℕ} (y : InfiniteSphereProduct (m + 1)) :
    ∃ y₁ y₂ x, y = infiniteJoin y₁ y₂ x := ⟨y.1, y.2.1, y.2.2, rfl⟩

/-- The pair `(h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₁ y₁, h₂ y₂, x)`. -/
theorem pair_smul_infiniteJoin {m : ℕ} (h₁ h₂ : IteratedWreath m)
    (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) :
    pair h₁ h₂ • infiniteJoin y₁ y₂ x = infiniteJoin (h₁ • y₁) (h₂ • y₂) x :=
  congrArg (InfiniteWreathSquare.pairAct (h₁, h₂))
    (one_smul ℤˣ (_ : InfiniteWreathSquare.Cover (InfiniteSphereProduct m)))

/-- The element `ω` acts by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
theorem swap_smul_infiniteJoin {m : ℕ} (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) :
    swap m • infiniteJoin y₁ y₂ x = infiniteJoin y₂ y₁ (-x) :=
  Prod.ext (one_smul (IteratedWreath m) (y₂ : InfiniteSphereProduct m))
    (Prod.ext (one_smul (IteratedWreath m) (y₁ : InfiniteSphereProduct m)) rfl)

/-- The element `ω (h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₂ y₂, h₁ y₁, -x)`. This is formula (12) in
Definition 2.1 of arXiv:2004.12350. -/
theorem swap_mul_pair_smul_infiniteJoin {m : ℕ} (h₁ h₂ : IteratedWreath m)
    (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) :
    (swap m * pair h₁ h₂) • infiniteJoin y₁ y₂ x = infiniteJoin (h₂ • y₂) (h₁ • y₁) (-x) := by
  rw [mul_smul, pair_smul_infiniteJoin, swap_smul_infiniteJoin]

/-! ### The orbit spaces -/

/-- The spaces `Pe(ℝ^∞, 2^m)/𝒮_m` together with their topology. -/
def infiniteWreathTowerTop : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | m + 1 => TopCat.of (InfiniteWreathSquare (infiniteWreathTowerTop m))

/-- **The space `Pe(ℝ^∞, 2^m)/𝒮_m`**: a point for `m = 0`, and `(X × X × S^∞)/±` for the space `X`
with index `m` if the index is `m + 1`. -/
def InfiniteWreathTower (m : ℕ) : Type := infiniteWreathTowerTop m

instance (m : ℕ) : TopologicalSpace (InfiniteWreathTower m) :=
  inferInstanceAs (TopologicalSpace (infiniteWreathTowerTop m))

theorem infiniteWreathTower_succ (m : ℕ) :
    InfiniteWreathTower (m + 1) = InfiniteWreathSquare (InfiniteWreathTower m) := rfl

/-- The projection `Pe(ℝ^∞, 2^m) → Pe(ℝ^∞, 2^m)/𝒮_m`. -/
def infiniteOrbitProj : ∀ m, C(InfiniteSphereProduct m, InfiniteWreathTower m)
  | 0 => .id PUnit
  | m + 1 => (InfiniteWreathSquare.mk (X := InfiniteWreathTower m)).comp
      (InfiniteWreathSquare.Cover.map (infiniteOrbitProj m))

/-- **The group `𝒮_m` acts on `Pe(ℝ^∞, 2^m)` by a covering space action** with orbit space
`InfiniteWreathTower m`. Since `Pe(ℝ^∞, 2^m)` is contractible, `InfiniteWreathTower m` is a
classifying space of `𝒮_m`. -/
theorem isQuotientCoveringMap_infiniteOrbitProj (m : ℕ) :
    IsQuotientCoveringMap (infiniteOrbitProj m) (IteratedWreath m) := by
  induction m with
  | zero =>
    exact {
      toIsQuotientMap := (Homeomorph.refl PUnit).isQuotientMap
      continuous_const_smul := fun _ ↦ continuous_id
      apply_eq_iff_mem_orbit := fun {x y} ↦ ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ rfl⟩
      disjoint := fun _ ↦ ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ rfl⟩ }
  | succ m ih =>
    exact InfiniteWreathSquare.isQuotientCoveringMap_wreath (G := IteratedWreath m)
      (X := InfiniteSphereProduct m) (Y := InfiniteWreathTower m) ih

/-- The action of `𝒮_m` on `Pe(ℝ^∞, 2^m)` is free. -/
theorem isFreeAction_infiniteSphereProduct (m : ℕ) :
    IsFreeAction (IteratedWreath m) (InfiniteSphereProduct m) := fun g x h ↦
  have := (isQuotientCoveringMap_infiniteOrbitProj m).isCancelSMul
  IsCancelSMul.right_cancel g 1 x (h.trans (one_smul _ x).symm)

/-! ### The epicycles -/

/-- The points of the configuration `ecy(y)`: for `m = 0` the origin, and then the points
`x + ε ecy_i(y₁)` and `-x + ε ecy_i(y₂)` for `y = (y₁, y₂, x)`. -/
def epicyclePoint (ε : ℝ) : ∀ m, InfiniteSphereProduct m → Fin (2 ^ m) → InfiniteEuclidean
  | 0, _, _ => 0
  | m + 1, y, i => Sum.elim (fun j ↦ y.2.2.val + ε • epicyclePoint ε m y.1 j)
      (fun j ↦ -y.2.2.val + ε • epicyclePoint ε m y.2.1 j) ((blocks m).symm i)

variable {ε : ℝ} {m : ℕ}

theorem epicyclePoint_inl (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) (j : Fin (2 ^ m)) :
    epicyclePoint ε (m + 1) (infiniteJoin y₁ y₂ x) (blocks m (.inl j)) =
      x.val + ε • epicyclePoint ε m y₁ j := by
  rw [epicyclePoint, Equiv.symm_apply_apply]
  rfl

theorem epicyclePoint_inr (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) (j : Fin (2 ^ m)) :
    epicyclePoint ε (m + 1) (infiniteJoin y₁ y₂ x) (blocks m (.inr j)) =
      -x.val + ε • epicyclePoint ε m y₂ j := by
  rw [epicyclePoint, Equiv.symm_apply_apply]
  rfl

theorem continuous_epicyclePoint (ε : ℝ) (m : ℕ) (i : Fin (2 ^ m)) :
    Continuous fun y ↦ epicyclePoint ε m y i := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · have h : Continuous fun p : InfiniteSphereProduct m × InfiniteSphereProduct m ×
          InfiniteSphere ↦ p.2.2.val + ε • epicyclePoint ε m p.1 j := by
        have := (ih j).comp (continuous_fst (Y := InfiniteSphereProduct m × InfiniteSphere))
        simp only [Function.comp_def] at this
        fun_prop
      exact h.congr fun p ↦ (epicyclePoint_inl p.1 p.2.1 p.2.2 j).symm
    · have h : Continuous fun p : InfiniteSphereProduct m × InfiniteSphereProduct m ×
          InfiniteSphere ↦ -p.2.2.val + ε • epicyclePoint ε m p.2.1 j := by
        have := (ih j).comp ((continuous_fst (Y := InfiniteSphere)).comp
          (continuous_snd (X := InfiniteSphereProduct m)))
        simp only [Function.comp_def] at this
        fun_prop
      exact h.congr fun p ↦ (epicyclePoint_inr p.1 p.2.1 p.2.2 j).symm

/-- For `0 < ε < 1/3` the points of the configuration have norm at most `3/2`. -/
theorem eucNorm_epicyclePoint_le (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) (y : InfiniteSphereProduct m)
    (i : Fin (2 ^ m)) : eucNorm (epicyclePoint ε m y i) ≤ 3 / 2 := by
  induction m with
  | zero =>
    rw [epicyclePoint, eucNorm_eq_zero.mpr rfl]
    norm_num
  | succ m ih =>
    have key (v w : InfiniteEuclidean) (hv : eucNorm v = 1) (hw : eucNorm w ≤ 3 / 2) :
        eucNorm (v + ε • w) ≤ 3 / 2 := by
      refine (eucNorm_add_le _ _).trans ?_
      rw [hv, eucNorm_smul, abs_of_pos h0]
      nlinarith [eucNorm_nonneg w]
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_infiniteJoin y
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · rw [epicyclePoint_inl]
      exact key _ _ x.eucNorm_val (ih _ _)
    · rw [epicyclePoint_inr]
      exact key _ _ (by rw [eucNorm_neg, x.eucNorm_val]) (ih _ _)

/-- For `0 < ε < 1/3` the points of the configuration are different. -/
theorem epicyclePoint_injective (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (y : InfiniteSphereProduct m) : Function.Injective (epicyclePoint ε m y) := by
  induction m with
  | zero =>
    have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
    exact Function.injective_of_subsingleton _
  | succ m ih =>
    have key (x : InfiniteSphere) (v w : InfiniteEuclidean) (hv : eucNorm v ≤ 3 / 2)
        (hw : eucNorm w ≤ 3 / 2) : x.val + ε • v ≠ -x.val + ε • w := fun h ↦ by
      have h2 : (2 : ℝ) • x.val = ε • w + -(ε • v) := by
        rw [two_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_assoc, h, add_neg_cancel_left]
      have h3 := congrArg eucNorm h2
      have h4 := eucNorm_add_le (ε • w) (-(ε • v))
      rw [← h3, eucNorm_neg, eucNorm_smul, eucNorm_smul, eucNorm_smul, x.eucNorm_val,
        abs_of_pos h0, abs_two] at h4
      nlinarith
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_infiniteJoin y
    have hn := eucNorm_epicyclePoint_le h0 h1 m
    intro i i' h
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i <;>
      obtain ⟨j' | j', rfl⟩ := (blocks m).surjective i' <;>
      simp only [epicyclePoint_inl, epicyclePoint_inr] at h
    · rw [ih y₁ (smul_right_injective _ h0.ne' (add_left_cancel h))]
    · exact absurd h (key x _ _ (hn _ _) (hn _ _))
    · exact absurd h.symm (key x _ _ (hn _ _) (hn _ _))
    · rw [ih y₂ (smul_right_injective _ h0.ne' (add_left_cancel h))]

/-- The points of `ecy(g y)` are those of `ecy(y)` in the order given by `ι_m(g)`. -/
theorem epicyclePoint_smul (ε : ℝ) (m : ℕ) (g : IteratedWreath m) (y : InfiniteSphereProduct m)
    (i : Fin (2 ^ m)) : epicyclePoint ε m (g • y) (sylowHom m g i) = epicyclePoint ε m y i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpair (h₁ h₂ : IteratedWreath m) (y i) : epicyclePoint ε (m + 1) (pair h₁ h₂ • y)
        (sylowHom (m + 1) (pair h₁ h₂) i) = epicyclePoint ε (m + 1) y i := by
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_infiniteJoin y
      rw [pair_smul_infiniteJoin]
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [sylowHom_pair_inl, epicyclePoint_inl, epicyclePoint_inl, ih]
      · rw [sylowHom_pair_inr, epicyclePoint_inr, epicyclePoint_inr, ih]
    have hswap (y i) : epicyclePoint ε (m + 1) (swap m • y) (sylowHom (m + 1) (swap m) i) =
        epicyclePoint ε (m + 1) y i := by
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_infiniteJoin y
      rw [swap_smul_infiniteJoin]
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [sylowHom_swap_inl, epicyclePoint_inr, epicyclePoint_inl, InfiniteSphere.val_neg,
          neg_neg]
      · rw [sylowHom_swap_inr, epicyclePoint_inl, epicyclePoint_inr, InfiniteSphere.val_neg]
    obtain ⟨h₁, h₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap g
    · exact hpair _ _ _ _
    · rw [mul_smul, map_mul, Equiv.Perm.mul_apply, hpair, hswap]

/-- **The Ptolemaic epicycles** `ecy : Pe(ℝ^∞, 2^m) → F(ℝ^∞, 2^m)`, for `0 < ε < 1/3`: Definition
2.1 of arXiv:2004.12350. -/
def epicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    C(InfiniteSphereProduct m, InfiniteConfiguration (Fin (2 ^ m))) :=
  ⟨fun y ↦ ⟨epicyclePoint ε m y, epicyclePoint_injective h0 h1 m y⟩,
    (continuous_pi fun i ↦ continuous_epicyclePoint ε m i).subtype_mk _⟩

/-- The map `ecy` is equivariant along the embedding `ι_m : 𝒮_m → Sym(2^m)`. -/
theorem epicycles_smul (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) (g : IteratedWreath m)
    (y : InfiniteSphereProduct m) :
    epicycles h0 h1 m (g • y) = sylowHom m g • epicycles h0 h1 m y :=
  InfiniteConfiguration.ext_point fun i ↦ by
    obtain ⟨j, rfl⟩ := (sylowHom m g).surjective i
    rw [InfiniteConfiguration.point_smul, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact epicyclePoint_smul ε m g y j

/-! ### The map of orbit spaces -/

/-- The orbit space `F(ℝ^∞, ι)/Sym(ι)`, the space of unordered configurations. -/
abbrev UnorderedInfiniteConfiguration (ι : Type) : Type :=
  orbitRel.Quotient (Equiv.Perm ι) (InfiniteConfiguration ι)

/-- The projection `F(ℝ^∞, ι) → F(ℝ^∞, ι)/Sym(ι)`. -/
def unorderedProj (ι : Type) : C(InfiniteConfiguration ι, UnorderedInfiniteConfiguration ι) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem factorsThrough_epicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    Function.FactorsThrough ((unorderedProj (Fin (2 ^ m))).comp (epicycles h0 h1 m))
      (infiniteOrbitProj m) := fun y y' h ↦ by
  obtain ⟨g, rfl⟩ := (isQuotientCoveringMap_infiniteOrbitProj m).apply_eq_iff_mem_orbit.mp h
  exact Quotient.sound ⟨sylowHom m g, (epicycles_smul h0 h1 m g y').symm⟩

/-- **The map `Pe(ℝ^∞, 2^m)/𝒮_m → F(ℝ^∞, 2^m)/Sym(2^m)`** induced by the map `ecy`. -/
def orbitEpicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    C(InfiniteWreathTower m, UnorderedInfiniteConfiguration (Fin (2 ^ m))) :=
  (isQuotientCoveringMap_infiniteOrbitProj m).toIsQuotientMap.lift _
    (factorsThrough_epicycles h0 h1 m)

theorem orbitEpicycles_apply (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) (y : InfiniteSphereProduct m) :
    orbitEpicycles h0 h1 m (infiniteOrbitProj m y) = unorderedProj _ (epicycles h0 h1 m y) :=
  DFunLike.congr_fun ((isQuotientCoveringMap_infiniteOrbitProj m).toIsQuotientMap.lift_comp _
    (factorsThrough_epicycles h0 h1 m)) y

open Height GroupCohomologyTwo

/-- **The restriction `H*(Sym(2^m); 𝔽₂) → H*(𝒮_m; 𝔽₂)` is injective**, for the classifying spaces of
the two groups. -/
theorem groupRes_sylowHom_injective (m n : ℕ) : Function.Injective (groupRes (sylowHom m) n) :=
  groupRes_injective_of_odd_index_range _ (sylowHom_injective m) (odd_index_range_sylowHom m) n

/-- **Theorem 4.1 of arXiv:2004.12350 for `d = ∞`.** The map
`Pe(ℝ^∞, 2^m)/𝒮_m → F(ℝ^∞, 2^m)/Sym(2^m)` induced by the Ptolemaic epicycles is injective in
mod-2 cohomology. -/
theorem pull_orbitEpicycles_injective (h0 : 0 < ε) (h1 : ε < 1 / 3) (m n : ℕ) :
    Function.Injective (pull (orbitEpicycles h0 h1 m) R n) := by
  have hq := InfiniteConfiguration.isQuotientCoveringMap_quotientMk (ι := Fin (2 ^ m))
  have hq' := isQuotientCoveringMap_infiniteOrbitProj m
  have h (x : H (TauCeti.classifyingSpace (Equiv.Perm (Fin (2 ^ m)))) n) :
      pull (orbitEpicycles h0 h1 m) R n (freeModelEquiv hq n x) =
        freeModelEquiv hq' n (groupRes (sylowHom m) n x) :=
    pull_freeModelEquiv hq hq' (sylowHom m) (epicycles h0 h1 m) (epicycles_smul h0 h1 m) _
      (orbitEpicycles_apply h0 h1 m) n x
  intro x y hxy
  obtain ⟨x, rfl⟩ := (freeModelEquiv hq n).surjective x
  obtain ⟨y, rfl⟩ := (freeModelEquiv hq n).surjective y
  rw [h, h] at hxy
  rw [groupRes_sylowHom_injective m n ((freeModelEquiv hq' n).injective hxy)]

end WreathTower

end TopComb
