module

public import TopComb.HyperplaneCut.Gysin

@[expose] public section

/-!
# Transfers of products are annihilated by the Gysin map

Let `c : ι → ℕ` be a nonconstant colouring of a finite set. We compare three patterns:

* `Pattern.full ι`: distinct points, up to all permutations, that is, unordered configurations;
* `Pattern.coloured c`: distinct points, up to the permutations that preserve the colours;
* `Pattern.block c`: points of the same colour are distinct, up to the permutations that preserve
  the colours, that is, the product of the spaces of unordered configurations of each colour.

For the pattern `block c` the points of different colours can be moved apart in the direction of
the first coordinate, so the restriction to the configurations that are not level is injective
(`restrict_block_injective`) and the Gysin map vanishes (`gysin_block`). By naturality the Gysin map
of the unordered configurations vanishes on the transfers of the classes that are pulled back from
the product (`gysin_transfer_block`). If the number of sheets is odd, then it vanishes on the
classes of the unordered configurations whose pullbacks to the coloured configurations come from
the product (`gysin_eq_zero_of_odd`).
-/

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti unitInterval

namespace TopComb.HyperplaneCut

namespace Pattern

variable {ι : Type}

local notation "𝔽₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- Distinct points up to all permutations. -/
def full (ι : Type) : Pattern ι where
  rel i j := i ≠ j
  group := ⊤
  rel_perm g _ _ _ h e := h (g.injective e)
  exists_rel g _ hg := by
    by_contra! h
    exact hg (Equiv.ext fun i ↦ (h i).symm)

/-- The permutations that preserve a colouring. -/
def colourGroup (c : ι → ℕ) : Subgroup (Equiv.Perm ι) where
  carrier := {g | ∀ i, c (g i) = c i}
  mul_mem' {g h} hg hh i := (hg (h i)).trans (hh i)
  one_mem' _ := rfl
  inv_mem' {g} hg i := by simpa using (hg (g⁻¹ i)).symm

/-- Distinct points up to the permutations that preserve a colouring. -/
def coloured (c : ι → ℕ) : Pattern ι where
  rel i j := i ≠ j
  group := colourGroup c
  rel_perm g _ _ _ h e := h (g.injective e)
  exists_rel g _ hg := (full ι).exists_rel g trivial hg

/-- Families of points in which points of the same colour are distinct, up to the permutations that
preserve the colouring. -/
def block (c : ι → ℕ) : Pattern ι where
  rel i j := i ≠ j ∧ c i = c j
  group := colourGroup c
  rel_perm g hg i j h := ⟨fun e ↦ h.1 (g.injective e), by rw [hg i, hg j, h.2]⟩
  exists_rel g hg h := by
    obtain ⟨i, hi⟩ := (full ι).exists_rel g trivial h
    exact ⟨i, hi, (hg i).symm⟩

theorem coloured_le_full (c : ι → ℕ) : coloured c ≤ full ι := ⟨le_top, fun _ _ h ↦ h⟩

theorem coloured_rel_full (c : ι → ℕ) (i j : ι) (h : (coloured c).rel i j) :
    (full ι).rel i j := h

theorem coloured_le_block (c : ι → ℕ) : coloured c ≤ block c := ⟨_root_.le_refl _, fun _ _ h ↦ h.1⟩

variable [Fintype ι] (c : ι → ℕ) (W : Type) [TopologicalSpace W]

/-! ### Moving the colours apart -/

/-- A number that exceeds the differences of the first coordinates of the points. -/
def spread (x : ι → ℝ × W) : ℝ := 1 + ∑ i, |(x i).1|

omit [TopologicalSpace W] in
variable {W} in
theorem sub_lt_spread (x : ι → ℝ × W) {i j : ι} (h : i ≠ j) :
    (x i).1 - (x j).1 < spread W x := by
  classical
  have h₁ : |(x i).1| + |(x j).1| ≤ ∑ i, |(x i).1| := by
    rw [← Finset.sum_pair (f := fun i ↦ |(x i).1|) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  have h₂ := le_abs_self (x i).1
  have h₃ := neg_abs_le (x j).1
  rw [spread]
  linarith

/-- The points of the colour `n` are moved by `θ n s` in the direction of the first coordinate,
where `s` is the spread of the configuration. -/
def moveConf : C(I × (block c).Conf (ContinuousMap.id (ℝ × W)),
    (block c).Conf (ContinuousMap.id (ℝ × W))) where
  toFun z := ⟨fun i ↦ ((z.2 i).1 + z.1 * (spread W z.2 * c i), (z.2 i).2), fun i j h e ↦ by
    have e₂ : (z.2 i).2 = (z.2 j).2 := (Prod.ext_iff.1 e).2
    refine z.2.2 i j h (Prod.ext ?_ e₂)
    have e₁ : (z.2 i).1 + z.1 * (spread W z.2 * c i) = (z.2 j).1 + z.1 * (spread W z.2 * c j) :=
      (Prod.ext_iff.1 e).1
    rw [h.2] at e₁
    exact add_right_cancel e₁⟩
  continuous_toFun := Conf.continuous_mk fun i ↦ by
    have h (i : ι) : Continuous fun z : I × (block c).Conf (ContinuousMap.id (ℝ × W)) ↦ z.2 i :=
      (Conf.continuous_eval i).comp continuous_snd
    have hs : Continuous fun z : I × (block c).Conf (ContinuousMap.id (ℝ × W)) ↦ spread W z.2 :=
      continuous_const.add (continuous_finsetSum _ fun i _ ↦ (continuous_fst.comp (h i)).abs)
    exact ((continuous_fst.comp (h i)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hs.mul continuous_const))).prodMk
        (continuous_snd.comp (h i))

theorem moveConf_smul (θ : I) (g : (block c).group)
    (x : (block c).Conf (ContinuousMap.id (ℝ × W))) :
    moveConf c W (θ, g • x) = g • moveConf c W (θ, x) := by
  have hs : spread W (g • x) = spread W x :=
    congrArg (1 + ·) (Equiv.sum_comp g⁻¹.1 fun i ↦ |(x i).1|)
  have hc (i : ι) : c (g⁻¹.1 i) = c i := g⁻¹.2 i
  refine Conf.ext fun i ↦ Prod.ext ?_ rfl
  change (x (g⁻¹.1 i)).1 + θ * (spread W (g • x) * c i) =
    (x (g⁻¹.1 i)).1 + θ * (spread W x * c (g⁻¹.1 i))
  rw [hs, hc]

/-- The deformation of the space of configurations that moves the colours apart. -/
def move : C(I × (block c).Space (ContinuousMap.id (ℝ × W)),
    (block c).Space (ContinuousMap.id (ℝ × W))) where
  toFun z := Quotient.lift (fun x ↦ (block c).proj _ (moveConf c W (z.1, x))) (fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := hxy
    exact proj_eq_iff.2 ⟨g, (moveConf_smul c W z.1 g y).symm⟩) z.2
  continuous_toFun := by
    have h := IsOpenQuotientMap.id.prodMap (X := I) (Y := I)
      (isOpenQuotientMap_proj (block c) (ContinuousMap.id (ℝ × W)))
    refine h.isQuotientMap.continuous_iff.2 ?_
    exact ((block c).proj _).continuous.comp (moveConf c W).continuous

@[simp] theorem move_proj (θ : I) (x : (block c).Conf (ContinuousMap.id (ℝ × W))) :
    move c W (θ, (block c).proj _ x) = (block c).proj _ (moveConf c W (θ, x)) := rfl

theorem move_zero (z : (block c).Space (ContinuousMap.id (ℝ × W))) : move c W (0, z) = z := by
  obtain ⟨x, rfl⟩ := proj_surjective _ z
  refine congrArg ((block c).proj _) (Conf.ext fun i ↦ Prod.ext ?_ rfl)
  change (x i).1 + ((0 : I) : ℝ) * _ = _
  simp

variable {c} (hc : ∃ i j, c i ≠ c j)

include hc in
/-- At the end of the deformation no configuration is level. -/
theorem move_one_mem (z : (block c).Space (ContinuousMap.id (ℝ × W))) :
    move c W (1, z) ∈ (block c).notLevel (ContinuousMap.id (ℝ × W)) := by
  obtain ⟨x, rfl⟩ := proj_surjective _ z
  obtain ⟨i, j, hij⟩ : ∃ i j, c i < c j := by
    obtain ⟨i, j, h⟩ := hc
    exact h.lt_or_gt.elim (fun h ↦ ⟨i, j, h⟩) fun h ↦ ⟨j, i, h⟩
  refine ⟨i, j, fun e ↦ ?_⟩
  have e' : (x i).1 + ((1 : I) : ℝ) * (spread W x * c i) =
    (x j).1 + ((1 : I) : ℝ) * (spread W x * c j) := e
  have h₁ := sub_lt_spread (x : ι → ℝ × W) (i := i) (j := j) fun h ↦ hij.ne (congrArg c h)
  have h₂ : (c i : ℝ) + 1 ≤ c j := by exact_mod_cast hij
  have h₃ : 0 < spread W x := by
    rw [spread]
    positivity
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₃.le
  rw [Icc.coe_one, one_mul, one_mul] at e'
  linarith

include hc in
/-- **Restriction to the configurations that are not level** is injective in the cohomology of
`(block c).Space (ℝ × W)`. -/
theorem restrict_block_injective (n : ℕ) : Function.Injective ((block c).restrict W n) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  let E := ((block c).ambientPair W).fst
  let g : E ⟶ ((block c).ambientPair W).snd := ofHom
    ⟨fun z ↦ ⟨move c W (1, z), move_one_mem W hc z⟩,
      ((move c W).continuous.comp (by fun_prop)).subtype_mk _⟩
  have H : TopCat.Homotopy (𝟙 E) (g ≫ ((block c).ambientPair W).map) :=
    { toFun := move c W
      continuous_toFun := (move c W).continuous
      map_zero_left := move_zero c W
      map_one_left _ := rfl }
  have h := ConcreteCategory.congr_hom (H.congr_singularCohomologyMap 𝔽₂ (ZMod 2) 𝔽₂ n) z
  rw [TopCat.singularCohomologyMap_id, TopCat.singularCohomologyMap_comp] at h
  exact h.trans ((congrArg (TopCat.singularCohomologyMap g n) hz).trans (map_zero _))

/-! ### The vanishing theorem -/

variable [Nontrivial ι] [T2Space W] [LocallyCompactSpace W]

include hc in
/-- The Gysin map vanishes on the cohomology of the product of the configuration spaces of the
colours. -/
theorem gysin_block {p m : ℕ} (hm : p + codim ι = m)
    (v : (block c).Coh (ContinuousMap.id W) p) : (block c).gysin W hm v = 0 := by
  refine restrict_block_injective W hc m ?_
  rw [map_zero]
  exact LinearMap.mem_ker.1 (((block c).ker_restrict W hm).symm ▸ LinearMap.mem_range_self _ v)

variable (c) in
/-- The pullback from the product of the configuration spaces of the colours to the coloured
configurations. -/
def pullBlock (n : ℕ) :
    (block c).Coh (ContinuousMap.id W) n ⟶ (coloured c).Coh (ContinuousMap.id W) n :=
  TopCat.singularCohomologyMap
    (ofHom (spaceMap (coloured_le_block c) (ContinuousMap.id W) fun _ _ e ↦ e)) n

variable (c) in
/-- The covering of the unordered configurations by the coloured configurations. -/
def forgetColour : C((coloured c).Base W, (full ι).Base W) :=
  spaceMap (coloured_le_full c) (ContinuousMap.id W) fun _ _ e ↦ e

include hc in
/-- **The Gysin map vanishes on the transfers of products**: for the covering
`p : (coloured c).Base W → (full ι).Base W` and the inclusion `q` of the coloured configurations
into the product of the configuration spaces of the colours, `i_!(tr_p(q^* v)) = 0`. -/
theorem gysin_transfer_block {p m : ℕ} (hm : p + codim ι = m)
    (v : (block c).Coh (ContinuousMap.id W) p) :
    (full ι).gysin W hm (transfer (coloured_le_full c) (coloured_rel_full c) (ContinuousMap.id W) p
      (pullBlock c W p v)) = 0 := by
  rw [gysin_transfer, pullBlock, ← gysin_naturality, gysin_block W hc, map_zero, map_zero]

include hc in
/-- If the covering by the coloured configurations has an odd number of sheets, then the Gysin map
vanishes on the classes whose pullbacks to the coloured configurations come from the product. -/
theorem gysin_eq_zero_of_odd {d : ℕ} (hd : Odd d)
    (hs : ∀ b, Nat.card (forgetColour c W ⁻¹' {b}) = d) {p m : ℕ} (hm : p + codim ι = m)
    (y : (full ι).Coh (ContinuousMap.id W) p) (v : (block c).Coh (ContinuousMap.id W) p)
    (hy : TopCat.singularCohomologyMap (ofHom (forgetColour c W)) p y = pullBlock c W p v) :
    (full ι).gysin W hm y = 0 := by
  have h₁ : transfer (coloured_le_full c) (coloured_rel_full c) (ContinuousMap.id W) p
      (TopCat.singularCohomologyMap (ofHom (forgetColour c W)) p y) = d • y :=
    coveringTransfer_map 𝔽₂ 𝔽₂ _ _ hs p y
  have h₂ : d • y = y := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), (ZMod.natCast_eq_one_iff_odd (n := d)).2 hd, one_smul]
  rw [← h₂, ← h₁, hy]
  exact gysin_transfer_block W hc hm v

end Pattern

end TopComb.HyperplaneCut
