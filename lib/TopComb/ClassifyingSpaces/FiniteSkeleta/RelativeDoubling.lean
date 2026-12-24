module

public import TopComb.Cohomology.PairLocalization
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Relative cohomology as a summand of the cohomology of a double

For a subset `B` of a space `Z` let `D` be the double: two copies of `Z`, joined by the cylinder
over `B`, as a subspace of `Z × ℝ`. The projection `D → Z` is a retraction onto either copy, and
the relative group `Hⁿ(Z, B; M)` is the kernel of the restriction `Hⁿ(D; M) → Hⁿ(Z; M)` to the
bottom copy. This holds for every subset `B`, and the identification is natural in the pair and
linear over the cohomology of `Z`. Natural exact sequences for spaces therefore give exact
sequences for pairs.

* `TopComb.RelativeDouble.Double`: the double;
* `TopComb.RelativeDouble.toDouble`: the map `Hⁿ(Z, B; M) → Hⁿ(D; M)`;
* `TopComb.RelativeDouble.injective_toDouble`, `TopComb.RelativeDouble.exact_toDouble`: it
  identifies the relative group with the kernel of the restriction to the bottom copy;
* `TopComb.RelativeDouble.toDouble_rel`, `TopComb.RelativeDouble.toDouble_cup`: naturality and
  linearity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology TauCeti TopComb.PairLocalization

namespace TopComb.RelativeDouble

section Spaces

variable {Z : Type} (B : Set Z)

/-- The double of `Z` along `B`: the points `(z, s)` with `s = 0`, or `s = 1`, or `z ∈ B` and
`0 ≤ s ≤ 1`. -/
def carrier : Set (Z × ℝ) := {x | x.2 = 0 ∨ x.2 = 1 ∨ x.1 ∈ B ∧ x.2 ∈ Icc (0 : ℝ) 1}

/-- The double as a type. -/
abbrev Double : Type := carrier B

variable {B} in
/-- The height of a point of the double lies in the unit interval. -/
theorem height_mem (x : Double B) : x.1.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨z, s⟩, h | h | h⟩ := x
  · exact (show s = 0 from h).symm ▸ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
  · exact (show s = 1 from h).symm ▸ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  · exact h.2

/-- The lower part of the double. -/
def lower : Set (Double B) := {x | x.1.2 < 2 / 3}

/-- The upper part of the double. -/
def upper : Set (Double B) := {x | 1 / 3 < x.1.2}

variable {B} in
/-- The points of the double at intermediate heights lie over `B`. -/
theorem mem_of_mem_lower_of_mem_upper {x : Double B} (h : x ∈ lower B) (h' : x ∈ upper B) :
    x.1.1 ∈ B := by
  obtain ⟨⟨z, s⟩, hs | hs | hs⟩ := x
  · exact absurd (h'.trans_eq (show s = 0 from hs)) (by norm_num)
  · exact absurd ((show s = 1 from hs).symm.trans_lt h) (by norm_num)
  · exact hs.1

variable [TopologicalSpace Z]

/-- The lower part is open. -/
theorem isOpen_lower : IsOpen (lower B) :=
  isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const

/-- The upper part is open. -/
theorem isOpen_upper : IsOpen (upper B) :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)

omit [TopologicalSpace Z] in
/-- The two parts cover the double. -/
theorem upper_union_lower : upper B ∪ lower B = univ :=
  eq_univ_of_forall fun x ↦ (lt_or_ge (1 / 3 : ℝ) x.1.2).imp id fun h ↦
    show x.1.2 < 2 / 3 from h.trans_lt (by norm_num)

/-- The retraction of the double onto `Z`. -/
def fold : C(Double B, Z) := ⟨fun x ↦ x.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The bottom copy of `Z`. -/
def bottom : C(Z, Double B) := ⟨fun z ↦ ⟨(z, 0), Or.inl rfl⟩, by fun_prop⟩

/-- The bottom copy as a map into the lower part. -/
def bottomLower : C(Z, lower B) :=
  ⟨fun z ↦ ⟨bottom B z, show (0 : ℝ) < 2 / 3 by norm_num⟩, by fun_prop⟩

/-- The top copy as a map into the upper part. -/
def topUpper : C(Z, upper B) :=
  ⟨fun z ↦ ⟨⟨(z, 1), Or.inr (Or.inl rfl)⟩, show (1 / 3 : ℝ) < 1 by norm_num⟩, by fun_prop⟩

/-- Moving a point of the lower part down to the bottom. -/
def lowerContraction :
    ((bottomLower B).comp ((fold B).comp ⟨Subtype.val, continuous_subtype_val⟩)).Homotopy
      (ContinuousMap.id (lower B)) where
  toFun p := ⟨⟨(p.2.1.1.1, (p.1 : ℝ) * p.2.1.1.2), by
    obtain ⟨t, ⟨⟨⟨z, s⟩, h⟩, hs⟩⟩ := p
    have hs' : s < 2 / 3 := hs
    rcases h with h | h | h
    · exact Or.inl (show (t : ℝ) * s = 0 by rw [show s = 0 from h, mul_zero])
    · exact absurd ((show s = 1 from h).symm.trans_lt hs') (by norm_num)
    · exact Or.inr (Or.inr ⟨h.1, mul_nonneg t.2.1 h.2.1,
        (mul_le_of_le_one_left h.2.1 t.2.2).trans h.2.2⟩)⟩, by
    have h := height_mem p.2.1
    have hs : p.2.1.1.2 < 2 / 3 := p.2.2
    exact (mul_le_of_le_one_left h.1 p.1.2.2).trans_lt hs⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  map_zero_left x := Subtype.ext (Subtype.ext (Prod.ext rfl (zero_mul _)))
  map_one_left x := Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul _)))

/-- Moving a point of the upper part up to the top. -/
def upperContraction :
    ((topUpper B).comp ((fold B).comp ⟨Subtype.val, continuous_subtype_val⟩)).Homotopy
      (ContinuousMap.id (upper B)) where
  toFun p := ⟨⟨(p.2.1.1.1, 1 - (p.1 : ℝ) * (1 - p.2.1.1.2)), by
    obtain ⟨t, ⟨⟨⟨z, s⟩, h⟩, hs⟩⟩ := p
    have hs' : 1 / 3 < s := hs
    rcases h with h | h | h
    · exact absurd (hs'.trans_eq (show s = 0 from h)) (by norm_num)
    · exact Or.inr (Or.inl (show 1 - (t : ℝ) * (1 - s) = 1 by
        rw [show s = 1 from h, sub_self, mul_zero, sub_zero]))
    · have h₀ : 0 ≤ (t : ℝ) * (1 - s) := mul_nonneg t.2.1 (sub_nonneg.2 h.2.2)
      have h₁ : (t : ℝ) * (1 - s) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.2 h.2.2) t.2.2).trans (sub_le_self _ h.2.1)
      exact Or.inr (Or.inr ⟨h.1, sub_nonneg.2 h₁, sub_le_self _ h₀⟩)⟩, by
    have h := height_mem p.2.1
    have hs : 1 / 3 < p.2.1.1.2 := p.2.2
    have h₁ : (p.1 : ℝ) * (1 - p.2.1.1.2) ≤ 1 - p.2.1.1.2 :=
      mul_le_of_le_one_left (sub_nonneg.2 h.2) p.1.2.2
    exact show 1 / 3 < 1 - (p.1 : ℝ) * (1 - p.2.1.1.2) by linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  map_zero_left x := Subtype.ext (Subtype.ext (Prod.ext rfl
    (show 1 - 0 * (1 - x.1.1.2) = 1 by rw [zero_mul, sub_zero])))
  map_one_left x := Subtype.ext (Subtype.ext (Prod.ext rfl
    (show 1 - 1 * (1 - x.1.1.2) = x.1.1.2 by rw [one_mul, sub_sub_cancel])))

/-- `Z` is homotopy equivalent to the lower part. -/
def lowerEquiv : ContinuousMap.HomotopyEquiv Z (lower B) where
  toFun := bottomLower B
  invFun := (fold B).comp ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨lowerContraction B⟩

/-- The upper part is homotopy equivalent to `Z`, by the retraction. -/
def upperEquiv : ContinuousMap.HomotopyEquiv (upper B) Z where
  toFun := (fold B).comp ⟨Subtype.val, continuous_subtype_val⟩
  invFun := topUpper B
  left_inv := ⟨upperContraction B⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- The intermediate part of the double, as a subset of the upper part. -/
abbrev middle : Set (upper B) := Subtype.val ⁻¹' lower B

/-- The intermediate part of the double is homotopy equivalent to `B`, by the retraction. -/
def middleEquiv : ContinuousMap.HomotopyEquiv (middle B) B where
  toFun := ⟨fun x ↦ ⟨x.1.1.1.1, mem_of_mem_lower_of_mem_upper x.2 x.1.2⟩, by fun_prop⟩
  invFun := ⟨fun z ↦ ⟨⟨⟨(z.1, 1 / 2), Or.inr (Or.inr ⟨z.2, by norm_num, by norm_num⟩)⟩,
    show (1 / 3 : ℝ) < 1 / 2 by norm_num⟩, show (1 / 2 : ℝ) < 2 / 3 by norm_num⟩, by fun_prop⟩
  left_inv := ⟨{
    toFun := fun p ↦ ⟨⟨⟨(p.2.1.1.1.1, (1 - (p.1 : ℝ)) * (1 / 2) + p.1 * p.2.1.1.1.2), by
      have h := height_mem p.2.1.1
      have h₀ := p.1.2.1
      have h₁ := p.1.2.2
      refine Or.inr (Or.inr ⟨mem_of_mem_lower_of_mem_upper p.2.2 p.2.1.2, ?_, ?_⟩)
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 h₁) (by norm_num)) (mul_nonneg h₀ h.1)
      · change (1 - (p.1 : ℝ)) * (1 / 2) + p.1 * p.2.1.1.1.2 ≤ 1
        nlinarith [mul_le_of_le_one_right h₀ h.2]⟩, by
      have hs : 1 / 3 < p.2.1.1.1.2 := p.2.1.2
      have h₀ := p.1.2.1
      have h₁ := p.1.2.2
      change 1 / 3 < (1 - (p.1 : ℝ)) * (1 / 2) + p.1 * p.2.1.1.1.2
      nlinarith [mul_le_mul_of_nonneg_left hs.le h₀]⟩, by
      have hs : p.2.1.1.1.2 < 2 / 3 := p.2.2
      have h₀ := p.1.2.1
      have h₁ := p.1.2.2
      change (1 - (p.1 : ℝ)) * (1 / 2) + p.1 * p.2.1.1.1.2 < 2 / 3
      nlinarith [mul_le_mul_of_nonneg_left hs.le h₀]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
      fun_prop
    map_zero_left := fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl
      (show (1 - 0) * (1 / 2) + 0 * x.1.1.1.2 = (1 / 2 : ℝ) by ring))))
    map_one_left := fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl
      (show (1 - 1) * (1 / 2) + 1 * x.1.1.1.2 = x.1.1.1.2 by ring)))) }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- The retraction as a map of pairs from the upper part, relative to the intermediate part, to
`(Z, B)`. -/
def upperMap : TopPair.interPair (X := TopCat.of (Double B)) (upper B) (lower B) ⟶
    TopPair.ofSubset (X := TopCat.of Z) B :=
  TopPair.ofSubsetMap (TopCat.ofHom (upperEquiv B).toFun)
    fun x hx ↦ mem_of_mem_lower_of_mem_upper hx x.2

variable {B} {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z, Z')) (hf : MapsTo f B B')

/-- The map of doubles of a map of pairs. -/
def map : C(Double B, Double B') :=
  ⟨fun x ↦ ⟨(f x.1.1, x.1.2), x.2.imp id (Or.imp id fun h ↦ ⟨hf h.1, h.2⟩)⟩, by fun_prop⟩

/-- The map of doubles is compatible with the bottom copies. -/
theorem map_comp_bottom : (map f hf).comp (bottom B) = (bottom B').comp f := rfl

/-- The map of doubles is compatible with the retractions. -/
theorem fold_comp_map : (fold B').comp (map f hf) = f.comp (fold B) := rfl

end Spaces

/-! ### Relative cohomology -/

section Cohomology

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k) {Z : Type} [TopologicalSpace Z] (B : Set Z)

local notation "𝕜" => (ModuleCat.of k k)

/-- The pair `(Z, B)`. -/
abbrev pair : TopPair := TopPair.ofSubset (X := TopCat.of Z) B

/-- The pair of the double and its lower part. -/
abbrev doublePair : TopPair := TopPair.ofSubset (X := TopCat.of (Double B)) (lower B)

/-- The inclusion of the upper part, relative to the intermediate part, into the double, relative to
the lower part. -/
abbrev excise : TopPair.interPair (X := TopCat.of (Double B)) (upper B) (lower B) ⟶ doublePair B :=
  TopPair.excisionMap (X := TopCat.of (Double B)) (upper B) (lower B)

/-- Excision for the double. -/
theorem bijective_rel_excise (n : ℕ) : Function.Bijective (rel M (excise B) n) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (TopPair.isIso_singularCohomologyMap_excisionMap 𝕜 k M (X := TopCat.of (Double B)) (upper B)
      (lower B) (by rw [(isOpen_upper B).interior_eq, (isOpen_lower B).interior_eq,
        upper_union_lower]) n)

/-- The map of total spaces of the retraction of the upper part. -/
theorem fst_upperMap : TopPair.Hom.fst (upperMap B) = TopCat.ofHom (upperEquiv B).toFun :=
  TopPair.ofSubsetMap_fst _ _

/-- The map of subspaces of the retraction of the upper part. -/
theorem snd_upperMap : TopPair.Hom.snd (upperMap B) = TopCat.ofHom (middleEquiv B).toFun :=
  TopCat.ext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)

/-- The map of total spaces of the inclusion of the upper part. -/
theorem fst_excise : TopPair.Hom.fst (excise B) =
    TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(upper B, Double B)) :=
  TopCat.ext fun x ↦ TopPair.excisionMap_fst_apply _ _ x

/-- The retraction of the upper part induces isomorphisms of relative cohomology. -/
theorem bijective_rel_upperMap (n : ℕ) : Function.Bijective (rel M (upperMap B) n) := by
  refine (ConcreteCategory.isIso_iff_bijective _).1
    (TopPair.isIso_singularCohomologyMap_of_forall_isIso (upperMap B) (fun m ↦ ?_) (fun m ↦ ?_) n)
  · rw [fst_upperMap]
    exact (upperEquiv B).isIso_singularCohomologyMap 𝕜 k M m
  · rw [snd_upperMap]
    exact (middleEquiv B).isIso_singularCohomologyMap 𝕜 k M m

/-- The identification of `Hⁿ(Z, B; M)` with the cohomology of the double relative to its lower
part. -/
def excisionEquiv (n : ℕ) : R M (pair B) n ≃ₗ[k] R M (doublePair B) n :=
  (LinearEquiv.ofBijective _ (bijective_rel_upperMap M B n)).trans
    (LinearEquiv.ofBijective _ (bijective_rel_excise M B n)).symm

/-- The class of the double that corresponds to a relative class. -/
theorem rel_excise_excisionEquiv (n : ℕ) (x : R M (pair B) n) :
    rel M (excise B) n (excisionEquiv M B n x) = rel M (upperMap B) n x :=
  (LinearEquiv.ofBijective _ (bijective_rel_excise M B n)).apply_symm_apply _

/-- The restriction to the bottom copy of `Z`. -/
abbrev toBottom (n : ℕ) : H M (TopCat.of (Double B)) n →ₗ[k] H M (TopCat.of Z) n :=
  pull M (TopCat.ofHom (bottom B)) n

/-- The pullback along the retraction. -/
abbrev ofFold (n : ℕ) : H M (TopCat.of Z) n →ₗ[k] H M (TopCat.of (Double B)) n :=
  pull M (TopCat.ofHom (fold B)) n

/-- **The map** `Hⁿ(Z, B; M) → Hⁿ(D; M)` from the relative cohomology to the cohomology of the
double. -/
def toDouble (n : ℕ) : R M (pair B) n →ₗ[k] H M (TopCat.of (Double B)) n :=
  forget M (doublePair B) n ∘ₗ (excisionEquiv M B n).toLinearMap

/-- Pullback along a composite, on elements. -/
theorem pull_pull {X Y W : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ W) (n : ℕ) (x : H M W n) :
    pull M f n (pull M g n x) = pull M (f ≫ g) n x :=
  (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g n) x).symm

/-- The retraction splits the restriction to the bottom copy. -/
theorem toBottom_ofFold (n : ℕ) (x : H M (TopCat.of Z) n) :
    toBottom M B n (ofFold M B n x) = x := by
  rw [toBottom, ofFold, pull_pull]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := 𝕜) (k := k) (M := M)
    (TopCat.of Z) n) x

/-- The restriction to the lower part vanishes if and only if the restriction to the bottom copy
does. -/
theorem restrict_lower_eq_zero_iff (n : ℕ) (x : H M (TopCat.of (Double B)) n) :
    pull M (doublePair B).map n x = 0 ↔ toBottom M B n x = 0 := by
  have h : toBottom M B n x =
      pull M (TopCat.ofHom (bottomLower B)) n (pull M (doublePair B).map n x) :=
    (pull_pull M (TopCat.ofHom (bottomLower B)) (doublePair B).map n x).symm
  have hb : Function.Injective (pull M (TopCat.ofHom (bottomLower B)) n) :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      ((lowerEquiv B).isIso_singularCohomologyMap 𝕜 k M n)).1
  exact (map_eq_zero_iff (pull M (TopCat.ofHom (bottomLower B)) n) hb).symm.trans
    (Iff.of_eq (congrArg (· = 0) h.symm))

/-- Every class of the lower part extends to the double. -/
theorem surjective_restrict_lower (n : ℕ) :
    Function.Surjective (pull M (doublePair B).map n) := by
  intro y
  have hb : Function.Injective (pull M (TopCat.ofHom (bottomLower B)) n) :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      ((lowerEquiv B).isIso_singularCohomologyMap 𝕜 k M n)).1
  exact ⟨ofFold M B n (pull M (TopCat.ofHom (bottomLower B)) n y),
    hb ((pull_pull M (TopCat.ofHom (bottomLower B)) (doublePair B).map n _).trans
      (toBottom_ofFold M B n _))⟩

/-- **The relative cohomology embeds in the cohomology of the double.** -/
theorem injective_toDouble (n : ℕ) : Function.Injective (toDouble M B n) := by
  have key : ∀ y : R M (doublePair B) n, forget M (doublePair B) n y = 0 → y = 0 := by
    intro y hy
    cases n with
    | zero => exact forget_zero_inj hy
    | succ n =>
      obtain ⟨z, rfl⟩ := lift_delta hy
      obtain ⟨w, rfl⟩ := surjective_restrict_lower M B n z
      exact delta_restrict w
  exact (injective_iff_map_eq_zero _).2 fun x hx ↦
    (excisionEquiv M B n).map_eq_zero_iff.1 (key _ hx)

/-- **The image of the relative cohomology** consists of the classes of the double that vanish on
the bottom copy. -/
theorem exact_toDouble (n : ℕ) : Function.Exact (toDouble M B n) (toBottom M B n) := by
  intro x
  rw [← restrict_lower_eq_zero_iff]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := lift_forget hx
    obtain ⟨z, rfl⟩ := (excisionEquiv M B n).surjective y
    exact ⟨z, rfl⟩
  · rintro ⟨y, rfl⟩
    exact restrict_forget _

/-- The classes from the relative group vanish on the bottom copy. -/
theorem toBottom_toDouble (n : ℕ) (x : R M (pair B) n) : toBottom M B n (toDouble M B n x) = 0 :=
  (exact_toDouble M B n _).2 ⟨x, rfl⟩

variable {M B}

/-- A class of the double relative to the lower part which has the right restriction to the upper
part represents a given relative class. -/
theorem toDouble_eq {n : ℕ} {x : R M (pair B) n} {y : R M (doublePair B) n}
    (h : rel M (excise B) n y = rel M (upperMap B) n x) :
    toDouble M B n x = forget M (doublePair B) n y := by
  refine congrArg (forget M (doublePair B) n) ((bijective_rel_excise M B n).1 ?_)
  exact (rel_excise_excisionEquiv M B n x).trans h.symm

/-- Pullback of relative classes along a composite, on elements. -/
theorem rel_rel {P Q S : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ S) (n : ℕ) (x : R M S n) :
    rel M f n (rel M g n x) = rel M (f ≫ g) n x :=
  (TopPair.singularCohomologyMap_comp_apply f g n x).symm

variable {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z, Z')) (hf : MapsTo f B B')

/-- The map of pairs of a continuous map that carries `B` into `B'`. -/
abbrev pairMap : pair B ⟶ pair B' := TopPair.ofSubsetMap (TopCat.ofHom f) hf

/-- **Naturality** in the pair. -/
theorem toDouble_rel (n : ℕ) (x : R M (pair B') n) :
    toDouble M B n (rel M (pairMap f hf) n x) =
      pull M (TopCat.ofHom (map f hf)) n (toDouble M B' n x) := by
  let D : doublePair B ⟶ doublePair B' :=
    TopPair.ofSubsetMap (TopCat.ofHom (map f hf)) fun _ h ↦ h
  let u : C(upper B, upper B') := ⟨fun x ↦ ⟨map f hf x.1, x.2⟩, by fun_prop⟩
  let U : TopPair.interPair (X := TopCat.of (Double B)) (upper B) (lower B) ⟶
      TopPair.interPair (X := TopCat.of (Double B')) (upper B') (lower B') :=
    TopPair.ofSubsetMap (TopCat.ofHom u) fun _ h ↦ h
  have hD : TopPair.Hom.fst D = TopCat.ofHom (map f hf) := TopPair.ofSubsetMap_fst _ _
  have hU : TopPair.Hom.fst U = TopCat.ofHom u := TopPair.ofSubsetMap_fst _ _
  have h₀ := pull_forget (M := M) D (excisionEquiv M B' n x)
  rw [hD] at h₀
  refine (toDouble_eq (y := rel M D n (excisionEquiv M B' n x)) ?_).trans h₀.symm
  have h₁ : excise B ≫ D = U ≫ excise B' := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, hD, hU, fst_excise, fst_excise]
    rfl
  have h₂ : upperMap B ≫ pairMap f hf = U ≫ upperMap B' := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, hU, fst_upperMap, fst_upperMap,
      TopPair.ofSubsetMap_fst]
    rfl
  rw [rel_rel, h₁, ← rel_rel, rel_excise_excisionEquiv, rel_rel, rel_rel, h₂]

/-- **Linearity** over the cohomology of `Z`: the product with a class of `Z` corresponds to the
product with its pullback to the double. -/
theorem toDouble_cup {p q n : ℕ} (h : p + q = n) (t : H 𝕜 (TopCat.of Z) p)
    (x : R M (pair B) q) :
    toDouble M B n ((pair B).singularCup k (λ_ 𝕜).inv (λ_ M).hom p q n h t x) =
      (TopCat.of (Double B)).singularCup k (λ_ 𝕜).inv (λ_ M).hom p q n h
        (ofFold 𝕜 B p t) (toDouble M B q x) := by
  refine (toDouble_eq (y := (doublePair B).singularCup k (λ_ 𝕜).inv (λ_ M).hom p q n h
    (ofFold 𝕜 B p t) (excisionEquiv M B q x)) ?_).trans
      (TopPair.singularCohomologyπ_singularCup k (doublePair B) (λ_ 𝕜).inv (λ_ M).hom p q n h _ _)
  refine (TopPair.singularCup_naturality k (excise B) (λ_ 𝕜).inv (λ_ M).hom p q n h _ _).symm.trans
    (Eq.trans ?_ (TopPair.singularCup_naturality k (upperMap B) (λ_ 𝕜).inv (λ_ M).hom p q n h t x))
  have h₁ : TopCat.singularCohomologyMap (TopPair.Hom.fst (excise B)) p (ofFold 𝕜 B p t) =
      TopCat.singularCohomologyMap (TopPair.Hom.fst (upperMap B)) p t := by
    rw [fst_excise, fst_upperMap]
    exact pull_pull 𝕜 _ (TopCat.ofHom (fold B)) p t
  have h₂ := rel_excise_excisionEquiv M B q x
  exact congrArg₂ (fun a b ↦ (TopPair.interPair (X := TopCat.of (Double B)) (upper B)
    (lower B)).singularCup k (λ_ 𝕜).inv (λ_ M).hom p q n h a b) h₁ h₂

end Cohomology

/-! ### Exact sequences of kernels -/

section Kernels

variable {k : Type*} [CommRing k] {A A' C C' E E' : Type*} [AddCommGroup A] [Module k A]
  [AddCommGroup A'] [Module k A'] [AddCommGroup C] [Module k C] [AddCommGroup C'] [Module k C']
  [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']

/-- A map of exact sequences with a compatible splitting has an exact sequence of kernels. Here
`f, g` and `f', g'` are the two sequences, `α, β, γ` the map between them, and `σ` a section of `α`
that is compatible with a section `τ` of `β`. -/
theorem exists_preimage_of_split {f : A →ₗ[k] C} {g : C →ₗ[k] E} {f' : A' →ₗ[k] C'}
    (h : Function.Exact f g) {α : A →ₗ[k] A'} {β : C →ₗ[k] C'} {σ : A' →ₗ[k] A} {τ : C' →ₗ[k] C}
    (hαβ : ∀ a, β (f a) = f' (α a)) (hστ : ∀ a, f (σ a) = τ (f' a)) (hσ : ∀ a, α (σ a) = a)
    {c : C} (hc : β c = 0) (hg : g c = 0) : ∃ a, α a = 0 ∧ f a = c := by
  obtain ⟨a, rfl⟩ := (h c).1 hg
  refine ⟨a - σ (α a), by rw [map_sub, hσ, sub_self], ?_⟩
  rw [map_sub, hστ, ← hαβ, hc, map_zero, sub_zero]

end Kernels

end TopComb.RelativeDouble
