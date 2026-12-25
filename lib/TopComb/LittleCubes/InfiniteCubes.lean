module

public import TopComb.LittleCubes.CubeEpicycles

/-!
# The little cubes operad in infinite dimension

The inclusion `C_d(n) → C_{d+1}(n)` maps the little cubes `cᵢ` to `cᵢ × [0, 1]`. The space `C_∞(n)`
is the union of the spaces `C_d(n)` with the colimit topology: a set is open if its intersections
with all `C_d(n)` are open.

* `InfiniteCubeConfiguration n`: the space `C_∞(n)`, the configurations of little cubes in
  `[0, 1]^ℕ` for which almost all sides are `[0, 1]`, with the inclusions `ofFinite d` of `C_d(n)`;
* `InfiniteCubeConfiguration.exists_isTrivialFrom`: **the image of a compact space in `C_∞(n)` lies
  in one of the spaces `C_d(n)`**;
* `infiniteLittleCubes`: **the operad `C_∞`**; its structural map is k-continuous. It is `𝔖`-free
  (`isSymmetricFree_infiniteLittleCubes`), and `littleCubesInclusion d` is the morphism of operads
  `C_d → C_∞`;
* `WreathTower.InfiniteCubeEpicycles`, `WreathTower.infiniteCubeEpicycleMap`: **the space
  `Ce(ℝ^∞, 2^m)` and the equivariant map `cecy : Ce(ℝ^∞, 2^m) → C_∞(2^m)`**.

This is the case `d = ∞` in Remark 2.2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

open Equiv Topology
open MulOpposite (op)

universe w

namespace TopComb

/-! ### Cubes with almost all sides `[0, 1]` -/

namespace LittleCube

/-- The sides of the cube are `[0, 1]` from the coordinate `d` on. -/
def IsTrivialFrom (c : LittleCube ℕ) (d : ℕ) : Prop := ∀ s, d ≤ s → c.lower s = 0 ∧ c.upper s = 1

theorem IsTrivialFrom.mono {c : LittleCube ℕ} {d e : ℕ} (h : c.IsTrivialFrom d) (hde : d ≤ e) :
    c.IsTrivialFrom e := fun s hs ↦ h s (hde.trans hs)

theorem isTrivialFrom_one (d : ℕ) : (1 : LittleCube ℕ).IsTrivialFrom d := fun _ _ ↦ ⟨rfl, rfl⟩

theorem IsTrivialFrom.comp {c c' : LittleCube ℕ} {d : ℕ} (h : c.IsTrivialFrom d)
    (h' : c'.IsTrivialFrom d) : (c.comp c').IsTrivialFrom d := fun s hs ↦ by
  obtain ⟨h1, h2⟩ := h s hs
  obtain ⟨h3, h4⟩ := h' s hs
  simp [LittleCube.comp, coord, h1, h2, h3, h4]

/-- The cube `c × [0, 1] × [0, 1] × ⋯`. -/
def extend {d : ℕ} (c : LittleCube (Fin d)) : LittleCube ℕ where
  lower s := if h : s < d then c.lower ⟨s, h⟩ else 0
  upper s := if h : s < d then c.upper ⟨s, h⟩ else 1
  lower_nonneg s := by
    split_ifs with h
    · exact c.lower_nonneg _
    · exact le_rfl
  lower_lt_upper s := by
    split_ifs with h
    · exact c.lower_lt_upper _
    · exact one_pos
  upper_le_one s := by
    split_ifs with h
    · exact c.upper_le_one _
    · exact le_rfl

/-- The first `d` sides of a cube. -/
def truncate (d : ℕ) (c : LittleCube ℕ) : LittleCube (Fin d) where
  lower s := c.lower s
  upper s := c.upper s
  lower_nonneg _ := c.lower_nonneg _
  lower_lt_upper _ := c.lower_lt_upper _
  upper_le_one _ := c.upper_le_one _

variable {d : ℕ}

theorem lower_extend (c : LittleCube (Fin d)) (s : Fin d) : c.extend.lower s = c.lower s :=
  dite_eq_left s.2

theorem upper_extend (c : LittleCube (Fin d)) (s : Fin d) : c.extend.upper s = c.upper s :=
  dite_eq_left s.2

theorem isTrivialFrom_extend (c : LittleCube (Fin d)) : c.extend.IsTrivialFrom d := fun _ hs ↦
  ⟨dite_eq_right hs.not_gt, dite_eq_right hs.not_gt⟩

theorem truncate_extend (c : LittleCube (Fin d)) : c.extend.truncate d = c :=
  LittleCube.ext (funext c.lower_extend) (funext c.upper_extend)

theorem IsTrivialFrom.ext {c c' : LittleCube ℕ} (h : c.IsTrivialFrom d) (h' : c'.IsTrivialFrom d)
    (hc : c.truncate d = c'.truncate d) : c = c' := by
  refine LittleCube.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · rcases lt_or_ge s d with hs | hs
    · exact congrArg (fun b : LittleCube (Fin d) ↦ b.lower ⟨s, hs⟩) hc
    · rw [(h s hs).1, (h' s hs).1]
  · rcases lt_or_ge s d with hs | hs
    · exact congrArg (fun b : LittleCube (Fin d) ↦ b.upper ⟨s, hs⟩) hc
    · rw [(h s hs).2, (h' s hs).2]

theorem extend_truncate {c : LittleCube ℕ} (h : c.IsTrivialFrom d) : (c.truncate d).extend = c :=
  (isTrivialFrom_extend _).ext h (truncate_extend _)

theorem extend_comp (c c' : LittleCube (Fin d)) : (c.comp c').extend = c.extend.comp c'.extend := by
  refine (isTrivialFrom_extend _).ext ((isTrivialFrom_extend c).comp (isTrivialFrom_extend c')) ?_
  rw [truncate_extend]
  refine LittleCube.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · change c.lower s + (c.upper s - c.lower s) * c'.lower s =
      c.extend.lower s + (c.extend.upper s - c.extend.lower s) * c'.extend.lower s
    rw [lower_extend, upper_extend, lower_extend]
  · change c.lower s + (c.upper s - c.lower s) * c'.upper s =
      c.extend.lower s + (c.extend.upper s - c.extend.lower s) * c'.extend.upper s
    rw [lower_extend, upper_extend, upper_extend]

theorem extend_one : (1 : LittleCube (Fin d)).extend = 1 :=
  (isTrivialFrom_extend _).ext (isTrivialFrom_one d) (truncate_extend _)

theorem Separated.extend {c c' : LittleCube (Fin d)} (h : c.Separated c') :
    c.extend.Separated c'.extend := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, ?_⟩
  rwa [lower_extend, upper_extend, lower_extend, upper_extend]

theorem Separated.truncate {c c' : LittleCube ℕ} (h : c.Separated c') (hc : c.IsTrivialFrom d)
    (hc' : c'.IsTrivialFrom d) : (c.truncate d).Separated (c'.truncate d) := by
  obtain ⟨s, h⟩ := h
  rcases lt_or_ge s d with hs | hs
  · exact ⟨⟨s, hs⟩, h⟩
  · rw [(hc s hs).1, (hc s hs).2, (hc' s hs).1, (hc' s hs).2] at h
    exact absurd h (by norm_num)

theorem continuous_extend : Continuous (extend (d := d)) := by
  refine continuous_iff.2 ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · by_cases h : s < d
    · simpa only [extend, h, ↓reduceDIte] using continuous_lower (ι := Fin d) ⟨s, h⟩
    · simpa only [extend, h, ↓reduceDIte] using continuous_const
  · by_cases h : s < d
    · simpa only [extend, h, ↓reduceDIte] using continuous_upper (ι := Fin d) ⟨s, h⟩
    · simpa only [extend, h, ↓reduceDIte] using continuous_const

theorem continuous_truncate : Continuous (truncate d) :=
  continuous_iff.2 ⟨fun s ↦ continuous_lower (s : ℕ), fun s ↦ continuous_upper (s : ℕ)⟩

instance {ι : Type*} : T2Space (LittleCube ι) :=
  .of_injective_continuous (f := fun c ↦ (c.lower, c.upper))
    (fun _ _ h ↦ LittleCube.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) continuous_vertices

end LittleCube

instance {ι : Type*} {n : ℕ} : T2Space (CubeConfiguration ι n) :=
  .of_injective_continuous Subtype.val_injective continuous_subtype_val

/-! ### The space -/

/-- **The space `C_∞(n)`**: the `n`-tuples of little cubes in `[0, 1]^ℕ` with pairwise disjoint
interiors for which, from some coordinate on, all sides are `[0, 1]`. -/
def InfiniteCubeConfiguration (n : ℕ) : Type :=
  {c : CubeConfiguration ℕ n // ∃ d, ∀ i, (c.cube i).IsTrivialFrom d}

namespace InfiniteCubeConfiguration

variable {n k d : ℕ}

/-- The cubes of the configuration in `[0, 1]^ℕ`. -/
def val (c : InfiniteCubeConfiguration n) : CubeConfiguration ℕ n := c.1

theorem val_injective : Function.Injective (val (n := n)) := Subtype.val_injective

/-- All sides are `[0, 1]` from the coordinate `d` on, that is, `c` lies in `C_d(n)`. -/
def IsTrivialFrom (c : InfiniteCubeConfiguration n) (d : ℕ) : Prop :=
  ∀ i, (c.val.cube i).IsTrivialFrom d

theorem exists_isTrivialFrom_point (c : InfiniteCubeConfiguration n) : ∃ d, c.IsTrivialFrom d := c.2

theorem IsTrivialFrom.mono {c : InfiniteCubeConfiguration n} {e : ℕ} (h : c.IsTrivialFrom d)
    (hde : d ≤ e) : c.IsTrivialFrom e := fun i ↦ (h i).mono hde

/-- The inclusion `C_d(n) → C_∞(n)`. -/
def ofFinite (d : ℕ) (c : CubeConfiguration (Fin d) n) : InfiniteCubeConfiguration n :=
  ⟨⟨fun i ↦ (c.cube i).extend, fun _ _ h ↦ (c.separated h).extend⟩, d,
    fun i ↦ (c.cube i).isTrivialFrom_extend⟩

theorem cube_val_ofFinite (c : CubeConfiguration (Fin d) n) (i : Fin n) :
    (ofFinite d c).val.cube i = (c.cube i).extend := rfl

theorem isTrivialFrom_ofFinite (c : CubeConfiguration (Fin d) n) :
    (ofFinite d c).IsTrivialFrom d := fun i ↦ (c.cube i).isTrivialFrom_extend

/-- The configuration in `C_d(n)` of an element of `C_∞(n)` that lies in `C_d(n)`. -/
def toFinite (c : InfiniteCubeConfiguration n) (h : c.IsTrivialFrom d) :
    CubeConfiguration (Fin d) n :=
  ⟨fun i ↦ (c.val.cube i).truncate d, fun i j hij ↦ (c.val.separated hij).truncate (h i) (h j)⟩

theorem ofFinite_toFinite (c : InfiniteCubeConfiguration n) (h : c.IsTrivialFrom d) :
    ofFinite d (c.toFinite h) = c :=
  val_injective (CubeConfiguration.ext fun i ↦ LittleCube.extend_truncate (h i))

theorem ofFinite_injective : Function.Injective (ofFinite (n := n) d) := fun c c' h ↦
  CubeConfiguration.ext fun i ↦ by
    rw [← (c.cube i).truncate_extend, ← (c'.cube i).truncate_extend, ← cube_val_ofFinite,
      ← cube_val_ofFinite, h]

/-- The image of `C_d(n)` in `C_∞(n)` consists of the configurations with sides `[0, 1]` from the
coordinate `d` on. -/
theorem mem_range_ofFinite {c : InfiniteCubeConfiguration n} :
    c ∈ Set.range (ofFinite (n := n) d) ↔ c.IsTrivialFrom d :=
  ⟨by rintro ⟨c, rfl⟩; exact isTrivialFrom_ofFinite c, fun h ↦ ⟨_, ofFinite_toFinite c h⟩⟩

/-- **The colimit topology** on `C_∞(n) = ⋃ C_d(n)`. -/
instance : TopologicalSpace (InfiniteCubeConfiguration n) :=
  ⨆ d, .coinduced (ofFinite d) inferInstance

/-- A set in `C_∞(n)` is open if and only if its preimages in all `C_d(n)` are open. -/
theorem isOpen_iff {U : Set (InfiniteCubeConfiguration n)} :
    IsOpen U ↔ ∀ d, IsOpen (ofFinite d ⁻¹' U) := by
  rw [isOpen_iSup_iff]
  exact forall_congr' fun d ↦ isOpen_coinduced

theorem isClosed_iff {A : Set (InfiniteCubeConfiguration n)} :
    IsClosed A ↔ ∀ d, IsClosed (ofFinite d ⁻¹' A) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- A map from `C_∞(n)` is continuous if and only if its restrictions to all `C_d(n)` are. -/
theorem continuous_iff_ofFinite {Z : Type*} [TopologicalSpace Z]
    {f : InfiniteCubeConfiguration n → Z} :
    Continuous f ↔ ∀ d, Continuous fun c ↦ f (ofFinite d c) :=
  continuous_iSup_dom.trans (forall_congr' fun _ ↦ continuous_coinduced_dom)

theorem continuous_ofFinite (d : ℕ) : Continuous (ofFinite (n := n) d) :=
  continuous_iff_ofFinite.1 continuous_id d

theorem continuous_val : Continuous (val (n := n)) :=
  continuous_iff_ofFinite.2 fun _ ↦ CubeConfiguration.continuous_iff.2 fun i ↦
    LittleCube.continuous_extend.comp (CubeConfiguration.continuous_cube i)

instance : T2Space (InfiniteCubeConfiguration n) :=
  .of_injective_continuous val_injective continuous_val

/-- A map to `C_∞(n)` with values in some `C_d(n)` is continuous if the vertices of the cubes depend
continuously on the point. -/
theorem continuous_of_val {Z : Type*} [TopologicalSpace Z] {f : Z → InfiniteCubeConfiguration n}
    (h : ∀ z, (f z).IsTrivialFrom d) (hf : Continuous fun z ↦ (f z).val) : Continuous f := by
  have h1 : Continuous fun z ↦ (f z).toFinite (h z) := CubeConfiguration.continuous_iff.2 fun i ↦
    LittleCube.continuous_truncate.comp ((CubeConfiguration.continuous_cube i).comp hf)
  exact ((continuous_ofFinite d).comp h1).congr fun z ↦ ofFinite_toFinite (f z) (h z)

/-- **The image of a compact space in `C_∞(n)` lies in one of the spaces `C_d(n)`.** -/
theorem exists_isTrivialFrom {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : K → InfiniteCubeConfiguration n} (hf : Continuous f) :
    ∃ d, ∀ x, (f x).IsTrivialFrom d := by
  by_contra hn
  push Not at hn
  choose x hx using hn
  -- the sets of the points `f (x j)`, `j ≥ d`, are closed: they have finite intersections with all
  -- spaces `C_e(n)`
  let A (d : ℕ) : Set (InfiniteCubeConfiguration n) := (fun j ↦ f (x j)) '' Set.Ici d
  have hA (d : ℕ) : IsClosed (A d) := isClosed_iff.2 fun e ↦ by
    refine (Set.Finite.subset (s := ofFinite e ⁻¹' ((fun j ↦ f (x j)) '' Set.Iio e))
      (((Set.finite_Iio e).image _).preimage ofFinite_injective.injOn) ?_).isClosed
    rintro c ⟨j, -, hj⟩
    refine ⟨j, Set.mem_Iio.2 (not_le.1 fun hej ↦ hx j ?_), hj⟩
    beta_reduce at hj
    rw [hj]
    exact (isTrivialFrom_ofFinite c).mono hej
  have hcover : Set.range f ⊆ ⋃ d, (A d)ᶜ := fun c _ ↦ by
    obtain ⟨e, he⟩ := c.exists_isTrivialFrom_point
    refine Set.mem_iUnion.2 ⟨e, ?_⟩
    rintro ⟨j, hj, hjc⟩
    refine hx j ?_
    beta_reduce at hjc
    rw [hjc]
    exact he.mono hj
  obtain ⟨d, hd⟩ := (isCompact_range hf).elim_directed_cover _ (fun d ↦ (hA d).isOpen_compl) hcover
    (directed_of_isDirected_le fun d e hde ↦
      Set.compl_subset_compl.2 (Set.image_mono (Set.Ici_subset_Ici.2 hde)))
  exact hd ⟨x d, rfl⟩ ⟨d, Set.self_mem_Ici, rfl⟩

/-! ### The operad -/

/-- The right action `(c₁, …, c_n) · π = (c_{π(1)}, …, c_{π(n)})`. -/
instance : MulAction (Perm (Fin n))ᵐᵒᵖ (InfiniteCubeConfiguration n) where
  smul π c := ⟨π • c.val, c.exists_isTrivialFrom_point.imp fun _ h i ↦ h (π.unop i)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem val_op_smul (π : (Perm (Fin n))ᵐᵒᵖ) (c : InfiniteCubeConfiguration n) :
    (π • c).val = π • c.val := rfl

instance : ContinuousConstSMul (Perm (Fin n))ᵐᵒᵖ (InfiniteCubeConfiguration n) :=
  ⟨fun π ↦ continuous_iff_ofFinite.2 fun d ↦
    ((continuous_ofFinite d).comp (continuous_const_smul π)).congr fun _ ↦ rfl⟩

/-- The left action `σ (c₁, …, c_n) = (c_{σ⁻¹(1)}, …, c_{σ⁻¹(n)})`. -/
instance : MulAction (Perm (Fin n)) (InfiniteCubeConfiguration n) where
  smul σ c := op σ⁻¹ • c
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem val_smul (σ : Perm (Fin n)) (c : InfiniteCubeConfiguration n) :
    (σ • c).val = σ • c.val := rfl

/-- The symmetric sequence of the spaces `C_∞(n)`. -/
abbrev sequence : SymmetricSequence.{0} := .mk InfiniteCubeConfiguration

theorem val_relabel {m : ℕ} (e : Fin m ≃ Fin n) (c : InfiniteCubeConfiguration n) :
    (show InfiniteCubeConfiguration m from sequence.relabel e c).val =
      (CubeConfiguration.sequence ℕ).relabel e c.val := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

instance : Unique (InfiniteCubeConfiguration 0) where
  default := ⟨default, 0, fun i ↦ i.elim0⟩
  uniq _ := val_injective (Subsingleton.elim _ _)

instance : Unique (sequence.obj 0) := inferInstanceAs (Unique (InfiniteCubeConfiguration 0))

/-- The unit of `C_∞`. -/
instance : One (InfiniteCubeConfiguration 1) :=
  ⟨⟨1, 0, fun _ ↦ LittleCube.isTrivialFrom_one 0⟩⟩

theorem isTrivialFrom_compose (n : Fin k → ℕ) {b : ∀ i, CubeConfiguration ℕ (n i)}
    {a : CubeConfiguration ℕ k} (hb : ∀ i j, ((b i).cube j).IsTrivialFrom d)
    (ha : ∀ i, (a.cube i).IsTrivialFrom d) (p : Fin (∑ i, n i)) :
    ((CubeConfiguration.compose n b a).cube p).IsTrivialFrom d := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
  rw [CubeConfiguration.cube_compose]
  exact (ha i).comp (hb i j)

/-- Finitely many configurations lie in one of the spaces `C_d`. -/
theorem exists_common {α : Type*} (n : Fin k → ℕ) {b : ∀ i, α → InfiniteCubeConfiguration (n i)}
    (hb : ∀ i, ∃ d, ∀ x, (b i x).IsTrivialFrom d) : ∃ d, ∀ i x, (b i x).IsTrivialFrom d := by
  choose e he using hb
  exact ⟨Finset.univ.sup e, fun i x ↦ (he i x).mono (Finset.le_sup (Finset.mem_univ i))⟩

/-- The structural map of `C_∞`. -/
def compose (n : Fin k → ℕ) (b : ∀ i, InfiniteCubeConfiguration (n i))
    (a : InfiniteCubeConfiguration k) : InfiniteCubeConfiguration (∑ i, n i) :=
  ⟨CubeConfiguration.compose n (fun i ↦ (b i).val) a.val, by
    obtain ⟨d, hd⟩ := exists_common n (α := Unit) (b := fun i _ ↦ b i)
      fun i ↦ (b i).exists_isTrivialFrom_point.imp fun _ h _ ↦ h
    obtain ⟨e, he⟩ := a.exists_isTrivialFrom_point
    exact ⟨max d e, isTrivialFrom_compose n
      (fun i j ↦ (hd i ()).mono (le_max_left d e) j) (he.mono (le_max_right d e))⟩⟩

theorem val_compose (n : Fin k → ℕ) (b : ∀ i, InfiniteCubeConfiguration (n i))
    (a : InfiniteCubeConfiguration k) :
    (compose n b a).val = CubeConfiguration.compose n (fun i ↦ (b i).val) a.val := rfl

/-- **The structural map of `C_∞` is k-continuous**: on a compact space the maps have values in some
`C_d`. -/
theorem kContinuous_compose (n : Fin k → ℕ) : KContinuous.{w}
    fun p : (∀ i, InfiniteCubeConfiguration (n i)) × InfiniteCubeConfiguration k ↦
      compose n p.1 p.2 := fun K u ↦ by
  have hb (i : Fin k) : Continuous fun x ↦ (u x).1 i :=
    (continuous_apply i).comp (continuous_fst.comp u.continuous)
  have ha : Continuous fun x ↦ (u x).2 := continuous_snd.comp u.continuous
  obtain ⟨d, hd⟩ := exists_common n (b := fun i x ↦ (u x).1 i)
    fun i ↦ exists_isTrivialFrom (hb i)
  obtain ⟨e, he⟩ := exists_isTrivialFrom ha
  refine continuous_of_val (d := max d e) (fun x ↦ isTrivialFrom_compose n
    (fun i j ↦ (hd i x).mono (le_max_left d e) j) ((he x).mono (le_max_right d e))) ?_
  exact (CubeConfiguration.continuous_compose n).comp
    ((continuous_pi fun i ↦ continuous_val.comp (hb i)).prodMk (continuous_val.comp ha))

end InfiniteCubeConfiguration

open InfiniteCubeConfiguration

/-- **The little cubes operad `C_∞`** in infinite dimension; see Remark 2.2 of arXiv:2004.12350. -/
def infiniteLittleCubes : TopOperad.{w, 0} where
  toSymmetricSequence := sequence
  comp := compose
  continuous_comp := kContinuous_compose
  one := (1 : InfiniteCubeConfiguration 1)
  comp_assoc n m c b a := val_injective <| (val_relabel _ _).trans
    ((littleCubes.{w} ℕ).comp_assoc n m (fun p ↦ (c p).val) (fun i ↦ (b i).val) a.val)
  comp_one a := val_injective <| ((littleCubes.{w} ℕ).comp_one a.val).trans (val_relabel _ _).symm
  one_comp b := val_injective <| ((littleCubes.{w} ℕ).one_comp b.val).trans (val_relabel _ _).symm
  comp_smul n b a π := val_injective <|
    ((littleCubes.{w} ℕ).comp_smul n (fun i ↦ (b i).val) a.val π).trans
      (val_relabel (blockPermutation n π)
        (compose (fun i ↦ n (π.symm i)) (fun i ↦ b (π.symm i)) a)).symm
  smul_comp n b a σ := val_injective <|
    (littleCubes.{w} ℕ).smul_comp n (fun i ↦ (b i).val) a.val σ

/-- The operad `C_∞` is `𝔖`-free. -/
theorem isSymmetricFree_infiniteLittleCubes : infiniteLittleCubes.{w}.IsSymmetricFree :=
  fun n _ c h ↦ isSymmetricFree_littleCubes.{w} n (x := InfiniteCubeConfiguration.val c)
    (congrArg InfiniteCubeConfiguration.val h)

/-- **The morphism of operads `C_d → C_∞`** given by the inclusions `C_d(n) → C_∞(n)`. -/
def littleCubesInclusion (d : ℕ) :
    TopOperad.Hom (littleCubes.{w} (Fin d)) infiniteLittleCubes.{w} where
  toFun _ := ofFinite d
  continuous_toFun _ := (continuous_ofFinite d).continuousGeneratedBy
  map_smul _ _ := rfl
  map_comp n b a := val_injective <| CubeConfiguration.ext fun p ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    refine (congrArg LittleCube.extend (CubeConfiguration.cube_compose n b a i j)).trans ?_
    refine (LittleCube.extend_comp _ _).trans ?_
    exact (CubeConfiguration.cube_compose n (fun i ↦ (ofFinite d (b i)).val) (ofFinite d a).val
      i j).symm
  map_one := val_injective <| CubeConfiguration.ext fun _ ↦ LittleCube.extend_one

/-! ### The little cubes epicycles in infinite dimension -/

/-- The action of `ℤ/2` on pairs of little cubes: the generator exchanges the two cubes. -/
instance : MulAction ℤˣ (InfiniteCubeConfiguration 2) := .compHom _ signToPerm

namespace WreathTower

variable {m : ℕ}

/-- **The space `Ce(ℝ^∞, 2^m)` of the little cubes epicycles**: Remark 2.2 of arXiv:2004.12350 for
`d = ∞`. It is `C_∞(1)` for `m = 0`, and
`Ce(ℝ^∞, 2^{m+1}) = (Ce(ℝ^∞, 2^m) × Ce(ℝ^∞, 2^m)) × C_∞(2)`. -/
abbrev InfiniteCubeEpicycles (m : ℕ) : Type :=
  Tower (InfiniteCubeConfiguration 1) (InfiniteCubeConfiguration 2) m

/-- The structural map `μ : (C_∞(2^m) × C_∞(2^m)) × C_∞(2) → C_∞(2^{m+1})`. -/
def infiniteComposePair (b₁ b₂ : InfiniteCubeConfiguration (2 ^ m))
    (a : InfiniteCubeConfiguration 2) : InfiniteCubeConfiguration (2 ^ (m + 1)) :=
  infiniteLittleCubes.{0}.relabel (finCongr (two_blocks m).symm)
    (infiniteLittleCubes.{0}.comp (fun _ : Fin 2 ↦ 2 ^ m)
      (Fin.cons b₁ (Fin.cons b₂ finZeroElim)) a)

theorem val_infiniteComposePair (b₁ b₂ : InfiniteCubeConfiguration (2 ^ m))
    (a : InfiniteCubeConfiguration 2) :
    (infiniteComposePair b₁ b₂ a).val = composePair b₁.val b₂.val a.val := by
  have h : (fun i ↦ ((Fin.cons b₁ (Fin.cons b₂ finZeroElim) :
      ∀ _ : Fin 2, InfiniteCubeConfiguration (2 ^ m)) i).val) = ![b₁.val, b₂.val] :=
    funext fun i ↦ by fin_cases i <;> rfl
  refine (val_relabel _ _).trans (congrArg ((CubeConfiguration.sequence ℕ).relabel _) ?_)
  exact (val_compose (fun _ : Fin 2 ↦ 2 ^ m) _ a).trans
    (congrArg (fun b ↦ CubeConfiguration.compose (fun _ : Fin 2 ↦ 2 ^ m) b a.val) h)

/-- **The map `cecy : Ce(ℝ^∞, 2^m) → C_∞(2^m)`**: Remark 2.2 of arXiv:2004.12350 for `d = ∞`. It is
the identity of `C_∞(1)` for `m = 0`, and then `cecy(y₁, y₂, x) = μ(cecy(y₁), cecy(y₂); x)`. -/
def infiniteCubeEpicycleMap : ∀ m, InfiniteCubeEpicycles m → InfiniteCubeConfiguration (2 ^ m)
  | 0 => fun c ↦ c
  | m + 1 => fun y ↦
    infiniteComposePair (infiniteCubeEpicycleMap m y.1) (infiniteCubeEpicycleMap m y.2.1) y.2.2

theorem infiniteCubeEpicycleMap_join (y₁ y₂ : InfiniteCubeEpicycles m)
    (x : InfiniteCubeConfiguration 2) :
    infiniteCubeEpicycleMap (m + 1) (towerJoin y₁ y₂ x) =
      infiniteComposePair (infiniteCubeEpicycleMap m y₁) (infiniteCubeEpicycleMap m y₂) x := rfl

/-- The map `cecy` for `d = ∞` is given by the same formula as in finite dimension. -/
theorem val_infiniteCubeEpicycleMap (y : InfiniteCubeEpicycles m) :
    (infiniteCubeEpicycleMap m y).val =
      cubeEpicycleMap ℕ m (towerFun InfiniteCubeConfiguration.val
        InfiniteCubeConfiguration.val m y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
    rw [infiniteCubeEpicycleMap_join, val_infiniteComposePair, ih, ih, towerFun_towerJoin,
      cubeEpicycleMap_join]

/-- **The map `cecy` is equivariant for `d = ∞`** along the embedding `ι_m : 𝒮_m → 𝔖_{2^m}`:
Remark 2.2 of arXiv:2004.12350. -/
theorem infiniteCubeEpicycleMap_smul (g : IteratedWreath m) (y : InfiniteCubeEpicycles m) :
    infiniteCubeEpicycleMap m (g • y) = sylowHom m g • infiniteCubeEpicycleMap m y :=
  val_injective (by
    rw [val_smul, val_infiniteCubeEpicycleMap, val_infiniteCubeEpicycleMap,
      towerFun_smul (g := InfiniteCubeConfiguration.val) _ fun _ ↦ rfl, cubeEpicycleMap_smul])

/-- The map `cecy : Ce(ℝ^∞, 2^m) → C_∞(2^m)` is k-continuous. -/
theorem kContinuous_infiniteCubeEpicycleMap (m : ℕ) :
    KContinuous.{w} (infiniteCubeEpicycleMap m) := by
  induction m with
  | zero => exact continuous_id.continuousGeneratedBy
  | succ m ih =>
    have h1 : KContinuous.{w} fun y : InfiniteCubeEpicycles m × InfiniteCubeEpicycles m ×
        InfiniteCubeConfiguration 2 ↦ infiniteCubeEpicycleMap m y.1 :=
      ih.comp continuous_fst.continuousGeneratedBy
    have h2 : KContinuous.{w} fun y : InfiniteCubeEpicycles m × InfiniteCubeEpicycles m ×
        InfiniteCubeConfiguration 2 ↦ infiniteCubeEpicycleMap m y.2.1 :=
      ih.comp (continuous_fst.comp continuous_snd).continuousGeneratedBy
    have h3 : KContinuous.{w} fun y : InfiniteCubeEpicycles m × InfiniteCubeEpicycles m ×
        InfiniteCubeConfiguration 2 ↦
          ((Fin.cons (infiniteCubeEpicycleMap m y.1)
            (Fin.cons (infiniteCubeEpicycleMap m y.2.1) finZeroElim) :
              ∀ _ : Fin 2, InfiniteCubeConfiguration (2 ^ m)), y.2.2) :=
      (KContinuous.pi fun i ↦ by
        fin_cases i
        · exact h1
        · exact h2).prodMk (continuous_snd.comp continuous_snd).continuousGeneratedBy
    exact (SymmetricSequence.continuous_relabel (O := sequence)
      (finCongr (two_blocks m).symm)).continuousGeneratedBy.comp
        ((kContinuous_compose fun _ : Fin 2 ↦ 2 ^ m).comp h3)

end WreathTower

end TopComb
