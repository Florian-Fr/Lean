module

public import TopComb.TransformationGroups.FamilyJoin.IndexedJoin
public import TopComb.TransformationGroups.NumerableFamilies
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Logic.Small.Basic

/-!
# Constructions of `𝔉`-numerable `G`-spaces

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, pp. 47–48. The definition
`IsFamilyNumerable 𝔉 X` uses a locally finite partition of unity by `G`-functions. By Dold's lemma
(6.9) it is enough to have continuous `G`-functions `π_j ≥ 0` with `Σ_j π_j = 1` and `G`-maps
`π_j⁻¹ ]0, 1] → G/G_j`, `G_j ∈ 𝔉` (`isFamilyNumerable_of_hasSum`), with an index set in an arbitrary
universe. Consequences:

* `composedPartition`: a partition of unity `(w_j)` on `X` and partitions of unity on the sets
  `w_j⁻¹ ]0, 1]` compose to a locally finite partition of unity on `X`;
* `IsFamilyNumerable.of_posSet`: `X` is `𝔉`-numerable if the `G`-subspaces `w_j⁻¹ ]0, 1]` of an
  invariant partition of unity are;
* `IsFamilyNumerable.comap`: a `G`-space with a `G`-map to an `𝔉`-numerable `G`-space (in any
  universe) is `𝔉`-numerable;
* `isFamilyNumerable_quotient`, `isFamilyNumerable_sigma`, `isFamilyNumerable_join`: homogeneous
  spaces `G/H` with `H ∈ 𝔉`, topological sums and joins of `𝔉`-numerable `G`-spaces are
  `𝔉`-numerable;
* `IsFamilyNumerable.exists_stabilizer_le`: every isotropy group of an `𝔉`-numerable `G`-space is
  subconjugate to a member of `𝔉`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace TopComb

universe u u' v w w'

/-! ### Composition of partitions of unity -/

section Composition

variable {X : Type u} [TopologicalSpace X]

theorem hasSum_partitionOfUnity {J : Type*} (t : PartitionOfUnity J X) (x : X) :
    HasSum (fun j => t j x) 1 := by
  rw [← t.sum_finsupport (mem_univ x)]
  exact hasSum_sum_of_ne_finset_zero fun j hj => not_not.mp fun h =>
    hj ((t.mem_finsupport _).mpr h)

/-- The function `w · s`, extended by zero from `w⁻¹ ]0, 1]` to `X`. -/
def extendMul (w : C(X, ℝ)) (h0 : ∀ x, 0 ≤ w x) (s : C({x // 0 < w x}, ℝ))
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) : C(X, ℝ) where
  toFun x := if h : 0 < w x then w x * s ⟨x, h⟩ else 0
  continuous_toFun := by
    set F : X → ℝ := fun x => if h : 0 < w x then w x * s ⟨x, h⟩ else 0 with hF
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : 0 < w x
    · have hu : IsOpen {y | 0 < w y} := isOpen_lt continuous_const w.continuous
      refine hu.continuousOn_iff.mp (continuousOn_iff_continuous_domRestrict.mpr ?_) hx
      refine ((w.continuous.comp continuous_subtype_val).mul s.continuous).congr fun y => ?_
      change w y.val * s y = if h : 0 < w y.val then w y.val * s ⟨y.val, h⟩ else 0
      rw [dite_eq_left (show 0 < w y.val from y.2)]
    · have hz : w x = 0 := le_antisymm (not_lt.mp hx) (h0 x)
      have hFx : F x = 0 := dite_eq_right hx
      rw [ContinuousAt, hFx]
      refine squeeze_zero (g := w) (fun y => ?_) (fun y => ?_) (hz ▸ w.continuous.tendsto x)
      · simp only [hF]
        split_ifs with h
        · exact mul_nonneg h.le (hs _).1
        · exact le_rfl
      · simp only [hF]
        split_ifs with h
        · exact mul_le_of_le_one_right h.le (hs _).2
        · exact h0 y

theorem extendMul_of_pos {w : C(X, ℝ)} {h0 s hs} {x : X} (h : 0 < w x) :
    extendMul w h0 s hs x = w x * s ⟨x, h⟩ := dite_eq_left h

theorem extendMul_of_not_pos {w : C(X, ℝ)} {h0 s hs} {x : X} (h : ¬ 0 < w x) :
    extendMul w h0 s hs x = 0 := dite_eq_right h

theorem extendMul_nonneg {w : C(X, ℝ)} {h0 s hs} (x : X) : 0 ≤ extendMul w h0 s hs x := by
  by_cases h : 0 < w x
  · rw [extendMul_of_pos h]
    exact mul_nonneg h.le (hs _).1
  · rw [extendMul_of_not_pos h]

variable {J : Type w} {K : J → Type w'} (w : J → C(X, ℝ)) (h0 : ∀ j x, 0 ≤ w j x)
  (h1 : ∀ x, HasSum (fun j => w j x) 1) (s : ∀ j, K j → C({x // 0 < w j x}, ℝ))
  (s0 : ∀ j k x, 0 ≤ s j k x) (s1 : ∀ j x, HasSum (fun k => s j k x) 1)

/-- The products `w_j · s_{j,k}`, extended by zero. -/
def composedFun (i : Σ j, K j) : C(X, ℝ) :=
  extendMul (w i.1) (h0 i.1) (s i.1 i.2)
    fun x => ⟨s0 _ _ _, le_hasSum (s1 i.1 x) i.2 fun k _ => s0 _ k x⟩

include h1 in
theorem hasSum_composedFun (x : X) : HasSum (fun i => composedFun w h0 s s0 s1 i x) 1 := by
  have hj (j : J) : HasSum (fun k => composedFun w h0 s s0 s1 ⟨j, k⟩ x) (w j x) := by
    by_cases h : 0 < w j x
    · have hs := (s1 j ⟨x, h⟩).mul_left (w j x)
      rw [mul_one] at hs
      exact hs.congr_fun fun k => extendMul_of_pos h
    · rw [le_antisymm (not_lt.mp h) (h0 j x)]
      exact hasSum_zero.congr_fun fun k => extendMul_of_not_pos h
  refine (h1 x).sigma_of_hasSum hj ((summable_sigma_of_nonneg fun i => extendMul_nonneg x).mpr
    ⟨fun j => (hj j).summable, ?_⟩)
  exact (h1 x).summable.congr fun j => (hj j).tsum_eq.symm

/-- **Composition of partitions of unity.** Let `(w_j)` be a partition of unity on `X` and, for
each `j`, `(s_{j,k})_k` a partition of unity on the set `w_j⁻¹ ]0, 1]`, neither of them
necessarily locally finite. Dold's lemma applied to the functions `w_j · s_{j,k}` gives a locally
finite partition of unity `(ρ_{j,k})` on `X`. -/
def composedPartition : PartitionOfUnity (Σ j, K j) X :=
  doldPartition (fun _ x => extendMul_nonneg x) (hasSum_composedFun w h0 h1 s s0 s1)

/-- `ρ_{j,k}` is supported in the set where `w_j` and `s_{j,k}` are positive. -/
theorem composedPartition_ne_zero {i : Σ j, K j} {x : X}
    (h : composedPartition w h0 h1 s s0 s1 i x ≠ 0) :
    ∃ hx : 0 < w i.1 x, 0 < s i.1 i.2 ⟨x, hx⟩ := by
  have hne := doldPartition_ne_zero _ _ h
  have hx : 0 < w i.1 x := by
    by_contra hx
    exact hne (extendMul_of_not_pos hx)
  refine ⟨hx, (s0 _ _ _).lt_of_ne' fun h' => hne ?_⟩
  exact (extendMul_of_pos hx).trans (by rw [h', mul_zero])

end Composition

/-! ### `G`-subspaces of positivity -/

section Numerable

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The open `G`-subspace `w⁻¹ ]0, ∞[` for a continuous `G`-function `w`. -/
def posSet (w : C(X, ℝ)) (hw : ∀ (g : G) x, w (g • x) = w x) : SubMulAction G X where
  carrier := {x | 0 < w x}
  smul_mem' g x hx := by
    change 0 < w (g • x)
    rwa [hw]

theorem isOpen_posSet (w : C(X, ℝ)) (hw : ∀ (g : G) x, w (g • x) = w x) :
    IsOpen (posSet w hw : Set X) :=
  isOpen_lt continuous_const w.continuous

variable [TopologicalSpace G]

/-- **Recognition of `𝔉`-numerable `G`-spaces.** It is enough to have continuous `G`-functions
`π_j ≥ 0` on `X`, with an index set in any universe, whose pointwise sum is `1` (no finiteness is
required), and `G`-maps `π_j⁻¹ ]0, 1] → G/G_j` with `G_j ∈ 𝔉`. -/
theorem isFamilyNumerable_of_hasSum {𝔉 : Set (Subgroup G)} {J : Type w} (π : J → C(X, ℝ))
    (h0 : ∀ j x, 0 ≤ π j x) (h1 : ∀ x, HasSum (fun j => π j x) 1)
    (hπ : ∀ j (g : G) x, π j (g • x) = π j x) {H : J → Subgroup G} (hH : ∀ j, H j ∈ 𝔉)
    (f : ∀ j, EquivariantMap G (posSet (π j) (hπ j)) (G ⧸ H j)) : IsFamilyNumerable 𝔉 X := by
  -- only the indices with `π_j ≠ 0` matter, and these form a set of the size of `X`
  let T := {j : J // ∃ x, π j x ≠ 0}
  have hT : Small.{u} T := by
    have hc (x : X) : Countable {j // π j x ≠ 0} :=
      ((h1 x).summable.countable_support).to_subtype
    let q : (Σ x : X, {j // π j x ≠ 0}) → T := fun z => ⟨z.2.1, z.1, z.2.2⟩
    exact small_of_surjective (f := q) fun ⟨j, x, hx⟩ => ⟨⟨x, j, hx⟩, rfl⟩
  let e : Shrink.{u} T → J := fun i => ((equivShrink T).symm i).1
  have he : Injective e := Subtype.val_injective.comp (equivShrink T).symm.injective
  have h1' (x : X) : HasSum (fun i => π (e i) x) 1 := by
    refine (he.hasSum_iff (f := fun j => π j x) fun j hj => ?_).mpr (h1 x)
    by_contra h
    exact hj ⟨equivShrink T ⟨j, x, h⟩, by simp [e]⟩
  refine ⟨Shrink.{u} T, fun i => posSet (π (e i)) (hπ (e i)), fun i => H (e i),
    fun i => f (e i), doldPartition (fun i => h0 (e i)) h1', fun i => isOpen_posSet _ _,
    fun i => hH _, fun i => (f (e i)).toContinuousMap.continuous,
    fun i g x => (f (e i)).map_smul g x, fun i x hx => ?_,
    fun i g x => doldPartition_smul _ _ (fun i => hπ (e i)) i g x⟩
  exact (h0 _ x).lt_of_ne' (doldPartition_ne_zero _ h1' hx)

/-- A `G`-space `X` is `𝔉`-numerable if it has continuous `G`-functions `w_j ≥ 0` with pointwise
sum `1` such that the `G`-subspaces `w_j⁻¹ ]0, 1]` are `𝔉`-numerable. -/
theorem IsFamilyNumerable.of_posSet {𝔉 : Set (Subgroup G)} {J : Type w} (w : J → C(X, ℝ))
    (h0 : ∀ j x, 0 ≤ w j x) (h1 : ∀ x, HasSum (fun j => w j x) 1)
    (hw : ∀ j (g : G) x, w j (g • x) = w j x)
    (h : ∀ j, IsFamilyNumerable 𝔉 (posSet (w j) (hw j))) : IsFamilyNumerable 𝔉 X := by
  choose K U H f t hUo hH hfc hfe htU hti using h
  let s (j : J) (k : K j) : C({x // 0 < w j x}, ℝ) := t j k
  have s0 : ∀ j k x, 0 ≤ s j k x := fun j k x => (t j).nonneg k x
  have s1 : ∀ j x, HasSum (fun k => s j k x) 1 := fun j x => hasSum_partitionOfUnity (t j) x
  have hinv (i : Σ j, K j) (g : G) (x : X) :
      composedFun w h0 s s0 s1 i (g • x) = composedFun w h0 s s0 s1 i x := by
    by_cases hx : 0 < w i.1 x
    · have hx' : 0 < w i.1 (g • x) := by rwa [hw]
      refine (extendMul_of_pos hx').trans (Eq.trans ?_ (extendMul_of_pos hx).symm)
      rw [hw]
      exact congrArg _ (hti i.1 i.2 g ⟨x, hx⟩)
    · have hx' : ¬ 0 < w i.1 (g • x) := by rwa [hw]
      exact (extendMul_of_not_pos hx').trans (extendMul_of_not_pos hx).symm
  have hpos (i : Σ j, K j) (x : posSet (composedFun w h0 s s0 s1 i) (hinv i)) :
      ∃ hx : 0 < w i.1 x.1, (⟨x.1, hx⟩ : posSet (w i.1) (hw i.1)) ∈ U i.1 i.2 := by
    have hx0 : 0 < composedFun w h0 s s0 s1 i x.1 := x.2
    have hx : 0 < w i.1 x.1 := by
      by_contra hx
      exact hx0.ne' (extendMul_of_not_pos hx)
    refine ⟨hx, htU i.1 i.2 fun h' => hx0.ne' ((extendMul_of_pos hx).trans ?_)⟩
    exact mul_eq_zero_of_right _ h'
  refine isFamilyNumerable_of_hasSum (composedFun w h0 s s0 s1) (fun i x => extendMul_nonneg x)
    (hasSum_composedFun w h0 h1 s s0 s1) hinv (H := fun i => H i.1 i.2) (fun i => hH _ _)
    fun i => ⟨⟨fun x => f i.1 i.2 ⟨⟨x.1, (hpos i x).1⟩, (hpos i x).2⟩, ?_⟩, fun g x => ?_⟩
  · exact (hfc i.1 i.2).comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  · exact hfe i.1 i.2 g ⟨⟨x.1, (hpos i x).1⟩, (hpos i x).2⟩

/-- A `G`-space `X` with a `G`-map to an `𝔉`-numerable `G`-space `Y`, in any universe, is
`𝔉`-numerable (tom Dieck, *Transformation Groups*, p. 47). -/
theorem IsFamilyNumerable.comap {𝔉 : Set (Subgroup G)} {Y : Type u'} [TopologicalSpace Y]
    [MulAction G Y] (hY : IsFamilyNumerable 𝔉 Y) (φ : EquivariantMap G X Y) :
    IsFamilyNumerable 𝔉 X := by
  obtain ⟨J, U, H, f, t, hUo, hH, hfc, hfe, htU, hti⟩ := hY
  refine isFamilyNumerable_of_hasSum (fun j => (t j).comp φ.toContinuousMap)
    (fun j x => t.nonneg j _) (fun x => hasSum_partitionOfUnity t (φ x))
    (fun j g x => (congrArg (t j) (φ.map_smul g x)).trans (hti j g _)) hH
    fun j => ⟨⟨fun x => f j ⟨φ x.1, htU j (ne_of_gt x.2)⟩, ?_⟩, fun g x => ?_⟩
  · exact (hfc j).comp
      ((φ.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _)
  · refine Eq.trans (congrArg (f j) (Subtype.ext ?_)) (hfe j g ⟨φ x.1, htU j (ne_of_gt x.2)⟩)
    exact φ.map_smul g x.1

/-- An `𝔉`-numerable `G`-space is `𝔉'`-numerable for every `𝔉' ⊇ 𝔉`. -/
theorem IsFamilyNumerable.mono {𝔉 𝔉' : Set (Subgroup G)} (h : 𝔉 ⊆ 𝔉')
    (hX : IsFamilyNumerable 𝔉 X) : IsFamilyNumerable 𝔉' X := by
  obtain ⟨J, U, H, f, t, hUo, hH, hfc, hfe, htU, hti⟩ := hX
  exact ⟨J, U, H, f, t, hUo, fun j => h (hH j), hfc, hfe, htU, hti⟩

/-- For `H ∈ 𝔉` the homogeneous space `G/H` is `𝔉`-numerable. -/
theorem isFamilyNumerable_quotient {𝔉 : Set (Subgroup G)} {H : Subgroup G} (hH : H ∈ 𝔉) :
    IsFamilyNumerable 𝔉 (G ⧸ H) :=
  isFamilyNumerable_of_hasSum (J := Unit) (fun _ => ContinuousMap.const _ 1)
    (fun _ _ => zero_le_one) (fun _ => hasSum_unique _) (fun _ _ _ => rfl) (fun _ => hH)
    fun _ => ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩

/-- Every isotropy group of an `𝔉`-numerable `G`-space is subconjugate to a member of `𝔉`. -/
theorem IsFamilyNumerable.exists_stabilizer_le {𝔉 : Set (Subgroup G)}
    (hX : IsFamilyNumerable 𝔉 X) (x : X) :
    ∃ H ∈ 𝔉, ∃ g : G, ∀ k, k • x = x → g⁻¹ * k * g ∈ H := by
  obtain ⟨J, U, H, f, t, hUo, hH, hfc, hfe, htU, hti⟩ := hX
  obtain ⟨j, hj⟩ : ∃ j, t j x ≠ 0 := by
    by_contra! h
    have := hasSum_partitionOfUnity t x
    simp only [h] at this
    exact zero_ne_one (hasSum_zero.unique this)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f j ⟨x, htU j hj⟩)
  refine ⟨H j, hH j, g, fun k hk => ?_⟩
  have h : (⟨x, htU j hj⟩ : U j) = k • ⟨x, htU j hj⟩ := Subtype.ext hk.symm
  have h' := congrArg (f j) h
  rw [hfe, ← hg] at h'
  have := QuotientGroup.eq.mp h'
  rwa [mul_assoc]

section Sigma

variable {A : Type w} {Y : A → Type u'} [∀ a, TopologicalSpace (Y a)]

open scoped Classical in
variable (Y) in
/-- The indicator function of the summand `Y_a` of a topological sum. -/
def sigmaIndicator (a : A) : C(Σ a, Y a, ℝ) :=
  ⟨fun x => if x.1 = a then 1 else 0,
    continuous_sigma fun b => continuous_const (y := if b = a then (1 : ℝ) else 0)⟩

open scoped Classical in
theorem sigmaIndicator_apply (a : A) (x : Σ a, Y a) :
    sigmaIndicator Y a x = if x.1 = a then 1 else 0 := rfl

theorem sigmaIndicator_nonneg (a : A) (x : Σ a, Y a) : 0 ≤ sigmaIndicator Y a x := by
  rw [sigmaIndicator_apply]
  split_ifs <;> norm_num

theorem sigmaIndicator_pos_iff {a : A} {x : Σ a, Y a} : 0 < sigmaIndicator Y a x ↔ x.1 = a := by
  rw [sigmaIndicator_apply]
  split_ifs with h <;> simp [h]

theorem hasSum_sigmaIndicator (x : Σ a, Y a) : HasSum (fun a => sigmaIndicator Y a x) 1 := by
  classical
  refine (hasSum_ite_eq x.1 (1 : ℝ)).congr_fun fun a => ?_
  rw [sigmaIndicator_apply]
  simp only [eq_comm]

/-- The projection of the summand `{x | x.1 = a}` of a topological sum to `Y_a`. -/
def sigmaFiber (a : A) (x : {x : (Σ a, Y a) // x.1 = a}) : Y a := x.2 ▸ x.1.2

omit [∀ a, TopologicalSpace (Y a)] in
@[simp] theorem mk_sigmaFiber (a : A) (x : {x : (Σ a, Y a) // x.1 = a}) :
    (⟨a, sigmaFiber a x⟩ : Σ a, Y a) = x.1 := by
  obtain ⟨⟨b, y⟩, rfl⟩ := x
  rfl

theorem continuous_sigmaFiber (a : A) : Continuous (sigmaFiber (Y := Y) a) := by
  refine continuous_def.mpr fun V hV => ?_
  convert (isOpenMap_sigmaMk V hV).preimage
    (continuous_subtype_val (p := fun x : Σ a, Y a => x.1 = a)) using 1
  ext ⟨⟨b, y⟩, rfl⟩
  refine ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, h⟩ => ?_⟩
  rw [sigma_mk_injective h] at hz
  exact hz

variable [∀ a, MulAction G (Y a)]

omit [TopologicalSpace G] [∀ a, TopologicalSpace (Y a)] in
theorem sigmaFiber_smul (a : A) (g : G) (x : {x : (Σ a, Y a) // x.1 = a}) :
    sigmaFiber a ⟨g • x.1, x.2⟩ = g • sigmaFiber a x := by
  obtain ⟨⟨b, y⟩, rfl⟩ := x
  rfl

/-- Topological sums of `𝔉`-numerable `G`-spaces are `𝔉`-numerable. -/
theorem isFamilyNumerable_sigma {𝔉 : Set (Subgroup G)} (h : ∀ a, IsFamilyNumerable 𝔉 (Y a)) :
    IsFamilyNumerable 𝔉 (Σ a, Y a) :=
  .of_posSet (sigmaIndicator Y) sigmaIndicator_nonneg hasSum_sigmaIndicator (fun _ _ _ => rfl)
    fun a => (h a).comap
      { toFun := fun x => sigmaFiber a ⟨x.1, sigmaIndicator_pos_iff.mp x.2⟩
        continuous_toFun := (continuous_sigmaFiber a).comp (continuous_subtype_val.subtype_mk _)
        map_smul' := fun g x => sigmaFiber_smul a g ⟨x.1, sigmaIndicator_pos_iff.mp x.2⟩ }

/-- The diagonal action on a topological sum of `G`-spaces is continuous. -/
theorem continuousSMul_sigma [∀ a, ContinuousSMul G (Y a)] : ContinuousSMul G (Σ a, Y a) where
  continuous_smul := by
    let f : (Σ a, Y a × G) → Σ a, Y a := fun z => ⟨z.1, z.2.2 • z.2.1⟩
    have hf : Continuous f := continuous_sigma fun a =>
      continuous_sigmaMk.comp (continuous_snd.smul continuous_fst)
    exact (hf.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap

end Sigma

/-- The join of `𝔉`-numerable `G`-spaces, with the Milnor topology, is `𝔉`-numerable. -/
theorem isFamilyNumerable_join {𝔉 : Set (Subgroup G)} {J : Type w} {Y : J → Type u'}
    [∀ j, TopologicalSpace (Y j)] [∀ j, MulAction G (Y j)]
    (h : ∀ j, IsFamilyNumerable 𝔉 (Y j)) : IsFamilyNumerable 𝔉 (IndexedMilnorJoin Y) :=
  .of_posSet (fun j => ⟨fun x => x.weight j, IndexedMilnorJoin.continuous_weight j⟩)
    (fun j x => x.nonneg j) (fun x => x.sum) (fun _ _ _ => rfl) fun j => (h j).comap
      ⟨⟨fun x => x.1.label j x.2, IndexedMilnorJoin.continuous_label j⟩, fun _ _ => rfl⟩

end Numerable

end TopComb
