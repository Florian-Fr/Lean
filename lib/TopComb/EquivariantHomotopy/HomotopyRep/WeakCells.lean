module

public import TopComb.GCW.Discrete

/-!
# The weak topology of a system of cells

Let `T` be a Hausdorff space with a family of maps of disks which has all the properties of the
characteristic maps of a CW complex except that the topology of `T` may be coarser than the weak
topology. With the weak topology the set `T` is a CW complex. A map into it is continuous if it
is continuous into `T` and locally meets only finitely many closed cells.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval Pointwise

universe u

namespace TopComb

/-- A family of characteristic maps in a space, without a condition on the topology. -/
structure CellSystem (T : Type u) [TopologicalSpace T] where
  /-- The cells. -/
  Cell : Type u
  /-- The dimension of a cell. -/
  dim : Cell → ℕ
  /-- The characteristic map of a cell. -/
  chr (c : Cell) : C(CubeDisk (dim c), T)
  eq_of_chr_eq {c d : Cell} {x : CubeDisk (dim c)} {y : CubeDisk (dim d)} :
    ‖x.1‖ < 1 → ‖y.1‖ < 1 → chr c x = chr d y → c = d
  chr_injOn {c : Cell} {x y : CubeDisk (dim c)} :
    ‖x.1‖ < 1 → ‖y.1‖ < 1 → chr c x = chr c y → x = y
  boundary (c : Cell) : ∃ F : Set Cell, F.Finite ∧ ∀ x : CubeDisk (dim c), ‖x.1‖ = 1 →
    ∃ d ∈ F, dim d < dim c ∧ chr c x ∈ range (chr d)
  cover (t : T) : ∃ c x, chr c x = t

namespace CellSystem

variable {T : Type u} [TopologicalSpace T] (S : CellSystem T)

/-- A closed cell. -/
def closedCell (c : S.Cell) : Set T := range (S.chr c)

/-- An open cell. -/
def openCell (c : S.Cell) : Set T := S.chr c '' {x | ‖x.1‖ < 1}

theorem isCompact_closedCell (c : S.Cell) : IsCompact (S.closedCell c) :=
  isCompact_range (S.chr c).continuous

/-- Every point of a closed cell lies in an open cell, of smaller dimension for a boundary
point. -/
theorem exists_openCell (n : ℕ) : ∀ (c : S.Cell) (x : CubeDisk (S.dim c)), S.dim c = n →
    ∃ d, S.chr c x ∈ S.openCell d ∧ S.dim d ≤ S.dim c ∧ (‖x.1‖ = 1 → S.dim d < S.dim c) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro c x hc
  rcases x.norm_lt_one_or_eq_one with hx | hx
  · exact ⟨c, ⟨x, hx, rfl⟩, le_rfl, fun h => (hx.ne h).elim⟩
  · obtain ⟨F, -, hF⟩ := S.boundary c
    obtain ⟨d, -, hd, y, hy⟩ := hF x hx
    obtain ⟨e, he, hed, -⟩ := ih _ (hc ▸ hd) d y rfl
    exact ⟨e, hy ▸ he, by omega, fun _ => by omega⟩

theorem boundary_notMem {c : S.Cell} {x : CubeDisk (S.dim c)} (hx : ‖x.1‖ = 1) :
    S.chr c x ∉ S.openCell c := by
  rintro ⟨y, hy, hxy⟩
  obtain ⟨d, ⟨z, hz, hxz⟩, -, hd⟩ := S.exists_openCell _ c x rfl
  obtain rfl := S.eq_of_chr_eq hy hz (hxy.trans hxz.symm)
  exact (hd hx).ne rfl

/-- The space `T` with the weak topology of the closed cells. -/
def Weak (_ : CellSystem T) : Type u := T

instance : TopologicalSpace S.Weak :=
  ⨆ c, .coinduced (S.chr c) (inferInstanceAs (TopologicalSpace (CubeDisk (S.dim c))))

/-- The characteristic maps as maps into the weak topology. -/
def wchr (c : S.Cell) : C(CubeDisk (S.dim c), S.Weak) :=
  ⟨S.chr c, continuous_iff_coinduced_le.mpr
    (le_iSup (fun c => TopologicalSpace.coinduced (S.chr c) inferInstance) c)⟩

/-- A map from the weak topology is continuous if it is so on every cell. -/
theorem continuous_of_chr {Z : Type*} [TopologicalSpace Z] {f : S.Weak → Z}
    (hf : ∀ c, Continuous fun x => f (S.wchr c x)) : Continuous f :=
  continuous_iSup_dom.mpr fun c => continuous_coinduced_dom.mpr (hf c)

theorem isClosed_iff {A : Set S.Weak} : IsClosed A ↔ ∀ c, IsClosed (S.wchr c ⁻¹' A) := by
  rw [isClosed_iSup_iff]
  exact forall_congr' fun c => isClosed_coinduced

/-- The identity from the weak topology to the given one. -/
def forget : C(S.Weak, T) := ⟨fun t => t, S.continuous_of_chr fun c => (S.chr c).continuous⟩

variable [T2Space T]

instance : T2Space S.Weak := .of_injective_continuous (f := S.forget) (fun _ _ h => h)
  S.forget.continuous

/-- A map into the weak topology is continuous if locally it meets finitely many cells. -/
theorem continuous_of_finite {Z : Type*} [TopologicalSpace Z] {f : Z → S.Weak}
    (hf : Continuous fun z => S.forget (f z))
    (hfin : ∀ z, ∃ U ∈ 𝓝 z, ∃ F : Set S.Cell, F.Finite ∧ ∀ y ∈ U, ∃ c ∈ F,
      S.forget (f y) ∈ S.closedCell c) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun A hA => isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨U, hU, F, hF, hUF⟩ := hfin z
  have hB : IsClosed (⋃ c ∈ F, S.chr c '' (S.wchr c ⁻¹' A)) :=
    hF.isClosed_biUnion fun c _ =>
      ((S.isClosed_iff.mp hA c).isCompact.image (S.chr c).continuous).isClosed
  have hz' : z ∈ closure (f ⁻¹' A ∩ U) := mem_closure_iff_nhds.mpr fun V hV => by
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff_nhds.mp hz (V ∩ U) (Filter.inter_mem hV hU)
    exact ⟨y, hy.1, hyA, hy.2⟩
  have h : z ∈ (fun z => S.forget (f z)) ⁻¹' ⋃ c ∈ F, S.chr c '' (S.wchr c ⁻¹' A) :=
    closure_minimal (fun y hy => by
      obtain ⟨c, hc, x, hx⟩ := hUF y hy.2
      refine mem_iUnion₂.mpr ⟨c, hc, x, ?_, hx⟩
      change S.chr c x ∈ A
      rw [hx]
      exact hy.1) (hB.preimage hf) hz'
  obtain ⟨c, -, x, hx, hxz⟩ := mem_iUnion₂.mp h
  have hxz' : S.wchr c x = f z := hxz
  change f z ∈ A
  rw [← hxz']
  exact hx

omit [T2Space T] in
/-- A homotopy from the weak topology is continuous if it is so on every cell. -/
theorem continuous_prod_of_chr {Z : Type*} [TopologicalSpace Z] {f : I × S.Weak → Z}
    (hf : ∀ c, Continuous fun p : I × CubeDisk (S.dim c) => f (p.1, S.wchr c p.2)) :
    Continuous f := by
  have hs : ∀ w, Continuous fun t => f (t, w) := fun w => by
    obtain ⟨c, x, rfl⟩ := S.cover w
    exact (hf c).comp (.prodMk_left x)
  let Φ : S.Weak → C(I, Z) := fun w => ⟨fun t => f (t, w), hs w⟩
  have hΦ : Continuous Φ := S.continuous_of_chr fun c =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((hf c).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨Φ, hΦ⟩).comp continuous_swap

/-! ### The CW complex -/

section Complex

variable (c : S.Cell)

open scoped Classical in
/-- The characteristic map extended to all vectors. -/
def chrExt (z : Fin (S.dim c) → ℝ) : S.Weak :=
  if h : z ∈ closedBall (0 : Fin (S.dim c) → ℝ) 1 then S.wchr c ⟨z, h⟩
    else S.wchr c (CubeDisk.center _)

omit [T2Space T] in
theorem chrExt_coe (x : CubeDisk (S.dim c)) : S.chrExt c x.1 = S.wchr c x := dite_eq_left x.2

omit [T2Space T] in
theorem chrExt_image {A : Set (Fin (S.dim c) → ℝ)} (hA : A ⊆ closedBall 0 1) :
    S.chrExt c '' A = S.wchr c '' {x | x.1 ∈ A} := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hA hz⟩, hz, (S.chrExt_coe c ⟨z, hA hz⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, S.chrExt_coe c x⟩

omit [T2Space T] in
theorem chrExt_ball : S.chrExt c '' ball 0 1 = S.openCell c := by
  rw [S.chrExt_image c ball_subset_closedBall]
  simp only [mem_ball_zero_iff]
  rfl

omit [T2Space T] in
theorem chrExt_closedBall : S.chrExt c '' closedBall 0 1 = S.closedCell c := by
  rw [S.chrExt_image c subset_rfl, show {x : CubeDisk (S.dim c) | x.1 ∈ closedBall
    (0 : Fin (S.dim c) → ℝ) 1} = univ from eq_univ_of_forall fun x => x.2, image_univ]
  rfl

omit [T2Space T] in
theorem injOn_chrExt : InjOn (S.chrExt c) (ball 0 1) := fun x hx y hy h => by
  have hx' := ball_subset_closedBall hx
  have hy' := ball_subset_closedBall hy
  rw [S.chrExt_coe c ⟨x, hx'⟩, S.chrExt_coe c ⟨y, hy'⟩] at h
  exact congrArg Subtype.val (S.chr_injOn (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy) h)

/-- The characteristic map as a partial equivalence. -/
def chrEquiv : PartialEquiv (Fin (S.dim c) → ℝ) S.Weak := (S.injOn_chrExt c).toPartialEquiv

omit [T2Space T] in
theorem continuousOn_chrExt : ContinuousOn (S.chrExt c) (closedBall 0 1) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((S.wchr c).continuous.congr fun x => (S.chrExt_coe c x).symm)

theorem continuousOn_chrEquiv_symm : ContinuousOn (S.chrEquiv c).symm (S.chrEquiv c).target := by
  refine continuousOn_iff_isClosed.mpr fun A hA => ⟨S.wchr c '' {x | x.1 ∈ A},
    ((hA.preimage continuous_subtype_val).isCompact.image (S.wchr c).continuous).isClosed, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, z, hz, rfl⟩
    refine ⟨⟨⟨z, ball_subset_closedBall hz⟩, ?_, (S.chrExt_coe c _).symm⟩, z, hz, rfl⟩
    have h : (S.chrEquiv c).symm (S.chrEquiv c z) = z := (S.chrEquiv c).left_inv hz
    change (S.chrEquiv c).symm (S.chrEquiv c z) ∈ A at ht
    rwa [h] at ht
  · rintro ⟨⟨x, hx, hxz⟩, z, hz, rfl⟩
    refine ⟨?_, z, hz, rfl⟩
    have h : (S.chrEquiv c).symm (S.chrEquiv c z) = z := (S.chrEquiv c).left_inv hz
    change (S.chrEquiv c).symm (S.chrEquiv c z) ∈ A
    have hz' := mem_ball_zero_iff.mp hz
    rw [S.chrExt_coe c ⟨z, ball_subset_closedBall hz⟩] at hxz
    rcases x.norm_lt_one_or_eq_one with hx1 | hx1
    · have hxz' : x.1 = z := congrArg Subtype.val (S.chr_injOn hx1 hz' hxz)
      rw [h, ← hxz']
      exact hx
    · exact (S.boundary_notMem hx1 ⟨_, hz', hxz.symm⟩).elim

/-- **The weak topology of a system of cells is a CW complex.** -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set S.Weak) where
  cell n := {c : S.Cell // S.dim c = n}
  map n i := i.2 ▸ S.chrEquiv i.1
  source_eq := by
    rintro n ⟨c, rfl⟩
    rfl
  continuousOn := by
    rintro n ⟨c, rfl⟩
    exact S.continuousOn_chrExt c
  continuousOn_symm := by
    rintro n ⟨c, rfl⟩
    exact S.continuousOn_chrEquiv_symm c
  pairwiseDisjoint' := by
    rintro ⟨n, c, rfl⟩ - ⟨m, d, rfl⟩ - hcd
    refine disjoint_left.mpr fun t h₁ h₂ => hcd ?_
    have h₁' : t ∈ S.openCell c := S.chrExt_ball c ▸ h₁
    have h₂' : t ∈ S.openCell d := S.chrExt_ball d ▸ h₂
    obtain ⟨x, hx, hxt⟩ := h₁'
    obtain ⟨y, hy, rfl⟩ := h₂'
    obtain rfl := S.eq_of_chr_eq hx hy hxt
    rfl
  mapsTo' := by
    classical
    rintro n ⟨c, rfl⟩
    obtain ⟨F, hF, hFc⟩ := S.boundary c
    have hinj (m : ℕ) := (Subtype.val_injective (p := fun d => S.dim d = m)).injOn (s := univ)
    refine ⟨fun m => (hF.preimage ((hinj m).mono (subset_univ _))).toFinset, fun z hz => ?_⟩
    obtain ⟨d, hd, hdc, hzd⟩ := hFc ⟨z, sphere_subset_closedBall hz⟩
      (mem_sphere_zero_iff_norm.mp hz)
    refine mem_iUnion₂.mpr ⟨S.dim d, hdc, mem_iUnion₂.mpr ⟨⟨d, rfl⟩,
      (Set.Finite.mem_toFinset _).mpr hd, ?_⟩⟩
    have h : S.chrExt c z ∈ S.chrExt d '' closedBall 0 1 := by
      rw [S.chrExt_closedBall, S.chrExt_coe c ⟨z, sphere_subset_closedBall hz⟩]
      exact hzd
    exact h
  closed' A _ hA := S.isClosed_iff.mpr fun c => by
    have h : IsClosed (A ∩ S.chrExt c '' closedBall 0 1) := hA _ ⟨c, rfl⟩
    have h' : S.wchr c ⁻¹' (A ∩ S.chrExt c '' closedBall 0 1) = S.wchr c ⁻¹' A :=
      Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, x.1, x.2, S.chrExt_coe c x⟩⟩
    exact h' ▸ h.preimage (S.wchr c).continuous
  union' := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨c, x, rfl⟩ := S.cover t
    exact mem_iUnion₂.mpr ⟨S.dim c, ⟨c, rfl⟩, x.1, x.2, S.chrExt_coe c x⟩

theorem openCell_cwComplex {n : ℕ} (i : {c : S.Cell // S.dim c = n}) :
    letI := S.cwComplex
    RelCWComplex.openCell (C := (univ : Set S.Weak)) n i = S.openCell i.1 := by
  obtain ⟨i, rfl⟩ := i
  exact S.chrExt_ball i

end Complex

/-! ### Cellular actions -/

section Action

variable {G : Type*} [Group G] [MulAction G T]

variable (G) in
/-- Translations permute the open cells, and an element preserving an open cell fixes it
pointwise. -/
structure IsCellular : Prop where
  smul_openCell (g : G) (c : S.Cell) : ∃ d, S.dim d = S.dim c ∧ g • S.openCell c = S.openCell d
  smul_eq (g : G) (c : S.Cell) : g • S.openCell c = S.openCell c → ∀ x ∈ S.openCell c, g • x = x

theorem closure_openCell (c : S.Cell) : closure (S.openCell c) = S.closedCell c := by
  refine subset_antisymm (closure_minimal (image_subset_range _ _)
    (S.isCompact_closedCell c).isClosed) ?_
  rintro _ ⟨x, rfl⟩
  refine image_closure_subset_closure_image (S.chr c).continuous ⟨x, ?_, rfl⟩
  rw [closure_subtype]
  have h : (Subtype.val '' {x : CubeDisk (S.dim c) | ‖x.1‖ < 1}) = ball 0 1 := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_ball_zero_iff.mpr hy
    · exact fun hz => ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.mp hz, rfl⟩
  rw [h, closure_ball _ one_ne_zero]
  exact x.2

instance : MulAction G S.Weak := inferInstanceAs (MulAction G T)

variable {S} [ContinuousConstSMul G T] (hS : S.IsCellular G)
include hS

theorem IsCellular.smul_closedCell (g : G) (c : S.Cell) :
    ∃ d, g • S.closedCell c = S.closedCell d := by
  obtain ⟨d, -, hd⟩ := hS.smul_openCell g c
  exact ⟨d, by rw [← S.closure_openCell, ← S.closure_openCell, ← hd, closure_smul]⟩

theorem IsCellular.continuousConstSMul : ContinuousConstSMul G S.Weak where
  continuous_const_smul g := S.continuous_of_chr fun c => by
    obtain ⟨d, hd⟩ := hS.smul_closedCell g c
    have h : Continuous fun x => g • S.chr c x := (S.chr c).continuous.const_smul g
    refine S.continuous_of_finite h fun _ =>
      ⟨univ, Filter.univ_mem, {d}, finite_singleton d, fun x _ => ⟨d, rfl, ?_⟩⟩
    rw [← hd]
    exact smul_mem_smul_set ⟨x, rfl⟩

omit [ContinuousConstSMul G T] in
theorem IsCellular.isCellularAction :
    letI := S.cwComplex
    IsCellularAction G (univ : Set S.Weak) := by
  let _ := S.cwComplex
  refine ⟨fun g n i => ?_, fun g n i hg x hx => ?_⟩
  · obtain ⟨d, hdi, hd⟩ := hS.smul_openCell g i.1
    refine ⟨⟨d, hdi.trans i.2⟩, ?_⟩
    rw [S.openCell_cwComplex, S.openCell_cwComplex]
    exact hd
  · rw [S.openCell_cwComplex] at hg hx
    exact hS.smul_eq g i.1 hg x hx

end Action

end CellSystem

end TopComb
