module

public import TopComb.GCW.Basic

/-!
# Systems of equivariant cells

Let `T` be a Hausdorff `G`-space with a family of equivariant cells `G/H × Dⁿ → T` which has all
the properties of the characteristic maps of a `G`-complex except that the topology of `T` may be
coarser than the weak topology. For a compact group `G` the set `T` with the weak topology is a
`G`-complex. The cells may also be attached in an order which is not the one of the dimensions;
then the weak topology is filtered by successive attachments of cells. A map into it is continuous
if it is continuous into `T` and locally meets only finitely many closed cells. For discrete
groups and ordinary cells see `TopComb.CellSystem`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

universe u v

namespace TopComb

/-- A family of equivariant characteristic maps `(g, x) ↦ g • φ_c(x)` in a `G`-space, without a
condition on the topology. -/
structure GCellSystem (G : Type v) [Group G] [TopologicalSpace G] (T : Type u)
    [TopologicalSpace T] [MulAction G T] where
  /-- The cells. -/
  Cell : Type u
  /-- The dimension of a cell. -/
  dim : Cell → ℕ
  /-- The position of a cell in the order of attachment. -/
  rank : Cell → ℕ
  /-- The isotropy group of a cell. -/
  iso : Cell → Subgroup G
  isClosed_iso (c : Cell) : IsClosed (iso c : Set G)
  /-- The map of the disk belonging to a cell. -/
  chr (c : Cell) : C(CubeDisk (dim c), T)
  smul_chr (c : Cell) : ∀ h ∈ iso c, ∀ x, h • chr c x = chr c x
  eq_of_smul_eq {c d : Cell} {x : CubeDisk (dim c)} {y : CubeDisk (dim d)} (g : G) :
    ‖x.1‖ < 1 → ‖y.1‖ < 1 → g • chr c x = chr d y → c = d
  injective {c : Cell} {x y : CubeDisk (dim c)} (g : G) :
    ‖x.1‖ < 1 → ‖y.1‖ < 1 → g • chr c x = chr c y → x = y ∧ g ∈ iso c
  boundary (c : Cell) : ∃ F : Set Cell, F.Finite ∧ ∀ x : CubeDisk (dim c), ‖x.1‖ = 1 →
    ∃ d ∈ F, rank d < rank c ∧ ∃ (g : G) (y : _), g • chr d y = chr c x
  cover (t : T) : ∃ (c : Cell) (g : G) (x : _), g • chr c x = t

namespace GCellSystem

variable {G : Type v} [Group G] [TopologicalSpace G] {T : Type u} [TopologicalSpace T]
  [MulAction G T] (S : GCellSystem G T)

/-- The equivariant characteristic map of a cell. -/
def cellMap (c : S.Cell) (p : G × CubeDisk (S.dim c)) : T := p.1 • S.chr c p.2

/-- A closed cell. -/
def closedCell (c : S.Cell) : Set T := range (S.cellMap c)

/-- An open cell. -/
def openCell (c : S.Cell) : Set T := S.cellMap c '' {p | ‖p.2.1‖ < 1}

theorem openCell_subset_closedCell (c : S.Cell) : S.openCell c ⊆ S.closedCell c :=
  image_subset_range _ _

theorem smul_mem_closedCell {c : S.Cell} (g : G) {t : T} (h : t ∈ S.closedCell c) :
    g • t ∈ S.closedCell c := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨(g * p.1, p.2), mul_smul _ _ _⟩

theorem disjoint_openCell {c d : S.Cell} {t : T} (h : t ∈ S.openCell c) (h' : t ∈ S.openCell d) :
    c = d := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, hqp⟩ := h'
  refine S.eq_of_smul_eq (q.1⁻¹ * p.1) hp hq ?_
  rw [mul_smul, inv_smul_eq_iff]
  exact hqp.symm

/-- Every point of a closed cell lies in an open cell, of smaller rank for a boundary point. -/
theorem exists_openCell (n : ℕ) : ∀ (c : S.Cell) (p : G × CubeDisk (S.dim c)), S.rank c = n →
    ∃ d, S.cellMap c p ∈ S.openCell d ∧ S.rank d ≤ S.rank c ∧
      (‖p.2.1‖ = 1 → S.rank d < S.rank c) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro c p hc
  rcases p.2.norm_lt_one_or_eq_one with hx | hx
  · exact ⟨c, ⟨p, hx, rfl⟩, le_rfl, fun h => (hx.ne h).elim⟩
  · obtain ⟨F, -, hF⟩ := S.boundary c
    obtain ⟨d, -, hd, g, y, hy⟩ := hF p.2 hx
    obtain ⟨e, he, hed, -⟩ := ih _ (hc ▸ hd) d (p.1 * g, y) rfl
    refine ⟨e, ?_, by omega, fun _ => by omega⟩
    rwa [cellMap, mul_smul, hy] at he

theorem boundary_notMem {c : S.Cell} {p : G × CubeDisk (S.dim c)} (hx : ‖p.2.1‖ = 1) :
    S.cellMap c p ∉ S.openCell c := fun h => by
  obtain ⟨d, hd, -, hlt⟩ := S.exists_openCell _ c p rfl
  obtain rfl := S.disjoint_openCell h hd
  exact (hlt hx).ne rfl

theorem exists_mem_openCell (t : T) : ∃ c, t ∈ S.openCell c := by
  obtain ⟨c, g, x, rfl⟩ := S.cover t
  obtain ⟨d, hd, -⟩ := S.exists_openCell _ c (g, x) rfl
  exact ⟨d, hd⟩

/-- The space `T` with the weak topology of the closed cells. -/
def Weak (_ : GCellSystem G T) : Type u := T

instance : TopologicalSpace S.Weak :=
  ⨆ c, .coinduced (S.cellMap c) (inferInstanceAs (TopologicalSpace (G × CubeDisk (S.dim c))))

instance : MulAction G S.Weak := inferInstanceAs (MulAction G T)

/-- The characteristic maps as maps into the weak topology. -/
def wmap (c : S.Cell) : C(G × CubeDisk (S.dim c), S.Weak) :=
  ⟨S.cellMap c, continuous_iff_coinduced_le.mpr
    (le_iSup (fun c => TopologicalSpace.coinduced (S.cellMap c) inferInstance) c)⟩

/-- A map from the weak topology is continuous if it is so on every cell. -/
theorem continuous_of_cellMap {Z : Type*} [TopologicalSpace Z] {f : S.Weak → Z}
    (hf : ∀ c, Continuous fun x => f (S.wmap c x)) : Continuous f :=
  continuous_iSup_dom.mpr fun c => continuous_coinduced_dom.mpr (hf c)

theorem isClosed_iff {A : Set S.Weak} : IsClosed A ↔ ∀ c, IsClosed (S.wmap c ⁻¹' A) := by
  rw [isClosed_iSup_iff]
  exact forall_congr' fun c => isClosed_coinduced

/-- A map on the product of a locally compact space with the weak topology is continuous if it is
so on every cell. -/
theorem continuous_prod_of_cellMap {W Z : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace Z] {f : W × S.Weak → Z}
    (hf : ∀ c, Continuous fun p : W × (G × CubeDisk (S.dim c)) => f (p.1, S.wmap c p.2)) :
    Continuous f := by
  have hs : ∀ w, Continuous fun t => f (t, w) := fun w => by
    obtain ⟨c, g, x, rfl⟩ := S.cover w
    exact (hf c).comp (.prodMk_left (g, x))
  let Φ : S.Weak → C(W, Z) := fun w => ⟨fun t => f (t, w), hs w⟩
  have hΦ : Continuous Φ := S.continuous_of_cellMap fun c =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((hf c).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨Φ, hΦ⟩).comp continuous_swap

instance [IsTopologicalGroup G] [LocallyCompactSpace G] : ContinuousSMul G S.Weak where
  continuous_smul := S.continuous_prod_of_cellMap fun c => by
    have h : Continuous fun p : G × (G × CubeDisk (S.dim c)) =>
        S.wmap c (p.1 * p.2.1, p.2.2) := by fun_prop
    exact h.congr fun p => mul_smul _ _ _

variable [ContinuousSMul G T]

theorem continuous_cellMap (c : S.Cell) : Continuous (S.cellMap c) :=
  continuous_fst.smul ((S.chr c).continuous.comp continuous_snd)

/-- The identity from the weak topology to the given one. -/
def forget : C(S.Weak, T) :=
  ⟨fun t => t, S.continuous_of_cellMap fun c => S.continuous_cellMap c⟩

theorem isCompact_closedCell [CompactSpace G] (c : S.Cell) : IsCompact (S.closedCell c) :=
  isCompact_range (S.continuous_cellMap c)

variable [T2Space T]

instance : T2Space S.Weak := .of_injective_continuous (f := S.forget) (fun _ _ h => h)
  S.forget.continuous

variable [CompactSpace G]

/-- A map into the weak topology is continuous if locally it meets finitely many cells. -/
theorem continuous_of_finite {Z : Type*} [TopologicalSpace Z] {f : Z → S.Weak}
    (hf : Continuous fun z => S.forget (f z))
    (hfin : ∀ z, ∃ U ∈ 𝓝 z, ∃ F : Set S.Cell, F.Finite ∧ ∀ y ∈ U, ∃ c ∈ F,
      S.forget (f y) ∈ S.closedCell c) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun A hA => isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨U, hU, F, hF, hUF⟩ := hfin z
  have hB : IsClosed (⋃ c ∈ F, S.cellMap c '' (S.wmap c ⁻¹' A)) :=
    hF.isClosed_biUnion fun c _ =>
      ((S.isClosed_iff.mp hA c).isCompact.image (S.continuous_cellMap c)).isClosed
  have hz' : z ∈ closure (f ⁻¹' A ∩ U) := mem_closure_iff_nhds.mpr fun V hV => by
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff_nhds.mp hz (V ∩ U) (Filter.inter_mem hV hU)
    exact ⟨y, hy.1, hyA, hy.2⟩
  have h : z ∈ (fun z => S.forget (f z)) ⁻¹' ⋃ c ∈ F, S.cellMap c '' (S.wmap c ⁻¹' A) :=
    closure_minimal (fun y hy => by
      obtain ⟨c, hc, x, hx⟩ := hUF y hy.2
      refine mem_iUnion₂.mpr ⟨c, hc, x, ?_, hx⟩
      change S.cellMap c x ∈ A
      rw [hx]
      exact hy.1) (hB.preimage hf) hz'
  obtain ⟨c, -, x, hx, hxz⟩ := mem_iUnion₂.mp h
  have hxz' : S.wmap c x = f z := hxz
  change f z ∈ A
  rw [← hxz']
  exact hx

/-! ### The complex -/

/-- The union of the cells of rank less than `n`. -/
def skel (n : ℕ) : Set S.Weak := {t | ∃ c, S.rank c < n ∧ t ∈ S.openCell c}

omit [ContinuousSMul G T] [T2Space T] [CompactSpace G] in
theorem closedCell_subset_skel {c : S.Cell} {n : ℕ} (h : S.rank c < n) :
    S.closedCell c ⊆ S.skel n := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨d, hd, hdc, -⟩ := S.exists_openCell _ c p rfl
  exact ⟨d, hdc.trans_lt h, hd⟩

/-- A subset of the skeleton of rank `n` is closed if its preimages under the cells of rank
at most `n` are closed. -/
theorem isClosed_of_subset_skel {n : ℕ} {A : Set S.Weak} (hA : A ⊆ S.skel (n + 1))
    (h : ∀ c, S.rank c ≤ n → IsClosed (S.wmap c ⁻¹' A)) : IsClosed A := by
  suffices key : ∀ k, ∀ c, S.rank c = k → IsClosed (S.wmap c ⁻¹' A) from
    S.isClosed_iff.mpr fun c => key _ c rfl
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro c hk
  by_cases hc : S.rank c ≤ n
  · exact h c hc
  obtain ⟨F, hF, hFc⟩ := S.boundary c
  let F' := {d ∈ F | S.rank d < S.rank c}
  have hF' : F'.Finite := hF.subset fun _ h => h.1
  have hB : IsClosed (⋃ d ∈ F', S.wmap d '' (S.wmap d ⁻¹' A)) :=
    hF'.isClosed_biUnion fun d hd =>
      ((ih _ (hk ▸ hd.2) d rfl).isCompact.image (S.wmap d).continuous).isClosed
  convert hB.preimage (S.wmap c).continuous using 1
  ext p
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases p.2.norm_lt_one_or_eq_one with hx | hx
    · obtain ⟨d, hd, hpd⟩ := hA hp
      obtain rfl := S.disjoint_openCell (t := S.cellMap c p) ⟨p, hx, rfl⟩ hpd
      omega
    · obtain ⟨d, hd, hdc, g, y, hy⟩ := hFc p.2 hx
      have he : S.wmap d (p.1 * g, y) = S.wmap c p := by
        change (p.1 * g) • S.chr d y = p.1 • S.chr c p.2
        rw [mul_smul, hy]
      refine mem_iUnion₂.mpr ⟨d, ⟨hd, hdc⟩, (p.1 * g, y), ?_, he⟩
      change S.wmap d _ ∈ A
      rw [he]
      exact hp
  · obtain ⟨d, -, q, hq, hqp⟩ := mem_iUnion₂.mp hp
    change S.wmap c p ∈ A
    rw [← hqp]
    exact hq

variable {S} in
/-- The disk of a cell, for a given value of the dimension. -/
def castDisk {c : S.Cell} {m : ℕ} (h : S.dim c = m) (x : CubeDisk m) : CubeDisk (S.dim c) :=
  h ▸ x

omit [ContinuousSMul G T] [T2Space T] [CompactSpace G] in
theorem norm_castDisk {c : S.Cell} {m : ℕ} (h : S.dim c = m) (x : CubeDisk m) :
    ‖(castDisk h x).1‖ = ‖x.1‖ := by subst h; rfl

omit [ContinuousSMul G T] [T2Space T] [CompactSpace G] in
theorem exists_castDisk {c : S.Cell} {m : ℕ} (h : S.dim c = m) (y : CubeDisk (S.dim c)) :
    ∃ x : CubeDisk m, castDisk h x = y := by subst h; exact ⟨y, rfl⟩

/-- The cells of rank `n`, if they all have dimension `m`. -/
def attachment {n m : ℕ} (hm : ∀ c, S.rank c = n → S.dim c = m) :
    GCellAttachment.{u, v, u} G (S.skel n) (S.skel (n + 1)) m where
  ι := {c : S.Cell // S.rank c = n}
  isotropy c := S.iso c.1
  isClosed_isotropy c := S.isClosed_iso c.1
  charMap c := ⟨fun x => S.wmap c.1 (1, castDisk (hm c.1 c.2) x), by
    obtain ⟨c, hc⟩ := c
    have h := hm c hc
    subst h
    exact (S.wmap c).continuous.comp (.prodMk_right 1)⟩
  smul_charMap := by
    rintro ⟨c, hc⟩ h hh x
    change h • (1 : G) • S.chr c _ = (1 : G) • S.chr c _
    rw [one_smul, S.smul_chr c h hh]
  subset := fun t ⟨c, hc, ht⟩ => ⟨c, hc.trans (Nat.lt_succ_self n), ht⟩
  smul_mem_base := by
    rintro g _ ⟨c, hc, p, hp, rfl⟩
    exact ⟨c, hc, (g * p.1, p.2), hp, mul_smul _ _ _⟩
  smul_charMap_mem := by
    rintro ⟨c, rfl⟩ g x
    exact S.closedCell_subset_skel (Nat.lt_succ_self _)
      (S.smul_mem_closedCell g (mem_range_self _))
  charMap_mem_base := by
    rintro ⟨c, rfl⟩ x hx
    obtain ⟨d, hd, -, hdc⟩ := S.exists_openCell _ c (1, castDisk (hm c rfl) x) rfl
    exact ⟨d, hdc (by rwa [norm_castDisk]), hd⟩
  charMap_notMem_base := by
    rintro ⟨c, rfl⟩ x hx ⟨d, hd, h⟩
    obtain rfl := S.disjoint_openCell (t := S.cellMap c (1, castDisk (hm c rfl) x))
      ⟨(1, _), by rwa [mem_ofPred_eq, norm_castDisk], rfl⟩ h
    exact lt_irrefl _ hd
  injective := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩ g g' x x' hx hx' h
    rw [← norm_castDisk S (hm c hc)] at hx
    rw [← norm_castDisk S (hm d hd)] at hx'
    change g • (1 : G) • S.chr c _ = g' • (1 : G) • S.chr d _ at h
    rw [one_smul, one_smul] at h
    have hcd : c = d := S.disjoint_openCell (t := S.cellMap c (g, castDisk (hm c hc) x))
      ⟨(g, _), hx, rfl⟩ ⟨(g', _), hx', h.symm⟩
    subst hcd
    obtain ⟨h₁, h₂⟩ := S.injective (g'⁻¹ * g) hx hx' (by rw [mul_smul, h, inv_smul_smul])
    refine ⟨rfl, ?_, ?_⟩
    · have h := hm c hc
      subst h
      exact h₁
    · have h₃ := (S.iso c).inv_mem h₂
      rwa [mul_inv_rev, inv_inv] at h₃
  exists_eq := by
    rintro y ⟨c, hc, hy⟩ hyA
    have hcn : S.rank c = n := by
      by_contra hne
      exact hyA ⟨c, by omega, hy⟩
    obtain ⟨⟨g, y⟩, hp, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := S.exists_castDisk (hm c hcn) y
    refine ⟨⟨c, hcn⟩, g, x, by rwa [mem_ofPred_eq, norm_castDisk] at hp, ?_⟩
    change g • (1 : G) • S.chr c _ = g • S.chr c _
    rw [one_smul]
  isClosed_of := by
    intro A hA hAn h
    refine S.isClosed_of_subset_skel hA fun c hc => ?_
    rcases hc.lt_or_eq with hc | hc
    · convert hAn.preimage (S.wmap c).continuous using 1
      exact Set.ext fun p => ⟨fun hp => ⟨hp, S.closedCell_subset_skel hc ⟨p, rfl⟩⟩, fun hp => hp.1⟩
    · have h' := h ⟨c, hc⟩
      have hd := hm c hc
      subst hd
      convert h' using 1
      ext p
      change p.1 • S.chr c p.2 ∈ A ↔ p.1 • (1 : G) • S.chr c p.2 ∈ A
      rw [one_smul]

/-- **The weak topology of a system of equivariant cells is a `G`-complex**, if the cells are
ordered by the dimension. -/
def gcwComplex (hr : ∀ c, S.rank c = S.dim c) : GCWComplex G (univ : Set S.Weak) where
  skeletonLT := S.skel
  skeletonLT_zero := eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => Nat.not_lt_zero _ h
  isGCellAttachment n := ⟨S.attachment fun c hc => (hr c).symm.trans hc⟩
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := eq_univ_of_forall fun t => by
    obtain ⟨c, hc⟩ := S.exists_mem_openCell t
    exact mem_iUnion.mpr ⟨S.rank c + 1, c, Nat.lt_succ_self _, hc⟩
  isClosed_of_inter A _ h := S.isClosed_iff.mpr fun c => by
    convert (h (S.rank c + 1)).preimage (S.wmap c).continuous using 1
    exact Set.ext fun p => ⟨fun hp => ⟨hp, S.closedCell_subset_skel (Nat.lt_succ_self _) ⟨p, rfl⟩⟩,
      fun hp => hp.1⟩

end GCellSystem

end TopComb
