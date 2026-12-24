module

public import TopComb.EquivariantHomotopy.HomotopyRep.JoinRepresentation
public import TopComb.HomotopyRepresentations.TorusJoins.JoinSystem

/-!
# The join as a complex of a product of groups

Let `X` be a `G₁`-complex and let `Y` be a `G₂`-complex, for compact groups `G₁` and `G₂`. The
product `G₁ × G₂` acts on the join `X * Y`, and the product of an orbit `G₁/A` and an orbit `G₂/B`
is the orbit `(G₁ × G₂)/(A × B)`. Therefore the join of a cell `G₁/A × Dᵖ` and a cell `G₂/B × D^q`
is a cell `(G₁ × G₂)/(A × B) × D^(p+q+1)`, and `X * Y` has the `(G₁ × G₂)`-homotopy type of a
`(G₁ × G₂)`-complex with these cells and the cells of `X` and `Y`.

For a single group `G` which is not finite, the product `G/A × G/B` need not have a preferred
decomposition into orbits. The action of `G` on the join of two `G`-complexes is the restriction of
the action of `G × G` to the diagonal; in this form the join is accessible to cellular methods
(compare T. tom Dieck, *Transformation Groups*, II (10.5), p. 169).

* `TopComb.GCellSystem.prodJoin`: the system of cells of the join;
* `TopComb.GCWComplex.exists_prodJoin`: the `(G₁ × G₂)`-complex.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval

universe u

namespace TopComb

open PairJoin

/-- The action of `G₁ × G₂` on the join of a `G₁`-space and a `G₂`-space. -/
@[reducible] def PairJoin.prodAction {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂] [MulAction G₁ X]
    [MulAction G₂ Y] : MulAction (G₁ × G₂) (PairJoin X Y) where
  smul g p := ⟨p.wt, fun h => g.1 • p.fst h, fun h => g.2 • p.snd h⟩
  one_smul p := PairJoin.ext rfl (fun h _ => one_smul G₁ (p.fst h)) fun h _ =>
    one_smul G₂ (p.snd h)
  mul_smul g g' p := PairJoin.ext rfl (fun h _ => mul_smul g.1 g'.1 (p.fst h))
    fun h _ => mul_smul g.2 g'.2 (p.snd h)

attribute [local instance] PairJoin.prodAction

/-- The action of `G₁ × G₂` on the join is continuous. -/
theorem PairJoin.continuousSMul_prodAction {G₁ G₂ X Y : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G₁ X] [MulAction G₂ Y] [ContinuousSMul G₁ X] [ContinuousSMul G₂ Y] :
    ContinuousSMul (G₁ × G₂) (PairJoin X Y) where
  continuous_smul := by
    have hc {P : (G₁ × G₂) × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.2 :=
      _root_.continuous_snd.comp continuous_subtype_val
    have hr {P : (G₁ × G₂) × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.1 :=
      _root_.continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun p : (G₁ × G₂) × PairJoin X Y => p.2.wt := by fun_prop
    exact continuous_of hw ((_root_.continuous_fst.comp hr).smul (fst_comp hc fun p => p.2))
      ((_root_.continuous_snd.comp hr).smul (snd_comp hc fun p => p.2))

namespace GCellSystem

/-- The isotropy groups of the points of an open cell are conjugate to the group of the cell. -/
theorem exists_stabilizer_eq {G T : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace T]
    [MulAction G T] (S : GCellSystem G T) {c : S.Cell} {t : T} (h : t ∈ S.openCell c) :
    ∃ g : G, MulAction.stabilizer G t = (S.iso c).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨⟨g, x⟩, hx, rfl⟩ := h
  refine ⟨g, ?_⟩
  have h₁ : MulAction.stabilizer G (S.chr c x) = S.iso c :=
    le_antisymm (fun k hk => (S.injective k hx hx hk).2) fun k hk => S.smul_chr c k hk x
  rw [← h₁]
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj g _

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y]
  (S : GCellSystem G₁ X) (R : GCellSystem G₂ Y)

/-- The disks of the join of two cells: the points `[φ(x), ψ(y); t]`. -/
def prodJoinMap (a : S.Cell) (b : R.Cell) :
    C(CubeDisk (S.dim a + 1 + R.dim b), PairJoin X Y) where
  toFun z := mk' (S.chr a (JoinDisk.left z)) (R.chr b (JoinDisk.right z)) (JoinDisk.weight z)
  continuous_toFun := continuous_mk'.comp
    (((S.chr a).continuous.comp JoinDisk.continuous_left).prodMk
      (((R.chr b).continuous.comp JoinDisk.continuous_right).prodMk JoinDisk.continuous_weight))

omit [TopologicalSpace G₁] [TopologicalSpace G₂] in
/-- The inclusion of a factor is equivariant. -/
theorem prodJoin_inl_smul (g : G₁ × G₂) (x : X) : inl X Y (g.1 • x) = g • inl X Y x :=
  PairJoin.ext rfl (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim

omit [TopologicalSpace G₁] [TopologicalSpace G₂] in
/-- The inclusion of a factor is equivariant. -/
theorem prodJoin_inr_smul (g : G₁ × G₂) (y : Y) : inr X Y (g.2 • y) = g • inr X Y y :=
  PairJoin.ext rfl (fun h _ => (lt_irrefl _ h).elim) fun _ _ => rfl

variable {S R} in
/-- Every point of the join of two closed cells lies in the closed cell of the join. -/
theorem exists_prodJoinMap (a : S.Cell) (b : R.Cell) (x : CubeDisk (S.dim a))
    (y : CubeDisk (R.dim b)) (g : G₁ × G₂) {p : PairJoin X Y}
    (hx : ∀ h, g.1 • S.chr a x = p.fst h) (hy : ∀ h, g.2 • R.chr b y = p.snd h) :
    ∃ z, g • prodJoinMap S R a b z = p := by
  obtain ⟨z, h₁, h₂, h₃⟩ := JoinDisk.exists_coords x p.wt y
  refine ⟨z, PairJoin.ext h₂ (fun _ h => ?_) fun _ h => ?_⟩
  · rw [← hx h, ← h₁]
    rfl
  · rw [← hy h, ← h₃]
    rfl

/-- **The cells of a join for a product of groups.** -/
def prodJoin : GCellSystem (G₁ × G₂) (PairJoin X Y) where
  Cell := S.Cell ⊕ R.Cell ⊕ S.Cell × R.Cell
  dim := Sum.elim S.dim (Sum.elim R.dim fun c => S.dim c.1 + 1 + R.dim c.2)
  rank := Sum.elim S.rank (Sum.elim R.rank fun c => S.rank c.1 + 1 + R.rank c.2)
  iso := Sum.elim (fun a => (S.iso a).prod ⊤) (Sum.elim (fun b => (⊤ : Subgroup G₁).prod (R.iso b))
    fun c => (S.iso c.1).prod (R.iso c.2))
  isClosed_iso := by
    rintro (a | b | ⟨a, b⟩)
    · exact (S.isClosed_iso a).prod isClosed_univ
    · exact isClosed_univ.prod (R.isClosed_iso b)
    · exact (S.isClosed_iso a).prod (R.isClosed_iso b)
  chr
    | .inl a => (inl X Y).comp (S.chr a)
    | .inr (.inl b) => (inr X Y).comp (R.chr b)
    | .inr (.inr (a, b)) => prodJoinMap S R a b
  smul_chr := by
    rintro (a | b | ⟨a, b⟩) h hh x
    · exact (prodJoin_inl_smul h _).symm.trans (congrArg _ (S.smul_chr a h.1 hh.1 x))
    · exact (prodJoin_inr_smul h _).symm.trans (congrArg _ (R.smul_chr b h.2 hh.2 x))
    · exact PairJoin.ext rfl (fun _ _ => S.smul_chr a h.1 hh.1 _)
        fun _ _ => R.smul_chr b h.2 hh.2 _
  eq_of_smul_eq := by
    rintro (a | b | ⟨a, b⟩) (a' | b' | ⟨a', b'⟩) x y g hx hy h
    · rw [S.eq_of_smul_eq g.1 hx hy (fst_congr h zero_lt_one zero_lt_one)]
    · exact (one_ne_zero (congrArg PairJoin.wt h)).elim
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff y).mp hy).2.1).2.ne
        (congrArg PairJoin.wt h).symm).elim
    · exact (zero_ne_one (congrArg PairJoin.wt h)).elim
    · rw [R.eq_of_smul_eq g.2 hx hy (snd_congr h zero_lt_one zero_lt_one)]
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff y).mp hy).2.1).1.ne
        (congrArg PairJoin.wt h)).elim
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff x).mp hx).2.1).2.ne
        (congrArg PairJoin.wt h)).elim
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff x).mp hx).2.1).1.ne
        (congrArg PairJoin.wt h).symm).elim
    · have hx' := (JoinDisk.norm_lt_one_iff x).mp hx
      have hy' := (JoinDisk.norm_lt_one_iff y).mp hy
      have wx := JoinDisk.weight_mem hx'.2.1
      have wy := JoinDisk.weight_mem hy'.2.1
      have h₁ : a = a' := S.eq_of_smul_eq g.1 hx'.1 hy'.1 (fst_congr h wx.1 wy.1)
      have h₂ : b = b' := R.eq_of_smul_eq g.2 hx'.2.2 hy'.2.2 (snd_congr h wx.2 wy.2)
      rw [h₁, h₂]
  injective := by
    rintro (a | b | ⟨a, b⟩) x y g hx hy h
    · have := S.injective g.1 hx hy (fst_congr h zero_lt_one zero_lt_one)
      exact ⟨this.1, this.2, trivial⟩
    · have := R.injective g.2 hx hy (snd_congr h zero_lt_one zero_lt_one)
      exact ⟨this.1, trivial, this.2⟩
    · have hx' := (JoinDisk.norm_lt_one_iff x).mp hx
      have hy' := (JoinDisk.norm_lt_one_iff y).mp hy
      have wx := JoinDisk.weight_mem hx'.2.1
      have wy := JoinDisk.weight_mem hy'.2.1
      have h₁ := S.injective g.1 hx'.1 hy'.1 (fst_congr h wx.1 wy.1)
      have h₂ := R.injective g.2 hx'.2.2 hy'.2.2 (snd_congr h wx.2 wy.2)
      exact ⟨JoinDisk.ext h₁.1 (congrArg PairJoin.wt h) h₂.1, h₁.2, h₂.2⟩
  boundary := by
    rintro (a | b | ⟨a, b⟩)
    · obtain ⟨F, hF, h⟩ := S.boundary a
      refine ⟨Sum.inl '' F, hF.image _, fun x hx => ?_⟩
      obtain ⟨d, hd, hda, g, y, hy⟩ := h x hx
      exact ⟨.inl d, ⟨d, hd, rfl⟩, hda, (g, 1), y,
        (prodJoin_inl_smul (g, (1 : G₂)) _).symm.trans (congrArg (inl X Y) hy)⟩
    · obtain ⟨F, hF, h⟩ := R.boundary b
      refine ⟨(fun d => .inr (.inl d)) '' F, hF.image _, fun x hx => ?_⟩
      obtain ⟨d, hd, hda, g, y, hy⟩ := h x hx
      exact ⟨.inr (.inl d), ⟨d, hd, rfl⟩, hda, (1, g), y,
        (prodJoin_inr_smul ((1 : G₁), g) _).symm.trans (congrArg (inr X Y) hy)⟩
    · obtain ⟨F, hF, h⟩ := S.boundary a
      obtain ⟨E, hE, h'⟩ := R.boundary b
      refine ⟨{.inl a, .inr (.inl b)} ∪ ((fun d => .inr (.inr (d, b))) '' F ∪
        (fun d => .inr (.inr (a, d))) '' E), (toFinite _).union ((hF.image _).union (hE.image _)),
        fun z hz => ?_⟩
      by_cases h₀ : 0 < JoinDisk.weight z
      swap
      · refine ⟨.inr (.inl b), .inl (.inr rfl), show R.rank b < S.rank a + 1 + R.rank b by omega,
          1, JoinDisk.right z, (one_smul _ _).trans ?_⟩
        exact PairJoin.ext (le_antisymm unitInterval.nonneg' (not_lt.mp h₀))
          (fun h _ => (lt_irrefl _ h).elim) fun _ _ => rfl
      by_cases h₁ : JoinDisk.weight z < 1
      swap
      · refine ⟨.inl a, .inl (.inl rfl), show S.rank a < S.rank a + 1 + R.rank b by omega,
          1, JoinDisk.left z, (one_smul _ _).trans ?_⟩
        exact PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one')
          (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim
      rcases (JoinDisk.left z).norm_lt_one_or_eq_one with hx | hx
      swap
      · obtain ⟨d, hd, hda, g, x, hgx⟩ := h _ hx
        obtain ⟨w, hw⟩ := exists_prodJoinMap (p := prodJoinMap S R a b z) d b x
          (JoinDisk.right z) (g, 1) (fun _ => hgx) fun _ => one_smul _ _
        exact ⟨.inr (.inr (d, b)), .inr (.inl ⟨d, hd, rfl⟩),
          show S.rank d + 1 + R.rank b < S.rank a + 1 + R.rank b by omega, _, w, hw⟩
      rcases (JoinDisk.right z).norm_lt_one_or_eq_one with hy | hy
      swap
      · obtain ⟨d, hd, hda, g, y, hgy⟩ := h' _ hy
        obtain ⟨w, hw⟩ := exists_prodJoinMap (p := prodJoinMap S R a b z) a d (JoinDisk.left z)
          y (1, g) (fun _ => one_smul _ _) fun _ => hgy
        exact ⟨.inr (.inr (a, d)), .inr (.inr ⟨d, hd, rfl⟩),
          show S.rank a + 1 + R.rank d < S.rank a + 1 + R.rank b by omega, _, w, hw⟩
      exact (hz.not_lt ((JoinDisk.norm_lt_one_iff z).mpr
        ⟨hx, JoinDisk.abs_mid_lt h₀ h₁, hy⟩)).elim
  cover p := by
    by_cases h₀ : 0 < p.wt
    · obtain ⟨a, g, x, hx⟩ := S.cover (p.fst h₀)
      by_cases h₁ : p.wt < 1
      · obtain ⟨b, g', y, hy⟩ := R.cover (p.snd h₁)
        obtain ⟨w, hw⟩ := exists_prodJoinMap a b x y (g, g') (fun _ => hx) fun _ => hy
        exact ⟨.inr (.inr (a, b)), _, w, hw⟩
      · exact ⟨.inl a, (g, 1), x, (prodJoin_inl_smul (g, (1 : G₂)) _).symm.trans
          (PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one')
          (fun _ _ => hx) fun h _ => (lt_irrefl _ h).elim)⟩
    · have h₁ : p.wt < 1 := lt_of_le_of_lt (not_lt.mp h₀) zero_lt_one
      obtain ⟨b, g, y, hy⟩ := R.cover (p.snd h₁)
      exact ⟨.inr (.inl b), (1, g), y, (prodJoin_inr_smul ((1 : G₁), g) _).symm.trans
        (PairJoin.ext (le_antisymm unitInterval.nonneg' (not_lt.mp h₀))
        (fun h _ => (lt_irrefl _ h).elim) fun _ _ => hy)⟩

/-! ### Comparison with the join -/

section Compare

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MulAction G (PairJoin X Y)] [ContinuousSMul G (PairJoin X Y)] [T2Space X] [T2Space Y]

omit [MulAction G₁ X] [MulAction G₂ Y] in
/-- **Cells of a join and the topology.** Let the compact group `G` act on the join `X * Y`, and let
`J` be a system of equivariant cells of `X * Y` such that the coordinates of the points of a cell
lie in compact sets and such that joins of compact sets lie in finite unions of closed cells. If the
identities of `X` and `Y` are homotopic to maps with locally compact image, by homotopies `F` and
`K` for which `F * K` is equivariant, then `X * Y` has the `G`-homotopy type of the space of the
cells with the weak topology. -/
theorem gHomotopyEquivalent_weak_pairJoin (J : GCellSystem G (PairJoin X Y))
    (hfin : ∀ (L : Set X) (N : Set Y), IsCompact L → IsCompact N →
      ∃ D : Set J.Cell, D.Finite ∧ ∀ p : PairJoin X Y, (∀ h, p.fst h ∈ L) →
        (∀ h, p.snd h ∈ N) → ∃ c ∈ D, p ∈ J.closedCell c)
    (hcc : ∀ c : J.Cell, ∃ (L : Set X) (N : Set Y), IsCompact L ∧ IsCompact N ∧
      ∀ p ∈ J.closedCell c, (∀ h, p.fst h ∈ L) ∧ ∀ h, p.snd h ∈ N)
    {F : C(I × X, X)} {K : C(I × Y, Y)} (hF0 : ∀ x, F (0, x) = x) (hK0 : ∀ y, K (0, y) = y)
    (hfL : IsLocallyCompactMap fun x => F (1, x)) (hgL : IsLocallyCompactMap fun y => K (1, y))
    (hΦG : ∀ (k : G) (t : I) (p : PairJoin X Y), mapHomotopy F K (t, squashHomotopy (t, k • p)) =
      k • mapHomotopy F K (t, squashHomotopy (t, p))) :
    GHomotopyEquivalent G J.Weak (PairJoin X Y) := by
  let W := J.Weak
  let Φ : C(I × PairJoin X Y, PairJoin X Y) :=
    (mapHomotopy F K).comp ⟨fun q => (q.1, squashHomotopy q), by fun_prop⟩
  have hΦ0 : ∀ p, Φ (0, p) = p := fun p => by
    change mapHomotopy F K (0, squashHomotopy (0, p)) = p
    rw [squashHomotopy_zero]
    exact PairJoin.ext rfl (fun _ _ => hF0 _) fun _ _ => hK0 _
  have hj : Continuous fun p => (show W from Φ (1, p)) := by
    refine J.continuous_of_finite (show Continuous fun p => Φ (1, p) by fun_prop) fun p => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ : ∃ U ∈ 𝓝 p, ∃ L : Set X, IsCompact L ∧
        ∀ q ∈ U, ∀ h, (Φ (1, q)).fst h ∈ L := by
      by_cases hp : (p.wt : ℝ) < 1 / 3
      · refine ⟨{q | (q.wt : ℝ) < 1 / 3}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp,
          ∅, isCompact_empty, fun q hq h => ?_⟩
        change 0 < squash (1, q.wt) at h
        rw [squash_one_low hq] at h
        exact (lt_irrefl _ h).elim
      · have hp' : 0 < p.wt := show (0 : ℝ) < p.wt by linarith
        obtain ⟨U, hU, L, hL, h⟩ := hfL (p.fst hp')
        obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
        exact ⟨_, (isOpen_fst hV).mem_nhds ⟨hp', hpV⟩, L, hL, fun q ⟨_, hq⟩ _ => h (hVU hq)⟩
    obtain ⟨V, hV, N, hN, hVM⟩ : ∃ V ∈ 𝓝 p, ∃ N : Set Y, IsCompact N ∧
        ∀ q ∈ V, ∀ h, (Φ (1, q)).snd h ∈ N := by
      by_cases hp : 2 / 3 < (p.wt : ℝ)
      · refine ⟨{q | 2 / 3 < (q.wt : ℝ)}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp,
          ∅, isCompact_empty, fun q hq h => ?_⟩
        change squash (1, q.wt) < 1 at h
        rw [squash_one_high hq] at h
        exact (lt_irrefl _ h).elim
      · have hp' : p.wt < 1 := show (p.wt : ℝ) < 1 by linarith
        obtain ⟨U, hU, L, hL, h⟩ := hgL (p.snd hp')
        obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
        exact ⟨_, (isOpen_snd hV).mem_nhds ⟨hp', hpV⟩, L, hL, fun q ⟨_, hq⟩ _ => h (hVU hq)⟩
    obtain ⟨D, hD, h⟩ := hfin L N hL hN
    exact ⟨U ∩ V, Filter.inter_mem hU hV, D, hD, fun q hq => h _ (hUL q hq.1) (hVM q hq.2)⟩
  have hΦW : Continuous fun q : I × W => (show W from Φ (q.1, q.2)) := by
    refine J.continuous_prod_of_cellMap fun c => ?_
    obtain ⟨L, N, hL, hN, hc⟩ := hcc c
    obtain ⟨D, hD, h⟩ := hfin (F '' univ ×ˢ L) (K '' univ ×ˢ N)
      ((isCompact_univ.prod hL).image F.continuous) ((isCompact_univ.prod hN).image K.continuous)
    have hcc := J.continuous_cellMap c
    refine J.continuous_of_finite (show Continuous fun q : I ×
      (G × CubeDisk _) => Φ (q.1, J.cellMap c q.2) by fun_prop)
        fun _ => ⟨univ, Filter.univ_mem, D, hD, fun q _ => h _ (fun _ => ?_) fun _ => ?_⟩
    · exact ⟨_, ⟨trivial, (hc _ ⟨q.2, rfl⟩).1 _⟩, rfl⟩
    · exact ⟨_, ⟨trivial, (hc _ ⟨q.2, rfl⟩).2 _⟩, rfl⟩
  let i : GMap G W (PairJoin X Y) := ⟨J.forget, fun _ _ => rfl⟩
  let j : GMap G (PairJoin X Y) W := ⟨⟨_, hj⟩, fun k p => hΦG k 1 p⟩
  have h₁ : IsGHomotopic G (ContinuousMap.id W) (j.1.comp i.1) :=
    ⟨⟨_, hΦW⟩, fun k t p => hΦG k t p, hΦ0, fun _ => rfl⟩
  have h₂ : IsGHomotopic G (ContinuousMap.id (PairJoin X Y)) (i.1.comp j.1) :=
    ⟨Φ, hΦG, hΦ0, fun _ => rfl⟩
  exact ⟨i, j, h₁.symm, h₂.symm⟩

variable [CompactSpace G₁] [CompactSpace G₂] [ContinuousSMul G₁ X] [ContinuousSMul G₂ Y]

/-- **The join of a `G₁`-space and a `G₂`-space** has the `(G₁ × G₂)`-homotopy type of the space of
its cells with the weak topology, if the identities of the factors are equivariantly homotopic to
maps with locally compact image. -/
theorem gHomotopyEquivalent_weak_prodJoin (hcS : S.CompactFinite) (hcR : R.CompactFinite)
    {f : GMap G₁ X X} {g : GMap G₂ Y Y} (hf : IsGHomotopic G₁ (ContinuousMap.id X) f.1)
    (hfL : IsLocallyCompactMap f.1) (hg : IsGHomotopic G₂ (ContinuousMap.id Y) g.1)
    (hgL : IsLocallyCompactMap g.1) :
    GHomotopyEquivalent (G₁ × G₂) (S.prodJoin R).Weak (PairJoin X Y) := by
  obtain ⟨F, hF, hF0, hF1⟩ := hf
  obtain ⟨K, hK, hK0, hK1⟩ := hg
  have := PairJoin.continuousSMul_prodAction (G₁ := G₁) (G₂ := G₂) (X := X) (Y := Y)
  have hF1' : (fun x => F (1, x)) = f.1 := funext hF1
  have hK1' : (fun x => K (1, x)) = g.1 := funext hK1
  refine gHomotopyEquivalent_weak_pairJoin (S.prodJoin R) (fun L N hL hN => ?_) (fun c => ?_)
    hF0 hK0 (hF1' ▸ hfL) (hK1' ▸ hgL) fun k t p =>
      PairJoin.ext rfl (fun _ _ => hF k.1 t _) fun _ _ => hK k.2 t _
  · obtain ⟨A, hA, hLA⟩ := hcS L hL
    obtain ⟨B, hB, hMB⟩ := hcR N hN
    refine ⟨Sum.inl '' A ∪ ((fun b => .inr (.inl b)) '' B ∪ (fun c => .inr (.inr c)) '' (A ×ˢ B)),
      (hA.image _).union ((hB.image _).union ((hA.prod hB).image _)), fun p hp hp' => ?_⟩
    by_cases h₀ : 0 < p.wt <;> by_cases h₁ : p.wt < 1
    · obtain ⟨a, ha, ⟨g, x⟩, hx⟩ := hLA _ (hp h₀)
      obtain ⟨b, hb, ⟨g', y⟩, hy⟩ := hMB _ (hp' h₁)
      obtain ⟨z, hz⟩ := exists_prodJoinMap a b x y (g, g') (fun _ => hx) fun _ => hy
      exact ⟨_, .inr (.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩), ((g, g'), z), hz⟩
    · obtain ⟨a, ha, ⟨g, x⟩, hx⟩ := hLA _ (hp h₀)
      exact ⟨_, .inl ⟨a, ha, rfl⟩, ((g, 1), x), (prodJoin_inl_smul (g, (1 : G₂)) _).symm.trans
        (PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one') (fun _ _ => hx)
        fun h _ => (lt_irrefl _ h).elim)⟩
    · obtain ⟨b, hb, ⟨g, y⟩, hy⟩ := hMB _ (hp' h₁)
      exact ⟨_, .inr (.inl ⟨b, hb, rfl⟩), ((1, g), y),
        (prodJoin_inr_smul ((1 : G₁), g) _).symm.trans (PairJoin.ext
          (le_antisymm unitInterval.nonneg' (not_lt.mp h₀)) (fun h _ => (lt_irrefl _ h).elim)
          fun _ _ => hy)⟩
    · exact (h₀ (lt_of_lt_of_le zero_lt_one (not_lt.mp h₁))).elim
  · rcases c with a | b | ⟨a, b⟩
    · refine ⟨_, ∅, S.isCompact_closedCell a, isCompact_empty, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ⟨fun _ => ⟨(x.1.1, x.2), rfl⟩, fun h => (lt_irrefl _ h).elim⟩
    · refine ⟨∅, _, isCompact_empty, R.isCompact_closedCell b, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ⟨fun h => (lt_irrefl _ h).elim, fun _ => ⟨(x.1.2, x.2), rfl⟩⟩
    · refine ⟨_, _, S.isCompact_closedCell a, R.isCompact_closedCell b, ?_⟩
      rintro _ ⟨⟨g, z⟩, rfl⟩
      exact ⟨fun _ => ⟨(g.1, JoinDisk.left z), rfl⟩, fun _ => ⟨(g.2, JoinDisk.right z), rfl⟩⟩

end Compare

end GCellSystem

/-- **The join of a `G₁`-complex and a `G₂`-complex** of finite dimension has the
`(G₁ × G₂)`-homotopy type of a `(G₁ × G₂)`-complex `Z`. The cells of `Z` are those of `X` and `Y`,
with the isotropy groups `A × G₂` and `G₁ × B`, and the joins of the cells of `X` and `Y`, with the
isotropy groups `A × B`, up to conjugation. As a set with an action, `Z` is the join itself. -/
theorem GCWComplex.exists_prodJoin {G₁ G₂ : Type u} [Group G₁] [Group G₂] [TopologicalSpace G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [CompactSpace G₁]
    [CompactSpace G₂] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G₁ X]
    [MulAction G₂ Y] [ContinuousSMul G₁ X] [ContinuousSMul G₂ Y] [T2Space X] [T2Space Y]
    (K : GCWComplex G₁ (univ : Set X)) (L : GCWComplex G₂ (univ : Set Y)) {n m : ℕ}
    (hK : K.skeletonLT n = univ) (hL : L.skeletonLT m = univ) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction (G₁ × G₂) Z)
      (_ : ContinuousSMul (G₁ × G₂) Z) (Q : GCWComplex (G₁ × G₂) (univ : Set Z)),
      GHomotopyEquivalent (G₁ × G₂) Z (PairJoin X Y) ∧ Q.skeletonLT (n + m) = univ ∧
      (∃ f : Z → PairJoin X Y, Function.Injective f ∧ ∀ (g : G₁ × G₂) z, f (g • z) = g • f z) ∧
      ∀ k (c : Q.cell k), ∃ (g : G₁ × G₂) (N : Subgroup (G₁ × G₂)),
        Q.isotropy k c = N.map (MulAut.conj g).toMonoidHom ∧
        ((∃ a : K.cell k, N = (K.isotropy k a).prod ⊤) ∨
          (∃ b : L.cell k, N = (⊤ : Subgroup G₁).prod (L.isotropy k b)) ∨
          ∃ p q a b, k = p + 1 + q ∧ N = (K.isotropy p a).prod (L.isotropy q b)) := by
  let S := GCellSystem.ofComplex K
  let R := GCellSystem.ofComplex L
  let J := S.prodJoin R
  have hr : ∀ c : J.Cell, J.rank c = J.dim c := by
    rintro (a | b | ⟨a, b⟩) <;> rfl
  have := PairJoin.continuousSMul_prodAction (G₁ := G₁) (G₂ := G₂) (X := X) (Y := Y)
  obtain ⟨f, hf, hfL⟩ := K.exists_locallyCompactMap hK
  obtain ⟨g, hg, hgL⟩ := L.exists_locallyCompactMap hL
  refine ⟨J.Weak, inferInstance, inferInstance, inferInstance, J.gcwComplex hr,
    GCellSystem.gHomotopyEquivalent_weak_prodJoin S R (GCellSystem.compactFinite_ofComplex K)
      (GCellSystem.compactFinite_ofComplex L) hf hfL hg hgL, ?_,
        ⟨fun z => z, fun _ _ h => h, fun _ _ => rfl⟩, ?_⟩
  · refine eq_univ_of_forall fun t => ?_
    obtain ⟨c, hc⟩ := J.exists_mem_openCell t
    refine ⟨c, ?_, hc⟩
    have h₁ (a : S.Cell) : a.1 < n := HomotopyRep.le_of_ordCell K hK a.2
    have h₂ (b : R.Cell) : b.1 < m := HomotopyRep.le_of_ordCell L hL b.2
    rcases c with a | b | ⟨a, b⟩
    · exact (h₁ a).trans_le (Nat.le_add_right _ _)
    · exact (h₂ b).trans_le (Nat.le_add_left _ _)
    · have := h₁ a
      have := h₂ b
      change a.1 + 1 + b.1 < n + m
      omega
  · intro k c
    let Q := J.gcwComplex hr
    have hx : Q.charMap k c (CubeDisk.center _) ∈ Q.openCell k c :=
      ⟨1, CubeDisk.center _, by rw [CubeDisk.norm_center]; exact zero_lt_one, one_smul _ _⟩
    obtain ⟨d, hd, hxd⟩ := Q.openCell_subset_skeletonLT k c hx
    have hdk : J.dim d = k := (hr d).symm.trans (le_antisymm (Nat.lt_succ_iff.mp hd)
      (not_lt.mp fun h => disjoint_left.mp (Q.disjoint_openCell_skeletonLT le_rfl c) hx
        (show _ ∈ J.skel k from ⟨d, h, hxd⟩)))
    obtain ⟨g, hg⟩ := J.exists_stabilizer_eq hxd
    refine ⟨g, J.iso d, (Q.stabilizer_charMap_center k c).symm.trans hg, ?_⟩
    subst hdk
    rcases d with a | b | ⟨a, b⟩
    · exact .inl ⟨a.2, rfl⟩
    · exact .inr (.inl ⟨b.2, rfl⟩)
    · exact .inr (.inr ⟨a.1, b.1, a.2, b.2, rfl, rfl⟩)

end TopComb
