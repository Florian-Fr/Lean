module

public import TopComb.Spaces.QuotientJoinTopology
public import TopComb.Connectivity.SimplyConnectedCover
public import TauCeti.Topology.Homotopy.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Homotopy.Contractible

/-!
# The join of two spaces is path-connected, and simply connected if one factor is

For nonempty spaces `X` and `Y`, the join `X ∗ Y` (`TopComb.QuotientJoin X Y`) is path-connected
(`TopComb.QuotientJoin.pathConnectedSpace`); if moreover `X` or `Y` is path-connected, it is simply
connected (`TopComb.QuotientJoin.simplyConnectedSpace_of_left`,
`TopComb.QuotientJoin.simplyConnectedSpace_of_right`). No other hypothesis is made on the spaces.

The proof for a path-connected `X` applies `TopComb.simplyConnectedSpace_of_cover` to the open
cover by `A = {t > 0}` and `B = {t < 1}`. The inclusion of `A` is null-homotopic (it deformation
retracts onto `X`, which is contractible in the join through the cone over a point of `Y`), so
paths in `A` with the same endpoints are homotopic in `X ∗ Y`. A path in `B` is pushed down to `Y`
by the deformation of `B` onto `Y`, then lifted to the level `t = 1/2` along the segments
`[x₀, y, s]`; the two ends of this deformation lie in cones `X ∗ {y}`, which are contractible, and
there they are homotopic to paths with `t > 0` because `X` is path-connected.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-- A null-homotopic map carries any two paths with the same endpoints to homotopic paths. -/
theorem homotopic_map_of_homotopy_const {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
    {f : C(S, Z)} {c : Z} (F : f.Homotopy (ContinuousMap.const S c)) {s s' : S}
    (p q : Path s s') : (p.map f.continuous).Homotopic (q.map f.continuous) := by
  have hp := Path.Homotopic.map_trans_evalAt F p
  have hq := Path.Homotopic.map_trans_evalAt F q
  have heq : p.map (map_continuous (ContinuousMap.const S c)) =
      q.map (map_continuous (ContinuousMap.const S c)) := by
    ext t
    rfl
  rw [heq] at hp
  have h := hp.trans hq.symm
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans] at h
  have h' := congrArg (·.trans (Path.Homotopic.Quotient.mk (F.evalAt s')).symm) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

private theorem quotient_trans_symm {Z : Type*} [TopologicalSpace Z] {a b c : Z}
    (f : Path.Homotopic.Quotient a b) (g : Path.Homotopic.Quotient b c) :
    (f.trans g).symm = g.symm.trans f.symm := by
  induction f using Path.Homotopic.Quotient.ind with | mk f => ?_
  induction g using Path.Homotopic.Quotient.ind with | mk g => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

namespace QuotientJoin

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The parameter `1/2`. -/
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The segment `s ↦ [x, y, (1 - s) a + s b]`. -/
def seg (x : X) (y : Y) (a b : I) : Path (mk (x, y, a) : QuotientJoin X Y) (mk (x, y, b)) where
  toFun s := mk (x, y, Set.Icc.convexComb a b s)
  continuous_toFun := continuous_mk.comp (continuous_const.prodMk (continuous_const.prodMk
    (Set.Icc.continuous_convexComb a b)))
  source' := by simp
  target' := by simp

@[simp] theorem seg_apply (x : X) (y : Y) (a b s : I) :
    seg x y a b s = mk (x, y, Set.Icc.convexComb a b s) := rfl

theorem param_seg (x : X) (y : Y) (a b s : I) :
    (param (seg x y a b s) : ℝ) = (1 - s) * a + s * b := rfl

private theorem mem_trans {Z : Type*} [TopologicalSpace Z] {S : Set Z} {a b c : Z} {γ : Path a b}
    {γ' : Path b c} (h : ∀ t, γ t ∈ S) (h' : ∀ t, γ' t ∈ S) (t : I) : γ.trans γ' t ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

theorem seg_mem_nearX {x : X} {y : Y} {a b : I} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) (s : I) :
    seg x y a b s ∈ nearX := by
  change (0 : ℝ) < (1 - s) * a + s * b
  rcases eq_or_lt_of_le s.2.2 with h | h
  · rw [h]
    linarith
  · nlinarith [s.2.1]

theorem seg_mem_nearY {x : X} {y : Y} {a b : I} (ha : (a : ℝ) < 1) (hb : (b : ℝ) < 1) (s : I) :
    seg x y a b s ∈ nearY := by
  change (1 - s) * (a : ℝ) + s * b < 1
  rcases eq_or_lt_of_le s.2.1 with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hb h, mul_le_mul_of_nonneg_left ha.le
      (sub_nonneg.2 s.2.2)]

/-- The join of two nonempty spaces is path-connected. -/
theorem pathConnectedSpace [Nonempty X] [Nonempty Y] : PathConnectedSpace (QuotientJoin X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  -- every point is joined to `[x₀, y₀, 0]`
  have h : ∀ z : QuotientJoin X Y, Joined z (mk (x₀, y₀, 0)) := fun z => by
    obtain ⟨⟨x, y, t⟩, rfl⟩ := exists_mk z
    refine ⟨(seg x y t 1).trans (((seg x y₀ 1 0).cast (mk_one x y y₀) rfl).trans
      ((Path.refl _).cast (mk_zero x x₀ y₀) rfl))⟩
  refine ⟨⟨mk (x₀, y₀, 0)⟩, fun z z' => (h z).trans (h z').symm⟩

/-- The level `t = 1/2` over `Y`, `y ↦ [x₀, y, 1/2]`. -/
private def midY (x₀ : X) : C(Y, QuotientJoin X Y) :=
  ⟨fun y => mk (x₀, y, half), by fun_prop⟩

/-- The segments `[x₀, y, s/2]` from `Y` to the level `t = 1/2`. -/
private def homMidY (x₀ : X) : (inY (Y := Y) x₀).Homotopy (midY x₀) where
  toFun q := mk (x₀, q.2, Set.Icc.convexComb 0 half q.1)
  continuous_toFun := continuous_mk.comp (continuous_const.prodMk (continuous_snd.prodMk
    ((Set.Icc.continuous_convexComb 0 half).comp continuous_fst)))
  map_zero_left y := by simp
  map_one_left y := by simp [midY]

theorem cone_respects (p p' : X × Unit × I) (r : I) (h : mk p = mk p') :
    (mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 r) : QuotientJoin X Unit) =
      mk (p'.1, p'.2.1, Set.Icc.convexComb p'.2.2 0 r) := by
  rcases mk_eq_mk_iff.1 h with rfl | ⟨h1, h2, -⟩ | ⟨h1, h2, h3⟩
  · rfl
  · simp only [h1, h2, Set.Icc.convexComb_eq]
    exact mk_zero _ _ _
  · rw [h1, h2, h3]

theorem homY_mk (x₀ : X) (p : X × Y × I) (hp : mk p ∈ nearY) (r : I) :
    homY x₀ (r, ⟨mk p, hp⟩) = mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 r) :=
  descendHom_mk (f := fun q : (X × Y × I) × I => mk (q.1.1, q.1.2.1,
    Set.Icc.convexComb q.1.2.2 0 q.2)) homY_respects p hp r

/-- The cone `X ∗ {pt}` is contractible: `[x, pt, (1 - r) t]` contracts it onto its apex. -/
theorem contractibleSpace_cone [Nonempty X] : ContractibleSpace (QuotientJoin X Unit) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [contractible_iff_id_nullhomotopic]
  let g : QuotientJoin X Unit × I → QuotientJoin X Unit := fun q =>
    Quotient.lift (fun p : X × Unit × I => mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 q.2))
      (fun p p' h => cone_respects p p' q.2 (Quotient.sound h)) q.1
  have hg : Continuous g := continuous_of_continuous_mk_prod (by
    change Continuous fun q : (X × Unit × I) × I =>
      (mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 0 q.2) : QuotientJoin X Unit)
    exact continuous_mk.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (Set.Icc.continuous_convexComb_prod.comp (continuous_fst.snd.snd.prodMk
        (continuous_const.prodMk continuous_snd))))))
  refine ⟨mk (x₀, (), 0), ⟨{
    toFun := fun q => g (q.2, q.1)
    continuous_toFun := hg.comp continuous_swap
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩⟩
  · obtain ⟨p, rfl⟩ := exists_mk z
    change mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 0) = _
    rw [Set.Icc.convexComb_zero]
    rfl
  · obtain ⟨p, rfl⟩ := exists_mk z
    simp only [g, ContinuousMap.const_apply]
    change mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 1) = _
    rw [Set.Icc.convexComb_one]
    exact mk_zero _ _ _

/-- The cone over `X` at `y`, `[x, pt, t] ↦ [x, y, t]`. -/
def coneAt (y : Y) : C(QuotientJoin X Unit, QuotientJoin X Y) :=
  map (ContinuousMap.id X) (ContinuousMap.const Unit y)

/-- **The cone step.** For `w` with `0 < t < 1`, the deformation of `{t < 1}` onto `Y` followed by
the segment up to the level `1/2` is homotopic to a path with `t > 0`. -/
private theorem exists_homotopic_nearX [PathConnectedSpace X] (x₀ : X) (w : nearY (X := X) (Y := Y))
    (hw : w.1 ∈ nearX) :
    ∃ c : Path (ContinuousMap.subtypeVal nearY w) (midY x₀ (toY w)), (∀ t, c t ∈ nearX) ∧
      (((homY x₀).evalAt w).trans ((homMidY x₀).evalAt (toY w))).Homotopic c := by
  induction w using subtypeInd with | h p hp => ?_
  obtain ⟨ξ, y, τ⟩ := p
  have hτ : (0 : ℝ) < τ := hw
  have : Nonempty X := ⟨x₀⟩
  have : ContractibleSpace (QuotientJoin X Unit) := contractibleSpace_cone
  -- the path in the cone and its replacement with `t > 0`
  let c' : Path (mk (ξ, (), τ) : QuotientJoin X Unit) (mk (x₀, (), half)) :=
    (seg ξ () τ 0).trans ((seg x₀ () 0 half).cast (mk_zero _ _ _) rfl)
  let α : Path ξ x₀ := PathConnectedSpace.somePath ξ x₀
  let c'' : Path (mk (ξ, (), τ) : QuotientJoin X Unit) (mk (x₀, (), half)) :=
    { toFun := fun s => mk (α s, (), Set.Icc.convexComb τ half s)
      continuous_toFun := continuous_mk.comp (α.continuous.prodMk (continuous_const.prodMk
        (Set.Icc.continuous_convexComb τ half)))
      source' := by simp
      target' := by simp }
  have hc : c'.Homotopic c'' := SimplyConnectedSpace.paths_homotopic _ _
  have hend : midY x₀ (toY ⟨mk (ξ, y, τ), hp⟩) = coneAt y (mk (x₀, (), half)) := by
    rw [toY_mk]
    rfl
  have hs : ContinuousMap.subtypeVal nearY ⟨mk (ξ, y, τ), hp⟩ = coneAt y (mk (ξ, (), τ)) := rfl
  refine ⟨(c''.map (coneAt y).continuous).cast hs hend, fun s => ?_, ?_⟩
  · change (0 : ℝ) < (1 - s) * τ + s * (1 / 2)
    nlinarith [mul_nonneg s.2.1 (sub_nonneg.2 τ.2.2), mul_nonneg (sub_nonneg.2 s.2.2) τ.2.1,
      s.2.2]
  · have heq : ⇑(((homY x₀).evalAt ⟨mk (ξ, y, τ), hp⟩).trans
        ((homMidY x₀).evalAt (toY ⟨mk (ξ, y, τ), hp⟩))) = ⇑(c'.map (coneAt y).continuous) := by
      funext s
      simp only [c', Path.trans_apply, Path.map_coe, Function.comp_apply,
        ContinuousMap.Homotopy.evalAt_apply]
      split_ifs
      · rw [homY_mk]
        rfl
      · change mk (x₀, toY ⟨mk (ξ, y, τ), hp⟩, _) = _
        rw [toY_mk]
        rfl
    have heq' : ((homY x₀).evalAt ⟨mk (ξ, y, τ), hp⟩).trans
        ((homMidY x₀).evalAt (toY ⟨mk (ξ, y, τ), hp⟩)) =
        (c'.map (coneAt y).continuous).cast hs hend :=
      Path.ext (heq.trans (Path.cast_coe _ _ _).symm)
    rw [heq']
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.eq.2 (hc.map _)]

/-- **The join with a path-connected space is simply connected.** If `X` is path-connected and
`Y` is nonempty, then `X ∗ Y` is simply connected. -/
theorem simplyConnectedSpace_of_left [PathConnectedSpace X] [Nonempty Y] :
    SimplyConnectedSpace (QuotientJoin X Y) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  -- `A = nearX`: paths in it with equal endpoints are homotopic in the join
  let F : (ContinuousMap.subtypeVal (nearX (X := X) (Y := Y))).Homotopy
      (ContinuousMap.const _ (mk (x₀, y₀, 0))) :=
    (homX y₀).trans (((inXNull x₀ y₀).compContinuousMap toX).cast rfl (by ext; rfl))
  have hAloop : ∀ {z z' : QuotientJoin X Y} (p q : Path z z'), (∀ t, p t ∈ nearX) →
      (∀ t, q t ∈ nearX) → p.Homotopic q := by
    intro z z' p q hp hq
    have hz : z ∈ nearX := p.source ▸ hp 0
    have hz' : z' ∈ nearX := p.target ▸ hp 1
    have h := homotopic_map_of_homotopy_const F (p.codRestrict (x := ⟨z, hz⟩) (y := ⟨z', hz'⟩) hp)
      (q.codRestrict (x := ⟨z, hz⟩) (y := ⟨z', hz'⟩) hq)
    have e1 : (p.codRestrict (x := ⟨z, hz⟩) (y := ⟨z', hz'⟩) hp).map
        (ContinuousMap.subtypeVal nearX).continuous = p :=
      Path.map_codRestrict (x := ⟨z, hz⟩) (y := ⟨z', hz'⟩) p hp
    have e2 : (q.codRestrict (x := ⟨z, hz⟩) (y := ⟨z', hz'⟩) hq).map
        (ContinuousMap.subtypeVal nearX).continuous = q :=
      Path.map_codRestrict (x := ⟨z, hz⟩) (y := ⟨z', hz'⟩) q hq
    rwa [e1, e2] at h
  refine simplyConnectedSpace_of_cover isOpen_nearX isOpen_nearY
    ((union_comm _ _).trans nearY_union_nearX) (z₀ := mk (x₀, y₀, 1)) ?_ hAloop ?_ ?_
  · -- every point of `A` is joined to `z₀` in `A`
    intro z hz
    obtain ⟨⟨x, y, t⟩, rfl⟩ := exists_mk z
    have ht : (0 : ℝ) < t := hz
    let α : Path x₀ x := PathConnectedSpace.somePath x₀ x
    have hx1 : (inX y₀) x = mk (x, y, 1) := mk_one x y₀ y
    refine ⟨(α.map (inX y₀).continuous).trans ((seg x y 1 t).cast hx1 rfl),
      mem_trans (fun s => ?_) (fun s => seg_mem_nearX one_pos ht s)⟩
    change (0 : ℝ) < 1
    exact one_pos
  · -- every point of `B` is joined in `B` to a point of `A`
    intro z hz
    obtain ⟨⟨x, y, t⟩, rfl⟩ := exists_mk z
    have ht : (t : ℝ) < 1 := hz
    refine ⟨mk (x₀, y, half), (show (0 : ℝ) < 1 / 2 by norm_num),
      (seg x₀ y half 0).trans ((seg x y 0 t).cast (mk_zero x₀ x y) rfl),
      mem_trans (seg_mem_nearY (show (1 / 2 : ℝ) < 1 by norm_num) zero_lt_one)
        (seg_mem_nearY zero_lt_one ht)⟩
  · -- a path in `B` between points of `A` is homotopic to a path in `A`
    intro w w' hw hw' p hp
    have hwY : w ∈ nearY := p.source ▸ hp 0
    have hwY' : w' ∈ nearY := p.target ▸ hp 1
    let p' : Path (⟨w, hwY⟩ : nearY (X := X) (Y := Y)) ⟨w', hwY'⟩ := p.codRestrict hp
    let η := p'.map toY.continuous
    have h1 := Path.Homotopic.map_trans_evalAt (homY x₀) p'
    have h2 := Path.Homotopic.map_trans_evalAt (homMidY x₀) η
    obtain ⟨c, hc, hcw⟩ := exists_homotopic_nearX x₀ ⟨w, hwY⟩ hw
    obtain ⟨c', hc', hcw'⟩ := exists_homotopic_nearX x₀ ⟨w', hwY'⟩ hw'
    let q₁ := (c.trans (η.map (midY x₀).continuous)).trans c'.symm
    have hq₁ : (p'.map (ContinuousMap.subtypeVal nearY).continuous).Homotopic q₁ := by
      rw [← Path.Homotopic.Quotient.eq] at h1 h2 hcw hcw' ⊢
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h1 h2
      rw [Path.Homotopic.Quotient.mk_trans] at hcw hcw'
      have hη : p'.map ((inY x₀).comp toY).continuous = η.map (inY x₀).continuous := by
        ext s
        rfl
      rw [hη] at h1
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, ← hcw, ← hcw']
      have hp1 := congrArg (·.trans (Path.Homotopic.Quotient.mk ((homY x₀).evalAt
        ⟨w', hwY'⟩)).symm) h1
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at hp1
      rw [hp1]
      have hη2 := congrArg (·.trans (Path.Homotopic.Quotient.mk ((homMidY x₀).evalAt
        (toY ⟨w', hwY'⟩))).symm) h2
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at hη2
      rw [hη2, quotient_trans_symm]
      simp only [Path.Homotopic.Quotient.trans_assoc]
    have e : w = ContinuousMap.subtypeVal nearY ⟨w, hwY⟩ := rfl
    have e' : w' = ContinuousMap.subtypeVal nearY ⟨w', hwY'⟩ := rfl
    have hpp : (p'.map (ContinuousMap.subtypeVal nearY).continuous).cast e e' = p :=
      Path.ext (funext fun t => by simp [p'])
    refine ⟨q₁.cast e e', fun s => ?_, ?_⟩
    · change q₁ s ∈ nearX
      refine mem_trans (mem_trans hc (fun s => ?_)) (fun s => ?_) s
      · change (0 : ℝ) < 1 / 2
        norm_num
      · rw [Path.symm_apply]
        exact hc' _
    · rw [← hpp]
      exact Path.Homotopic.Quotient.eq.1 (by
        rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast,
          Path.Homotopic.Quotient.eq.2 hq₁])

end QuotientJoin

end TopComb
