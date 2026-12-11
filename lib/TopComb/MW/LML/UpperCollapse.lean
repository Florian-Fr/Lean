module

public import TopComb.Unknot.PrismComplex
public import TopComb.Unknot.CollapseImage
public import TopComb.Unknot.BallCollapse
public import TopComb.Unknot.CollarPush
public import TopComb.Unknot.GaugeChart
public import TopComb.MW.LML.UpperCut

@[expose] public section

/-!
# Collapsing the ribbon to its zero section

The ribbon on the seam is a product with cube fibers. Sweeping the two halves
of each interval fiber over a finite triangulation collapses it onto its zero
section. The collapse passes through the given PL ribbon parametrization and
continues to hold after adjoining a disk meeting the ribbon in that section.
-/

noncomputable section

open Set Metric Geometry TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A cylinder over a compact polyhedron collapses to its floor, including
when the base is not a manifold. -/
theorem collapses_prod_interval {A : Set E} (hA : IsCompactPolyhedron A) {u v : ℝ} (huv : u < v) :
    Collapses (A ×ˢ Icc u v) (A ×ˢ {u}) := by
  classical
  obtain ⟨K, hK, rfl⟩ := hA
  let lo : Finset E → E →ᵃ[ℝ] ℝ := fun _ => AffineMap.const ℝ E u
  let hi : Finset E → E →ᵃ[ℝ] ℝ := fun _ => AffineMap.const ℝ E v
  have hY : IsClosed (K.space ×ˢ {u}) := (show IsCompactPolyhedron K.space from ⟨K, hK, rfl⟩).isClosed.prod isClosed_singleton
  have hs := collapses_prismComplex K K.faces hK Subset.rfl lo hi hY
    (fun _ _ _ _ => huv.le) (fun _ _ _ _ => huv) (fun _ hs _ hx => ⟨K.convexHull_subset_space hs hx, rfl⟩)
  have hc := hs (by
    intro s hs q hq hqo
    obtain ⟨t, hts, hqt⟩ := (not_mem_openFace_iff hq.1).1 hqo
    have hne : t.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hqt⟩)
    exact Or.inr (mem_iUnion₂.2 ⟨t, K.down_closed hs hts.le hne,
      mem_iUnion.2 ⟨Finset.card_lt_card hts, hqt, hq.2⟩⟩)) (by
    intro s hs q hq hqo hlt hmem
    exact hlt.ne' hmem.2)
  convert hc using 1
  ext q
  constructor
  · intro hq
    obtain ⟨s, hs, hqs⟩ := SimplicialComplex.mem_space_iff.1 hq.1
    exact Or.inr (mem_iUnion₂.2 ⟨s, hs, hqs, hq.2⟩)
  · rintro (⟨hq, hu⟩ | h)
    · exact ⟨hq, by rw [mem_singleton_iff.1 hu]; exact ⟨le_rfl, huv.le⟩⟩
    · obtain ⟨s, hs, hq⟩ := mem_iUnion₂.1 h
      exact ⟨K.convexHull_subset_space hs hq.1, hq.2⟩

/-- Both halves of a compact interval fiber collapse onto the central section. -/
theorem collapses_prod_interval_zero {A : Set E} (hA : IsCompactPolyhedron A) {r : ℝ} (hr : 0 < r) :
    Collapses (A ×ˢ Icc (-r) r) (A ×ˢ {(0 : ℝ)}) := by
  let floor := A ×ˢ {(0 : ℝ)}
  let upper := A ×ˢ Icc (0 : ℝ) r
  let lower := A ×ˢ Icc (-r) (0 : ℝ)
  have hfloor : IsCompact floor := hA.isCompact.prod isCompact_singleton
  have hc : Collapses upper floor := collapses_prod_interval hA hr
  have half : Collapses (upper ∪ lower) lower := by
    have h := hc.union_right (hA.isClosed.prod isClosed_Icc) (show lower ∩ upper ⊆ floor from
      fun _ h => ⟨h.1.1, le_antisymm h.1.2.2 h.2.2.1⟩)
    rwa [union_eq_right.2 (show floor ⊆ lower from fun _ h => ⟨h.1, by
      rw [mem_singleton_iff.1 h.2]; exact ⟨neg_nonpos.2 hr.le, le_rfl⟩⟩)] at h
  let f : E × ℝ →ᴬ[ℝ] E × ℝ := ((ContinuousLinearMap.fst ℝ E ℝ).prod
    (-(ContinuousLinearMap.snd ℝ E ℝ))).toContinuousAffineMap
  have hinj : Function.Injective f := by
    rintro ⟨x,t⟩ ⟨y,u⟩ he
    change (x, -t) = (y, -u) at he
    exact Prod.ext (Prod.mk.inj he).1 (neg_injective (Prod.mk.inj he).2)
  have him : f '' upper = lower := by
    ext p
    constructor
    · rintro ⟨q, ⟨hx, h0, h1⟩, rfl⟩
      exact ⟨hx, neg_le_neg h1, neg_nonpos.2 h0⟩
    · rintro ⟨hx, h0, h1⟩
      exact ⟨(p.1, -p.2), ⟨hx, neg_nonneg.2 h1, neg_le.2 h0⟩,
        Prod.ext rfl (neg_neg _)⟩
  have hfl : f '' floor = floor := by
    ext p
    constructor
    · rintro ⟨⟨x,t⟩, ⟨hx, rfl : t = 0⟩, rfl⟩
      exact ⟨hx, neg_zero⟩
    · rintro ⟨hx, ht⟩
      exact ⟨p, ⟨hx, ht⟩, Prod.ext rfl (show -p.2 = p.2 by rw [mem_singleton_iff.1 ht, neg_zero])⟩
  have hlow := hc.image_of_isPLOn hfloor (isPLOn_continuousAffineMap f _) hinj.injOn
  rw [him, hfl] at hlow
  have hun : A ×ˢ Icc (-r) r = upper ∪ lower := by
    ext p
    change (_ ∧ _ ≤ p.2 ∧ p.2 ≤ _) ↔ (_ ∧ 0 ≤ p.2 ∧ p.2 ≤ _) ∨ (_ ∧ _ ≤ p.2 ∧ p.2 ≤ 0)
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      exact (le_total 0 p.2).imp (fun h => ⟨hx, h, hhi⟩) (fun h => ⟨hx, hlo, h⟩)
    · rintro (⟨hx, hlo, hhi⟩ | ⟨hx, hlo, hhi⟩)
      · exact ⟨hx, (neg_nonpos.2 hr.le).trans hlo, hhi⟩
      · exact ⟨hx, hlo, hhi.trans hr.le⟩
  rw [hun]
  exact half.trans hlow

private theorem snoc_mem_closedBall {n : ℕ} {x : Fin n → ℝ} {t r : ℝ} (hr : 0 ≤ r) :
    Fin.snoc x t ∈ closedBall (0 : Fin (n + 1) → ℝ) r ↔
      x ∈ closedBall 0 r ∧ t ∈ Icc (-r) r := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, Set.mem_Icc, abs_le]

/-- A product with a closed cube of any positive radius collapses onto its
zero section. -/
theorem collapses_prod_cube_zero {A : Set E} (hA : IsCompactPolyhedron A) {r : ℝ} (hr : 0 < r)
    (n : ℕ) : Collapses (A ×ˢ closedBall (0 : Fin n → ℝ) r) (A ×ˢ {(0 : Fin n → ℝ)}) := by
  induction n with
  | zero =>
    have heq : closedBall (0 : Fin 0 → ℝ) r = {0} := by
      ext x
      rw [Subsingleton.elim x 0]
      exact ⟨fun _ => rfl, fun _ => mem_closedBall_self hr.le⟩
    rw [heq]
  | succ n ih =>
    let A' := A ×ˢ closedBall (0 : Fin n → ℝ) r
    have hA' := UKCollar.isCompactPolyhedron_prod hA (isCell_closedBall_zero (q := n) r).isCompactPolyhedron
    let base := ContinuousLinearMap.fst ℝ (E × (Fin n → ℝ)) ℝ
    let x := (ContinuousLinearMap.fst ℝ E (Fin n → ℝ)).comp base
    let v := (ContinuousLinearMap.snd ℝ E (Fin n → ℝ)).comp base
    let t := ContinuousLinearMap.snd ℝ (E × (Fin n → ℝ)) ℝ
    let pack := x.toContinuousAffineMap.prod ((snocL n).comp (v.prod t).toContinuousAffineMap)
    have pack_apply (q : (E × (Fin n → ℝ)) × ℝ) : pack q = (q.1.1, Fin.snoc q.1.2 q.2) := rfl
    have pinj : Function.Injective pack := by
      rintro ⟨⟨x,y⟩,t⟩ ⟨⟨x',y'⟩,t'⟩ he
      rw [pack_apply, pack_apply] at he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      have hv := congrArg Fin.init h₂
      have ht := congrFun h₂ (Fin.last n)
      simp only [Fin.init_snoc, Fin.snoc_last] at hv ht
      exact Prod.ext (Prod.ext h₁ hv) ht
    have hc := (collapses_prod_interval_zero hA' hr).image_of_isPLOn
      (hA'.isCompact.prod isCompact_singleton) (isPLOn_continuousAffineMap pack _) pinj.injOn
    have hfull : pack '' (A' ×ˢ Icc (-r) r) = A ×ˢ closedBall (0 : Fin (n + 1) → ℝ) r := by
      ext p
      constructor
      · rintro ⟨q, ⟨⟨hx, hy⟩, ht⟩, rfl⟩
        exact ⟨hx, (snoc_mem_closedBall hr.le).2 ⟨hy, ht⟩⟩
      · rintro ⟨hx, hy⟩
        have hy' : Fin.snoc (Fin.init p.2) (p.2 (Fin.last n)) ∈ closedBall 0 r := by
          rwa [Fin.snoc_init_self]
        obtain ⟨hv, ht⟩ := (snoc_mem_closedBall hr.le).1 hy'
        exact ⟨((p.1, Fin.init p.2), p.2 (Fin.last n)), ⟨⟨hx, hv⟩, ht⟩, Prod.ext rfl (Fin.snoc_init_self _)⟩
    let embed := (ContinuousLinearMap.inl ℝ (E × (Fin n → ℝ)) ℝ).toContinuousAffineMap
    have einj : Function.Injective embed := fun _ _ h => congrArg Prod.fst h
    have hmid : pack '' (A' ×ˢ {(0 : ℝ)}) = (pack.comp embed) '' A' := by
      ext p
      constructor
      · rintro ⟨⟨q,t⟩, ⟨hq, rfl : t = 0⟩, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q, 0), ⟨hq, rfl⟩, rfl⟩
    rw [hfull, hmid] at hc
    have hl := ih.image_of_isPLOn (hA.isCompact.prod isCompact_singleton)
      (isPLOn_continuousAffineMap (pack.comp embed) _) (pinj.comp einj).injOn
    have hz : (Fin.snoc (0 : Fin n → ℝ) 0 : Fin (n + 1) → ℝ) = 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have hlast : (pack.comp embed) '' (A ×ˢ {(0 : Fin n → ℝ)}) = A ×ˢ {(0 : Fin (n + 1) → ℝ)} := by
      ext p
      constructor
      · rintro ⟨⟨z,v⟩, ⟨hz', rfl : v = 0⟩, rfl⟩
        exact ⟨hz', hz⟩
      · rintro ⟨hp, hp0⟩
        exact ⟨(p.1,0), ⟨hp,rfl⟩, Prod.ext rfl (hz.trans (mem_singleton_iff.1 hp0).symm)⟩
    rw [hlast] at hl
    exact hc.trans hl

end TopComb.MW.LinearFrame.LML
