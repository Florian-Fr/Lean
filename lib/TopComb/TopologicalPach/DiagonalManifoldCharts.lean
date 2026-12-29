module

public import TopComb.TopologicalPach.DiagonalGeneralDegree
public import TopComb.HyperplaneCut.ThomClass
public import TopComb.TransformationGroups.KnotSpacePush

/-! # Local product charts for the diagonal pair

Compactly supported point pushes in a manifold chart vary continuously with the point being
moved. Compactness gives continuity of the joint inverse. These pushes trivialize the pair
`(M × M, (M × M) ∖ Δ)` over the first factor, with fixed fibre the punctured manifold pair. -/

@[expose] public section

noncomputable section
open Set Function Topology Metric TauCeti CategoryTheory MonoidalCategory
open TopComb.HyperplaneCut TopComb.ConePair

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {B E : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]

include E in
/-- A compact parameter neighbourhood of a point and a family of homeomorphisms,
coded by a homeomorphism over that neighbourhood, moving the point to the parameter. -/
theorem exists_local_point_push_family (x : B) :
    ∃ (W : Set B), IsCompact W ∧ W ∈ 𝓝 x ∧
      ∃ F : B × W ≃ₜ B × W, (∀ p, (F p).2 = p.2) ∧ ∀ y : W, (F (x,y)).1 = y := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  let c := e x
  obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ > 0, closedBall c ρ ⊆ e.target :=
    nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds (e.map_source hx))
  let W := e.symm '' closedBall c (ρ / 2)
  have hW : IsCompact W :=
    (isCompact_closedBall c (ρ/2)).image_of_continuousOn
      (e.continuousOn_symm.mono fun v hv => hρN ((closedBall_subset_closedBall (by linarith)) hv))
  have hWy (y : W) : (y : B) ∈ e.source := by
    obtain ⟨v, hv, hvy⟩ := y.2
    exact hvy ▸ e.map_target (hρN ((closedBall_subset_closedBall (by linarith)) hv))
  have hp (y : W) : ‖e y - c‖ < ρ := by
    obtain ⟨v, hv, hvy⟩ := y.2
    rw [← hvy, e.right_inv (hρN ((closedBall_subset_closedBall (by linarith)) hv))]
    have h := mem_closedBall_iff_norm.1 hv
    exact h.trans_lt (by linarith)
  have hWn : W ∈ 𝓝 x := by
    refine Filter.mem_of_superset (Filter.inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds c (by positivity : 0 < ρ/2)))) ?_
    intro y hy
    exact ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  let p (y : W) := e y - c
  have hpc : Continuous p :=
    (e.continuousOn.comp_continuous continuous_subtype_val hWy).sub continuous_const
  have hbij (y : W) := bijective_push (c := c) (p := p y) (ρ := ρ) (hp y) 1
  have hfix (y : W) {v : E} (hv : v ∉ closedBall c ρ) : push c (p y) ρ 1 v = v :=
    push_of_le hρ 1 (by rw [mem_closedBall_iff_norm, not_le] at hv; exact hv.le)
  have hmaps (y : W) {v : E} (hv : v ∈ e.target) : push c (p y) ρ 1 v ∈ e.target := by
    by_cases h : push c (p y) ρ 1 v ∈ closedBall c ρ
    · exact hρN h
    · rwa [(hbij y).1 (hfix y h)]
  let G : B × W → B × W := fun q =>
    (if q.1 ∈ e.source then e.symm (push c (p q.2) ρ 1 (e q.1)) else q.1, q.2)
  have hG₁ {b : B} (hb : b ∈ e.source) (y : W) :
      G (b, y) = (e.symm (push c (p y) ρ 1 (e b)), y) :=
    Prod.ext (ite_eq_left hb) rfl
  have hG₂ {b : B} (hb : b ∉ e.symm '' closedBall c ρ) (y : W) : G (b, y) = (b,y) := by
    by_cases h : b ∈ e.source
    · rw [hG₁ h, hfix y fun h' => hb ⟨_, h', e.left_inv h⟩, e.left_inv h]
    · exact Prod.ext (ite_eq_right h) rfl
  have hK : IsClosed (e.symm '' closedBall c ρ) :=
    ((isCompact_closedBall c ρ).image_of_continuousOn
      (e.continuousOn_symm.mono hρN)).isClosed
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun ⟨b,y⟩ => ?_
    by_cases hb : b ∈ e.source
    · have hpcont : ContinuousOn (fun q : B × W => push c (p q.2) ρ 1 (e q.1))
          (e.source ×ˢ univ) := by
        unfold push
        have hec : ContinuousOn (fun q : B × W => e q.1) (e.source ×ˢ univ) :=
          e.continuousOn.comp continuousOn_fst fun _ h => h.1
        have hpp : ContinuousOn (fun q : B × W => p q.2) (e.source ×ˢ univ) :=
          (hpc.comp continuous_snd).continuousOn
        have hscalar : Continuous (fun v : E => (1 : ℝ) * max 0 (1 - ‖v - c‖ / ρ)) := by
          fun_prop
        exact hec.add ((hscalar.comp_continuousOn hec).smul hpp)
      have h₁ : ContinuousOn (fun q : B × W => (e.symm (push c (p q.2) ρ 1 (e q.1)), q.2))
          (e.source ×ˢ univ) :=
        ContinuousOn.prodMk (e.continuousOn_symm.comp hpcont
          fun q hq => hmaps _ (e.map_source hq.1)) continuousOn_snd
      have h₂ : e.source ×ˢ univ ∈ 𝓝 (b,y) :=
        (e.open_source.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩
      exact (h₁.congr fun q hq => hG₁ hq.1 q.2).continuousAt h₂
    · have hb' : b ∉ e.symm '' closedBall c ρ := fun ⟨v,hv,hvb⟩ =>
        hb (hvb ▸ e.map_target (hρN hv))
      refine continuousAt_id.congr ?_
      filter_upwards [(hK.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hb',mem_univ y⟩] with q hq
      exact (hG₂ hq.1 q.2).symm
  have hGi : Injective G := by
    rintro ⟨b,y⟩ ⟨b',y'⟩ h
    obtain rfl : y = y' := congrArg Prod.snd h
    by_cases hb : b ∈ e.source <;> by_cases hb' : b' ∈ e.source
    · rw [hG₁ hb, hG₁ hb'] at h
      have h' := (hbij y).1 (e.symm.injOn (hmaps y (e.map_source hb)) (hmaps y (e.map_source hb'))
        (Prod.ext_iff.1 h).1)
      rw [e.injOn hb hb' h']
    · exact absurd (show b' ∈ e.source by
        have h' : (G (b,y)).1 = b' := (congrArg Prod.fst h).trans (ite_eq_right hb')
        rw [← h', hG₁ hb]
        exact e.map_target (hmaps y (e.map_source hb))) hb'
    · exact absurd (show b ∈ e.source by
        have h' : (G (b',y)).1 = b := (congrArg Prod.fst h).symm.trans (ite_eq_right hb)
        rw [← h', hG₁ hb']
        exact e.map_target (hmaps y (e.map_source hb'))) hb
    · have h' : (G (b,y)).1 = (G (b',y)).1 := congrArg Prod.fst h
      rw [show (G (b,y)).1 = b from ite_eq_right hb,
        show (G (b',y)).1 = b' from ite_eq_right hb'] at h'
      rw [h']
  have hGs : Surjective G := by
    rintro ⟨b,y⟩
    by_cases hb : b ∈ e.source
    · obtain ⟨v,hv⟩ := (hbij y).2 (e b)
      have hvt : v ∈ e.target := by
        by_cases h : v ∈ closedBall c ρ
        · exact hρN h
        · rw [← hfix y h, hv]
          exact e.map_source hb
      refine ⟨(e.symm v,y), ?_⟩
      rw [hG₁ (e.map_target hvt), e.right_inv hvt, hv, e.left_inv hb]
    · exact ⟨(b,y), Prod.ext (ite_eq_right hb) rfl⟩
  let : CompactSpace W := isCompact_iff_compactSpace.1 hW
  let F : B × W ≃ₜ B × W :=
    hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi,hGs⟩)
  refine ⟨W, hW,hWn,F,fun _ => rfl,fun y => ?_⟩
  change (G (x,y)).1 = y
  rw [hG₁ hx,push_center]
  change e.symm (c + (e y - c)) = y
  rw [show c + (e y - c) = e y by abel, e.left_inv (hWy y)]

end TopComb.TopologicalPach
