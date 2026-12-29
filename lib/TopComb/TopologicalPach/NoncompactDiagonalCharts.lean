module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TopComb.TopologicalPach.DiagonalGeneralDegree
public import TopComb.HyperplaneCut.ThomClass
public import TopComb.TransformationGroups.KnotSpacePush

/-!
# Diagonal local product charts without compactness

The chart-supported point pushes are proper even in a noncompact
manifold, since they fix the complement of a compact set. This gives
continuity of their joint inverse without compactness of the ambient
manifold.
-/

@[expose] public section

noncomputable section
open Set Function Topology Metric TauCeti CategoryTheory MonoidalCategory Limits Module AlgebraicTopology
open TopComb.HyperplaneCut TopComb.ConePair TopComb.BorelDimension

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {B E : Type} [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]

include E in
/-- A compact parameter neighbourhood of a point and a family of homeomorphisms,
coded by a homeomorphism over that neighbourhood, moving the point to the parameter. -/
theorem exists_local_point_push_family_noncompact (x : B) :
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
  let : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace E B
  have hKc : IsCompact (e.symm '' closedBall c ρ) :=
    (isCompact_closedBall c ρ).image_of_continuousOn (e.continuousOn_symm.mono hρN)
  have hproper : IsProperMap G := isProperMap_iff_isCompact_preimage.2
    ⟨hGc, fun {C} hC => by
      refine (hC.union (hKc.prod (isCompact_univ : IsCompact (univ : Set W)))).of_isClosed_subset
        (hC.isClosed.preimage hGc) ?_
      rintro ⟨b,y⟩ hy
      by_cases hb : b ∈ e.symm '' closedBall c ρ
      · exact Or.inr ⟨hb,mem_univ y⟩
      · exact Or.inl (show (b,y) ∈ C from hG₂ hb y ▸ hy)⟩
  let F : B × W ≃ₜ B × W :=
    (Equiv.ofBijective G ⟨hGi,hGs⟩).toHomeomorphOfContinuousClosed hGc hproper.isClosedMap
  refine ⟨W, hW,hWn,F,fun _ => rfl,fun y => ?_⟩
  change (G (x,y)).1 = y
  rw [hG₁ hx,push_center]
  change e.symm (c + (e y - c)) = y
  rw [show c + (e y - c) = e y by abel, e.left_inv (hWy y)]

variable [ConnectedSpace B]

/-- Restrict a parameterized point push to a subset of its parameter neighbourhood, and
identify the reference point of the fibre using a homeomorphism of the manifold. -/
def chartOfPointPushNoncompact {x₀ x : B} {W T : Set B} (hTW : T ⊆ W) (h : B ≃ₜ B) (hh : h x₀ = x)
    (F : B × W ≃ₜ B × W) (hF : ∀ p, (F p).2 = p.2) (hFx : ∀ y : W, (F (x,y)).1 = y) :
    PairChart (F := TopCat.of B) ({x₀}ᶜ : Set (TopCat.of B))
      (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
      (diagonalComplement (TopCat.of B)) T := by
  let toW : C(T,W) := ContinuousMap.inclusion hTW
  have hFs (p : B × W) : (F.symm p).2 = p.2 := by rw [← hF (F.symm p), F.apply_symm_apply]
  let e : T × B ≃ₜ ↥(Prod.fst ⁻¹' T : Set (B × B)) :=
    { toFun := fun p => ⟨((p.1 : B),(F (h p.2,toW p.1)).1),p.1.2⟩
      invFun := fun q => let y : T := ⟨q.1.1,q.2⟩
        (y,h.symm (F.symm (q.1.2,toW y)).1)
      left_inv := by
        rintro ⟨y,z⟩
        have hz : ((F (h z,toW y)).1,toW y) = F (h z,toW y) :=
          Prod.ext rfl (hF (h z,toW y)).symm
        change (y,h.symm (F.symm ((F (h z,toW y)).1,toW y)).1) = (y,z)
        rw [hz,F.symm_apply_apply,h.symm_apply_apply]
      right_inv := by
        intro q
        let y : T := ⟨q.1.1,q.2⟩
        have hz : ((F.symm (q.1.2,toW y)).1,toW y) = F.symm (q.1.2,toW y) :=
          Prod.ext rfl (hFs (q.1.2,toW y)).symm
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (F (h (h.symm (F.symm (q.1.2,toW y)).1),toW y)).1 = q.1.2
          rw [h.apply_symm_apply,hz,F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact
    { base := TopCat.of T
      total := e
      baseHomeo := Homeomorph.refl _
      mem_iff := by
        rintro ⟨y,z⟩
        change (y : B) ≠ (F (h z,toW y)).1 ↔ z ∈ ({x₀}ᶜ : Set B)
        rw [mem_compl_iff,mem_singleton_iff]
        constructor
        · intro hne hzx
          apply hne
          rw [hzx,hh,hFx]
          rfl
        · intro hne heq
          apply hne
          apply h.injective
          have hp : F (h z,toW y) = F (x,toW y) := by
            apply Prod.ext
            · rw [hFx]
              exact heq.symm
            · exact (hF (h z,toW y)).trans (hF (x,toW y)).symm
          exact (congrArg Prod.fst (F.injective hp)).trans hh.symm
      proj := fun _ => rfl }

include E in
/-- The punctured manifold pair over the first projection of its square is locally a product. -/
theorem diagonal_isLocalProduct_noncompact (x₀ : B) :
    ∃ V : B → Set B, IsLocalProduct
      (F := TopCat.of B) ({x₀}ᶜ : Set (TopCat.of B))
      (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
      (diagonalComplement (TopCat.of B)) V := by
  classical
  choose W hW hWn F hF hFx using
    (fun x : B => exists_local_point_push_family_noncompact (E := E) x)
  have hhom (x : B) : ∃ h : B ≃ₜ B, h x₀ = x := by
    refine (isPreconnected_univ : IsPreconnected (univ : Set B)).induction₂
      (fun a b => ∃ h : B ≃ₜ B, h a = b) ?_ ?_ ?_ (mem_univ x₀) (mem_univ x)
    · intro a _
      filter_upwards [nhdsWithin_le_nhds (hWn a)] with b hb
      let y : W a := ⟨b,hb⟩
      let H := F a
      have hs (q : B × W a) : (H.symm q).2 = q.2 := by
        rw [← hF a (H.symm q), H.apply_symm_apply]
      let h : B ≃ₜ B :=
        { toFun := fun c => (H (c,y)).1
          invFun := fun c => (H.symm (c,y)).1
          left_inv := fun c => by
            have hh : ((H (c,y)).1,y) = H (c,y) := Prod.ext rfl (hF a (c,y)).symm
            change (H.symm ((H (c,y)).1,y)).1 = c
            rw [hh,H.symm_apply_apply]
          right_inv := fun c => by
            have hh : ((H.symm (c,y)).1,y) = H.symm (c,y) := Prod.ext rfl (hs (c,y)).symm
            change (H ((H.symm (c,y)).1,y)).1 = c
            rw [hh,H.apply_symm_apply]
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact ⟨h,hFx a y⟩
    · rintro a b c - - - ⟨h,hh⟩ ⟨j,hj⟩
      exact ⟨h.trans j, by rw [Homeomorph.trans_apply,hh,hj]⟩
    · rintro a b - - ⟨h,hh⟩
      exact ⟨h.symm,h.symm_apply_eq.2 hh.symm⟩
  refine ⟨fun x => interior (W x), ⟨fun _ => isOpen_interior, ?_, ?_⟩⟩
  · exact eq_univ_of_forall fun y => mem_iUnion.2 ⟨y,mem_interior_iff_mem_nhds.2 (hWn y)⟩
  · intro x T _ hTV
    obtain ⟨h,hh⟩ := hhom x
    exact ⟨chartOfPointPushNoncompact (hTV.trans interior_subset) h hh (F x) (hF x) (hFx x)⟩


end TopComb.TopologicalPach
