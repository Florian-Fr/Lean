module

public import TopComb.MW.LML.TubeHemisphereGlueCharts
public import TopComb.MW.LML.TubeHemisphereGlueWall

@[expose] public section

/-! # Passing a closed cap filling through the actual physical chart -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {H : Set (V (k+1))} {J : (V (k+1)) × ℝ → V n} {M : Set (V n)}

/-- The uniform box about an angular set. Both time and transverse radii are measured in the original coordinates. -/
def capWindow (H : Set (V (k+1))) (p : ℕ) (r : ℝ) : Set (NormalParameter k p) :=
  (H ×ˢ Icc (1-r) (1+r)) ×ˢ closedBall 0 r

theorem capWindow_around {r : ℝ} (hr : 0<r) (x : V (k+1)) : capWindow H p r ∈ 𝓝[hemisphereParameters H p] ((x,1),0) := by
  have t : Icc (1-r) (1+r) ∈ 𝓝[Icc (0:ℝ) 2] (1:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  exact nhdsWithin_prod (nhdsWithin_prod self_mem_nhdsWithin t) (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr))

/-- A genuine chart over a compact angular footprint contains a whole box in both time and transverse directions. -/
theorem NormalBallPatch.exists_capWindow (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (compact : IsCompact H) (hs : H ⊆ CubeBd (k+1)) :
    ∃ r : ℝ, 0<r ∧ ∀ s ≤ r, capWindow H p s ⊆ P.paramBase ×ˢ Cube p := by
  obtain ⟨δ,hδ,margin⟩ := P.exists_rim_margin hJ compact hs
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun s h u hz => ?_⟩
  have hs1 := h.trans (min_le_right _ _)
  have hsδ := h.trans (min_le_left _ _)
  have base : u.1 ∈ continuedBase k := ⟨hs hz.1.1,by linarith [hz.1.2.1],by linarith [hz.1.2.2]⟩
  refine ⟨⟨base,margin _ base (mem_cthickening_of_dist_le _ (u.1.1,1) _ _ ⟨hz.1.1,rfl⟩ ?_)⟩,
    closedBall_subset_closedBall hs1 hz.2⟩
  rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
  exact ⟨hδ.le,abs_le.2 ⟨by linarith [hz.1.2.1],by linarith [hz.1.2.2]⟩⟩

/-- Having conjugated the cap product, check the wall in its own coordinates.
The target side can be specified in any parametrization of the cap chart. -/
theorem WallMatchesOn.of_transition (B : RibbonBaseCut k) {f q : NormalParameter k p → V n}
    {Q S T Z side : Set (NormalParameter k p)} (qi : InjOn q Q) (tq : T ⊆ Q) (g : PLEquiv S T)
    (physical : ∀ z : S, f z = q (g.toHomeomorph z).val)
    {a : NormalParameter k p → NormalParameter k p}
    (src : ∀ z ∈ Z, z.1.1 ∈ B.main → z ∈ S)
    (wall : ∀ z (hz : z ∈ Z), ∀ h : z.1.1 ∈ B.main ∩ B.cap, (g.toHomeomorph ⟨z,src z hz h.1⟩).val = a z)
    (outside : ∀ z (hz : z ∈ Z), ∀ h : z.1.1 ∈ B.main \ B.cap, (g.toHomeomorph ⟨z,src z hz h.1⟩).val ∉ side)
    (inside : ∀ z ∈ Z, z.1.1 ∈ B.cap → a z ∈ side ∩ Q) : WallMatchesOn B f (q ∘ a) Z := by
  constructor
  · intro z hz atWall
    exact (physical ⟨z,src z hz atWall.1⟩).trans (congrArg q (wall z hz atWall))
  · intro z hz strict w hw cap eq
    let u : S := ⟨z,src z hz strict.1⟩
    have he := qi (tq (g.toHomeomorph u).2) (inside w hw cap).2 ((physical u).symm.trans eq)
    exact outside z hz strict (he ▸ (inside w hw cap).1)

/-- Incorporate a physical cap correction, defined only on its closed side,
into the relative local model. Only the inward half of the zero line is prescribed. -/
theorem RibbonBaseCut.extendedTube_of_wallFilling {d ni nr k : ℕ} (B : RibbonBaseCut k) (D : SurgeryData d ni nr k)
    {A J : (V (k+1)) × ℝ → V nr} (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (left : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1)) (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    (P : ClosedHemisphereNormalMap (p:=D.q'-1) B.main J (D.M ∩ ball 0 1))
    {q : NormalParameter k (D.q'-1) → V nr} {C W : Set (NormalParameter k (D.q'-1))}
    (Q : IsNormalMapOn J (D.M ∩ ball 0 1) q C) {a : NormalParameter k (D.q'-1) → NormalParameter k (D.q'-1)}
    (ap : TauCeti.IsPLOn a W) (ai : InjOn a W) (am : MapsTo a W C) (az : ∀ z, z.2 ≤ 1 → (z,0) ∈ W → a (z,0) = (z,0))
    (an : ∀ x ∈ B.cap, W ∈ 𝓝[hemisphereParameters B.cap (D.q'-1)] ((x,1),0))
    (seam : ∀ x ∈ B.main ∩ B.cap, ∃ U ∈ 𝓝[continuedBase k ×ˢ Cube (D.q'-1)] ((x,1),0), WallMatchesOn B P.map (q ∘ a) U) :
    Nonempty (ExtendedTube D A) :=
  B.extendedTube_of_matchingWall D hJ hi left hu hq P ⟨W,q ∘ a,Q.comp ap ai am az,an⟩ seam

end TopComb.MW.LinearFrame.LML
