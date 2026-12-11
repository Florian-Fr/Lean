module

public import TopComb.MW.LML.TubeHemisphereGlueFilling
public import TopComb.MW.LML.TubeHemisphereGlueShift

@[expose] public section

/-! # Domains of the original two normal charts after shifting their angular cut -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {J : (V (k+1)) × ℝ → V n} {M : Set (V n)} {t s : ℝ}

/-- An angular margin in the original cap supplies a parameter-domain neighborhood
at every point in a displaced cap, including the added angular strip. -/
theorem angularRibbonCut_shiftedCap_around (ht : t ∈ Ioo (-1) 1) (hs : s ∈ Ioo (-1) 1) (ts : t ≤ s)
    {δ : ℝ} (small : s-t < δ) {U : Set ((V (k+1)) × ℝ)}
    (margin : cthickening δ ((angularRibbonCut k ht).cap ×ˢ ({1}:Set ℝ)) ∩ continuedBase k ⊆ U)
    {x : V (k+1)} (hx : x ∈ (angularRibbonCut k hs).cap) :
    U ×ˢ Cube p ∈ 𝓝[hemisphereParameters (angularRibbonCut k hs).cap p] ((x,1),0) := by
  obtain ⟨y,hy,hd⟩ := angularRibbonCut_cap_displacement ht hs ts hx
  have hnear : ∃ z ∈ (angularRibbonCut k ht).cap ×ˢ ({1}:Set ℝ), dist (x,1) z ≤ s-t :=
    ⟨(y,1),⟨hy,rfl⟩,by simpa [Prod.dist_eq] using hd⟩
  have z := relative_margin_after_shift small hnear margin
  rw [cthickening_singleton _ (sub_nonneg.2 small.le)] at z
  have v : U ∈ 𝓝[continuedBase k] (x,1) := mem_of_superset (inter_mem
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (sub_pos.2 small))) self_mem_nhdsWithin) z
  exact nhdsWithin_prod (nhdsWithin_mono _ (Set.prod_mono_left (t:=Icc (0:ℝ) 2) (angularRibbonCut k hs).cap_sub) v) self_mem_nhdsWithin

/-- Both original coordinate domains are relatively open at the central section
of each sufficiently small shifted hemisphere. -/
theorem eventually_shiftedPatchDomains (ht : t ∈ Ioo (-1) 1)
    (P : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).main) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).cap) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ h : t+ε ∈ Ioo (-1) 1,
      (∀ x ∈ (angularRibbonCut k h).main, P.paramBase ×ˢ Cube p ∈ 𝓝[hemisphereParameters (angularRibbonCut k h).main p] ((x,1),0)) ∧
      ∀ x ∈ (angularRibbonCut k h).cap, Q.paramBase ×ˢ Cube p ∈ 𝓝[hemisphereParameters (angularRibbonCut k h).cap p] ((x,1),0) := by
  let B := angularRibbonCut k ht
  obtain ⟨δ,hδ,wide⟩ := Q.exists_rim_margin hJ B.cap_ball.isCompactPolyhedron'.isCompact B.cap_sub
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε he
  intro h
  have ts : t ≤ t+ε := by linarith [he.1]
  refine ⟨fun x hx => ?_,fun x hx => angularRibbonCut_shiftedCap_around ht h ts (δ:=δ) (by linarith [he.2]) (U:=Q.paramBase)
    (fun z hz => ⟨hz.2,wide z hz.2 hz.1⟩) hx⟩
  have inc := angularRibbonCut_main_mono (k:=k) ht h ts
  exact nhdsWithin_mono _ (Set.prod_mono_left (t:=Cube p) (Set.prod_mono_left (t:=Icc (0:ℝ) 2) (angularRibbonCut k h).main_sub))
    ((P.hemisphereNormalMap hJ hi B.main_sub).around x (inc hx))

/-- A self-PL-equivalence of the entire closed side may leave the physical chart
away from its core. Restricting to the inverse image of the physical chart still
retains a neighborhood at every marked core point. -/
theorem ClosedHemisphereNormalMap.exists_rechart {H : Set (V (k+1))} (P : ClosedHemisphereNormalMap (p:=p) H J M)
    (a : PLEquiv (hemisphereParameters H p) (hemisphereParameters H p))
    (az : ∀ z : hemisphereParameters H p, z.val.1.2 ≤ 1 → z.val.2=0 → a.toHomeomorph z=z) :
    ∃ Q : ClosedHemisphereNormalMap (p:=p) H J M,
      (∀ z : hemisphereParameters H p, Q.map z = P.map (a.toHomeomorph z).val) ∧
      ∀ z : hemisphereParameters H p, z.val ∈ Q.domain → (a.toHomeomorph z).val ∈ P.domain := by
  let S := hemisphereParameters H p
  obtain ⟨u,up,act⟩ := a.exists_isPLOn_toFun
  have maps : MapsTo u S S := fun z hz => act ⟨z,hz⟩ ▸ (a.toHomeomorph ⟨z,hz⟩).2
  have inj : InjOn u S := fun z hz w hw eq => congrArg Subtype.val (a.toHomeomorph.injective (Subtype.ext
    ((act ⟨z,hz⟩).symm.trans (eq.trans (act ⟨w,hw⟩)))))
  have zero (b) (ht : b.2 ≤ 1) (hz : (b,(0:V p)) ∈ S) : u (b,0) = (b,0) :=
    (act ⟨_,hz⟩).trans (congrArg Subtype.val (az ⟨_,hz⟩ ht rfl))
  let W := S ∩ u ⁻¹' P.domain
  have normal : IsNormalMapOn J M (P.map ∘ u) W := P.normal.comp (up.mono inter_subset_left) (inj.mono inter_subset_left)
    (fun _ h => h.2) (fun b ht h => zero b ht h.1)
  refine ⟨⟨W,P.map ∘ u,normal,fun x hx => ?_⟩,fun z => congrArg P.map (act z),fun z hz => act z ▸ hz.2⟩
  have core : ((x,1),(0:V p)) ∈ S := ⟨⟨hx,by norm_num⟩,mem_closedBall_self zero_le_one⟩
  have cont : Tendsto u (𝓝[S] ((x,1),0)) (𝓝[S] (u ((x,1),0))) :=
    tendsto_nhdsWithin_iff.2 ⟨up.continuousOn _ core,mem_of_superset self_mem_nhdsWithin maps⟩
  rw [zero _ le_rfl core] at cont
  exact inter_mem self_mem_nhdsWithin (cont (P.around x hx))

end TopComb.MW.LinearFrame.LML
