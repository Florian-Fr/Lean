module

public import TopComb.MW.Main.LMLTubePatch
public import TopComb.MW.LML.CoreSimplexCut

@[expose] public section

/-!
# Two genuine normal charts with angular and time overlap at the rim

Each closed base hemisphere is a collapsible footprint at time one. Its normal
product is defined on an enlarged portion of the continued annulus. A uniform
relative thickening includes angular and time directions around the footprint.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k nr d ni : ℕ} {D : SurgeryData d ni nr k} {J : (V (k+1)) × ℝ → V nr}

/-- The image of a chosen angular set at the distinguished time one. -/
def rimFootprint (J : (V (k+1)) × ℝ → V nr) (H : Set (V (k+1))) : Set (V nr) :=
  (fun x => J (x,1)) '' H

/-- Over any angular ball, one actual-rank normal product contains an open
neighborhood of its rim footprint. Its transverse zero is the prescribed
annulus point, and its only intersections with the entire annulus are zeros. -/
theorem exists_continuedBallPatch (D : SurgeryData d ni nr k) (hJ : IsPiecewiseAffineOn J (continuedBase k))
    (hi : InjOn J (continuedBase k)) (hm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1)) (hk : 0 < k)
    (hd : 2*k+3 ≤ ni+nr-d) {H : Set (V (k+1))} (hH : IsPLBallE k H) (hs : H ⊆ CubeBd (k+1)) :
    Nonempty (NormalBallPatch k (D.q'-1) (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1)) := by
  have eq : k+1+(D.q'-1) = ni+nr-d := by dsimp [SurgeryData.q']; omega
  have pin (x) (hx : x ∈ H) : (x,(1:ℝ)) ∈ continuedBase k := ⟨hs hx,by norm_num⟩
  let f (x : V (k+1)) := J (x,1)
  have fp : TauCeti.IsPLOn f H := hJ.isPLOn.comp ((isPLOn_id _).prodMk
    (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (1:ℝ)) _)) pin
  have fi : InjOn f H := by
    intro x hx y hy he
    exact congrArg Prod.fst (hi (pin x hx) (pin y hy) he)
  have X := hH.of_plEquiv (PLEquiv.ofInjOn hH.isCompactPolyhedron' fp fi)
  have L := (isPLManifold_continuedBase k).of_plEquiv (PLEquiv.ofInjOn (continuedBase_poly k) hJ.isPLOn hi)
  apply exists_normalBallPatch (by dsimp [SurgeryData.q']; omega) (eq ▸ D.M_mfd) L
    (fun _ ⟨z,hz,he⟩ => he ▸ (hm hz).1) (PairCollar.exists_collapses_of_isPLBall X)
    (fun _ ⟨v,hv,he⟩ => ⟨(v,1),pin _ hv,he⟩)
  · rintro _ ⟨v,hv,rfl⟩
    rw [eq]
    exact D.isPLInteriorPoint_of_mem_openSlice (hm (pin _ hv))
  · rintro _ ⟨v,hv,rfl⟩
    exact isPLInteriorPoint_continuedImage hJ hi (hs hv) (by norm_num)
  · exact isOpen_ball
  · rintro _ ⟨v,hv,rfl⟩
    exact (hm (pin _ hv)).2

/-- A product on the physical slice pulls back to the original angular parameter and
time without any change along the zero section. -/
theorem NormalBallPatch.exists_parametrized {p : ℕ} {X M : Set (V nr)}
    (P : NormalBallPatch k p X (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    let U := continuedBase k ∩ J ⁻¹' P.base
    ∃ f : (((V (k+1)) × ℝ) × (V p)) → V nr,
      IsPiecewiseAffineOn f (U ×ˢ Cube p) ∧ InjOn f (U ×ˢ Cube p) ∧ MapsTo f (U ×ˢ Cube p) M ∧
      (∀ z ∈ U, f (z,0) = J z) ∧
      ∀ z ∈ U, ∀ w ∈ Cube p, f (z,w) ∈ J '' continuedBase k ↔ w = 0 := by
  let U := continuedBase k ∩ J ⁻¹' P.base
  have hU : IsCompactPolyhedron U := (continuedBase_poly k).inter_preimage hJ.isPLOn P.proper.1.2.1.isCompactPolyhedron'
  let a (u : ((V (k+1)) × ℝ) × (V p)) := (J u.1,u.2)
  obtain ⟨g,hg,he⟩ := P.chart.exists_isPLOn_toFun
  have hm : MapsTo a (U ×ˢ Cube p) (P.base ×ˢ Cube p) := fun _ h => ⟨h.1.2,h.2⟩
  have hp := hg.comp ((hJ.isPLOn.mono (show U ⊆ _ from inter_subset_left)).prodMap (isPLOn_id (Cube p))) hm
  have inj : InjOn a (U ×ˢ Cube p) := by
    intro x hx y hy eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (J x.1,x.2) = (J y.1,y.2) from eq)
    exact Prod.ext (hi hx.1.1 hy.1.1 e₁) e₂
  refine ⟨g ∘ a,hp.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (hU.isCompact.prod (isCompact_closedBall _ _)),?_,?_,?_,?_⟩
  · intro x hx y hy eq
    exact inj hx hy (congrArg Subtype.val (P.chart.toHomeomorph.injective (Subtype.ext
      (((he ⟨a x,hm hx⟩).symm.trans eq).trans (he ⟨a y,hm hy⟩)))))
  · intro x hx
    change g (a x) ∈ M
    rw [he ⟨a x,hm hx⟩]
    exact P.ambient_sub (P.chart.toHomeomorph _).2
  · intro z hz
    exact (he ⟨(J z,0),hz.2,mem_closedBall_self zero_le_one⟩).trans (P.zero ⟨J z,hz.2⟩)
  · intro z hz w hw
    change g (J z,w) ∈ _ ↔ _
    rw [he ⟨(J z,w),hz.2,hw⟩]
    exact P.trace ⟨(J z,w),hz.2,hw⟩

/-- Uniform angular and time margin, measured in the product norm. The domain
contains the relative closed thickening of the entire prescribed rim footprint. -/
theorem NormalBallPatch.exists_rim_margin {p : ℕ} {H : Set (V (k+1))} {M : Set (V nr)}
    (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hH : IsCompact H) (hs : H ⊆ CubeBd (k+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ continuedBase k,
      z ∈ cthickening δ (H ×ˢ ({1}:Set ℝ)) → J z ∈ P.base := by
  let U := (continuedBase k)ᶜ ∪ J ⁻¹' P.base
  have open_around : H ×ˢ ({1}:Set ℝ) ⊆ interior U := by
    rintro ⟨x,t⟩ ⟨hx,rfl : t=1⟩
    have hp : (x,(1:ℝ)) ∈ continuedBase k := ⟨hs hx,by norm_num⟩
    have hb := (P.around (J (x,1)) ⟨x,hx,rfl⟩).2
    have hpre : J ⁻¹' P.base ∈ 𝓝[continuedBase k] (x,1) :=
      ((tendsto_nhdsWithin_iff.2 ⟨hJ.continuousOn _ hp,Filter.mem_of_superset self_mem_nhdsWithin
        (fun y hy => mem_image_of_mem J hy)⟩) : Tendsto J _ (𝓝[J '' continuedBase k] (J (x,1)))) hb
    obtain ⟨W,hW,hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
    apply mem_interior_iff_mem_nhds.2 (mem_of_superset hW fun z hz => ?_)
    by_cases h : z ∈ continuedBase k
    · exact Or.inr (hWsub ⟨hz,h⟩)
    · exact Or.inl h
  obtain ⟨δ,hδ,sub⟩ := (hH.prod isCompact_singleton).exists_cthickening_subset_open isOpen_interior open_around
  exact ⟨δ,hδ,fun z hz hz' => (interior_subset (sub hz')).resolve_left (not_not_intro hz)⟩

/-- The two original-rank products on the chosen angular balls have a common
positive angular and time margin. Both margin statements use the same
continued annulus, including points lying across their common boundary. -/
theorem RibbonBaseCut.exists_normal_patches (B : RibbonBaseCut k)
    (D : SurgeryData d ni nr k) (hJ : IsPiecewiseAffineOn J (continuedBase k))
    (hi : InjOn J (continuedBase k)) (hm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1))
    (hk : 0 < k) (hd : 2*k+3 ≤ ni+nr-d) :
    ∃ (P : NormalBallPatch k (D.q'-1) (rimFootprint J B.main) (J '' continuedBase k) (D.M ∩ ball 0 1))
      (Q : NormalBallPatch k (D.q'-1) (rimFootprint J B.cap) (J '' continuedBase k) (D.M ∩ ball 0 1))
      (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      (∀ z ∈ continuedBase k, z ∈ cthickening δ (B.main ×ˢ ({1}:Set ℝ)) → J z ∈ P.base) ∧
      (∀ z ∈ continuedBase k, z ∈ cthickening δ (B.cap ×ˢ ({1}:Set ℝ)) → J z ∈ Q.base) := by
  obtain ⟨P⟩ := exists_continuedBallPatch D hJ hi hm hk hd B.main_ball B.main_sub
  obtain ⟨Q⟩ := exists_continuedBallPatch D hJ hi hm hk hd B.cap_ball B.cap_sub
  obtain ⟨a,ha,ha'⟩ := P.exists_rim_margin hJ B.main_ball.isCompactPolyhedron'.isCompact B.main_sub
  obtain ⟨b,hb,hb'⟩ := Q.exists_rim_margin hJ B.cap_ball.isCompactPolyhedron'.isCompact B.cap_sub
  let δ := min (min a b) (1/2)
  have haδ : δ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hbδ : δ ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨P,Q,δ,lt_min (lt_min ha hb) (by norm_num),(min_le_right _ _).trans_lt (by norm_num),
    fun _ hz ht => ha' _ hz (cthickening_mono haδ _ ht),fun _ hz ht => hb' _ hz (cthickening_mono hbδ _ ht)⟩

end TopComb.MW.LinearFrame.LML
