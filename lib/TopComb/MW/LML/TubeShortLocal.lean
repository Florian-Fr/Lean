module

public import TopComb.MW.LML.TubeShort

@[expose] public section

/-!
# Uniform injectivity of a locally glued annular tube

Once the prescribed core sphere is embedded, local injectivity of a sewn
chart at the points of the core suffices. A compact neighborhood of the core
has one common positive width on which the map is globally injective. Normal
rescaling then supplies the original annulus with its full marked tube.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

variable {d ni nr k n : ℕ}
local notation "S" => (Fin (k+1) → ℝ)
local notation "V" => (Fin nr → ℝ)

private def scaleNormal (k n : ℕ) (δ : ℝ) : AnnulusPoint k n →L[ℝ] AnnulusPoint k n :=
  (ContinuousLinearMap.id ℝ (Fin (k+1) → ℝ)).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (δ • ContinuousLinearMap.id ℝ (Fin n → ℝ)))

/-- Local injectivity along the original core gives one uniformly embedded short
strip. There is no additional separation hypothesis on the images of different
arcs or simplices. -/
theorem nonempty_extendedTube_of_locallyInjectiveStrip (D : SurgeryData d ni nr k) {A : S × ℝ → V}
    (hA : IsPiecewiseAffineOn A (CubeBd (k+1) ×ˢ Icc 0 1)) (hi : InjOn A (CubeBd (k+1) ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {B : AnnulusPoint k (D.q'-1) → V}
    (hB : IsPiecewiseAffineOn B (shortStrip k (D.q'-1) ρ))
    (hBm : MapsTo B (shortStrip k (D.q'-1) ρ) (D.M ∩ ball 0 1))
    (hBc : ∀ x ∈ CubeBd (k+1), ∀ t ∈ Icc (1-ρ) 1, B (x,t,0)=A (x,t))
    (hlocal : ∀ x ∈ CubeBd (k+1), ∃ U ∈ 𝓝[shortStrip k (D.q'-1) ρ] (x,1,0), InjOn B U) :
    Nonempty (ExtendedTube D A) := by
  let n := D.q'-1
  let X := shortStrip k n ρ
  let core (x : CubeBd (k+1)) : X := ⟨(x.val,1,0),x.2,⟨by linarith,by linarith⟩,mem_closedBall_self zero_le_one⟩
  have hcore : Continuous core := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  let : CompactSpace (CubeBd (k+1)) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hs := isCompact_range hcore
  let f (p : X) := B p
  have hfi : InjOn f (range core) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    change B (x.val,1,0)=B (y.val,1,0) at he
    have ht : (1:ℝ) ∈ Icc (1-ρ) 1 := ⟨by linarith,le_rfl⟩
    rw [hBc _ x.2 _ ht,hBc _ y.2 _ ht] at he
    have h := hi (show (x.val,1) ∈ CubeBd (k+1) ×ˢ Icc (0:ℝ) 1 from ⟨x.2,zero_le_one,le_rfl⟩)
      (show (y.val,1) ∈ CubeBd (k+1) ×ˢ Icc (0:ℝ) 1 from ⟨y.2,zero_le_one,le_rfl⟩) he
    exact congrArg core (Subtype.ext (congrArg Prod.fst h))
  have hfc : Continuous f := continuousOn_iff_continuous_domRestrict.mp hB.continuousOn
  obtain ⟨W,hW,hK,hWi⟩ := hfi.exists_isOpen_superset hs (fun _ _ => hfc.continuousAt) (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨U,hU,hUi⟩ := hlocal x x.2
    refine ⟨Subtype.val ⁻¹' U,?_,fun p hp q hq' he => Subtype.ext (hUi hp hq' he)⟩
    have hmap : Tendsto (Subtype.val : X → _) (𝓝 (core x)) (𝓝[X] (core x:X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,Eventually.of_forall Subtype.prop⟩
    exact hmap hU)
  obtain ⟨O,hO,hOW⟩ := isOpen_induced_iff.1 hW
  let K := CubeBd (k+1) ×ˢ ({(1,0)} : Set (ℝ × (Fin n → ℝ)))
  have hKc : IsCompact K := (isCompact_sphere _ _).prod isCompact_singleton
  have hKO : K ⊆ O := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hy' : y=(1,0) := hy
    subst y
    change core ⟨x,hx⟩ ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hK ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨r,hr,hrO⟩ := hKc.exists_cthickening_subset_open hO hKO
  let δ := min r ρ
  have hδ : 0 < δ := lt_min hr hρ
  have hdρ : δ ≤ ρ := min_le_right _ _
  let T := shortStrip k n δ
  let u := scaleNormal k n δ
  have hm (p : AnnulusPoint k n) (hp : p ∈ T) : u p ∈ X ∧ u p ∈ O := by
    obtain ⟨hx,ht,hw⟩ := hp
    have hw' : ‖δ • p.2.2‖ ≤ δ := by
      rw [norm_smul,Real.norm_of_nonneg hδ.le]
      have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hδ.le
      linarith
    refine ⟨⟨hx,⟨by change 1-ρ ≤ p.2.1; linarith [ht.1],by change p.2.1 ≤ 1+ρ; linarith [ht.2]⟩,
      mem_closedBall_zero_iff.2 (hw'.trans (hdρ.trans hρ1))⟩,?_⟩
    apply hrO
    apply mem_cthickening_of_dist_le (u p) (p.1,1,0) r K ⟨hx,rfl⟩
    change dist (p.1,p.2.1,δ • p.2.2) (p.1,1,0) ≤ r
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,dist_zero_right,max_le_iff]
    exact ⟨hr.le,⟨abs_le.2 ⟨by linarith [ht.1,min_le_left r ρ],by linarith [ht.2,min_le_left r ρ]⟩,
      hw'.trans (min_le_left _ _)⟩⟩
  have hui : Function.Injective u := by
    rintro ⟨x,t,w⟩ ⟨y,s,v⟩ he
    obtain ⟨hx,h'⟩ := Prod.mk.inj he
    exact Prod.ext hx (Prod.ext (Prod.mk.inj h').1 (smul_right_injective _ hδ.ne' (Prod.mk.inj h').2))
  apply nonempty_extendedTube_of_shortStrip D hA hi hu hq hδ (hdρ.trans hρ1) (B:=B ∘ u)
    (hB.comp (isPiecewiseAffineOn_continuousAffineMap u.toContinuousAffineMap T) fun p hp => (hm p hp).1) ?_
    (hBm.comp fun p hp => (hm p hp).1)
  · intro x hx t ht
    change B (x,t,δ • (0 : Fin n → ℝ)) = A (x,t)
    rw [smul_zero,hBc x hx t ⟨by linarith [ht.1],ht.2⟩]
  · intro p hp q hq' he
    let v : X := ⟨u p,(hm p hp).1⟩
    let w : X := ⟨u q,(hm q hq').1⟩
    have hv : v ∈ W := hOW ▸ (hm p hp).2
    have hw : w ∈ W := hOW ▸ (hm q hq').2
    exact hui (congrArg Subtype.val (hWi hv hw he))

end TopComb.MW.LinearFrame.LML
