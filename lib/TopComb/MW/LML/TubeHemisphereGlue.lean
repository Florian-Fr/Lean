module

public import TopComb.MW.LML.TubeShortLocal
public import TopComb.MW.LML.TubeContinuation
public import TopComb.MW.LML.RibbonBaseCut

@[expose] public section

/-!
# Gluing normal products along the actual equatorial germ

The angular variable and the annulus time form the base of each normal chart.
An injective change of coordinates may move both variables away from the zero
section. Agreement of the charts near the equator suffices to sew an embedded
product of positive uniform width along the entire marked terminal sphere.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Coordinates used by the physical normal patches. -/
abbrev NormalParameter (k p : ℕ) := ((V (k+1)) × ℝ) × V p

/-- An embedded normal map on part of the parameter space, with its actual prescribed zero section. -/
structure IsNormalMapOn {k p n : ℕ} (J : (V (k+1)) × ℝ → V n) (M : Set (V n))
    (f : NormalParameter k p → V n) (U : Set (NormalParameter k p)) : Prop where
  pl : TauCeti.IsPLOn f U
  inj : InjOn f U
  maps : MapsTo f U M
  zero : ∀ z, z.2 ≤ 1 → (z,0) ∈ U → f (z,0) = J z

variable {k p n : ℕ} {J : (V (k+1)) × ℝ → V n} {M : Set (V n)}
  {f g : NormalParameter k p → V n} {U W : Set (NormalParameter k p)}

theorem IsNormalMapOn.mono (h : IsNormalMapOn J M f U) (s : W ⊆ U) : IsNormalMapOn J M f W :=
  ⟨h.pl.mono s,h.inj.mono s,h.maps.mono_left s,fun z ht hz => h.zero z ht (s hz)⟩

theorem IsNormalMapOn.congr (h : IsNormalMapOn J M f U) (e : EqOn g f U) : IsNormalMapOn J M g U :=
  ⟨h.pl.congr e,fun _ hx _ hy eq => h.inj hx hy ((e hx).symm.trans (eq.trans (e hy))),
    fun _ hx => e hx ▸ h.maps hx,fun z ht hz => (e hz).trans (h.zero z ht hz)⟩

/-- Reparametrize one product, retaining its prescribed zero section. -/
theorem IsNormalMapOn.comp (h : IsNormalMapOn J M f U) {a : NormalParameter k p → NormalParameter k p}
    (pl : TauCeti.IsPLOn a W) (inj : InjOn a W) (maps : MapsTo a W U) (zero : ∀ z, z.2 ≤ 1 → (z,0) ∈ W → a (z,0) = (z,0)) :
    IsNormalMapOn J M (f ∘ a) W := by
  refine ⟨h.pl.comp pl maps,h.inj.comp inj maps,h.maps.comp maps,fun z ht hz => ?_⟩
  change f (a (z,0)) = J z
  rw [zero z ht hz]
  exact h.zero _ ht (zero z ht hz ▸ maps hz)

private def packShort (k p : ℕ) (r : ℝ) : AnnulusPoint k p →L[ℝ] NormalParameter k p :=
  ((ContinuousLinearMap.id ℝ ((V (k+1)) × ℝ)).prodMap (r • ContinuousLinearMap.id ℝ (V p))).comp
    (ContinuousLinearEquiv.prodAssoc ℝ (V (k+1)) ℝ (V p)).symm.toContinuousLinearMap

private theorem packShort_injective {r : ℝ} (hr : 0 < r) : Function.Injective (packShort k p r) := by
  rintro ⟨x,t,w⟩ ⟨y,s,v⟩ e
  change ((x,t),r • w) = ((y,s),r • v) at e
  obtain ⟨z,wv⟩ := Prod.mk.inj e
  exact Prod.ext (Prod.mk.inj z).1 (Prod.ext (Prod.mk.inj z).2 (smul_right_injective _ hr.ne' wv))

/-- A normal embedding germ around every point of the compact marked sphere has
one embedded short product for the original annulus. Width and injectivity are
proved after shrinking in both the time and transverse directions. -/
theorem nonempty_extendedTube_of_normalGerms {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    {A J : (V (k+1)) × ℝ → V nr} (Jpl : IsPiecewiseAffineOn J (continuedBase k))
    (Jinj : InjOn J (continuedBase k)) (left : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    {F : NormalParameter k (D.q'-1) → V nr}
    (localMaps : ∀ x ∈ CubeBd (k+1), ∃ U ∈ 𝓝[continuedBase k ×ˢ Cube (D.q'-1)] ((x,1),0),
      IsNormalMapOn J (D.M ∩ ball 0 1) F U) : Nonempty (ExtendedTube D A) := by
  let p := D.q'-1
  let S := continuedBase k ×ˢ Cube p
  have data (x : CubeBd (k+1)) : ∃ O : Set (NormalParameter k p), IsOpen O ∧ ((x.val,1),0) ∈ O ∧
      IsNormalMapOn J (D.M ∩ ball 0 1) F (O ∩ S) := by
    obtain ⟨U,hU,hf⟩ := localMaps x.val x.2
    obtain ⟨O,ho,hx,hsub⟩ := mem_nhdsWithin.1 hU
    exact ⟨O,ho,hx,hf.mono hsub⟩
  choose O hO hcore hreg using data
  let Ω := ⋃ x : CubeBd (k+1), O x
  let K := (CubeBd (k+1) ×ˢ ({1}:Set ℝ)) ×ˢ ({0}:Set (V p))
  have hK : IsCompact K := ((isCompact_sphere _ _).prod isCompact_singleton).prod isCompact_singleton
  obtain ⟨r,hr,hrO⟩ := hK.exists_cthickening_subset_open (isOpen_iUnion hO : IsOpen Ω) (by
    rintro ⟨⟨x,t⟩,w⟩ ⟨⟨hx,rfl : t=1⟩,rfl : w=0⟩
    exact mem_iUnion.2 ⟨⟨x,hx⟩,hcore _⟩)
  let ρ := min r 1
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r := min_le_left _ _
  let T := shortStrip k p ρ
  let a := packShort k p ρ
  have am : MapsTo a T (Ω ∩ S) := by
    rintro ⟨x,t,w⟩ ⟨hx,ht,hw⟩
    have hn : ‖ρ • w‖ ≤ ρ := by
      rw [norm_smul,Real.norm_of_nonneg hρ.le]
      simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hρ.le
    refine ⟨hrO (mem_cthickening_of_dist_le _ ((x,1),0) _ K ⟨⟨hx,rfl⟩,rfl⟩ ?_),
      ⟨hx,by change 0 ≤ t; linarith [ht.1],by change t ≤ 2; linarith [ht.2]⟩,
      mem_closedBall_zero_iff.2 (hn.trans hρ1)⟩
    change dist ((x,t),ρ • w) ((x,1),0) ≤ r
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,dist_zero_right,max_le_iff]
    exact ⟨⟨hr.le,abs_le.2 ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,hn.trans hρr⟩
  have pl : TauCeti.IsPLOn F (Ω ∩ S) := by
    apply isPLOn_of_locally
    rintro z ⟨hz,_⟩
    obtain ⟨x,hx⟩ := mem_iUnion.1 hz
    exact ⟨O x,hO x,hx,(hreg x).pl.mono fun _ h => ⟨h.2,h.1.2⟩⟩
  have sub : CubeBd (k+1) ×ˢ Icc (0:ℝ) 1 ⊆ continuedBase k :=
    Set.prod_mono_right (Icc_subset_Icc le_rfl (by norm_num))
  apply nonempty_extendedTube_of_locallyInjectiveStrip D ((Jpl.mono sub).congr left.symm)
    (fun _ hz _ hw e => Jinj (sub hz) (sub hw) ((left hz).trans (e.trans (left hw).symm))) hu hq hρ hρ1
    (B:=F ∘ a)
  · apply (pl.comp (isPLOn_continuousAffineMap a.toContinuousAffineMap T) am).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    exact (isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.1 (am hz).1
    exact (hreg x).maps ⟨hx,(am hz).2⟩
  · intro x hx t ht
    have hm := am (show (x,t,0) ∈ T from ⟨hx,⟨ht.1,by linarith [ht.2]⟩,mem_closedBall_self zero_le_one⟩)
    change ((x,t),ρ • (0:V p)) ∈ Ω ∩ S at hm
    rw [smul_zero] at hm
    obtain ⟨i,hi⟩ := mem_iUnion.1 hm.1
    change F ((x,t),ρ • (0:V p)) = A (x,t)
    rw [smul_zero]
    exact ((hreg i).zero _ ht.2 ⟨hi,hm.2⟩).trans (left ⟨hx,by linarith [ht.1],ht.2⟩)
  · intro x hx
    let i : CubeBd (k+1) := ⟨x,hx⟩
    have he : a (x,1,0) ∈ O i := by
      change ((x,1),ρ • (0:V p)) ∈ _
      rw [smul_zero]
      exact hcore i
    refine ⟨(a ⁻¹' O i) ∩ T,inter_mem (mem_nhdsWithin_of_mem_nhds (((hO i).preimage a.continuous).mem_nhds he))
      self_mem_nhdsWithin,(hreg i).inj.comp (packShort_injective hρ).injOn fun _ h => ⟨h.1,(am h.2).2⟩⟩

/-- Normal parameters on one angular hemisphere with a relative neighborhood
across its closed boundary and across the original seam time. -/
structure HemisphereNormalMap {k p n : ℕ} (H : Set (V (k+1))) (J : (V (k+1)) × ℝ → V n) (M : Set (V n)) where
  domain : Set (NormalParameter k p)
  map : NormalParameter k p → V n
  normal : IsNormalMapOn J M map domain
  around : ∀ x ∈ H, domain ∈ 𝓝[continuedBase k ×ˢ Cube p] ((x,1),0)

/-- Two hemisphere embeddings agreeing as germs at their common equator sew to
the actual terminal tube, including its exact intersection with the given annulus. -/
theorem RibbonBaseCut.extendedTube_of_matchingGerms {d ni nr k : ℕ} (B : RibbonBaseCut k) (D : SurgeryData d ni nr k)
    {A J : (V (k+1)) × ℝ → V nr} (Jpl : IsPiecewiseAffineOn J (continuedBase k))
    (Jinj : InjOn J (continuedBase k)) (left : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    (P : HemisphereNormalMap (p:=D.q'-1) B.main J (D.M ∩ ball 0 1))
    (Q : HemisphereNormalMap (p:=D.q'-1) B.cap J (D.M ∩ ball 0 1))
    (equal : ∀ x ∈ B.main ∩ B.cap, P.map =ᶠ[𝓝[continuedBase k ×ˢ Cube (D.q'-1)] ((x,1),0)] Q.map) :
    Nonempty (ExtendedTube D A) := by
  classical
  let S := continuedBase k ×ˢ Cube (D.q'-1)
  let F (z : NormalParameter k (D.q'-1)) := if z.1.1 ∈ B.main then P.map z else Q.map z
  apply nonempty_extendedTube_of_normalGerms D Jpl Jinj left hu hq (F:=F)
  intro x hx
  have exists_local {f U} (reg : IsNormalMapOn J (D.M ∩ ball 0 1) f U) (hU : U ∈ 𝓝[S] ((x,1),0))
      (e : F =ᶠ[𝓝[S] ((x,1),0)] f) : ∃ T ∈ 𝓝[S] ((x,1),0), IsNormalMapOn J (D.M ∩ ball 0 1) F T :=
    ⟨U ∩ {z | F z = f z},inter_mem hU e,(reg.mono inter_subset_left).congr (fun _ h => h.2)⟩
  have angle : Continuous (fun z : NormalParameter k (D.q'-1) => z.1.1) := continuous_fst.comp continuous_fst
  by_cases hm : x ∈ B.main
  · apply exists_local P.normal (P.around x hm)
    by_cases hc : x ∈ B.cap
    · filter_upwards [equal x ⟨hm,hc⟩] with z hz
      simp [F,← hz]
    · have openOutside := B.cap_ball.isCompactPolyhedron'.isCompact.isClosed.isOpen_compl.preimage angle
      filter_upwards [mem_nhdsWithin_of_mem_nhds (openOutside.mem_nhds (show ((x,1),0) ∈ _ from hc)),
        self_mem_nhdsWithin] with z hz hS
      have hcover := B.cover.ge hS.1.1
      simp [F,hcover.resolve_right hz]
  · apply exists_local Q.normal (Q.around x ((B.cover.ge hx).resolve_left hm))
    have openOutside := B.main_ball.isCompactPolyhedron'.isCompact.isClosed.isOpen_compl.preimage angle
    filter_upwards [mem_nhdsWithin_of_mem_nhds (openOutside.mem_nhds (show ((x,1),0) ∈ _ from hm))] with z hz
    simp [F,show z.1.1 ∉ B.main from hz]

end TopComb.MW.LinearFrame.LML
