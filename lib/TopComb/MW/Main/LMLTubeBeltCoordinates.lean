module

public import TopComb.MW.Main.LMLTubeBelt
public import TopComb.MW.Main.LMLTubeCoboundary

@[expose] public section

/-!
# Normalizing both geometric stable gauges on the same cubical belt

Angular parameters stay fixed, time is centered at one, and the auxiliary
coordinate of the global graph chart is centered at one half. Both hemisphere
charts use the same ordering of the original normal and stabilizing factors.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology Filter TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

abbrev LocalStableParam (k p v : ℕ) := ((((V (k+1) × ℝ) × V p) × V v) × (V (k+1) × ℝ))
abbrev GlobalStableParam (k ni : ℕ) := (((V (k+1) × ℝ) × ℝ) × V ni)

/-- The same continuous linear reindexing of normal variables is used on both
hemispheres, so all added coordinates are unchanged by the physical transition. -/
def localBeltCoordinates {k p v s : ℕ} (L : ((V p × V v) × (V (k+1) × ℝ)) ≃L[ℝ] V s) :
    LocalStableParam k p v ≃ᴬ[ℝ] BeltParam k s :=
  let A := V (k+1) × ℝ
  let assoc := (((LinearEquiv.prodAssoc ℝ A (V p) (V v)).prodCongr (LinearEquiv.refl ℝ A)).trans
    (LinearEquiv.prodAssoc ℝ A (V p × V v) A)).trans ((LinearEquiv.refl ℝ A).prodCongr L.toLinearEquiv)
  assoc.toContinuousLinearEquiv.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ _ ((0,-1),0))

theorem localBeltCoordinates_apply {k p v s : ℕ} (L : ((V p × V v) × (V (k+1) × ℝ)) ≃L[ℝ] V s)
    (u : LocalStableParam k p v) : localBeltCoordinates L u =
    ((u.1.1.1.1,u.1.1.1.2-1),L ((u.1.1.2,u.1.2),u.2)) := by
  change ((0+u.1.1.1.1,-1+u.1.1.1.2),0+L ((u.1.1.2,u.1.2),u.2)) = _
  simp [sub_eq_add_neg,add_comm]

/-- The graph chart's radial parameter equals one half at its transverse zero. -/
def globalBeltCoordinates (k : ℕ) {ni s : ℕ} (M : (ℝ × V ni) ≃L[ℝ] V s) :
    GlobalStableParam k ni ≃ᴬ[ℝ] BeltParam k s :=
  let A := V (k+1) × ℝ
  let assoc := (LinearEquiv.prodAssoc ℝ A ℝ (V ni)).trans ((LinearEquiv.refl ℝ A).prodCongr M.toLinearEquiv)
  assoc.toContinuousLinearEquiv.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ _ ((0,-1), -M (1/2,0)))

theorem globalBeltCoordinates_apply (k : ℕ) {ni s : ℕ} (M : (ℝ × V ni) ≃L[ℝ] V s) (u : GlobalStableParam k ni) :
    globalBeltCoordinates k M u = ((u.1.1.1,u.1.1.2-1),M (u.1.2-1/2,u.2)) := by
  change ((0+u.1.1.1,-1+u.1.1.2),-M (1/2,0)+M (u.1.2,u.2)) = _
  rw [show (u.1.2-1/2,u.2) = (u.1.2,u.2) - ((1/2:ℝ),(0 : V ni)) by simp, map_sub]
  simp [sub_eq_add_neg,add_comm]

section Equivalences

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def affineImageEquiv (L : E ≃ᴬ[ℝ] F) (A : Set E) : PLEquiv A (L '' A) := PLEquiv.ofInverse L L.symm
  (isPLOn_continuousAffineMap L.toContinuousAffineMap _) (isPLOn_continuousAffineMap L.symm.toContinuousAffineMap _)
  (mapsTo_image _ _) (by rintro _ ⟨z,hz,rfl⟩; simpa using hz) (fun _ _ => L.symm_apply_apply _) (fun _ _ => L.apply_symm_apply _)

end Equivalences

variable {k p v s ni : ℕ}
def unrestrictedLocal (k p v : ℕ) : Set (LocalStableParam k p v) :=
  ((((CubeBd (k+1) ×ˢ univ) ×ˢ univ) ×ˢ univ) ×ˢ univ)

private theorem local_image_angles (L : ((V p × V v) × (V (k+1) × ℝ)) ≃L[ℝ] V s) :
    localBeltCoordinates L '' unrestrictedLocal k p v = beltAngles k s := by
  refine Subset.antisymm (fun _ ⟨u,hu,he⟩ => he ▸ ?_) (fun y hy => ?_)
  · rw [localBeltCoordinates_apply]
    exact ⟨⟨hu.1.1.1.1,mem_univ _⟩,mem_univ _⟩
  · let z := (localBeltCoordinates L).symm y
    have e : (localBeltCoordinates L) z = y := (localBeltCoordinates L).apply_symm_apply y
    rw [localBeltCoordinates_apply] at e
    exact ⟨z,⟨⟨⟨⟨(congrArg (fun t : BeltParam k s => t.1.1) e) ▸ hy.1.1,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩,
      (localBeltCoordinates L).apply_symm_apply y⟩

private theorem liftedDomain_near (D : ℝ) (hd : 0 < D) (x : V (k+1)) :
    withStabilizers v k D (continuedBase k ×ˢ Cube p) ∈ 𝓝[unrestrictedLocal k p v] ((((x,1),0),0),0) :=
  nhdsWithin_prod (nhdsWithin_prod (nhdsWithin_prod (nhdsWithin_prod self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))))
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))) (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos hd))))
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))

/-- The zero in the external stabilization, in physical coordinate order. -/
def externalZero {k : ℕ} (p v : ℕ) (z : (V (k+1)) × ℝ) : LocalStableParam k p v := (((z,0),0),0)

/-- The zero in the graph straightening product. -/
def graphZero {k : ℕ} (ni : ℕ) (z : (V (k+1)) × ℝ) : GlobalStableParam k ni := ((z,1/2),0)

theorem localBelt_zero (L : ((V p × V v) × (V (k+1) × ℝ)) ≃L[ℝ] V s) (z : (V (k+1)) × ℝ) :
    localBeltCoordinates L (externalZero p v z) = ((z.1,z.2-1),0) := by
  rw [localBeltCoordinates_apply]
  exact Prod.ext rfl (map_zero L)

theorem globalBelt_zero (M : (ℝ × V ni) ≃L[ℝ] V s) (z : (V (k+1)) × ℝ) :
    globalBeltCoordinates k M (graphZero ni z) = ((z.1,z.2-1),0) := by simp [globalBeltCoordinates_apply,graphZero]

private theorem localBelt_zero_iff (L : ((V p × V v) × (V (k+1) × ℝ)) ≃L[ℝ] V s) (u : LocalStableParam k p v) :
    (localBeltCoordinates L u).2 = 0 ↔ u = externalZero p v u.1.1.1 := by
  rw [localBeltCoordinates_apply]
  change L ((u.1.1.2,u.1.2),u.2) = 0 ↔ _
  rw [map_eq_zero_iff L L.injective]
  simp [externalZero,Prod.ext_iff]

private theorem globalBelt_zero_iff (M : (ℝ × V ni) ≃L[ℝ] V s) (u : GlobalStableParam k ni) :
    (globalBeltCoordinates k M u).2 = 0 ↔ u = graphZero ni u.1.1 := by
  rw [globalBeltCoordinates_apply]
  change M (u.1.2-1/2,u.2) = 0 ↔ _
  rw [map_eq_zero_iff M M.injective]
  simp [graphZero,Prod.ext_iff,sub_eq_zero]

variable {d nr : ℕ} {D : SurgeryData d ni nr k} {J : (V (k+1)) × ℝ → V nr} {H : Set (V (k+1))} {X : Set (V nr)}

/-- Globalize the realized stable comparison of one hemisphere, with any choice
of chart fixing its complete angular and time zero section. -/
theorem NormalBallPatch.exists_global_stable_gauge (P : NormalBallPatch k p X (J '' continuedBase k) (D.M ∩ ball 0 1))
    (G : ContinuedStableChart D J) (nearBase : ∀ x ∈ H, P.paramBase ∈ 𝓝[continuedBase k] (x,1))
    (E : PLEquiv (P.paramBase ×ˢ Cube p) P.ambient)
    (sec : ∀ z (hz : z ∈ P.paramBase), (E.toHomeomorph ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩).val = J z)
    (hb : IsPLBallE k H) (hs : H ⊆ CubeBd (k+1)) (rank : 3 ≤ s)
    (L : ((V p × V (d-nr)) × (V (k+1) × ℝ)) ≃L[ℝ] V s) (M : (ℝ × V ni) ≃L[ℝ] V s) :
    let a := externalChart (d-nr) k G.ε E
    let C := withStabilizers (d-nr) k G.ε P.ambient ∩ G.carrier
    let U := overlapDomain a C
    let c := comparison a G.chart
    ∃ F : PLEquiv (beltSphere k s) (beltSphere k s),
      (∀ z : beltCenter k s, (F.toHomeomorph ⟨z.val,beltCenter_subset k s z.2⟩).val = z.val) ∧
      ∃ K ⊆ U, (∀ x ∈ H, K ∈ 𝓝[unrestrictedLocal k p (d-nr)] (externalZero p (d-nr) (x,1))) ∧
        ∀ u : U, u.val ∈ K → ∃ h : localBeltCoordinates L u.val ∈ beltSphere k s,
          (F.toHomeomorph ⟨localBeltCoordinates L u.val,h⟩).val = globalBeltCoordinates k M (c.toHomeomorph u).val := by
  intro a C U c
  let T := overlapDomain G.chart C
  let l := localBeltCoordinates L
  let m := globalBeltCoordinates k M
  let f := (affineImageEquiv l U).symm.trans (c.trans (affineImageEquiv m T))
  have ev (u : U) : (f.toHomeomorph ⟨l u,mem_image_of_mem l u.2⟩).val = m (c.toHomeomorph u).val :=
    congrArg (fun x : U => m (c.toHomeomorph x).val) (Subtype.ext (l.symm_apply_apply u))
  have ua : U ⊆ unrestrictedLocal k p (d-nr) := fun _ h =>
    ⟨⟨⟨⟨(a.symm.image_subset _ h).1.1.1.1.1,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩
  have wa : m '' T ⊆ beltAngles k s := by
    rintro _ ⟨u,hu,rfl⟩
    rw [show m u = _ from globalBeltCoordinates_apply k M u]
    exact ⟨⟨(G.chart.symm.image_subset _ hu).1.1.1,mem_univ _⟩,mem_univ _⟩
  have asec (z) (hz : z ∈ P.paramBase) : (a.toHomeomorph ⟨externalZero p (d-nr) z,
      ⟨⟨hz,mem_closedBall_self zero_le_one⟩,mem_closedBall_self (half_pos G.ε_pos).le⟩,mem_closedBall_self zero_le_one⟩).val = ((J z,0),0) :=
    (externalChart_apply _ _ _ _ _).trans (Prod.ext (Prod.ext (sec z hz) rfl) rfl)
  have source (u : U) (eq : u.val = externalZero p (d-nr) u.val.1.1.1) :
      (c.toHomeomorph u).val = graphZero ni u.val.1.1.1 := by
    let z := u.val.1.1.1
    have hz : z ∈ P.paramBase := (a.symm.image_subset C u.2).1.1.1
    have t := comparison_realizes a G.chart u
    have b : (a.toHomeomorph ⟨u.val,a.symm.image_subset C u.2⟩).val = ((J z,0),0) :=
      (congrArg (fun v => (a.toHomeomorph v).val) (Subtype.ext eq)).trans (asec z hz)
    exact congrArg Subtype.val (G.chart.toHomeomorph.injective (Subtype.ext (t.symm.trans (b.trans (G.center _ hz.1).symm))))
  have target (u : U) (eq : (c.toHomeomorph u).val = graphZero ni (c.toHomeomorph u).val.1.1) :
      u.val = externalZero p (d-nr) u.val.1.1.1 := by
    let z := (c.toHomeomorph u).val.1.1
    have hz : z ∈ continuedBase k := (G.chart.symm.image_subset C (c.toHomeomorph u).2).1.1
    have t := comparison_realizes a G.chart u
    have b := t.trans ((congrArg (fun v => (G.chart.toHomeomorph v).val) (Subtype.ext eq)).trans (G.center z hz))
    have bb := (externalChart_apply (d-nr) k G.ε E ⟨u.val,a.symm.image_subset C u.2⟩).symm.trans b
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj bb
    obtain ⟨h₀,hv⟩ := Prod.mk.inj h₁
    have hb' : z ∈ P.paramBase := ⟨hz,P.base_eq.le ⟨h₀ ▸ (E.toHomeomorph _).2,mem_image_of_mem J hz⟩⟩
    have eu := congrArg Subtype.val (E.toHomeomorph.injective (Subtype.ext (h₀.trans (sec z hb').symm)))
    have hw : u.val.1.1.2 = 0 := Prod.mk.inj (show (u.val.1.1.1,u.val.1.1.2)=(z,0) from eu) |>.2
    exact Prod.ext (Prod.ext (Prod.ext rfl hw) hv) h₂
  have un (x) (hx : x ∈ H) : U ∈ 𝓝[unrestrictedLocal k p (d-nr)] (externalZero p (d-nr) (x,1)) := by
    have hb := nearBase x hx
    have hz : (x,(1:ℝ)) ∈ P.paramBase := mem_of_mem_nhdsWithin (s:=continuedBase k) ⟨hs hx,by norm_num⟩ hb
    let u : withStabilizers (d-nr) k G.ε (P.paramBase ×ˢ Cube p) :=
      ⟨externalZero p (d-nr) (x,1),⟨⟨hz,mem_closedBall_self zero_le_one⟩,mem_closedBall_self (half_pos G.ε_pos).le⟩,mem_closedBall_self zero_le_one⟩
    have inc : withStabilizers (d-nr) k G.ε P.ambient ⊆ stableSlice D G.ε := fun _ h =>
      ⟨⟨P.ambient_sub h.1.1,closedBall_subset_ball (half_lt_self G.ε_pos) h.1.2⟩,mem_univ _⟩
    have nc : C ∈ 𝓝[withStabilizers (d-nr) k G.ε P.ambient] ((J (x,1),0),0) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ inc (G.around _ (hs hx) 1 (by constructor <;> norm_num)))
    exact nhdsWithin_le_of_mem (liftedDomain_near G.ε G.ε_pos x) (nhdsWithin_le_of_mem
      (nhdsWithin_prod (nhdsWithin_prod (nhdsWithin_prod hb self_mem_nhdsWithin) self_mem_nhdsWithin) self_mem_nhdsWithin)
      (overlapDomain_mem_nhds a Subset.rfl u (asec _ hz ▸ nc)))
  have lsec (x : V (k+1)) : l (externalZero p (d-nr) (x,1)) = ((x,0),0) := by simp [l,localBelt_zero]
  obtain ⟨F,hF,K,ku,ks,hn,hk⟩ := exists_global_belt_gauge rank hb hs f ((image_mono ua).trans (local_image_angles L).le) wa (by
    intro x hx
    have hh := (affineImageEquiv l (unrestrictedLocal k p (d-nr))).image_mem_nhdsWithin (f:=l) (fun _ => rfl)
      ua (show externalZero p (d-nr) (x,1) ∈ unrestrictedLocal k p (d-nr) from ⟨⟨⟨⟨hs hx,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩) (un x hx)
    rwa [show l '' unrestrictedLocal k p (d-nr) = _ from local_image_angles L,lsec] at hh)
    (by
      rintro ⟨_,⟨u,hu,rfl⟩⟩
      rw [ev ⟨u,hu⟩,globalBelt_zero_iff,localBelt_zero_iff]
      exact ⟨target _,fun h => by rw [source ⟨u,hu⟩ h]; rfl⟩)
    (by
      rintro ⟨_,⟨u,hu,rfl⟩⟩ he
      have ueq := (localBelt_zero_iff L u).1 he
      exact (ev ⟨u,hu⟩).trans ((congrArg m (source _ ueq)).trans
        ((globalBelt_zero M _).trans ((congrArg l ueq).trans (localBelt_zero L _)).symm)))
  refine ⟨F,hF,l ⁻¹' K,fun _ hu => l.injective.mem_set_image.1 (ku hu),fun x hx => ?_,
    fun u h => ⟨ks h,(hk ⟨l u,mem_image_of_mem l u.2⟩ h).trans (ev u)⟩⟩
  have t : Tendsto l (𝓝[unrestrictedLocal k p (d-nr)] (externalZero p (d-nr) (x,1)))
      (𝓝[beltAngles k s] (l (externalZero p (d-nr) (x,1)))) := tendsto_nhdsWithin_iff.2
    ⟨l.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,mem_of_superset self_mem_nhdsWithin
      (fun _ h => (local_image_angles L).le (mem_image_of_mem l h))⟩
  exact t (lsec x ▸ hn x hx)

end TopComb.MW.LinearFrame.LML
