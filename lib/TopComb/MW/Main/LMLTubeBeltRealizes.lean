module

public import TopComb.MW.Main.LMLTubeBeltCoordinates
public import TopComb.MW.Main.LMLTubeStableSigns

@[expose] public section

/-! # The external-coordinate coboundary germ acts on the stable sphere -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeStableWall

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p v : ℕ}

/-- Centering time and concatenating the two auxiliary factors recovers exactly
the stable wall ordering used by the compact clutching map. -/
theorem localBelt_source (u : LocalStableParam k p v) : localBeltCoordinates (source p v k) u =
    localPoint u.1.1 (auxiliary v k (u.1.2,u.2)) := by
  rw [localBeltCoordinates_apply,source_apply]
  rfl

/-- Transfer the actual coboundary identity on the unrestricted local parameters
to the neighborhood of the same angular point in the compact stable sphere. -/
theorem realizesChangeAt_of_localCoordinates {S T : Set (((V (k+1)) × ℝ) × V p)} (g : PLEquiv S T)
    (F : PLEquiv (beltSphere k (p+(v+(k+2)))) (beltSphere k (p+(v+(k+2))))) (x : CubeBd (k+1))
    (realizes : ∀ᶠ u in 𝓝[unrestrictedLocal k p v] (externalZero p v (x.val,1)), ∃ hu : u.1.1 ∈ S,
      ∃ h : localBeltCoordinates (source p v k) u ∈ beltSphere k (p+(v+(k+2))),
        (F.toHomeomorph ⟨localBeltCoordinates (source p v k) u,h⟩).val =
          localBeltCoordinates (source p v k) (((g.toHomeomorph ⟨u.1.1,hu⟩).val,u.1.2),u.2)) :
    RealizesChangeAt g F (beltZero (p+(v+(k+2))) x) := by
  let r := v+(k+2)
  let L := source p v k
  let l := localBeltCoordinates L
  let c := beltZero (p+r) x
  let unpack (y : beltSphere k (p+r)) := l.symm y.val
  have center : l (externalZero p v (x.val,1))=c.val := by simp [l,localBelt_zero,c,beltZero]
  have atCenter : unpack c = externalZero p v (x.val,1) := l.symm_apply_eq.2 center.symm
  have nearby : ∀ᶠ y : beltSphere k (p+r) in 𝓝 c, y.val ∈ beltWindow k (p+r) := by
    apply continuous_subtype_val.continuousAt
    exact (beltWindow_open _ _).mem_nhds (by simp [c,beltZero,beltWindow])
  have inDomain : ∀ᶠ y in 𝓝 c, unpack y ∈ unrestrictedLocal k p v := by
    filter_upwards [nearby] with y hy
    have angle := ((beltSphere_iff hy).1 y.2).1.1
    have eq := congrArg (fun w : BeltParam k (p+r) => w.1.1) (localBeltCoordinates_apply L (unpack y))
    change (l (l.symm y.val)).1.1=(unpack y).1.1.1.1 at eq
    rw [l.apply_symm_apply] at eq
    exact ⟨⟨⟨⟨eq ▸ angle,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩
  have tend : Tendsto unpack (𝓝 c) (𝓝[unrestrictedLocal k p v] (externalZero p v (x.val,1))) := by
    rw [← atCenter]
    exact tendsto_nhdsWithin_iff.2 ⟨(l.symm.continuous.comp continuous_subtype_val).continuousAt,inDomain⟩
  filter_upwards [tend realizes] with y hy
  let u := unpack y
  obtain ⟨hu,hm,act⟩ := hy
  let a := auxiliary v k (u.1.2,u.2)
  have back : l u = y.val := l.apply_symm_apply _
  have coords : localPoint u.1.1 a=y.val := (localBelt_source u).symm.trans back
  have phys : physicalPart p r y.val=u.1.1 := coords ▸ physicalPart_localPoint _ _
  have extra : splitR p r y.val.2=a := by rw [← coords]; exact splitR_append _ _
  change ∃ h : physicalPart p r y.val ∈ S, (F.toHomeomorph y).val = localPoint (g.toHomeomorph ⟨_,h⟩).val (splitR p r y.val.2)
  rw [phys,extra]
  refine ⟨hu,?_⟩
  have same : (⟨l u,hm⟩ : beltSphere k (p+r))=y := Subtype.ext back
  exact (congrArg (fun z => (F.toHomeomorph z).val) same.symm).trans (act.trans (localBelt_source _))

end TopComb.MW.LinearFrame.LML.TubeStableWall
