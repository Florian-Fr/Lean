module

public import TopComb.MW.LML.TubeHemisphereGlue
public import TopComb.MW.Main.LMLTubeOverlap

@[expose] public section

/-! # Sewing a filled physical overlap to the original hemisphere charts -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {H : Set (V (k+1))} {J : (V (k+1)) × ℝ → V n} {M : Set (V n)}

/-- An ambient representative of the genuine normal product in the given annular coordinates. -/
def NormalBallPatch.coordinateMap (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) : NormalParameter k p → V n :=
  (P.coordinates hJ hi).exists_isPLOn_toFun.choose

theorem NormalBallPatch.coordinateMap_apply (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) (z : P.paramBase ×ˢ Cube p) :
    P.coordinateMap hJ hi z = ((P.coordinates hJ hi).toHomeomorph z : V n) :=
  (P.coordinates hJ hi).exists_isPLOn_toFun.choose_spec.2 z

theorem NormalBallPatch.coordinateMap_normal (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    IsNormalMapOn J M (P.coordinateMap hJ hi) (P.paramBase ×ˢ Cube p) := by
  refine ⟨(P.coordinates hJ hi).exists_isPLOn_toFun.choose_spec.1,?_,?_,fun z _ hz =>
    (P.coordinateMap_apply hJ hi ⟨(z,0),hz⟩).trans (P.coordinates_zero hJ hi hz.1)⟩
  · intro z hz w hw eq
    exact congrArg Subtype.val ((P.coordinates hJ hi).toHomeomorph.injective (Subtype.ext
      ((P.coordinateMap_apply hJ hi ⟨z,hz⟩).symm.trans (eq.trans (P.coordinateMap_apply hJ hi ⟨w,hw⟩)))))
  · intro z hz
    exact P.coordinateMap_apply hJ hi ⟨z,hz⟩ ▸ P.ambient_sub ((P.coordinates hJ hi).toHomeomorph ⟨z,hz⟩).2

/-- The parameterized patch includes a neighborhood in angle, time and all normal variables. -/
def NormalBallPatch.hemisphereNormalMap (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) (hs : H ⊆ CubeBd (k+1)) :
    HemisphereNormalMap (p:=p) H J M where
  domain := P.paramBase ×ˢ Cube p
  map := P.coordinateMap hJ hi
  normal := P.coordinateMap_normal hJ hi
  around := by
    intro x hx
    have hz : (x,(1:ℝ)) ∈ continuedBase k := ⟨hs hx,by norm_num⟩
    have t : Tendsto J (𝓝[continuedBase k] (x,1)) (𝓝[J '' continuedBase k] (J (x,1))) :=
      tendsto_nhdsWithin_iff.2 ⟨hJ.continuousOn _ hz,mem_of_superset self_mem_nhdsWithin (fun _ hy => mem_image_of_mem J hy)⟩
    exact nhdsWithin_prod (inter_mem self_mem_nhdsWithin (t (P.around _ ⟨x,hx,rfl⟩).2)) self_mem_nhdsWithin

/-- A local filling of the original transition on the cap gives the exact
unstabilized tube. The filling can move angle and time away from its marked
inward zero section. Its domain can shrink independently around each cap point. -/
theorem RibbonBaseCut.extendedTube_of_overlapFilling {d ni nr k : ℕ} (B : RibbonBaseCut k) (D : SurgeryData d ni nr k)
    {A J : (V (k+1)) × ℝ → V nr} (hJ : IsPiecewiseAffineOn J (continuedBase k))
    (hi : InjOn J (continuedBase k)) (left : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    (P : NormalBallPatch k (D.q'-1) (rimFootprint J B.main) (J '' continuedBase k) (D.M ∩ ball 0 1))
    (Q : NormalBallPatch k (D.q'-1) (rimFootprint J B.cap) (J '' continuedBase k) (D.M ∩ ball 0 1))
    {U : Set (NormalParameter k (D.q'-1))} {a : NormalParameter k (D.q'-1) → NormalParameter k (D.q'-1)}
    (apl : TauCeti.IsPLOn a U) (ai : InjOn a U) (am : MapsTo a U (Q.paramBase ×ˢ Cube (D.q'-1)))
    (az : ∀ z, z.2 ≤ 1 → (z,0) ∈ U → a (z,0) = (z,0))
    (around : ∀ x ∈ B.cap, U ∈ 𝓝[continuedBase k ×ˢ Cube (D.q'-1)] ((x,1),0))
    (glue : ∀ x ∈ B.main ∩ B.cap,
      P.coordinateMap hJ hi =ᶠ[𝓝[continuedBase k ×ˢ Cube (D.q'-1)] ((x,1),0)] Q.coordinateMap hJ hi ∘ a) :
    Nonempty (ExtendedTube D A) :=
  B.extendedTube_of_matchingGerms D hJ hi left hu hq (P.hemisphereNormalMap hJ hi B.main_sub)
    ⟨U,Q.coordinateMap hJ hi ∘ a,(Q.coordinateMap_normal hJ hi).comp apl ai am az,around⟩ glue

/-- Agreement with the coordinate transition can be checked before applying the
second physical chart. No global ambient representative of the transition is needed. -/
theorem coordinateMaps_eventuallyEq_of_transition
    {H' : Set (V (k+1))} (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J H') (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    {S T : Set (NormalParameter k p)} (g : PLEquiv S T)
    (sp : S ⊆ P.paramBase ×ˢ Cube p) (tq : T ⊆ Q.paramBase ×ˢ Cube p)
    (realizes : ∀ z : S, ((P.coordinates hJ hi).toHomeomorph ⟨z.val,sp z.2⟩ : V n) =
      (Q.coordinates hJ hi).toHomeomorph ⟨(g.toHomeomorph z).val,tq (g.toHomeomorph z).2⟩)
    {l : Filter (NormalParameter k p)} {a : NormalParameter k p → NormalParameter k p}
    (match_germ : ∀ᶠ z in l, ∃ hz : z ∈ S, a z = (g.toHomeomorph ⟨z,hz⟩).val) :
    P.coordinateMap hJ hi =ᶠ[l] Q.coordinateMap hJ hi ∘ a := by
  filter_upwards [match_germ] with z hz
  obtain ⟨hz,e⟩ := hz
  change P.coordinateMap hJ hi z = Q.coordinateMap hJ hi (a z)
  rw [e,P.coordinateMap_apply hJ hi ⟨z,sp hz⟩,Q.coordinateMap_apply hJ hi ⟨_,tq (g.toHomeomorph ⟨z,hz⟩).2⟩]
  exact realizes ⟨z,hz⟩

end TopComb.MW.LinearFrame.LML
