module

public import TopComb.MW.LML.TubeHemisphereGlue

@[expose] public section

/-!
# Sewing along a marked equatorial wall

A filling on a closed hemisphere can meet the previous chart exactly on its
wall. Strict separation of the main side from the closed cap side prevents a
fold at the equator. The charts do not have to agree off their common wall.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {H : Set (V (k+1))} {J : (V (k+1)) × ℝ → V n} {M : Set (V n)}

/-- Parameter side of a closed angular hemisphere, through the longitudinal seam. -/
def hemisphereParameters (H : Set (V (k+1))) (p : ℕ) : Set (NormalParameter k p) :=
  (H ×ˢ Icc 0 2) ×ˢ Cube p

/-- A normal embedding defined on the closed side near every point of its footprint. -/
structure ClosedHemisphereNormalMap {k p n : ℕ} (H : Set (V (k+1))) (J : (V (k+1)) × ℝ → V n) (M : Set (V n)) where
  domain : Set (NormalParameter k p)
  map : NormalParameter k p → V n
  normal : IsNormalMapOn J M map domain
  around : ∀ x ∈ H, domain ∈ 𝓝[hemisphereParameters H p] ((x,1),0)

/-- A product on an open angular margin is also a product on its chosen closed side. -/
def HemisphereNormalMap.closed (P : HemisphereNormalMap (p:=p) H J M) (hs : H ⊆ CubeBd (k+1)) :
    ClosedHemisphereNormalMap (p:=p) H J M where
  domain := P.domain
  map := P.map
  normal := P.normal
  around := fun x hx => nhdsWithin_mono _ (Set.prod_mono_left (t:=Cube p) (Set.prod_mono_left (t:=Icc (0:ℝ) 2) hs)) (P.around x hx)

/-- Exact compatibility on the common wall and disjointness of the two different sides. -/
structure WallMatchesOn (B : RibbonBaseCut k) (f g : NormalParameter k p → V n)
    (U : Set (NormalParameter k p)) : Prop where
  wall : ∀ z ∈ U, z.1.1 ∈ B.main ∩ B.cap → f z = g z
  separate : ∀ z ∈ U, z.1.1 ∈ B.main \ B.cap → ∀ w ∈ U, w.1.1 ∈ B.cap → f z ≠ g w

private theorem WallMatchesOn.mono {B : RibbonBaseCut k} {f g : NormalParameter k p → V n} {U W : Set (NormalParameter k p)}
    (h : WallMatchesOn B f g U) (sub : W ⊆ U) : WallMatchesOn B f g W :=
  ⟨fun z hz => h.wall z (sub hz),fun z hz hs w hw => h.separate z (sub hz) hs w (sub hw)⟩

private theorem poly_normal_closedBall (z : NormalParameter k p) (r : ℝ) : IsCompactPolyhedron (closedBall z r) := by
  have ballPoly {m : ℕ} (x : V m) : IsCompactPolyhedron (closedBall x r) := by
    let f := (ContinuousAffineMap.id ℝ (V m)) - ContinuousAffineMap.const ℝ (V m) x
    have eq : closedBall x r = f ⁻¹' closedBall 0 r := by ext y; simp [f,mem_closedBall,dist_eq_norm]
    exact IsConvexCell.isCompactPolyhedron ⟨eq ▸ (isCell_closedBall_zero r).1.preimage f,isCompact_closedBall _ _⟩
  obtain ⟨⟨x,t⟩,w⟩ := z
  rw [← closedBall_prod_same,← closedBall_prod_same,Real.closedBall_eq_Icc]
  exact isCompactPolyhedron_prod (isCompactPolyhedron_prod (ballPoly x) (isCompactPolyhedron_Icc _ _)) (ballPoly w)

private theorem normal_on_union {U W : Set (NormalParameter k p)} {f g F : NormalParameter k p → V n}
    (hU : IsCompactPolyhedron U) (hW : IsCompactPolyhedron W)
    (hf : IsNormalMapOn J M f U) (hg : IsNormalMapOn J M g W) (fU : EqOn F f U) (fW : EqOn F g W)
    (split : ∀ a ∈ U, a ∉ W → ∀ b ∈ W, f a ≠ g b) : IsNormalMapOn J M F (U ∪ W) := by
  have a := hf.congr fU
  have b := hg.congr fW
  have off {z w} (hz : z ∈ U) (ho : z ∉ W) (hw : w ∈ W) : F z ≠ F w := by
    rw [fU hz,fW hw]
    exact split _ hz ho _ hw
  refine ⟨isPLOn_union hU hW a.pl b.pl,?_,fun _ h => h.elim (fun m => a.maps m) (fun m => b.maps m),fun z ht h => h.elim (a.zero z ht) (b.zero z ht)⟩
  intro z hz w hw eq
  by_cases zW : z ∈ W
  · by_cases wW : w ∈ W
    · exact b.inj zW wW eq
    · exact False.elim (off (hw.resolve_right wW) wW zW eq.symm)
  · by_cases wW : w ∈ W
    · exact False.elim (off (hz.resolve_right zW) zW wW eq)
    · exact a.inj (hz.resolve_right zW) (hw.resolve_right wW) eq

private theorem side_domain_near (P : ClosedHemisphereNormalMap (p:=p) H J M) (closed : IsClosed H) (x : V (k+1)) :
    ∃ O : Set (NormalParameter k p), IsOpen O ∧ ((x,1),0) ∈ O ∧ O ∩ hemisphereParameters H p ⊆ P.domain := by
  by_cases hx : x ∈ H
  · exact mem_nhdsWithin.1 (P.around x hx)
  · exact ⟨(fun z : NormalParameter k p => z.1.1) ⁻¹' Hᶜ,closed.isOpen_compl.preimage (continuous_fst.comp continuous_fst),
      hx,fun _ h => False.elim (h.1 h.2.1.1)⟩

/-- Local wall compatibility only has to be established at the equator itself. -/
private theorem wall_around {B : RibbonBaseCut k} {f g : NormalParameter k p → V n}
    (seam : ∀ x ∈ B.main ∩ B.cap, ∃ U ∈ 𝓝[continuedBase k ×ˢ Cube p] ((x,1),0), WallMatchesOn B f g U)
    (x : V (k+1)) : ∃ O : Set (NormalParameter k p), IsOpen O ∧ ((x,1),0) ∈ O ∧ WallMatchesOn B f g (O ∩ (continuedBase k ×ˢ Cube p)) := by
  have angle : Continuous (fun z : NormalParameter k p => z.1.1) := continuous_fst.comp continuous_fst
  by_cases hm : x ∈ B.main
  · by_cases hc : x ∈ B.cap
    · obtain ⟨U,hU,h⟩ := seam x ⟨hm,hc⟩
      obtain ⟨O,ho,hx,sub⟩ := mem_nhdsWithin.1 hU
      exact ⟨O,ho,hx,h.mono sub⟩
    · exact ⟨_,B.cap_ball.isCompactPolyhedron'.isClosed.isOpen_compl.preimage angle,hc,
        fun _ hz he => False.elim (hz.1 he.2),fun _ _ _ _ hw h => False.elim (hw.1 h)⟩
  · exact ⟨_,B.main_ball.isCompactPolyhedron'.isClosed.isOpen_compl.preimage angle,hm,
      fun _ hz he => False.elim (hz.1 he.1),fun _ hz h => False.elim (hz.1 h.1)⟩

/-- The marked tube from two closed-half charts, exact wall values, and
nonfolding on the two sides. The cap chart may end exactly at the wall. -/
theorem RibbonBaseCut.extendedTube_of_matchingWall {d ni nr k : ℕ} (B : RibbonBaseCut k) (D : SurgeryData d ni nr k)
    {A J : (V (k+1)) × ℝ → V nr} (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (left : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1)) (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    (P : ClosedHemisphereNormalMap (p:=D.q'-1) B.main J (D.M ∩ ball 0 1))
    (Q : ClosedHemisphereNormalMap (p:=D.q'-1) B.cap J (D.M ∩ ball 0 1))
    (seam : ∀ x ∈ B.main ∩ B.cap, ∃ U ∈ 𝓝[continuedBase k ×ˢ Cube (D.q'-1)] ((x,1),0), WallMatchesOn B P.map Q.map U) :
    Nonempty (ExtendedTube D A) := by
  classical
  let p := D.q'-1
  let S := continuedBase k ×ˢ Cube p
  let F (z : NormalParameter k p) := if z.1.1 ∈ B.cap then Q.map z else P.map z
  apply nonempty_extendedTube_of_normalGerms D hJ hi left hu hq (F:=F)
  intro x _
  let v : NormalParameter k p := ((x,1),0)
  obtain ⟨O₀,hO₀,x₀,dom₀⟩ := side_domain_near P B.main_ball.isCompactPolyhedron'.isClosed x
  obtain ⟨O₁,hO₁,x₁,dom₁⟩ := side_domain_near Q B.cap_ball.isCompactPolyhedron'.isClosed x
  obtain ⟨Z,hZ,xZ,matchZ⟩ := wall_around seam x
  obtain ⟨r,hr,within⟩ := Metric.mem_nhds_iff.1 (((hO₀.inter hO₁).inter hZ).mem_nhds (⟨⟨x₀,x₁⟩,xZ⟩ : v ∈ (O₀ ∩ O₁) ∩ Z))
  let K := closedBall v (r/2)
  have small : K ⊆ (O₀ ∩ O₁) ∩ Z := (closedBall_subset_ball (by linarith : r/2<r)).trans within
  have Kpoly := poly_normal_closedBall v (r/2)
  let cut (H : Set (V (k+1))) := K ∩ hemisphereParameters H p
  have poly {H : Set (V (k+1))} (hb : IsPLBallE k H) : IsCompactPolyhedron (cut H) := Kpoly.inter
    (isCompactPolyhedron_prod (isCompactPolyhedron_prod hb.isCompactPolyhedron' (isCompactPolyhedron_Icc _ _)) (isCell_closedBall p).isCompactPolyhedron)
  have Scover : K ∩ S = cut B.main ∪ cut B.cap := by
    ext z
    constructor
    · rintro ⟨hz,⟨hx,ht⟩,hw⟩
      rcases B.cover.ge hx with hin | hin
      · exact Or.inl ⟨hz,⟨hin,ht⟩,hw⟩
      · exact Or.inr ⟨hz,⟨hin,ht⟩,hw⟩
    · rintro (⟨hz,⟨hx,ht⟩,hw⟩ | ⟨hz,⟨hx,ht⟩,hw⟩)
      · exact ⟨hz,⟨B.main_sub hx,ht⟩,hw⟩
      · exact ⟨hz,⟨B.cap_sub hx,ht⟩,hw⟩
  have wall := matchZ.mono (show K ∩ S ⊆ Z ∩ S from fun _ h => ⟨(small h.1).2,h.2⟩)
  have mS : cut B.main ⊆ K ∩ S := fun _ h => Scover.ge (Or.inl h)
  have cS : cut B.cap ⊆ K ∩ S := fun _ h => Scover.ge (Or.inr h)
  refine ⟨K ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds v (half_pos hr))) self_mem_nhdsWithin,?_⟩
  rw [Scover]
  apply normal_on_union (poly B.main_ball) (poly B.cap_ball)
    (P.normal.mono (fun _ h => dom₀ ⟨(small h.1).1.1,h.2⟩))
    (Q.normal.mono (fun _ h => dom₁ ⟨(small h.1).1.2,h.2⟩))
  · intro z hz
    by_cases hc : z.1.1 ∈ B.cap
    · exact (ite_eq_left hc).trans (wall.wall z (mS hz) ⟨hz.2.1.1,hc⟩).symm
    · exact ite_eq_right hc
  · intro z hz
    exact ite_eq_left hz.2.1.1
  · intro z hz out w hw
    exact wall.separate z (mS hz) ⟨hz.2.1.1,fun h => out ⟨hz.1,⟨h,hz.2.1.2⟩,hz.2.2⟩⟩ w (cS hw) hw.2.1.1

end TopComb.MW.LinearFrame.LML
