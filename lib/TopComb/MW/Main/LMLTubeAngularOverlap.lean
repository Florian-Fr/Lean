module

public import TopComb.MW.Main.LMLTubeOverlap
public import TopComb.MW.LML.TubeAngularMark

@[expose] public section

/-!
# A common angular wall for the genuine normal-chart transition

Change the full cap chart while fixing all its annular zero parameters. The
corrected transition is still the physical change of coordinates and, near its
zero section, carries both sides of a small positive angular level to themselves.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Filter Topology

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "Param" => fun k p : ℕ => (V (k+1) × ℝ) × V p

variable {k p n : ℕ} {J : V (k+1) × ℝ → V n} {X M : Set (V n)}

private theorem NormalBallPatch.paramBase_poly
    (P : NormalBallPatch k p X (J '' continuedBase k) M) (hJ : IsPiecewiseAffineOn J (continuedBase k)) :
    IsCompactPolyhedron P.paramBase :=
  (continuedBase_poly k).inter_preimage hJ.isPLOn P.proper.1.2.1.isCompactPolyhedron'

/-- The common zero parameters of two chart overlaps can be read from their physical images. -/
theorem NormalBallPatch.zero_overlap (P : NormalBallPatch k p X (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) {C : Set (V n)}
    (cs : C ⊆ P.ambient) (z : V (k+1) × ℝ) :
    (z,0) ∈ overlapDomain (P.coordinates hJ hi) C ↔ z ∈ continuedBase k ∧ J z ∈ C := by
  let e := P.coordinates hJ hi
  constructor
  · intro h
    have inz := e.symm.image_subset C h
    have physical := (overlapDomain_iff e C ⟨_,inz⟩).1 h
    rw [P.coordinates_zero hJ hi inz.1] at physical
    exact ⟨inz.1.1,physical⟩
  · rintro ⟨hz,hC⟩
    have hb : z ∈ P.paramBase := ⟨hz,P.base_eq.le ⟨cs hC,mem_image_of_mem J hz⟩⟩
    apply (overlapDomain_iff e C ⟨(z,0),hb,mem_closedBall_self zero_le_one⟩).2
    rwa [P.coordinates_zero]

/-- There is a single correction on the *full* cap parameter domain. It preserves
the actual overlap, fixes the complete zero annulus and matches the source and
target angular sides on an open germ at every common zero parameter. -/
theorem RibbonBaseCut.eventually_angularTransition (B : RibbonBaseCut k)
    (P : NormalBallPatch k p (rimFootprint J B.main) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J B.cap) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (a : V (k+1) × ℝ → ℝ) (ap : TauCeti.IsPLOn a (continuedBase k)) (t : ℝ) :
    let e := P.coordinates hJ hi
    let f := Q.coordinates hJ hi
    let C := P.ambient ∩ Q.ambient
    let S := overlapDomain e C
    let T := overlapDomain f C
    ∃ δ > (0:ℝ), cthickening δ (B.centralEquator p) ∩ (continuedBase k ×ˢ Cube p) ⊆ S ∩ T ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ (U : PLEquiv (Q.paramBase ×ˢ Cube p) (Q.paramBase ×ˢ Cube p)) (g : PLEquiv S T),
      U.MapsPair T T ∧ (∀ z (hz : z ∈ Q.paramBase), (U.toHomeomorph ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩).val = (z,0)) ∧
      (∀ z : S, (e.toHomeomorph ⟨z.val,e.symm.image_subset C z.2⟩ : V n) =
        (U.symm.trans f).toHomeomorph ⟨(g.toHomeomorph z).val,f.symm.image_subset C (g.toHomeomorph z).2⟩) ∧
      (∀ z : S, z.val.2 = 0 → (g.toHomeomorph z).val = z.val) ∧
      ∀ x : S, x.val.2 = 0 → ∀ᶠ y : S in 𝓝 x,
        (a y.val.1 ≤ t+ε ↔ a (g.toHomeomorph y).val.1 ≤ t+ε) ∧
        (a y.val.1 < t+ε ↔ a (g.toHomeomorph y).val.1 < t+ε) := by
  let e := P.coordinates hJ hi
  let f := Q.coordinates hJ hi
  let C := P.ambient ∩ Q.ambient
  let S := overlapDomain e C
  let T := overlapDomain f C
  let Qp := Q.paramBase ×ˢ Cube p
  let Z := Q.paramBase ×ˢ ({0} : Set (V p))
  obtain ⟨δ,dpos,margin,g,phys,gzero⟩ := B.exists_transition P Q hJ hi
  refine ⟨δ,dpos,margin,?_⟩
  have src : S ⊆ P.paramBase ×ˢ Cube p := e.symm.image_subset C
  have dst : T ⊆ Qp := f.symm.image_subset C
  have zsub : Z ⊆ Qp := fun _ hx => ⟨hx.1,(mem_singleton_iff.1 hx.2).symm ▸ mem_closedBall_self zero_le_one⟩
  have cpp : IsCompactPolyhedron Qp := UKCollar.isCompactPolyhedron_prod (Q.paramBase_poly hJ) (isCell_cube p).isCompactPolyhedron
  have cpz : IsCompactPolyhedron Z := UKCollar.isCompactPolyhedron_prod (Q.paramBase_poly hJ)
    (UKCollar.isPLBall_singleton (0 : V p)).isCompactPolyhedron'
  have cpt := overlapDomain_poly f (P.proper.1.1.isCompactPolyhedron'.inter Q.proper.1.1.isCompactPolyhedron') inter_subset_right
  have zeroSrc (x : S) (hx : x.val.2=0) : (g.toHomeomorph x).val = x.val := by
    obtain ⟨⟨z,w⟩,hz⟩ := x
    change w=0 at hx
    subst w
    exact gzero z hz
  have zeroTgt (x : T) (hx : x.val.2=0) : (g.toHomeomorph.symm x).val = x.val := by
    obtain ⟨⟨z,w⟩,hz⟩ := x
    change w=0 at hx
    subst w
    have hS := (P.zero_overlap hJ hi (C:=C) inter_subset_left z).2 ((Q.zero_overlap hJ hi (C:=C) inter_subset_right z).1 hz)
    have eq : g.toHomeomorph ⟨(z,0),hS⟩ = ⟨(z,0),hz⟩ := Subtype.ext (gzero z hS)
    exact congrArg Subtype.val (g.toHomeomorph.symm_apply_eq.2 eq.symm)
  obtain ⟨_,v,_,vp,_,vm,_,_,_,ve⟩ := UKCollar.exists_maps' g
  let H (z : Param k p) := a z.1
  let A (z : Param k p) := H (v z)
  let ρ (z : Param k p) := ‖z.2‖
  have fstPL (K : Set (Param k p)) : TauCeti.IsPLOn (fun z : Param k p => z.1) K :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (V (k+1) × ℝ) (V p)).toContinuousAffineMap _
  have hpl : TauCeti.IsPLOn H Qp := ap.comp (fstPL Qp) (fun _ hz => hz.1.1)
  have apl : TauCeti.IsPLOn A T := (ap.comp (fstPL S) (fun _ hz => (src hz).1.1)).comp vp vm
  have agreeing : EqOn A H (T ∩ Z) := by
    intro x hx
    change H (v x) = H x
    rw [ve _ hx.1,zeroTgt ⟨x,hx.1⟩ (mem_singleton_iff.1 hx.2.2)]
  have rp : TauCeti.IsPLOn ρ Qp := (isPLOn_norm univ).comp
    (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (V (k+1) × ℝ) (V p)).toContinuousAffineMap _) (mapsTo_univ _ _)
  have rz (x : Param k p) (hx : x ∈ Qp) : ρ x=0 ↔ x ∈ Z := by
    change ‖x.2‖=0 ↔ _ ∧ x.2 ∈ ({0} : Set (V p))
    rw [norm_eq_zero,mem_singleton_iff,and_iff_right hx.1]
  have comparison := eventually_correct_angular_overlap cpp cpt cpz dst zsub hpl apl agreeing rp (fun x _ => norm_nonneg x.2) rz t
  filter_upwards [comparison] with ε he
  obtain ⟨U,marked,ufix,levels⟩ := he
  let R := U.restrictPair dst dst marked
  let g' := g.trans R
  have rv (y : T) : (R.toHomeomorph y : Param k p) = U.toHomeomorph ⟨y,dst y.2⟩ :=
    PLEquiv.restrictPair_apply _ _ _ _ _
  have fix (y : Qp) (hy : y.val.2=0) : U.toHomeomorph y=y := ufix y ⟨y.2.1,hy⟩
  refine ⟨U,g',marked,fun z hz => congrArg Subtype.val (fix ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩ rfl),
    fun z => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · let y := g.toHomeomorph z
    have eq : (⟨(g'.toHomeomorph z).val,dst (g'.toHomeomorph z).2⟩ : Qp) = U.toHomeomorph ⟨y,dst y.2⟩ := Subtype.ext (rv y)
    change (e.toHomeomorph ⟨z,src z.2⟩ : V n) = f.toHomeomorph (U.toHomeomorph.symm _)
    rw [eq,Homeomorph.symm_apply_apply]
    exact phys z
  · have eq := zeroSrc z hz
    exact (rv (g.toHomeomorph z)).trans ((congrArg Subtype.val (fix _ (by rw [eq,hz]))).trans eq)
  · have hgz := zeroSrc z hz
    have hy : (g.toHomeomorph z).val ∈ Z := ⟨(dst (g.toHomeomorph z).2).1,by rw [hgz,hz]; rfl⟩
    have h := g.toHomeomorph.continuous.continuousAt.eventually (levels (g.toHomeomorph z) hy)
    filter_upwards [h] with y h
    have eq : A (g.toHomeomorph y) = H y := by
      change H (v (g.toHomeomorph y)) = H y
      rw [ve _ (g.toHomeomorph y).2,Homeomorph.symm_apply_apply]
    rw [eq] at h
    change (_ ↔ a (R.toHomeomorph (g.toHomeomorph y)).val.1 ≤ _) ∧ (_ ↔ a (R.toHomeomorph (g.toHomeomorph y)).val.1 < _)
    rw [rv]
    exact h

end TopComb.MW.LinearFrame.LML
