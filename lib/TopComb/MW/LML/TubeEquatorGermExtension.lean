module

public import TopComb.MW.LML.TubeEquatorShell
public import TopComb.MW.LML.TubeEquatorExtension

@[expose] public section

/-! # Extendibility of an equatorial transition depends only on its germ -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k m : ℕ}

/-- A compact rim action fixing a uniform disk about the zero section extends
over the whole angular disk. Its action on the outer shell may move the base. -/
theorem rimExtends_of_fixes_normalBall (f : PLEquiv (diskRim k m) (diskRim k m))
    {r : ℝ} (hr : 0 < r) (h1 : r < 1)
    (fix : ∀ z : diskRim k m, ‖z.val.2‖ ≤ r → f.toHomeomorph z = z) : RimExtends f := by
  let A := Cube (k+1) ×ˢ sphere (0 : V m) r
  let W := CubeBd (k+1) ×ˢ cubeShell m r
  have hball : IsCompactPolyhedron (Cube m) := (isCell_closedBall _).isCompactPolyhedron
  have hsphere : IsCompactPolyhedron (sphere (0 : V m) r) := by
    have h := hball.inter_preimage (isPLOn_norm _) (isCompactPolyhedron_Icc r r)
    convert h using 1
    ext x
    simp only [mem_sphere_zero_iff_norm,mem_inter_iff,Cube,mem_closedBall_zero_iff,mem_preimage,mem_Icc]
    grind
  have pA : IsCompactPolyhedron A := isCompactPolyhedron_prod (isCell_closedBall _).isCompactPolyhedron hsphere
  have pshell := (cubeShellEquiv m r hr h1).isCompactPolyhedron
    (isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _) (isCompactPolyhedron_Icc _ _))
  have pW : IsCompactPolyhedron W := isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _) pshell
  have ws : W ⊆ diskRim k m := fun _ h => ⟨h.1,mem_closedBall_zero_iff.2 h.2.2⟩
  have mark : f.MapsPair W W := by
    intro z
    have ltIff : ‖(f.toHomeomorph z).val.2‖ < r ↔ ‖z.val.2‖ < r := by
      constructor
      · intro h
        rwa [f.toHomeomorph.injective (fix (f.toHomeomorph z) h.le)] at h
      · intro h
        rwa [fix z h.le]
    have outer := not_congr ltIff
    simpa only [W,cubeShell,mem_prod,mem_ofPred_eq,(f.toHomeomorph z).2.1,z.2.1,true_and,
      mem_closedBall_zero_iff.1 (f.toHomeomorph z).2.2,mem_closedBall_zero_iff.1 z.2.2,and_true,not_lt] using outer
  let g := f.restrictPair ws ws mark
  have value (z : W) : (g.toHomeomorph z).val = (f.toHomeomorph ⟨z.val,ws z.2⟩).val :=
    f.restrictPair_apply ws ws mark z
  obtain ⟨b,_,shell⟩ := PLEquiv.exists_union pA pW (PLEquiv.refl A) g
    (fun z ha hw => ((value ⟨z,hw⟩).trans
      (congrArg Subtype.val (fix _ (mem_sphere_zero_iff_norm.1 ha.2).le))).symm)
    (fun z h => ⟨z,h.1,h.2,rfl⟩)
  obtain ⟨e,edge⟩ := TubeEquator.exists_shell_side k m hr h1
  let s := (e.trans b).trans e.symm
  apply TubeEquator.rimExtends_of_side f s
  intro z hz
  let v := f.toHomeomorph z
  have hvc := (diskRim_maps_side f z).2 ⟨z.2.1,hz⟩
  let x : Cube (k+1) ×ˢ CubeBd m := ⟨z.val,sphere_subset_closedBall z.2.1,hz⟩
  let y : Cube (k+1) ×ˢ CubeBd m := ⟨v.val,sphere_subset_closedBall v.2.1,hvc.2⟩
  have hw : z.val ∈ W := ⟨z.2.1,h1.le.trans (mem_sphere_zero_iff_norm.1 hz).ge,mem_closedBall_zero_iff.1 z.2.2⟩
  have ex : e.toHomeomorph x = ⟨z.val,Or.inr hw⟩ := Subtype.ext (edge x z.2.1)
  suffices eq : s.toHomeomorph x = y from congrArg Subtype.val eq
  apply e.toHomeomorph.symm_apply_eq.2
  apply Subtype.ext
  change (b.toHomeomorph (e.toHomeomorph x)).val = (e.toHomeomorph y).val
  rw [ex,edge y v.2.1]
  exact (shell z.val hw).trans (value ⟨z.val,hw⟩)

/-- Two compact representatives of the same normal germ have the same
extension obstruction. No condition on either outer meridian is needed. -/
theorem RimExtends.congr_normal_germ {f g : PLEquiv (diskRim k m) (diskRim k m)}
    (ext : RimExtends g) {r : ℝ} (hr : 0 < r)
    (agree : ∀ z : diskRim k m, ‖z.val.2‖ ≤ r → f.toHomeomorph z = g.toHomeomorph z) :
    RimExtends f := by
  let a := min r (1/2 : ℝ)
  have ha : 0 < a := lt_min hr (by norm_num)
  have h1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ker := rimExtends_of_fixes_normalBall (f.trans g.symm) ha h1 (fun z hz => by
    change g.toHomeomorph.symm (f.toHomeomorph z) = z
    rw [agree z (hz.trans (min_le_left _ _)),Homeomorph.symm_apply_apply])
  exact (ker.trans ext).congr fun z => g.toHomeomorph.apply_symm_apply (f.toHomeomorph z)

end TopComb.MW.LinearFrame.LML
