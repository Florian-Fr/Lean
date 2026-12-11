module

public import TopComb.MW.LML.TubeEquatorGauge
public import TopComb.MW.LML.AssemblyProduct

@[expose] public section

/-! # Extending compact disk actions across concentric normal shells -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Set E} {n : ℕ} {r : ℝ}

abbrev normalDisk (B : Set E) (n : ℕ) (r : ℝ) := B ×ˢ closedBall (0 : V n) r
abbrev normalSphere (B : Set E) (n : ℕ) (r : ℝ) := B ×ˢ sphere (0 : V n) r

def diskRadius (r : ℝ) (z : E × V n) := (z.1,r • z.2)
def diskShell (r : ℝ) (z : E × V n) (t : ℝ) := (z.1,cubeShellMap r (z.2,t))

omit [FiniteDimensional ℝ E] in
theorem sphereScale (B : Set E) (n : ℕ) (hr : 0 < r) : ∃ e : PLEquiv (B ×ˢ CubeBd n) (normalSphere B n r),
    ∀ z : B ×ˢ CubeBd n, (e.toHomeomorph z).val=diskRadius r z.val := by
  let f := r • ContinuousLinearMap.id ℝ (V n)
  let g := r⁻¹ • ContinuousLinearMap.id ℝ (V n)
  let q : PLEquiv (CubeBd n) (sphere (0 : V n) r) := PLEquiv.ofInverse f g
    (isPLOn_continuousAffineMap f.toContinuousAffineMap _) (isPLOn_continuousAffineMap g.toContinuousAffineMap _)
    (fun z hz => mem_sphere_zero_iff_norm.2 (by change ‖r • z‖=r;rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.1 hz,mul_one]))
    (fun z hz => mem_sphere_zero_iff_norm.2 (by change ‖r⁻¹ • z‖=1;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hr.le),mem_sphere_zero_iff_norm.1 hz,inv_mul_cancel₀ hr.ne']))
    (fun z _ => by change r⁻¹ • r • z=z; rw [inv_smul_smul₀ hr.ne'])
    (fun z _ => by change r • r⁻¹ • z=z;rw [smul_inv_smul₀ hr.ne'])
  exact exists_product_map (PLEquiv.refl B) q

omit [FiniteDimensional ℝ E] in
private theorem shellChart (B : Set E) (n : ℕ) (hr : 0<r) (h1 : r<1) :
    ∃ C : PLEquiv ((B ×ˢ CubeBd n) ×ˢ Icc r 1) (B ×ˢ cubeShell n r),
      ∀ z, (C.toHomeomorph z).val=diskShell r z.val.1 z.val.2 := by
  let l := ContinuousLinearEquiv.prodAssoc ℝ E (V n) ℝ
  let e : PLEquiv ((B ×ˢ CubeBd n) ×ˢ Icc r 1) (B ×ˢ (CubeBd n ×ˢ Icc r 1)) := PLEquiv.ofInverse l l.symm
    (isPLOn_continuousAffineMap l.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap l.symm.toContinuousLinearMap.toContinuousAffineMap _)
    (fun _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    (fun _ _ => l.symm_apply_apply _) (fun _ _ => l.apply_symm_apply _)
  obtain ⟨a,af⟩ := exists_product_map (PLEquiv.refl B) (cubeShellEquiv n r hr h1)
  exact ⟨e.trans a,fun z => af (e.toHomeomorph z)⟩

/-- Extend the action on a solid normal disk by its boundary action throughout
the complementary shell. All the boundary action, including its base component,
is retained at every radial level. -/
theorem exists_shell_extension (hB : IsCompactPolyhedron B) (hr : 0 < r) (h1 : r < 1)
    (g : PLEquiv (normalDisk B n r) (normalDisk B n r))
    (gwall : g.MapsPair (normalSphere B n r) (normalSphere B n r)) :
    ∃ (G : PLEquiv (B ×ˢ Cube n) (B ×ˢ Cube n)) (b : PLEquiv (B ×ˢ CubeBd n) (B ×ˢ CubeBd n)),
      (∀ z : normalDisk B n r, (G.toHomeomorph ⟨z.val,z.2.1,closedBall_subset_closedBall h1.le z.2.2⟩).val=(g.toHomeomorph z).val) ∧
      (∀ z : B ×ˢ CubeBd n, ∃ h : diskRadius r z.val ∈ normalDisk B n r,
        (g.toHomeomorph ⟨_,h⟩).val=diskRadius r (b.toHomeomorph z).val) ∧
      ∀ z : B ×ˢ CubeBd n, ∀ t ∈ Icc r 1, ∃ h : diskShell r z.val t ∈ B ×ˢ Cube n,
        (G.toHomeomorph ⟨_,h⟩).val=diskShell r (b.toHomeomorph z).val t := by
  let D := normalDisk B n r
  let S := B ×ˢ cubeShell n r
  let T := normalSphere B n r
  let Z := B ×ˢ CubeBd n
  let J := Icc r 1
  have td : T ⊆ D := Set.prod_mono_right sphere_subset_closedBall
  have ts : T ⊆ S := fun z h => ⟨h.1,by change r≤‖z.2‖ ∧ ‖z.2‖ ≤1;rw [mem_sphere_zero_iff_norm.1 h.2];exact ⟨le_rfl,h1.le⟩⟩
  have both {z : E × V n} (hd : z ∈ D) (hs : z ∈ S) : z ∈ T :=
    ⟨hd.1,mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hd.2) hs.2.1)⟩
  obtain ⟨e,ev⟩ := sphereScale B n hr
  obtain ⟨C,cf⟩ := shellChart B n hr h1
  let t := g.restrictPair td td gwall
  let b := (e.trans t).trans e.symm
  have eb (z : Z) : e.toHomeomorph (b.toHomeomorph z)=t.toHomeomorph (e.toHomeomorph z) := e.toHomeomorph.apply_symm_apply _
  have rad (z : Z) : (g.toHomeomorph ⟨(e.toHomeomorph z).val,td (e.toHomeomorph z).2⟩).val = diskRadius r (b.toHomeomorph z).val :=
    (g.restrictPair_apply td td gwall _).symm.trans ((congrArg Subtype.val (eb z)).symm.trans (ev _))
  obtain ⟨a,af⟩ := exists_product_map b (PLEquiv.refl J)
  let s := C.symm.trans (a.trans C)
  have forward (z : Z) (u : ℝ) (hu : u ∈ J) : (s.toHomeomorph (C.toHomeomorph ⟨(z.val,u),z.2,hu⟩)).val = diskShell r (b.toHomeomorph z).val u := by
    let w : Z ×ˢ J := ⟨(z.val,u),z.2,hu⟩
    change (C.toHomeomorph (a.toHomeomorph (C.toHomeomorph.symm (C.toHomeomorph w)))).val = _
    rw [Homeomorph.symm_apply_apply,cf,af];rfl
  have atInner (z : Z) : diskShell r z.val r=diskRadius r z.val :=
    Prod.ext rfl (cubeShellEquiv_inner n r hr h1 ⟨z.val.2,z.2.2⟩)
  have onT (w : T) : (s.toHomeomorph ⟨w.val,ts w.2⟩).val=(g.toHomeomorph ⟨w.val,td w.2⟩).val := by
    obtain ⟨z,rfl⟩ := e.toHomeomorph.surjective w
    have eq : (⟨(e.toHomeomorph z).val,ts (e.toHomeomorph z).2⟩ : S) = C.toHomeomorph ⟨(z.val,r),z.2,le_rfl,h1.le⟩ :=
      Subtype.ext ((ev _).trans ((atInner _).symm.trans (cf ⟨(z.val,r),z.2,le_rfl,h1.le⟩).symm))
    rw [eq,forward z r ⟨le_rfl,h1.le⟩,atInner,rad]
  have ps : IsCompactPolyhedron S := C.isCompactPolyhedron (isCompactPolyhedron_prod
    (isCompactPolyhedron_prod hB (TopComb.MW.L4.isCompactPolyhedron_sphere _)) (isCompactPolyhedron_Icc _ _))
  obtain ⟨w,wd,ws⟩ := PLEquiv.exists_union (isCompactPolyhedron_prod hB (isCell_closedBall_zero r).isCompactPolyhedron)
    ps g s (fun _ hd hs => (onT ⟨_,both hd hs⟩).symm) (by
      intro z h
      let x := g.toHomeomorph.symm ⟨z,h.1⟩
      have e' : g.toHomeomorph x = ⟨z,h.1⟩ := g.toHomeomorph.apply_symm_apply _
      exact ⟨x,x.2,ts ((gwall x).1 (e'.symm ▸ both h.1 h.2)),(congrArg Subtype.val e').symm⟩)
  have un : D ∪ S=B ×ˢ Cube n := by
    ext z
    constructor
    · rintro (h|h)
      · exact ⟨h.1,closedBall_subset_closedBall h1.le h.2⟩
      · exact ⟨h.1,mem_closedBall_zero_iff.2 h.2.2⟩
    · intro h
      rcases le_total ‖z.2‖ r with l|l
      · exact Or.inl ⟨h.1,mem_closedBall_zero_iff.2 l⟩
      · exact Or.inr ⟨h.1,l,mem_closedBall_zero_iff.1 h.2⟩
  let G := w.cast un un
  refine ⟨G,b,fun z => (PLEquiv.cast_apply ..).trans (wd _ z.2),fun z => ?_,fun z u hu => ?_⟩
  · have hz : diskRadius r z.val∈D := ev z ▸ td (e.toHomeomorph z).2
    refine ⟨hz,?_⟩
    have eq : (⟨_,hz⟩ : D)=⟨(e.toHomeomorph z).val,td (e.toHomeomorph z).2⟩ := Subtype.ext (ev z).symm
    exact (congrArg (fun a => (g.toHomeomorph a).val) eq).trans (rad z)
  · let v : Z ×ˢ J := ⟨(z.val,u),z.2,hu⟩
    have hz : diskShell r z.val u ∈ S := cf v ▸ (C.toHomeomorph v).2
    refine ⟨un ▸ Or.inr hz,(PLEquiv.cast_apply ..).trans ((ws _ hz).trans ?_)⟩
    have eq : (⟨_,hz⟩ : S)=C.toHomeomorph v := Subtype.ext (cf v).symm
    exact (congrArg (fun a => (s.toHomeomorph a).val) eq).trans (forward z u hu)

end TopComb.MW.LinearFrame.LML.TubeEquator
