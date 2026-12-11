module

public import TopComb.MW.LML.BlockFacetGauge
public import TopComb.MW.LML.BlockHornFace
public import TopComb.MW.Main.LMLMarkedFaceCenter
public import TopComb.Unknot.LMLHudsonSphereCut
public import TopComb.MW.LML.AssemblyDiskClassification

@[expose] public section

/-! # Normal coordinates matching a full north facet to its gauge cap -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel UKCollar Freudenthal

local notation "V" => fun n : ℕ => Fin n → ℝ

namespace FacetRescale

abbrev face (m : ℕ) : Set (V (m+1)) := Cube (m+1) ∩ {y | y (Fin.last m)=1}

abbrev edge (m : ℕ) : Set (V (m+1)) := face m ∩ {y | Fin.init y ∈ CubeBd m}

abbrev cap (m : ℕ) (r : ℝ) := TopComb.MW.LML.cutSide (CubeBd (m+1)) (TopComb.MW.LML.sphereCutHeight m) r true

abbrev capEdge (m : ℕ) (r : ℝ) := TopComb.MW.LML.cutLevel (CubeBd (m+1)) (TopComb.MW.LML.sphereCutHeight m) r

def faceEquiv (m : ℕ) : PLEquiv (Cube m) (face m) :=
  let f (x : V m) : V (m+1) := Fin.snoc x (1:ℝ)
  let g : V (m+1) →L[ℝ] V m := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc
  PLEquiv.ofInverse f g ((isPLOn_continuousAffineMap ((snocL m).comp
    ((ContinuousAffineMap.id ℝ (V m)).prod (ContinuousAffineMap.const ℝ _ 1))) _).congr (fun _ _ => rfl))
    (isPLOn_continuousAffineMap g.toContinuousAffineMap _)
    (fun x hx => ⟨snoc_mem_cube.2 ⟨hx,by norm_num⟩,Fin.snoc_last ..⟩)
    (fun y hy => ((mem_cube_split_last _).1 hy.1).1) (fun x _ => by change Fin.init (Fin.snoc x (1:ℝ) : V (m+1)) = x; rw [Fin.init_snoc])
    (fun y hy => by change Fin.snoc (Fin.init y) 1 = y; rw [← show y (Fin.last m)=1 from hy.2,Fin.snoc_init_self])

variable {m : ℕ}

private theorem face_apply (x : Cube m) : ((faceEquiv m).toHomeomorph x).val = Fin.snoc x.val (1:ℝ) := rfl

private theorem face_sphere : face m ⊆ CubeBd (m+1) := fun y h => mem_sphere_iff_exists.2
  ⟨mem_closedBall_iff_abs.1 h.1,Fin.last m, by rw [show y (Fin.last m)=1 from h.2,abs_one]⟩

private theorem face_boundary : plBoundary m (face m) = edge m := by
  have hb := isPLBall_closedBall m
  ext y
  by_cases hy : y∈face m
  · obtain ⟨x,eq⟩ := (faceEquiv m).toHomeomorph.surjective ⟨y,hy⟩
    have h := (faceEquiv m).image_plBoundary hb x
    rw [plBoundary_closedBall,eq] at h
    have j : Fin.snoc x.val (1:ℝ) = y := (face_apply x).symm.trans (congrArg Subtype.val eq)
    have hi : Fin.init y=x.val := by rw [← j,Fin.init_snoc]
    change y∈plBoundary m (face m) ↔ y∈face m ∧ Fin.init y∈CubeBd m
    rw [and_iff_right hy,hi]; exact h
  · exact iff_of_false (fun h => hy (plBoundary_subset _ _ h)) (fun h => hy h.1)

theorem cubeZero : (0 : V (m+1)) ∈ Cube (m+1) := mem_closedBall_self zero_le_one

theorem north_mem_face (m : ℕ) : northPole m ∈ face m :=
  ⟨snoc_mem_cube.2 ⟨mem_closedBall_self zero_le_one,by norm_num⟩,Fin.snoc_last ..⟩

/-- Full and small facets correspond, including their intrinsic boundaries, while the
normal center and the center of the marked facet are fixed. -/
structure Change (m : ℕ) (r : ℝ) (C : PLEquiv (Cube (m+1)) (Cube (m+1))) : Prop where
  zero : (C.toHomeomorph ⟨0,cubeZero⟩).val=0
  pole : (C.toHomeomorph ⟨northPole m,(north_mem_face m).1⟩).val = northPole m
  facet : C.MapsPair (face m) (cap m r)
  rim : C.MapsPair (edge m) (capEdge m r)

/-- On the whole north facet this change is exactly the specified positive dilation. -/
theorem exists_exact {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ C : PLEquiv (Cube (m+1)) (Cube (m+1)), Change m r C ∧
      ∀ x : Cube m, (C.toHomeomorph ⟨Fin.snoc x.val 1,snoc_mem_cube.2 ⟨x.2,by norm_num⟩⟩).val =
        Fin.snoc (r • x.val) (1:ℝ) := by
  let e := faceEquiv m
  obtain ⟨b,hb⟩ := TopComb.MW.LML.exists_sphereCapChart m hr hr1
  let f := e.symm.trans b
  have hX := isPLBall_closedBall (m+1)
  have hF := (isPLBall_closedBall m).of_plEquiv e
  obtain ⟨hC,hCb⟩ := (TopComb.MW.LML.sphereCut_balls m hr hr1).1 true
  change plBoundary m (cap m r) = capEdge m r at hCb
  have subF : face m ⊆ plBoundary (m+1) (Cube (m+1)) := by rw [plBoundary_closedBall]; exact face_sphere
  have subC : cap m r ⊆ plBoundary (m+1) (Cube (m+1)) := by rw [plBoundary_closedBall]; exact fun _ h => h.1
  obtain ⟨g,hg⟩ := exists_extend_boundaryFace hX hX hF hC subF subC f
  let o : Cube (m+1) := ⟨0,cubeZero⟩
  have oi : o.val ∉ plBoundary (m+1) (Cube (m+1)) := by rw [plBoundary_closedBall]; simp [o]
  obtain ⟨j,hj,jb⟩ := TopComb.MW.LML.MarkedFace.move_ball_point hX (p := g.toHomeomorph o) (q := o)
    (fun h => oi ((g.image_plBoundary hX o).1 h)) oi
  let C := g.trans j
  have actF (x : face m) : (C.toHomeomorph ⟨x.val,x.2.1⟩).val=(f.toHomeomorph x).val := by
    let w : Cube (m+1) := ⟨x.val,x.2.1⟩
    have h := hg x.val x.2
    have hbd := (g.image_plBoundary hX w).2 (subF x.2)
    change (j.toHomeomorph (g.toHomeomorph w)).val = _
    rw [jb _ hbd]; exact h
  have cf : C.MapsPair (face m) (cap m r) := by
    intro x
    constructor
    · intro hx
      let z := f.toHomeomorph.symm ⟨(C.toHomeomorph x).val,hx⟩
      have eq := (actF z).trans (congrArg Subtype.val (f.toHomeomorph.apply_symm_apply _))
      exact C.toHomeomorph.injective (Subtype.ext eq) ▸ z.2
    · intro h; rw [actF ⟨x.val,h⟩]; exact (f.toHomeomorph _).2
  have cb : C.MapsPair (edge m) (capEdge m r) := by
    intro x
    by_cases h : x.val∈face m
    · rw [actF ⟨x.val,h⟩,← face_boundary,← hCb]
      exact f.image_plBoundary hF ⟨x.val,h⟩
    · exact iff_of_false (fun hc => h ((cf x).1 ⟨hc.1,hc.2.le⟩)) (fun he => h he.1)
  have scale (x : Cube m) : (C.toHomeomorph ⟨Fin.snoc x.val 1,snoc_mem_cube.2 ⟨x.2,by norm_num⟩⟩).val =
      Fin.snoc (r • x.val) (1:ℝ) := by
    have eq := actF (e.toHomeomorph x)
    change _ = (b.toHomeomorph (e.toHomeomorph.symm (e.toHomeomorph x))).val at eq
    rw [Homeomorph.symm_apply_apply,hb] at eq; exact eq
  refine ⟨C,⟨congrArg Subtype.val hj,?_,cf,cb⟩,scale⟩
  simpa only [northPole,smul_zero] using scale (⟨0,mem_closedBall_self zero_le_one⟩ : Cube m)

/-- The exact change is realized on the whole product over any fixed base set.
Its action on each normal disk is independent of the point of the base. -/
theorem exists_ambient_rescaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ (C : PLEquiv (Cube (m+1)) (Cube (m+1)))
      (G : PLEquiv (X ×ˢ Cube (m+1)) (X ×ˢ Cube (m+1))), Change m r C ∧
      (∀ x : Cube m, (C.toHomeomorph ⟨Fin.snoc x.val 1,snoc_mem_cube.2 ⟨x.2,by norm_num⟩⟩).val =
        Fin.snoc (r • x.val) (1:ℝ)) ∧
      ∀ z : X ×ˢ Cube (m+1), (G.toHomeomorph z).val=(z.val.1,(C.toHomeomorph ⟨z.val.2,z.2.2⟩).val) := by
  obtain ⟨C,hC,scale⟩ := exists_exact (m:=m) hr hr1
  obtain ⟨G,hG⟩ := exists_product_map (PLEquiv.refl X) C
  exact ⟨C,G,hC,scale,hG⟩

end FacetRescale
end TopComb.MW.LinearFrame.LML
