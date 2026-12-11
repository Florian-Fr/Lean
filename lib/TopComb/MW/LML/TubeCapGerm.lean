module

public import TopComb.MW.Main.LMLTubeOverlap
public import TopComb.MW.LML.TubeEquatorBoundedShell

@[expose] public section

/-! # Restricting a physical sphere map to a uniform germ over a closed angular cap -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Filter Metric Topology TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {B K : Set E} {n : ℕ}

/-- The compact coordinate change over a base with a marked boundary. Both
coordinate domains contain one whole disk of common positive radius. -/
structure MarkedCapGerm (B K : Set E) (n : ℕ) where
  source : Set (E × V n)
  target : Set (E × V n)
  source_poly : IsCompactPolyhedron source
  source_sub : source ⊆ B ×ˢ Cube n
  target_sub : target ⊆ B ×ˢ Cube n
  change : PLEquiv source target
  margin : ∃ σ : ℝ, 0 < σ ∧ TubeEquator.normalDisk B n σ ⊆ source ∩ target
  zero : ∀ z : source, z.val.2 = 0 → (change.toHomeomorph z).val = z.val
  wall : change.MapsPair (K ×ˢ Cube n) (K ×ˢ Cube n)

/-- The marked base point in the full product. -/
def capCenter (n : ℕ) (x : B) : B ×ˢ Cube n := ⟨(x.val,0),x.2,mem_closedBall_self zero_le_one⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A condition valid near every zero of a compact base holds on one disk of
positive radius, measured only in the normal coordinates. -/
private theorem exists_uniform_cap_radius (hB : IsCompact B) {Z : Set (B ×ˢ Cube n)}
    (localAt : ∀ x : B, Z ∈ 𝓝 (capCenter n x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : B ×ˢ Cube n, ‖z.val.2‖ ≤ r → z ∈ Z := by
  let : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have cont : Continuous (capCenter (B:=B) n) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  obtain ⟨r,hr,sub⟩ := (isCompact_range cont).exists_cthickening_subset_open isOpen_interior (by
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.2 (localAt x))
  refine ⟨r,hr,fun z hz => interior_subset (sub ?_)⟩
  let x : B := ⟨z.val.1,z.2.1⟩
  apply mem_cthickening_of_dist_le z (capCenter n x) r _ (mem_range_self x)
  simpa [capCenter,x,Subtype.dist_eq,Prod.dist_eq] using hz

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem uniform_cap_disk (hB : IsCompact B) {Z : Set (B ×ˢ Cube n)}
    (localAt : ∀ x : B, Z ∈ 𝓝 (capCenter n x)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : B ×ˢ Cube n, ‖z.val.2‖ ≤ r → z ∈ Z := by
  obtain ⟨r,hr,h⟩ := exists_uniform_cap_radius hB localAt
  exact ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,fun z hz => h z (hz.trans (min_le_left _ _))⟩

omit [FiniteDimensional ℝ F] in
/-- A global sphere map written in a cap chart. The forward and inverse chart
membership is required only near each center. The forward wall comparison
likewise need hold only in those neighborhoods. -/
theorem exists_markedCapGerm_of_chart {N S Wall : Set F} (hB : IsCompactPolyhedron B)
    (e : PLEquiv (B ×ˢ Cube n) N) (ns : N ⊆ S) (Fmap : PLEquiv S S)
    (center : ∀ x : B, Fmap.toHomeomorph ⟨(e.toHomeomorph (capCenter n x)).val,ns (e.toHomeomorph _).2⟩ =
      ⟨(e.toHomeomorph (capCenter n x)).val,ns (e.toHomeomorph _).2⟩)
    (wall : ∀ z : B ×ˢ Cube n, (e.toHomeomorph z).val ∈ Wall ↔ z.val.1 ∈ K)
    (forward : ∀ x : B, ∀ᶠ z in 𝓝 (capCenter n x),
      let y := Fmap.toHomeomorph ⟨(e.toHomeomorph z).val,ns (e.toHomeomorph z).2⟩
      y.val ∈ N ∧ (y.val ∈ Wall ↔ z.val.1 ∈ K))
    (back : ∀ x : B, ∀ᶠ z in 𝓝 (capCenter n x),
      (Fmap.toHomeomorph.symm ⟨(e.toHomeomorph z).val,ns (e.toHomeomorph z).2⟩).val ∈ N) :
    ∃ C : MarkedCapGerm B K n, ∀ z : C.source,
      (e.toHomeomorph ⟨(C.change.toHomeomorph z).val,C.target_sub (C.change.toHomeomorph z).2⟩).val =
      (Fmap.toHomeomorph ⟨(e.toHomeomorph ⟨z.val,C.source_sub z.2⟩).val,ns (e.toHomeomorph _).2⟩).val := by
  let P := B ×ˢ Cube n
  let N' := {y | ∃ z : S, z.val ∈ N ∧ y = (Fmap.toHomeomorph z).val}
  let f := e.trans (Fmap.restrictPair ns (Fmap.image_subset N) (Fmap.mapsPair_image N))
  have fv (z : P) : (f.toHomeomorph z).val =
      (Fmap.toHomeomorph ⟨(e.toHomeomorph z).val,ns (e.toHomeomorph z).2⟩).val :=
    Fmap.restrictPair_apply ns (Fmap.image_subset N) (Fmap.mapsPair_image N) (e.toHomeomorph z)
  let A := overlapDomain f (N' ∩ N)
  let D := overlapDomain e (N' ∩ N)
  obtain ⟨g,hg⟩ := exists_overlapChange f e (C:=N' ∩ N) inter_subset_left inter_subset_right
  have asub : A ⊆ P := f.symm.image_subset _
  have dsub : D ⊆ P := e.symm.image_subset _
  have eval (z : A) : (e.toHomeomorph ⟨(g.toHomeomorph z).val,dsub (g.toHomeomorph z).2⟩).val =
      (Fmap.toHomeomorph ⟨(e.toHomeomorph ⟨z.val,asub z.2⟩).val,ns (e.toHomeomorph _).2⟩).val :=
    (hg z).symm.trans (fv _)
  obtain ⟨r,hr,h1,hfor⟩ := uniform_cap_disk (n:=n) hB.isCompact forward
  let U := TubeEquator.normalDisk B n r
  have up : U ⊆ P := fun _ z => ⟨z.1,mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).trans h1)⟩
  have ua : U ⊆ A := by
    intro z hz
    apply (overlapDomain_iff f _ ⟨z,up hz⟩).2
    exact ⟨(f.toHomeomorph ⟨z,up hz⟩).2,(fv ⟨z,up hz⟩) ▸ (hfor ⟨z,up hz⟩ (mem_closedBall_zero_iff.1 hz.2)).1⟩
  have upoly : IsCompactPolyhedron U := isCompactPolyhedron_prod hB (isCell_closedBall_zero r).isCompactPolyhedron
  let V' := {y | ∃ z : A, z.val ∈ U ∧ y = (g.toHomeomorph z).val}
  let c := g.restrictPair ua (g.image_subset U) (g.mapsPair_image U)
  have vp : V' ⊆ P := (g.image_subset U).trans dsub
  have cv (z : U) : (c.toHomeomorph z).val = (g.toHomeomorph ⟨z.val,ua z.2⟩).val := g.restrictPair_apply ua (g.image_subset U) (g.mapsPair_image U) z
  have physical (z : U) : (e.toHomeomorph ⟨(c.toHomeomorph z).val,vp (c.toHomeomorph z).2⟩).val =
      (Fmap.toHomeomorph ⟨(e.toHomeomorph ⟨z.val,up z.2⟩).val,ns (e.toHomeomorph _).2⟩).val :=
    (congrArg (fun t : P => (e.toHomeomorph t).val) (show (⟨(c.toHomeomorph z).val,vp (c.toHomeomorph z).2⟩ : P) =
      ⟨(g.toHomeomorph ⟨z.val,ua z.2⟩).val,dsub (g.toHomeomorph _).2⟩ from Subtype.ext (cv z))).trans (eval ⟨z.val,ua z.2⟩)
  have zfix (z : U) (hz : z.val.2=0) : (c.toHomeomorph z).val=z.val := by
    obtain ⟨⟨x,y⟩,hx,hy⟩ := z
    change y=0 at hz
    subst y
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext
      ((physical ⟨(x,0),hx,hy⟩).trans (congrArg Subtype.val (center ⟨x,hx⟩)))))
  have centers (x : B) : (capCenter n x).val ∈ U := ⟨x.2,mem_closedBall_self hr.le⟩
  have dv (x : B) : (capCenter n x).val ∈ V' := by
    let z : U := ⟨(capCenter n x).val,centers x⟩
    exact zfix z rfl ▸ (c.toHomeomorph z).2
  have around (x : B) : {z : P | z.val ∈ V'} ∈ 𝓝 (capCenter n x) := by
    let u := capCenter n x
    have hd : {z : P | z.val ∈ D} ∈ 𝓝 u := by
      filter_upwards [back x] with z hz
      apply (overlapDomain_iff e _ z).2
      let y : S := ⟨(e.toHomeomorph z).val,ns (e.toHomeomorph z).2⟩
      exact ⟨⟨Fmap.toHomeomorph.symm y,hz,
        congrArg (fun w : S => w.val) (Fmap.toHomeomorph.apply_symm_apply y).symm⟩,(e.toHomeomorph z).2⟩
    let w : D := ⟨u.val,g.image_subset U (dv x)⟩
    have gi : (g.toHomeomorph.symm w).val = u.val := by
      let z : U := ⟨u.val,centers x⟩
      have rflCenter : g.toHomeomorph ⟨u.val,ua z.2⟩ = w := Subtype.ext ((cv z).symm.trans (zfix z rfl))
      exact congrArg Subtype.val (g.toHomeomorph.symm_apply_eq.2 rflCenter.symm)
    obtain ⟨v,-,hv,-,hv',-⟩ := g.symm.exists_maps
    have tends : ContinuousOn v D := hv.continuousOn
    have vzero : (v u.val).2 = 0 := congrArg Prod.snd ((hv' w).trans gi)
    have small : ‖(v u.val).2‖ ∈ Iio r := by
      change ‖(v u.val).2‖ < r
      rw [vzero,norm_zero]
      exact hr
    have openPre : {y | ‖(v y).2‖ < r} ∈ 𝓝[D] u.val :=
      ((tends _ w.2).snd.norm : Tendsto (fun y => ‖(v y).2‖) (𝓝[D] u.val) (𝓝 ‖(v u.val).2‖))
        (isOpen_Iio.mem_nhds small)
    have tend : Tendsto (Subtype.val : P → _) (𝓝 u) (𝓝[D] u.val) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,hd⟩
    filter_upwards [hd,tend openPre] with z hD hlt
    let y : D := ⟨z.val,hD⟩
    let pre := g.toHomeomorph.symm y
    have hx : pre.val ∈ U := ⟨(asub pre.2).1,mem_closedBall_zero_iff.2 (by
      change ‖(v z.val).2‖ < r at hlt
      rw [hv' y] at hlt
      exact hlt.le)⟩
    exact ⟨pre,hx,congrArg Subtype.val (g.toHomeomorph.apply_symm_apply y).symm⟩
  obtain ⟨σ,hσ,σ1,vσ⟩ := uniform_cap_disk hB.isCompact around
  refine ⟨⟨U,V',upoly,up,vp,c,⟨min σ r,lt_min hσ hr,?_⟩,zfix,?_⟩,physical⟩
  · intro z hz
    have norm := mem_closedBall_zero_iff.1 hz.2
    exact ⟨⟨hz.1,mem_closedBall_zero_iff.2 (norm.trans (min_le_right _ _))⟩,
      vσ ⟨z,hz.1,mem_closedBall_zero_iff.2 ((norm.trans (min_le_left _ _)).trans σ1)⟩ (norm.trans (min_le_left _ _))⟩
  · intro z
    have hc := (wall ⟨(c.toHomeomorph z).val,vp (c.toHomeomorph z).2⟩).symm
    rw [physical z] at hc
    exact (and_iff_left (vp (c.toHomeomorph z).2).2).trans (hc.trans
      (((hfor ⟨z.val,up z.2⟩ (mem_closedBall_zero_iff.1 z.2.2)).2).trans (and_iff_left (up z.2).2).symm))

end TopComb.MW.LinearFrame.LML
