module

public import TopComb.MW.LML.TubeEquatorBounded
public import TopComb.MW.LML.TubeEquatorMarkedFilling

@[expose] public section

/-! # From a stable disk germ in cap coordinates to the marked physical filling -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- A compactification over a base with marked boundary preserves that boundary
while agreeing exactly with the original stable change on a small closed disk. -/
theorem exists_bounded_zero_on_face {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B K : Set E} {n : ℕ} {U V' : Set (E × V n)}
    (hB : IsCompactPolyhedron B) (hK : IsCompactPolyhedron K) (kb : K ⊆ B)
    (hU : IsCompactPolyhedron U) (us : U ⊆ B ×ˢ Cube n) (vs : V' ⊆ B ×ˢ Cube n) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk B n σ ⊆ U ∩ V')
    (zero : ∀ z : U, z.val.2=0 → (g.toHomeomorph z).val=z.val)
    (mark : g.MapsPair (K ×ˢ Cube n) (K ×ˢ Cube n)) :
    ∃ (F : PLEquiv (B ×ˢ Cube n) (B ×ˢ Cube n)) (r : ℝ), 0<r ∧ r<1 ∧
      ∃ sub : normalDisk B n r ⊆ U,
        (∀ z : normalDisk B n r, (F.toHomeomorph ⟨z.val,us (sub z.2)⟩).val=(g.toHomeomorph ⟨z.val,sub z.2⟩).val) ∧
        F.MapsPair (K ×ˢ Cube n) (K ×ˢ Cube n) := by
  let A := B ×ˢ {(0 : V n)}
  have hA : IsCompactPolyhedron A := isCompactPolyhedron_prod hB (isPLBall_singleton (0:V n)).isCompactPolyhedron'
  have sub : A ⊆ B ×ˢ Cube n := fun z h => ⟨h.1,(show z.2=0 from h.2).symm ▸ mem_closedBall_self zero_le_one⟩
  have ret : g.MapsPair A A := by
    intro z
    constructor
    · intro h
      let y := g.toHomeomorph z
      have yu : y.val ∈ U := (margin ⟨h.1,(show y.val.2=0 from h.2).symm ▸ mem_closedBall_self hσ.le⟩).1
      have eq : g.toHomeomorph ⟨y.val,yu⟩=y := Subtype.ext (zero _ h.2)
      exact (congrArg Subtype.val (g.toHomeomorph.injective eq)) ▸ h
    · intro h
      exact (zero z h.2).symm ▸ h
  have support : SupportsShell B n A := by
    intro r hr _ z t ht h
    have hz : cubeShellMap r (z.val.2,t) = 0 := h.2
    have eq := norm_cubeShellMap hr ht ⟨z.val.2,z.2.2⟩
    rw [hz,norm_zero] at eq
    exact ((hr.trans_le ht.1).ne eq).elim
  obtain ⟨F,r,hr,h1,du,agree,_,block⟩ := exists_bounded_germ hB hU us vs g hσ margin hA sub Subset.rfl ret
    (fun z h => zero z h.2) support (fun _ : Unit => K) (fun _ => hK) (fun _ => kb) (fun _ => mark)
  exact ⟨F,r,hr,h1,du,agree,block ()⟩

/-- A true stable chart germ over the angular cap supplies a filling in the
original rank. Only its values near the rim zero section are compared. The
result recovers the prescribed compact boundary map everywhere and fixes the
longitudinal half-diameter over the entire cap. -/
theorem exists_markedFilling_of_diskGerm {k m r : ℕ} (dim : k+3 ≤ m) (codim : 4 ≤ m)
    (f : PLEquiv (diskRim k m) (diskRim k m)) (u : CubeBd m)
    (ray : ∀ z : diskRim k m, z.val.2 ∈ poleRay u.val → f.toHomeomorph z=z)
    {U V' : Set ((V (k+1)) × V (m+r))} (hU : IsCompactPolyhedron U)
    (us : U ⊆ Cube (k+1) ×ˢ Cube (m+r)) (vs : V' ⊆ Cube (k+1) ×ˢ Cube (m+r)) (g : PLEquiv U V')
    {σ : ℝ} (hσ : 0<σ) (margin : normalDisk (Cube (k+1)) (m+r) σ ⊆ U ∩ V')
    (zero : ∀ z : U, z.val.2=0 → (g.toHomeomorph z).val=z.val)
    (wall : g.MapsPair (diskRim k (m+r)) (diskRim k (m+r)))
    {η : ℝ} (hη : 0<η) (raw : ∀ z : diskRim k (m+r), ‖z.val.2‖ ≤ η → ∀ h : z.val ∈ U,
      (g.toHomeomorph ⟨z.val,h⟩).val=((stabilizeMany f r).toHomeomorph z).val) :
    ∃ H : PLEquiv (Cube (k+1) ×ˢ Cube m) (Cube (k+1) ×ˢ Cube m),
      (∀ z : diskRim k m, (H.toHomeomorph ⟨z.val,diskRim_subset z.2⟩).val=(f.toHomeomorph z).val) ∧
      ∀ z : Cube (k+1) ×ˢ Cube m, z.val.2 ∈ poleRay u.val → H.toHomeomorph z=z := by
  obtain ⟨G,a,ha,_,sub,agree,mark⟩ := exists_bounded_zero_on_face (isCell_closedBall _).isCompactPolyhedron
    (TopComb.MW.L4.isCompactPolyhedron_sphere _) sphere_subset_closedBall hU us vs g hσ margin zero wall
  let b := G.restrictPair diskRim_subset diskRim_subset mark
  have stable : RimExtends b := ⟨G,fun z => (G.restrictPair_apply diskRim_subset diskRim_subset mark z).symm⟩
  apply exists_markedFilling_of_stableGerm dim codim f u ray b stable (ρ:=min η a) (lt_min hη ha)
  intro z hz
  let w : normalDisk (Cube (k+1)) (m+r) a := ⟨z.val,sphere_subset_closedBall z.2.1,
    mem_closedBall_zero_iff.2 (hz.trans (min_le_right _ _))⟩
  exact Subtype.ext (((raw z (hz.trans (min_le_left _ _)) (sub w.2)).symm.trans (agree w).symm).trans
    (G.restrictPair_apply diskRim_subset diskRim_subset mark z).symm)

end TopComb.MW.LinearFrame.LML.TubeEquator
