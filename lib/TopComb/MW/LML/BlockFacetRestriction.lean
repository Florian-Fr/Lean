module

public import TopComb.MW.LML.BlockFacet
public import TopComb.MW.LML.AssemblyProduct

@[expose] public section

/-! # Reading the lower-rank correction on a fixed normal facet. -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k m : ℕ}

local notation "W" => fun k n : ℕ => V (k+1) × V n

def blockUnsnocLinear (k m : ℕ) : W k (m+1) →ₗ[ℝ] W k m × ℝ where
  toFun z := ((z.1,Fin.init z.2),z.2 (Fin.last m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blockSnocLinear (k m : ℕ) : W k m × ℝ →ₗ[ℝ] W k (m+1) where
  toFun z := (z.1.1,Fin.snoc z.1.2 z.2)
  map_add' x y := Prod.ext rfl (funext fun i => by refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp)
  map_smul' t x := Prod.ext rfl (funext fun i => by refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp)

theorem mem_cube_split_last (z : V (m+1)) :
    z ∈ Cube (m+1) ↔ Fin.init z ∈ Cube m ∧ z (Fin.last m) ∈ Icc (-1 : ℝ) 1 := by
  simpa only [Fin.snoc_init_self] using (snoc_mem_cube (y := Fin.init z) (t := z (Fin.last m)))

/-- Split the last normal coordinate while keeping an arbitrary base unchanged. -/
def splitBaseLast (k m : ℕ) (U : Set (V (k+1))) :
    PLEquiv (U ×ˢ Cube (m+1)) ((U ×ˢ Cube m) ×ˢ Icc (-1 : ℝ) 1) :=
  PLEquiv.ofInverse (blockUnsnocLinear k m) (blockSnocLinear k m)
    (isPLOn_continuousAffineMap (blockUnsnocLinear k m).toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (blockSnocLinear k m).toContinuousLinearMap.toContinuousAffineMap _)
    (fun z hz => ⟨⟨hz.1,((mem_cube_split_last _).1 hz.2).1⟩,((mem_cube_split_last _).1 hz.2).2⟩)
    (fun z hz => ⟨hz.1.1,snoc_mem_cube.2 ⟨hz.1.2,hz.2⟩⟩)
    (fun z _ => Prod.ext rfl (Fin.snoc_init_self _))
    (fun z _ => by
      rcases z with ⟨⟨x,y⟩,t⟩
      change ((x,Fin.init (Fin.snoc y t : V (m+1))),(Fin.snoc y t : V (m+1)) (Fin.last m)) = _
      simp only [Fin.init_snoc,Fin.snoc_last])

/-- Adjoin the identity in one normal coordinate. An off-core base change
continues to act through the original block map. -/
theorem exists_stabilize_last (a : PLEquiv (diskRim k m) (diskRim k m)) :
    ∃ b : PLEquiv (diskRim k (m+1)) (diskRim k (m+1)), ∀ z : diskRim k (m+1),
      let u : diskRim k m := ⟨(z.val.1,Fin.init z.val.2),z.2.1,((mem_cube_split_last _).1 z.2.2).1⟩
      (b.toHomeomorph z : W k (m+1)) = ((a.toHomeomorph u).val.1,
        Fin.snoc (a.toHomeomorph u).val.2 (z.val.2 (Fin.last m))) := by
  obtain ⟨P,hP⟩ := exists_product_map a (PLEquiv.refl (Icc (-1 : ℝ) 1))
  let s := splitBaseLast k m (CubeBd (k+1))
  refine ⟨(s.trans P).trans s.symm,fun z => ?_⟩
  exact congrArg (blockSnocLinear k m) (hP (s.toHomeomorph z))

def stabilizeLast (a : PLEquiv (diskRim k m) (diskRim k m)) :
    PLEquiv (diskRim k (m+1)) (diskRim k (m+1)) := (exists_stabilize_last a).choose

/-- Add the positive endpoint of the last normal coordinate. -/
def rimNorthPoint (u : diskRim k m) : diskRim k (m+1) :=
  ⟨(u.val.1,Fin.snoc u.val.2 1),u.2.1,snoc_mem_cube.2 ⟨u.2.2,by norm_num⟩⟩

theorem stabilizeLast_north (a : PLEquiv (diskRim k m) (diskRim k m)) (u : diskRim k m) :
    (stabilizeLast a).toHomeomorph (rimNorthPoint u) = rimNorthPoint (a.toHomeomorph u) := by
  apply Subtype.ext
  have h := (exists_stabilize_last a).choose_spec (rimNorthPoint u)
  simp only [rimNorthPoint,Fin.init_snoc,Fin.snoc_last] at h
  exact h

/-- Once the normal facet map is known, its inverse gives the rank-one
reduction on the entire closed rim. -/
theorem rimExtends_corrected_at_north {δ : PLEquiv (diskRim k (m+1)) (diskRim k (m+1))}
    (a : PLEquiv (diskRim k m) (diskRim k m)) (north : ∀ u : diskRim k m,
      δ.toHomeomorph (rimNorthPoint u) = rimNorthPoint (a.toHomeomorph u)) :
    RimExtends ((stabilizeLast a.symm).trans δ) := by
  apply rimExtends_of_fixes_last_facet
  intro z h
  let u : diskRim k m := ⟨(z.val.1,Fin.init z.val.2),z.2.1,((mem_cube_split_last _).1 z.2.2).1⟩
  have eq : rimNorthPoint u = z := by
    apply Subtype.ext
    exact Prod.ext rfl (by change (Fin.snoc (Fin.init z.val.2) 1 : V (m+1))=z.val.2; rw [← h,Fin.snoc_init_self])
  rw [←eq]
  change δ.toHomeomorph ((stabilizeLast a.symm).toHomeomorph (rimNorthPoint u)) = _
  rw [stabilizeLast_north,north,show a.toHomeomorph (a.symm.toHomeomorph u) = u from a.toHomeomorph.apply_symm_apply _]

/-- The north rim facet itself in the upper-rank boundary. -/
def northRim (k m : ℕ) : Set (W k (m+1)) := diskRim k (m+1) ∩ {z | z.2 (Fin.last m) = 1}

/-- Its boundary faces in the remaining normal directions. -/
def northRimEdge (k m : ℕ) : Set (W k (m+1)) := northRim k m ∩ {z | Fin.init z.2 ∈ CubeBd m}

private def northEquiv (k m : ℕ) : PLEquiv (diskRim k m) (northRim k m) :=
  let l := ContinuousLinearMap.fst ℝ (W k m) ℝ
  PLEquiv.ofInverse (X := diskRim k m) (Y := northRim k m) (fun u => blockSnocLinear k m (u,1)) (fun z => (blockUnsnocLinear k m z).1)
    ((isPLOn_continuousAffineMap (blockSnocLinear k m).toContinuousLinearMap.toContinuousAffineMap univ).comp
      ((isPLOn_id _).prodMk (isPLOn_const' (1:ℝ) _)) (mapsTo_univ _ _))
    (isPLOn_continuousAffineMap (l.comp (blockUnsnocLinear k m).toContinuousLinearMap).toContinuousAffineMap _)
    (fun u hu => ⟨(rimNorthPoint ⟨u,hu⟩).2,by change (Fin.snoc u.2 1 : V (m+1)) _=1; rw [Fin.snoc_last]⟩)
    (fun z hz => ⟨hz.1.1,((mem_cube_split_last _).1 hz.1.2).1⟩)
    (fun u _ => by
      rcases u with ⟨x,y⟩
      change (x,Fin.init (Fin.snoc y 1 : V (m+1))) = _
      rw [Fin.init_snoc])
    (fun z hz => Prod.ext rfl (by change (Fin.snoc (Fin.init z.2) 1 : V (m+1)) = z.2;
                                  rw [← show z.2 (Fin.last m) = 1 from hz.2,Fin.snoc_init_self]))

/-- Inversion preserves the very same boundary triangulation. -/
theorem IsBlockRim.symm {a : PLEquiv (diskRim k m) (diskRim k m)} (h : IsBlockRim a) :
    IsBlockRim a.symm := by
  obtain ⟨K,hK,blocks⟩ := h.blocks
  exact ⟨fun x => a.toHomeomorph.symm_apply_eq.2 (h.zero x).symm, h.side.symm,
    K,hK,fun σ hσ => (blocks σ hσ).symm⟩

/-- A block change carrying the marked north facet to itself descends to a
block change in one lower dimension. The original triangulation certifies its blocks. -/
theorem exists_north_block_correction (δ : BlockRim k (m+1))
    (hn : δ.val.MapsPair (northRim k m) (northRim k m))
    (he : δ.val.MapsPair (northRimEdge k m) (northRimEdge k m))
    (h0 : ∀ x : CubeBd (k+1), δ.val.toHomeomorph (rimNorthPoint (zeroOfRim x m)) =
      rimNorthPoint (zeroOfRim x m)) :
    ∃ a : BlockRim k m, RimExtends ((stabilizeLast a.val).trans δ.val) := by
  let e := northEquiv k m
  let R := δ.val.restrictPair inter_subset_left inter_subset_left hn
  let a := (e.trans R).trans e.symm
  have matchNorth (u : diskRim k m) : δ.val.toHomeomorph (rimNorthPoint u) = rimNorthPoint (a.toHomeomorph u) := by
    have h := congrArg Subtype.val (e.toHomeomorph.apply_symm_apply (R.toHomeomorph (e.toHomeomorph u)))
    exact Subtype.ext ((δ.val.restrictPair_apply _ _ hn (e.toHomeomorph u)).symm.trans h.symm)
  have embedInj : Function.Injective (rimNorthPoint (k := k) (m := m)) := by
    intro x y h
    have eq : (rimNorthPoint x).val = (rimNorthPoint y).val := congrArg Subtype.val h
    exact e.toHomeomorph.injective (Subtype.ext eq)
  obtain ⟨K,hK,blocks⟩ := δ.property.blocks
  have ba : IsBlockRim a := by
    refine ⟨fun x => embedInj ((matchNorth _).symm.trans (h0 x)),fun x => ?_,K,hK,fun σ hσ x => ?_⟩
    · have h := he (rimNorthPoint x)
      rw [matchNorth] at h
      have edge (u : diskRim k m) : (rimNorthPoint u).val ∈ northRimEdge k m ↔ u.val.2 ∈ CubeBd m := by
        change _ ∧ Fin.init (Fin.snoc u.val.2 1 : V (m+1)) ∈ CubeBd m ↔ _
        simp only [Fin.init_snoc, and_iff_right (show (rimNorthPoint u).val ∈ northRim k m from
          ⟨(rimNorthPoint u).2,by change (Fin.snoc u.val.2 1 : V (m+1)) _ = 1; rw [Fin.snoc_last]⟩)]
      rw [edge,edge] at h
      exact ⟨fun v => ⟨x.2.1,h.1 v.2⟩,fun v => ⟨(a.toHomeomorph x).2.1,h.2 v.2⟩⟩
    · have h := blocks σ hσ (rimNorthPoint x)
      rw [matchNorth] at h
      have eqb (u : diskRim k m) : (rimNorthPoint u).val ∈ convexHull ℝ (σ : Set (V (k+1))) ×ˢ Cube (m+1) ↔
          u.val ∈ convexHull ℝ (σ : Set (V (k+1))) ×ˢ Cube m :=
        ⟨fun v => ⟨v.1,u.2.2⟩,fun v => ⟨v.1,(rimNorthPoint u).2.2⟩⟩
      rwa [eqb,eqb] at h
  exact ⟨⟨a.symm,ba.symm⟩,rimExtends_corrected_at_north a matchNorth⟩

end TopComb.MW.LinearFrame.LML
