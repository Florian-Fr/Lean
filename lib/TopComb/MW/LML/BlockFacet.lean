module

public import TopComb.MW.Main.LMLBlockFacet
public import TopComb.MW.LML.BlockFraming
public import TopComb.Unknot.BallCollapse

@[expose] public section

/-! # Extension after fixing one coordinate facet of a block rim

The rim and the north facet of the full product together are a PL ball: in the
base and the last coordinate they form a cube with a collared boundary. A rim
map fixing their intersection extends over this boundary ball by the identity,
and then over the whole product.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti SwapModel UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k m : ℕ}

/-- The full north facet in the product ball, orthogonal to the last normal coordinate. -/
def northWall (k m : ℕ) : Set (V (k+1) × V (m+1)) :=
  (Cube (k+1) ×ˢ Cube (m+1)) ∩ {z | z.2 (Fin.last m) = 1}

private def baseCup (n : ℕ) (x : V n) : V n × ℝ := cupMap 1 1 2 ((3 : ℝ) • x)

private theorem baseCup_pl (n : ℕ) : TauCeti.IsPLOn (baseCup n) univ :=
  isPLOn_cupMap.comp (isPLOn_continuousAffineMap
    ((3 : ℝ) • ContinuousLinearMap.id ℝ (V n)).toContinuousAffineMap _) (mapsTo_univ _ _)

private theorem image_scale (n : ℕ) :
    (fun x : V n => (3 : ℝ) • x) '' Cube n = closedBall 0 (1+2) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hx]
  · intro hy
    refine ⟨(1/3 : ℝ) • y,mem_closedBall_zero_iff.2 ?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/3)]
      linarith [mem_closedBall_zero_iff.1 hy]
    · change (3:ℝ) • (1/3:ℝ) • y = y
      rw [smul_smul]; norm_num

private theorem baseCup_image (n : ℕ) : baseCup n '' Cube n = cupSet 1 1 2 := by
  change (cupMap 1 1 2 ∘ (fun x : V n => (3:ℝ) • x)) '' Cube n = _
  rw [image_comp,image_scale,image_cupMap (by norm_num)]

private theorem baseCup_inj (n : ℕ) : InjOn (baseCup n) (Cube n) := by
  apply (injOn_cupMap (by norm_num : (0:ℝ)<2) (by norm_num : (1:ℝ)*1=1)).comp
    (smul_right_injective (V n) (by norm_num : (3:ℝ) ≠ 0)).injOn
  exact fun _ hx => image_scale n ▸ mem_image_of_mem _ hx

private theorem cup_mem {n : ℕ} (x : V n) (t : ℝ) :
    (x,t) ∈ cupSet 1 1 2 ↔
    (x ∈ Cube n ∧ t=1) ∨ (x ∈ CubeBd n ∧ t ∈ Icc (-1 : ℝ) 1) := by
  simp only [cupSet, mem_ofPred_eq, Cube, CubeBd, mem_closedBall_zero_iff,
    mem_sphere_zero_iff_norm, one_mul, mem_Icc]
  constructor
  · rintro (h | ⟨hx,c,⟨hl,hu⟩,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx,by linarith,by linarith⟩
  · rintro (h | ⟨hx,hl,hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx,1-t,⟨by linarith,by linarith⟩,by ring⟩

private def facetCup (z : V (k+1) × V m) : V (k+1) × V (m+1) :=
  ((baseCup _ z.1).1, Fin.snoc z.2 (baseCup _ z.1).2)

private theorem facetCup_pl : TauCeti.IsPLOn (facetCup (k := k) (m := m)) univ := by
  have H := (baseCup_pl (k+1)).comp
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (V (k+1)) (V m)).toContinuousAffineMap univ)
    (mapsTo_univ _ _)
  have P := isPLOn_prod_iff.1 H
  have S := (isPLOn_continuousAffineMap (snocL m) univ).comp
    ((isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (V (k+1)) (V m)).toContinuousAffineMap univ).prodMk P.2)
    (mapsTo_univ _ _)
  exact P.1.prodMk S

private theorem facetCup_inj : InjOn (facetCup (k := k) (m := m)) (Cube (k+1) ×ˢ Cube m) := by
  rintro ⟨x,y⟩ hx ⟨x',y'⟩ hx' eq
  have h₀ := congrArg Prod.fst eq
  have h₁ := congrArg Prod.snd eq
  change (Fin.snoc y (baseCup _ x).2 : V (m+1)) = (Fin.snoc y' (baseCup _ x').2 : V (m+1)) at h₁
  have ht := congrFun h₁ (Fin.last m)
  simp only [Fin.snoc_last] at ht
  exact Prod.ext (baseCup_inj _ hx.1 hx'.1 (Prod.ext h₀ ht))
    (by simpa only [Fin.init_snoc] using congrArg Fin.init h₁)

private theorem facetCup_image :
    facetCup (k := k) (m := m) '' (Cube (k+1) ×ˢ Cube m) = diskRim k (m+1) ∪ northWall k m := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,eq⟩
    obtain rfl : (baseCup _ u).1=x := congrArg Prod.fst eq
    obtain rfl : Fin.snoc v (baseCup _ u).2=y := congrArg Prod.snd eq
    have hh := (cup_mem (baseCup _ u).1 (baseCup _ u).2).1 (baseCup_image _ ▸ mem_image_of_mem _ hu)
    rcases hh with hl | hl
    · exact Or.inr ⟨⟨hl.1,snoc_mem_cube.2 ⟨hv,hl.2 ▸ (by norm_num : (1:ℝ) ∈ Icc (-1) 1)⟩⟩,
        by change (Fin.snoc v (baseCup _ u).2 : V (m+1)) _ = 1; rw [Fin.snoc_last,hl.2]⟩
    · exact Or.inl ⟨hl.1,snoc_mem_cube.2 ⟨hv,hl.2⟩⟩
  · intro hh
    have hcy : y ∈ Cube (m+1) := hh.elim (fun h => h.2) (fun h => h.1.2)
    have hy : Fin.init y ∈ Cube m ∧ y (Fin.last m) ∈ Icc (-1 : ℝ) 1 := by
      apply snoc_mem_cube.1
      simpa only [Fin.snoc_init_self] using hcy
    have hc : (x,y (Fin.last m)) ∈ cupSet 1 1 2 := (cup_mem x _).2 (hh.elim
      (fun h => Or.inr ⟨h.1,hy.2⟩) (fun h => Or.inl ⟨h.1.1,h.2⟩))
    obtain ⟨u,hu,eq⟩ := (baseCup_image _).ge hc
    refine ⟨(u,Fin.init y),⟨hu,hy.1⟩,?_⟩
    change ((baseCup _ u).1,Fin.snoc (Fin.init y) (baseCup _ u).2) = (x,y)
    rw [eq,Fin.snoc_init_self]

/-- The prescribed rim and the entire north facet form one full-dimensional PL ball
in the boundary of the product. -/
theorem rim_union_northWall_ball (k m : ℕ) :
    IsPLBallE (k+1+m) (diskRim k (m+1) ∪ northWall k m) := by
  have hB := cupProduct_ball (k := k) (q := m) (ca := 0)
  exact hB.of_plEquiv (PLEquiv.ofInjOn' hB.isCompactPolyhedron' (facetCup_pl.mono (subset_univ _))
    facetCup_inj facetCup_image)

private theorem northWall_poly : IsCompactPolyhedron (northWall k m) := by
  have hP := cupProduct_ball (k := k) (q := m+1) (ca := 0)
  let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) (Fin.last m)).comp
    (ContinuousLinearMap.snd ℝ (V (k+1)) (V (m+1)))
  have hs : IsCompactPolyhedron ({1} : Set ℝ) := by
    simpa using isCompactPolyhedron_convexHull_finset ({1} : Finset ℝ)
  exact hP.isCompactPolyhedron'.inter_preimage (isPLOn_continuousAffineMap l.toContinuousAffineMap _) hs

/-- A rim automorphism fixing one disk facet of every normal fiber extends pointwise
over the full product of disks. No block or base-preservation hypothesis is needed. -/
theorem rimExtends_of_fixes_last_facet (δ : PLEquiv (diskRim k (m+1)) (diskRim k (m+1)))
    (fixed : ∀ z : diskRim k (m+1), z.val.2 (Fin.last m) = 1 → δ.toHomeomorph z = z) :
    RimExtends δ := by
  have hB := cupProduct_ball (k := k) (q := m+1) (ca := 0)
  have hA := rim_union_northWall_ball k m
  have sub : diskRim k (m+1) ∪ northWall k m ⊆
      plBoundary (k+1+(m+1)) (Cube (k+1) ×ˢ Cube (m+1)) := by
    intro z h
    rcases h with h | h
    · exact (cupProduct_boundary_iff (q := m+1) (ca := 0) (diskRim_subset h)).2 (Or.inl h.1)
    · apply (cupProduct_boundary_iff (q := m+1) (ca := 0) h.1).2
      refine Or.inr (mem_sphere_iff_exists.2 ⟨mem_closedBall_iff_abs.1 h.1.2,Fin.last m,?_⟩)
      rw [h.2,abs_one]
  have hR : IsCompactPolyhedron (diskRim k (m+1)) := isCompactPolyhedron_prod
    (TopComb.MW.L4.isCompactPolyhedron_sphere _) (isCell_closedBall _).isCompactPolyhedron
  obtain ⟨f,fr,_⟩ := PLEquiv.exists_union hR northWall_poly δ (PLEquiv.refl _)
    (fun z hz h => congrArg Subtype.val (fixed ⟨z,hz⟩ h.2))
    (fun z h => ⟨z,h.1,h.2,(congrArg Subtype.val (fixed ⟨z,h.1⟩ h.2.2)).symm⟩)
  rw [show k+1+(m+1) = (k+m)+2 by omega] at hB sub
  rw [show k+1+m=(k+m)+1 by omega] at hA
  obtain ⟨H,hH⟩ := TopComb.MW.LML.extend_boundary_facet hB hA sub f
  exact ⟨H,fun x => (hH ⟨x,Or.inl x.2⟩).trans (fr _ x.2)⟩

end TopComb.MW.LinearFrame.LML
