module

public import TopComb.MW.Main.LMLBlockFacet
public import TopComb.MW.Main.LMLMarkedFaceCenter
public import TopComb.MW.LML.AssemblyProduct
public import TopComb.MW.LML.GeneralPositionWindow
public import TopComb.MW.LML.TubeSphereCap

@[expose] public section

/-! # Relative meridian moves in a base block times a transverse sphere

Two parametrized disks in a simplex block times a sphere, meeting the base boundary
properly and agreeing there, can be matched relative to that boundary. The projections
of both disks omit a sphere cap, making the supported move one of proper disks
in a ball.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Module TauCeti TopComb

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A product of two PL balls is a ball, with boundary the union of the two
products with one boundary factor. The formula holds for balls embedded in
arbitrary finite-dimensional model spaces. -/
theorem blockProduct_ball_boundary {a b : ℕ} {P : Set E} {Q : Set F}
    (hP : IsPLBallE a P) (hQ : IsPLBallE b Q) :
    IsPLBallE (a+b) (P ×ˢ Q) ∧ ∀ z : P ×ˢ Q,
      (z : E × F) ∈ plBoundary (a+b) (P ×ˢ Q) ↔
        z.val.1 ∈ plBoundary a P ∨ z.val.2 ∈ plBoundary b Q := by
  have sets : Cube a ×ˢ Cube b = closedBall (0 : V a × V b) 1 := by
    ext z
    simp only [mem_prod,Cube,mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
  have hc : IsPLBallE (a+b) (Cube a ×ˢ Cube b) := sets.symm ▸ isPLBall_closedBall_prod a b
  have hbd : plBoundary (a+b) (Cube a ×ˢ Cube b) = sphere 0 1 := by
    rw [plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) hc (sets ▸ isClosed_closedBall),
      sets,frontier_closedBall _ one_ne_zero]
  let e := (isPLBall_closedBall a).some.symm.trans hP.some
  let f := (isPLBall_closedBall b).some.symm.trans hQ.some
  obtain ⟨G,hG⟩ := exists_product_map e f
  refine ⟨hc.of_plEquiv G,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := G.toHomeomorph.surjective z
  have eS := e.image_plBoundary (isPLBall_closedBall a) ⟨x.val.1,x.2.1⟩
  have fS := f.image_plBoundary (isPLBall_closedBall b) ⟨x.val.2,x.2.2⟩
  rw [plBoundary_closedBall] at eS fS
  rw [G.image_plBoundary hc, hbd, hG, eS, fS]
  simp only [mem_sphere_zero_iff_norm, Prod.norm_def]
  have hl := mem_closedBall_zero_iff.1 x.2.1
  have hr := mem_closedBall_zero_iff.1 x.2.2
  grind

/-- A pole move is supported on a single ball disjoint from a transverse cap.
The statement includes vertex blocks, where the prescribed disk is an interior point. -/
theorem exists_supported_block_pole_move {d m : ℕ} (hlt : d ≤ m) (hc : 3 ≤ m+1)
    {B : Set E} {S : Set F} {X Y : Set (E × F)}
    (hB : IsPLBallE d B) (hS : IsPLSphere (m+1) S) (hX : IsPLBallE d X) (hY : IsPLBallE d Y)
    (xs : X ⊆ B ×ˢ S) (ys : Y ⊆ B ×ˢ S)
    (xp : ∀ x : X, (x : E × F) ∈ plBoundary d X ↔ x.val.1 ∈ plBoundary d B)
    (yp : ∀ y : Y, (y : E × F) ∈ plBoundary d Y ↔ y.val.1 ∈ plBoundary d B)
    (f : PLEquiv X Y) (eq : ∀ x : X, x.val.1 ∈ plBoundary d B → (f.toHomeomorph x : E × F) = x) :
    ∃ (p : F) (C : PoleCap (m+1) S (Prod.snd '' (X ∪ Y)) p) (M : PLEquiv (B ×ˢ C.main) (B ×ˢ C.main)),
      (∀ z : B ×ˢ C.main, z.val ∈ plBoundary (d+(m+1)) (B ×ˢ C.main) → M.toHomeomorph z = z) ∧
      ∀ x : X, ∃ h : x.val ∈ B ×ˢ C.main, (M.toHomeomorph ⟨x,h⟩ : E × F) = f.toHomeomorph x := by
  let K := Prod.snd '' (X ∪ Y)
  have hK : IsClosed K := ((hX.isCompactPolyhedron'.isCompact.union hY.isCompactPolyhedron'.isCompact).image continuous_snd).isClosed
  have hKS : K ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.elim (fun hx => (xs hx).2) (fun hy => (ys hy).2)
  have hdim : DimLE K m := by
    let L := ContinuousLinearMap.snd ℝ E F
    have hm := ((TopComb.MW.LML.dimLE_of_isPLBall hX).union (TopComb.MW.LML.dimLE_of_isPLBall hY)).image L.toLinearMap.toAffineMap
    exact hm.mono Subset.rfl (by exact_mod_cast hlt)
  obtain ⟨p,⟨C⟩⟩ := exists_poleCap_of_dim hS hK hKS hdim
  obtain ⟨hMain,bdMain⟩ := blockProduct_ball_boundary hB C.main_ball
  have projX (x : X) : x.val.2 ∈ C.main \ plBoundary (m+1) C.main :=
    C.track ⟨x,Or.inl x.2,rfl⟩
  have projY (y : Y) : y.val.2 ∈ C.main \ plBoundary (m+1) C.main :=
    C.track ⟨y,Or.inr y.2,rfl⟩
  have px : IsProperBallPair (d+(m+1)) d (B ×ˢ C.main) X := by
    refine ⟨⟨hMain,hX,fun x hx => ⟨(xs hx).1,(projX ⟨x,hx⟩).1⟩⟩,?_⟩
    ext z
    constructor
    · rintro ⟨h,hb⟩
      exact (xp ⟨z,h⟩).2 (((bdMain ⟨_,(xs h).1,(projX ⟨_,h⟩).1⟩).1 hb).resolve_right (projX ⟨_,h⟩).2)
    · intro hb
      have h := plBoundary_subset _ _ hb
      exact ⟨h,(bdMain ⟨_,(xs h).1,(projX ⟨_,h⟩).1⟩).2 (Or.inl ((xp ⟨_,h⟩).1 hb))⟩
  have py : IsProperBallPair (d+(m+1)) d (B ×ˢ C.main) Y := by
    refine ⟨⟨hMain,hY,fun y hy => ⟨(ys hy).1,(projY ⟨y,hy⟩).1⟩⟩,?_⟩
    ext z
    constructor
    · rintro ⟨h,hb⟩
      exact (yp ⟨z,h⟩).2 (((bdMain ⟨_,(ys h).1,(projY ⟨_,h⟩).1⟩).1 hb).resolve_right (projY ⟨_,h⟩).2)
    · intro hb
      have h := plBoundary_subset _ _ hb
      exact ⟨h,(bdMain ⟨_,(ys h).1,(projY ⟨_,h⟩).1⟩).2 (Or.inl ((yp ⟨_,h⟩).1 hb))⟩
  by_cases hd : 0 < d
  · obtain ⟨M,mB,mX⟩ := TopComb.MW.LML.exists_match_proper_disks hd (by omega) px py f (fun x h =>
      eq x (((bdMain ⟨x,px.1.2.2 x.2⟩).1 h).resolve_right (projX x).2))
    exact ⟨p,C,M,mB,fun x => ⟨px.1.2.2 x.2,mX x⟩⟩
  · have dd : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    obtain ⟨x,hx⟩ := hX.eq_singleton_of_zero
    obtain ⟨y,hy⟩ := hY.eq_singleton_of_zero
    let u : X := ⟨x,hx.symm ▸ mem_singleton x⟩
    let v : Y := ⟨y,hy.symm ▸ mem_singleton y⟩
    let u' : B ×ˢ C.main := ⟨x,px.1.2.2 u.2⟩
    let v' : B ×ˢ C.main := ⟨y,py.1.2.2 v.2⟩
    have hxb : x ∉ plBoundary (m+1) (B ×ˢ C.main) := by
      intro h
      have hh : x ∈ plBoundary 0 X := px.2.le ⟨u.2,by simpa using h⟩
      rwa [plBoundary_zero] at hh
    have hyb : y ∉ plBoundary (m+1) (B ×ˢ C.main) := by
      intro h
      have hh : y ∈ plBoundary 0 Y := py.2.le ⟨v.2,by simpa using h⟩
      rwa [plBoundary_zero] at hh
    obtain ⟨M,hm,hb⟩ := TopComb.MW.LML.MarkedFace.move_ball_point (by simpa using hMain : IsPLBallE (m+1) (B ×ˢ C.main))
      (p := u') (q := v') hxb hyb
    refine ⟨p,C,M,by simpa using hb,fun a => ⟨px.1.2.2 a.2,?_⟩⟩
    have au : a = u := Subtype.ext (hx ▸ a.2 : a.val ∈ ({x} : Set (E × F)))
    have av : (f.toHomeomorph a).val = y := hy ▸ (f.toHomeomorph a).2
    rw [av,au]
    exact congrArg Subtype.val hm

/-- Correct a prescribed meridian inside one base block, fixing its entire vertical
boundary. The domain and image of the meridian are supplied as actual PL disks. -/
theorem exists_block_pole_move {d m : ℕ} (_hd : 0 < d) (hlt : d ≤ m) (hc : 3 ≤ m+1)
    {B : Set E} {S : Set F} {X Y : Set (E × F)}
    (hB : IsPLBallE d B) (hS : IsPLSphere (m+1) S) (hX : IsPLBallE d X) (hY : IsPLBallE d Y)
    (xs : X ⊆ B ×ˢ S) (ys : Y ⊆ B ×ˢ S)
    (xp : ∀ x : X, (x : E × F) ∈ plBoundary d X ↔ x.val.1 ∈ plBoundary d B)
    (yp : ∀ y : Y, (y : E × F) ∈ plBoundary d Y ↔ y.val.1 ∈ plBoundary d B)
    (f : PLEquiv X Y) (eq : ∀ x : X, x.val.1 ∈ plBoundary d B → (f.toHomeomorph x : E × F) = x) :
    ∃ H : PLEquiv (B ×ˢ S) (B ×ˢ S),
      (∀ z : B ×ˢ S, z.val.1 ∈ plBoundary d B → H.toHomeomorph z = z) ∧
      ∀ x : X, (H.toHomeomorph ⟨x,xs x.2⟩ : E × F) = f.toHomeomorph x := by
  obtain ⟨_,C,M,mB,mX⟩ := exists_supported_block_pole_move hlt hc hB hS hX hY xs ys xp yp f eq
  obtain ⟨hMain,bdMain⟩ := blockProduct_ball_boundary hB C.main_ball
  obtain ⟨hCap,_⟩ := blockProduct_ball_boundary hB C.cap_ball
  have shared {z : E × F} (hm : z ∈ B ×ˢ C.main) (hh : z ∈ B ×ˢ C.cap) :
      M.toHomeomorph ⟨z,hm⟩ = ⟨z,hm⟩ :=
    mB _ ((bdMain _).2 (Or.inr (C.main_cap.le ⟨hm.2,hh.2⟩)))
  obtain ⟨u,um,uc⟩ := PLEquiv.exists_union hMain.isCompactPolyhedron' hCap.isCompactPolyhedron'
    M (PLEquiv.refl _) (fun _ hm hh => congrArg Subtype.val (shared hm hh))
    (fun z hz => ⟨z,hz.1,hz.2,(congrArg Subtype.val (shared hz.1 hz.2)).symm⟩)
  have un : B ×ˢ C.main ∪ B ×ˢ C.cap = B ×ˢ S := by rw [← prod_union, C.union_eq]
  refine ⟨u.cast un un,fun z hz => ?_,fun x => ?_⟩
  · apply Subtype.ext
    rw [PLEquiv.cast_apply]
    have h := C.union_eq.ge z.2.2
    rcases h with hm | hh
    · exact (um _ ⟨z.2.1,hm⟩).trans (congrArg Subtype.val (mB _ ((bdMain _).2 (Or.inl hz))))
    · exact uc _ ⟨z.2.1,hh⟩
  · obtain ⟨hx,he⟩ := mX x
    rw [PLEquiv.cast_apply,um _ hx]
    exact he

end TopComb.MW.LinearFrame.LML
