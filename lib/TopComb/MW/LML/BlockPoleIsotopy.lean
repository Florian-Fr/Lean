module

public import TopComb.MW.LML.BlockPoleMove
public import TopComb.MW.LML.AssemblyAlexander

@[expose] public section

/-! # Parametrized meridian moves relative to a block horn

The meridian correction in one base block is realized by a PL isotopy supported
in the ball left after deleting a transverse cap. The whole bottom and the vertical
boundary of the base stay fixed.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar

local notation "I" => Icc (0 : ℝ) 1

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The PL Alexander isotopy on an arbitrary embedded PL ball. -/
theorem exists_ball_alexander {d : ℕ} {B : Set E} (hB : IsPLBallE d B) (M : PLEquiv B B)
    (fix : ∀ z : B, z.val ∈ plBoundary d B → M.toHomeomorph z = z) :
    ∃ V : PLEquiv (B ×ˢ I) (B ×ˢ I),
      (∀ z : B ×ˢ I, (V.toHomeomorph z).val.2 = z.val.2) ∧
      (∀ z : B ×ˢ I, z.val.2 = 0 → V.toHomeomorph z = z) ∧
      (∀ z : B ×ˢ I, z.val.2 = 1 → (V.toHomeomorph z).val.1 = M.toHomeomorph ⟨z.val.1,z.2.1⟩) ∧
      ∀ z : B ×ˢ I, z.val.1 ∈ plBoundary d B → V.toHomeomorph z = z := by
  let f := (isPLBall_closedBall d).some.symm.trans hB.some
  let m := (f.trans M).trans f.symm
  have bd (x : Cube d) : (f.toHomeomorph x).val ∈ plBoundary d B ↔ x.val ∈ CubeBd d := by
    have h := f.image_plBoundary (isPLBall_closedBall d) x
    rwa [plBoundary_closedBall] at h
  obtain ⟨A,atime,a₀,a₁,ab,_⟩ := exists_alexander_concordance m (fun x hx => by
    change (f.toHomeomorph.symm (M.toHomeomorph (f.toHomeomorph _)) : Fin d → ℝ) = _
    rw [fix _ ((bd _).2 hx),Homeomorph.symm_apply_apply])
  obtain ⟨P,pf⟩ := exists_product_map f (PLEquiv.refl I)
  let V := (P.symm.trans A).trans P
  have vf (z : Cube d ×ˢ I) : V.toHomeomorph (P.toHomeomorph z) = P.toHomeomorph (A.toHomeomorph z) := by
    change P.toHomeomorph (A.toHomeomorph (P.toHomeomorph.symm (P.toHomeomorph z))) = _
    rw [Homeomorph.symm_apply_apply]
  have fst (z : Cube d ×ˢ I) : (P.toHomeomorph z).val.1 = f.toHomeomorph ⟨z.val.1,z.2.1⟩ := congrArg Prod.fst (pf z)
  have snd (z : Cube d ×ˢ I) : (P.toHomeomorph z).val.2 = z.val.2 := congrArg Prod.snd (pf z)
  refine ⟨V,?_,?_,?_,?_⟩
  · rintro z
    obtain ⟨y,rfl⟩ := P.toHomeomorph.surjective z
    rw [vf]
    exact (snd (A.toHomeomorph y)).trans ((atime y).trans (snd y).symm)
  · intro z
    obtain ⟨y,rfl⟩ := P.toHomeomorph.surjective z
    intro h
    have hy := (snd y).symm.trans h
    have eq : y = ⟨(y.val.1,0),y.2.1,left_mem_Icc.2 zero_le_one⟩ := Subtype.ext (Prod.ext rfl hy)
    have ay : A.toHomeomorph y = y := Subtype.ext
      (((congrArg (fun z => (A.toHomeomorph z).val) eq).trans (a₀ ⟨y.val.1,y.2.1⟩)).trans (congrArg Subtype.val eq.symm))
    rw [vf,ay]
  · intro z
    obtain ⟨y,rfl⟩ := P.toHomeomorph.surjective z
    intro h
    have hy := (snd y).symm.trans h
    have eq : y = ⟨(y.val.1,1),y.2.1,right_mem_Icc.2 zero_le_one⟩ := Subtype.ext (Prod.ext rfl hy)
    let u : Cube d := ⟨y.val.1,y.2.1⟩
    have ay : (A.toHomeomorph y).val.1 = m.toHomeomorph u :=
      congrArg Prod.fst ((congrArg (fun z => (A.toHomeomorph z).val) eq).trans (a₁ u))
    rw [vf]
    refine (fst (A.toHomeomorph y)).trans ?_
    have ee : (⟨(A.toHomeomorph y).val.1,(A.toHomeomorph y).2.1⟩ : Cube d) = m.toHomeomorph u := Subtype.ext ay
    rw [ee]
    have fu : f.toHomeomorph u = ⟨(P.toHomeomorph y).val.1,(P.toHomeomorph y).2.1⟩ := Subtype.ext (fst y).symm
    change (f.toHomeomorph (f.toHomeomorph.symm (M.toHomeomorph (f.toHomeomorph u))) : E) = _
    rw [Homeomorph.apply_symm_apply,fu]
  · intro z
    obtain ⟨y,rfl⟩ := P.toHomeomorph.surjective z
    intro h
    have hy := (bd ⟨y.val.1,y.2.1⟩).1 ((fst y) ▸ h)
    rw [vf,show A.toHomeomorph y = y from Subtype.ext (ab y hy)]

/-- A PL isotopy of a block times a transverse sphere fixes the base wall and
at its top realizes the prescribed pointwise meridian motion. -/
theorem exists_block_pole_isotopy {d m : ℕ} (hlt : d ≤ m) (hc : 3 ≤ m+1)
    {B : Set E} {S : Set F} {X Y : Set (E × F)}
    (hB : IsPLBallE d B) (hS : IsPLSphere (m+1) S) (hX : IsPLBallE d X) (hY : IsPLBallE d Y)
    (xs : X ⊆ B ×ˢ S) (ys : Y ⊆ B ×ˢ S)
    (xp : ∀ x : X, (x : E × F) ∈ plBoundary d X ↔ x.val.1 ∈ plBoundary d B)
    (yp : ∀ y : Y, (y : E × F) ∈ plBoundary d Y ↔ y.val.1 ∈ plBoundary d B)
    (f : PLEquiv X Y) (eq : ∀ x : X, x.val.1 ∈ plBoundary d B → (f.toHomeomorph x : E × F) = x) :
    ∃ H : PLEquiv ((B ×ˢ S) ×ˢ I) ((B ×ˢ S) ×ˢ I),
      (∀ z : (B ×ˢ S) ×ˢ I, (H.toHomeomorph z).val.2 = z.val.2) ∧
      (∀ z : (B ×ˢ S) ×ˢ I, z.val.2 = 0 → H.toHomeomorph z = z) ∧
      (∀ z : (B ×ˢ S) ×ˢ I, z.val.1.1 ∈ plBoundary d B → H.toHomeomorph z = z) ∧
      ∀ x : X, (H.toHomeomorph ⟨(x.val,1),xs x.2,right_mem_Icc.2 zero_le_one⟩).val.1 = f.toHomeomorph x := by
  obtain ⟨_,C,M,mB,mX⟩ := exists_supported_block_pole_move hlt hc hB hS hX hY xs ys xp yp f eq
  obtain ⟨hMain,bd⟩ := blockProduct_ball_boundary hB C.main_ball
  obtain ⟨hCap,_⟩ := blockProduct_ball_boundary hB C.cap_ball
  obtain ⟨a,atime,a₀,a₁,af⟩ := exists_ball_alexander hMain M mB
  let A := (B ×ˢ C.main) ×ˢ I
  let D := (B ×ˢ C.cap) ×ˢ I
  have shared (z : (E × F) × ℝ) (ha : z ∈ A) (hd : z ∈ D) : a.toHomeomorph ⟨z,ha⟩ = ⟨z,ha⟩ :=
    af _ ((bd ⟨z.1,ha.1⟩).2 (Or.inr (C.main_cap.le ⟨ha.1.2,hd.1.2⟩)))
  have polyI := isCompactPolyhedron_Icc (0 : ℝ) 1
  obtain ⟨v,va,vd⟩ := PLEquiv.exists_union (isCompactPolyhedron_prod hMain.isCompactPolyhedron' polyI)
    (isCompactPolyhedron_prod hCap.isCompactPolyhedron' polyI) a (PLEquiv.refl D)
    (fun z ha hd => congrArg Subtype.val (shared z ha hd))
    (fun z h => ⟨z,h.1,h.2,(congrArg Subtype.val (shared z h.1 h.2)).symm⟩)
  have un : A ∪ D = (B ×ˢ S) ×ˢ I := by rw [← C.union_eq,prod_union,union_prod]
  let H := v.cast un un
  have ham (z : (B ×ˢ S) ×ˢ I) (h : z.val ∈ A) :
      (H.toHomeomorph z).val = (a.toHomeomorph ⟨z.val,h⟩).val := (PLEquiv.cast_apply ..).trans (va _ h)
  have hdc (z : (B ×ˢ S) ×ˢ I) (h : z.val ∈ D) : H.toHomeomorph z = z :=
    Subtype.ext ((PLEquiv.cast_apply ..).trans (vd _ h))
  refine ⟨H,fun z => ?_,fun z h => ?_,fun z h => ?_,fun x => ?_⟩
  · rcases un.ge z.2 with ha | hd
    · exact (congrArg Prod.snd (ham z ha)).trans (atime _)
    · rw [hdc z hd]
  · rcases un.ge z.2 with ha | hd
    · exact Subtype.ext ((ham z ha).trans (congrArg Subtype.val (a₀ _ h)))
    · exact hdc z hd
  · rcases un.ge z.2 with ha | hd
    · exact Subtype.ext ((ham z ha).trans (congrArg Subtype.val (af _ ((bd ⟨z.val.1,ha.1⟩).2 (Or.inl h)))))
    · exact hdc z hd
  · obtain ⟨hx,he⟩ := mX x
    exact (congrArg Prod.fst (ham _ ⟨hx,right_mem_Icc.2 zero_le_one⟩)).trans
      ((a₁ _ rfl).trans he)

end TopComb.MW.LinearFrame.LML
