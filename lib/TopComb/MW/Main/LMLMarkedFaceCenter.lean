module

public import TopComb.MW.Main.LMLMarkedFaceDouble
public import TopComb.Unknot.Lemma19

@[expose] public section

/-! # Moving interior points of a full ball while fixing its complement -/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.MarkedFace

open UKCollar

variable {n : ℕ}

private theorem move_apex {x y : Fin (n+1) → ℝ} (hx : l1Norm x < 1) (hy : l1Norm y < 1) :
    ∃ g : PLEquiv (crossBall (n+1)) (crossBall (n+1)),
      (g.toHomeomorph ⟨x,mem_crossBall.2 hx.le⟩ : Fin (n+1) → ℝ) = y ∧
      ∀ u : crossBall (n+1), u.val ∈ crossSphere (n+1) → g.toHomeomorph u = u := by
  obtain ⟨φ,hφ⟩ := (PLEquiv.refl (crossSphere (n+1))).exists_coneExtension
    (isPLSphere_crossSphere n) (isConeInjective_crossSphere_of_lt hx) (isConeInjective_crossSphere_of_lt hy)
  let ex := coneSet_crossSphere_of_lt (Nat.succ_pos n) hx
  let ey := coneSet_crossSphere_of_lt (Nat.succ_pos n) hy
  refine ⟨φ.cast ex ey,?_,?_⟩
  · obtain ⟨v,hv⟩ := crossSphere_nonempty (Nat.succ_pos n)
    have h := hφ v hv 0 ⟨le_rfl,zero_le_one⟩ ⟨v,hv,0,⟨le_rfl,zero_le_one⟩,rfl⟩
    rw [PLEquiv.cast_apply]
    simpa using h
  · intro u hu
    have h := hφ u.val hu 1 ⟨zero_le_one,le_rfl⟩ ⟨_,hu,1,⟨zero_le_one,le_rfl⟩,rfl⟩
    apply Subtype.ext; rw [PLEquiv.cast_apply]
    simpa only [one_smul,sub_self,zero_smul,add_zero] using h.trans (by simp [PLEquiv.refl])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An interior point of a PL ball can be moved to any other with boundary fixed pointwise. -/
theorem move_ball_point {F : Set E} (hF : IsPLBallE (n+1) F) {p q : F}
    (hp : p.val ∉ plBoundary (n+1) F) (hq : q.val ∉ plBoundary (n+1) F) :
    ∃ g : PLEquiv F F, g.toHomeomorph p = q ∧
      ∀ u : F, u.val ∈ plBoundary (n+1) F → g.toHomeomorph u = u := by
  obtain ⟨e,he⟩ := hF.exists_crossBall
  let a := e.toHomeomorph.symm p
  let b := e.toHomeomorph.symm q
  have lt (x : F) (hx : x.val ∉ plBoundary (n+1) F) : l1Norm (e.toHomeomorph.symm x).val < 1 := by
    refine lt_of_le_of_ne (mem_crossBall.1 (e.toHomeomorph.symm x).2) (fun eq => hx ?_)
    have h := (he (e.toHomeomorph.symm x)).2 (mem_crossSphere.2 eq)
    simpa using h
  obtain ⟨g,hg,hgb⟩ := move_apex (lt p hp) (lt q hq)
  refine ⟨e.symm.trans (g.trans e),?_,?_⟩
  · have ee : g.toHomeomorph a = b := Subtype.ext hg
    change e.toHomeomorph (g.toHomeomorph a) = q
    rw [ee]; exact e.toHomeomorph.apply_symm_apply _
  · intro u hu
    have hub := (he (e.toHomeomorph.symm u)).1 (by simpa using hu)
    change e.toHomeomorph (g.toHomeomorph (e.toHomeomorph.symm u)) = u
    rw [hgb _ hub,Homeomorph.apply_symm_apply]

/-- The point move extends to a self-map of the surrounding sphere supported in the face. -/
theorem move_face_point {S F : Set E} (hS : IsPLSphere (n+1) S) (hF : IsPLBallE (n+1) F)
    (hFS : F⊆S) {p q : F} (hp : p.val ∉ plBoundary (n+1) F) (hq : q.val ∉ plBoundary (n+1) F) :
    ∃ g : PLEquiv S S, g.toHomeomorph ⟨p,hFS p.2⟩ = ⟨q,hFS q.2⟩ ∧
      ∀ u : S, u.val ∉ F \ plBoundary (n+1) F → g.toHomeomorph u = u := by
  classical
  obtain ⟨a,ha,hab⟩ := move_ball_point hF hp hq
  let Q := closure (S \ F)
  obtain ⟨hQ,_,inter⟩ := ballComplementStmt _ _ _ _ hS hF hFS
  change IsPLBallE (n+1) Q at hQ
  change Q ∩ F = plBoundary (n+1) F at inter
  obtain ⟨g,gf,gq⟩ := PLEquiv.exists_union hF.isCompactPolyhedron' hQ.isCompactPolyhedron' a (PLEquiv.refl Q)
    (fun x hx hQx => congrArg Subtype.val (hab ⟨x,hx⟩ (inter.le ⟨hQx,hx⟩))) (fun x hx =>
      ⟨x,hx.1,hx.2,(congrArg Subtype.val (hab ⟨x,hx.1⟩ (inter.le ⟨hx.2,hx.1⟩))).symm⟩)
  have uni : F ∪ Q = S := Subset.antisymm (union_subset hFS (closure_minimal sdiff_subset hS.isCompact.isClosed))
    (fun x hx => by by_cases h : x∈F; exact Or.inl h; exact Or.inr (subset_closure ⟨hx,h⟩))
  refine ⟨g.cast uni uni,Subtype.ext ?_,fun u hu => Subtype.ext ?_⟩
  · rw [PLEquiv.cast_apply,gf _ p.2]; exact congrArg Subtype.val ha
  · have h : u.val ∈ Q := by
      by_cases h : u.val ∈ F
      · exact (inter.ge (not_not.1 (fun hn => hu ⟨h,hn⟩))).1
      · exact subset_closure ⟨u.2,h⟩
    rw [PLEquiv.cast_apply,gq _ h]; rfl

/-- Points in the open positive hemisphere are equivalent relative to the whole equator. -/
theorem move_positive_hemisphere {m : ℕ} (p q : crossSphere (m+2)) (hp : 0 < p.val 0) (hq : 0 < q.val 0) :
    ∃ g : PLEquiv (crossSphere (m+2)) (crossSphere (m+2)), g.toHomeomorph p = q ∧
      ∀ u : crossSphere (m+2), u.val 0=0 → g.toHomeomorph u=u := by
  have hs : |(1:ℝ)|=1 := abs_one
  have pos (u : crossSphere (m+2)) (hu : 0 < u.val 0) : u.val∈hemisphere (m+1) 1 := ⟨u.2,by simpa using hu.le⟩
  have bd (u : crossSphere (m+2)) (hu : 0 < u.val 0) : u.val∉plBoundary (m+1) (hemisphere (m+1) 1) := by
    rw [Lemma19.plBoundary_hemisphere hs]
    exact fun h => hu.ne' h.2
  obtain ⟨g,eq,fix⟩ := move_face_point (isPLSphere_crossSphere (m+1)) (Lemma19.isPLBall_hemisphere hs) inter_subset_left
    (p := ⟨p,pos p hp⟩) (q := ⟨q,pos q hq⟩) (bd p hp) (bd q hq)
  refine ⟨g,eq,fun u hu => fix u (fun h => h.2 ?_)⟩
  rw [Lemma19.plBoundary_hemisphere hs]
  exact ⟨u.2,hu⟩

end TopComb.MW.LML.MarkedFace
