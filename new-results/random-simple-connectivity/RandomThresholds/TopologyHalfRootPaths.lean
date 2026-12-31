import RandomThresholds.TopologyLowerSteps

/-! Actual bounded-depth paths from half-cut slab vertices to a lower
boundary component or the actual global root. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (hd : ∀ e : E, X.degree e = 2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1 = e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
variable (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
noncomputable abbrev HalfNormal := (X.halfCut r k i).normalize

noncomputable def halfCutOldVertex (v : V) : (X.halfCut r k i).NormalVertex :=
  (Equiv.ofBijective (X.halfCutVertexMap r k i he)
    (X.halfCutVertexMap_bijective hc r k i he hd hv hconn)).symm
    ⟨Sum.inl v,⟨X.vertexSlab r k i v,by simp [halfFanVertexLevels]⟩⟩

theorem halfCutOldVertex_projection (v : V) :
    (X.halfCut r k i).normalProjection (X.halfCutOldVertex hc r k i hd he hv hconn v) = Sum.inl v := by
  have H := (Equiv.ofBijective (X.halfCutVertexMap r k i he)
    (X.halfCutVertexMap_bijective hc r k i he hd hv hconn)).apply_symm_apply
    ⟨Sum.inl v,⟨X.vertexSlab r k i v,by simp [halfFanVertexLevels]⟩⟩
  exact congrArg Sigma.fst H

theorem halfCutOldVertex_unique (v : V) (a : (X.halfCut r k i).NormalVertex)
    (ha : (X.halfCut r k i).normalProjection a = Sum.inl v) :
    a = X.halfCutOldVertex hc r k i hd he hv hconn v := by
  apply (X.halfCutVertexMap_bijective hc r k i he hd hv hconn).1
  rw [show X.halfCutVertexMap r k i he (X.halfCutOldVertex hc r k i hd he hv hconn v) =
    ⟨Sum.inl v,⟨X.vertexSlab r k i v,by simp [halfFanVertexLevels]⟩⟩ from
      (Equiv.ofBijective _ (X.halfCutVertexMap_bijective hc r k i he hd hv hconn)).apply_symm_apply _]
  have hm := X.halfCutVertexSlab_mem r k i he a
  rw [ha] at hm
  change X.halfCutVertexSlab r k i he a ∈ ({X.vertexSlab r k i v} : Finset ℕ) at hm
  apply Sigma.ext ha
  exact (Subtype.heq_iff_coe_eq (fun t => by
    change t ∈ X.halfFanVertexLevels r k i ((X.halfCut r k i).normalProjection a) ↔
      t ∈ X.halfFanVertexLevels r k i (Sum.inl v)
    rw [ha])).mpr (Finset.mem_singleton.mp hm)

theorem halfCutOldVertex_slab (v : V) :
    X.halfCutVertexSlab r k i he (X.halfCutOldVertex hc r k i hd he hv hconn v) =
      X.vertexSlab r k i v := by
  have H := X.halfCutVertexSlab_mem r k i he (X.halfCutOldVertex hc r k i hd he hv hconn v)
  rw [X.halfCutOldVertex_projection hc r k i hd he hv hconn v] at H
  exact Finset.mem_singleton.mp H

theorem halfCut_old_edge_step (e : E) (b : Bool) (hn : e ∉ X.halfSlabEdges r k i) :
    ∃ w : List (Dart (X.HalfCutE r k i)),
      (X.HalfNormal r k i).Walk
        (X.halfCutOldVertex hc r k i hd he hv hconn (X.endpoint e b))
        (X.halfCutOldVertex hc r k i hd he hv hconn (X.endpoint e (!b))) w ∧ w.length=1 := by
  let a : X.HalfFanE r k i := .inl ⟨e,hn⟩
  have ha : a ∉ X.halfContour r k i := by
    rintro ⟨f,p,h⟩
    dsimp [a] at h
    cases h
  let q : X.HalfCutE r k i := .inl ⟨a,ha⟩
  have h₀ : (X.HalfNormal r k i).endpoint q b =
      X.halfCutOldVertex hc r k i hd he hv hconn (X.endpoint e b) :=
    X.halfCutOldVertex_unique hc r k i hd he hv hconn _ _ rfl
  have h₁ : (X.HalfNormal r k i).endpoint q (!b) =
      X.halfCutOldVertex hc r k i hd he hv hconn (X.endpoint e (!b)) :=
    X.halfCutOldVertex_unique hc r k i hd he hv hconn _ _ rfl
  exact ⟨[(q,b)],h₀ ▸ h₁ ▸ Walk.single (X:=X.HalfNormal r k i) (q,b),rfl⟩

/-- From the upper endpoint of a crossed old edge there is a single
actual half-edge to the upper copy of the contour. -/
theorem halfCut_upper_mid_step (e : E) (b : Bool) (hq : e ∈ X.halfSlabEdges r k i)
    (hlt : X.vertexSlab r k i (X.endpoint e (!b)) < X.vertexSlab r k i (X.endpoint e b)) :
    ∃ v : X.HalfBoundaryVertex r k i,
      X.halfBoundaryVertexSide r k i he v = true ∧
      ∃ w : List (Dart (X.HalfCutE r k i)),
        (X.HalfNormal r k i).Walk (X.halfCutOldVertex hc r k i hd he hv hconn (X.endpoint e b)) v.1 w ∧
          w.length = 1 := by
  classical
  let E' : X.HalfMid r k i := ⟨e,hq⟩
  let a : X.HalfFanE r k i := .inr (.inl (E',b))
  have ha : a ∉ X.halfContour r k i := by
    rintro ⟨f,p,h⟩
    dsimp [a] at h
    cases h
  let q : X.HalfCutE r k i := .inl ⟨a,ha⟩
  let z := (X.HalfNormal r k i).endpoint q true
  have h₀ : (X.HalfNormal r k i).endpoint q false =
      X.halfCutOldVertex hc r k i hd he hv hconn (X.endpoint e b) :=
    X.halfCutOldVertex_unique hc r k i hd he hv hconn _ _ rfl
  have hz : X.halfCutVertexSlab r k i he z = X.vertexSlab r k i (X.endpoint e b) := by
    have H : X.halfCutVertexSlab r k i he z =
        X.halfCutVertexSlab r k i he ((X.HalfNormal r k i).endpoint q false) := rfl
    rw [H,h₀,X.halfCutOldVertex_slab hc r k i hd he hv hconn]
  let mid : X.HalfFanV r k i := .inr (.inl E')
  obtain ⟨f,j,hj⟩ := he e
  let f' : X.HalfAffected r k i := ⟨f,Or.inr ⟨j,hj ▸ hq⟩⟩
  let p' : {t : Fin 3 // (X.boundary f'.1 t).1 ∈ X.halfSlabEdges r k i} := ⟨j,hj ▸ hq⟩
  let midT : X.HalfTouched r k i := ⟨mid,.inr (.inr ⟨f',.inr p'⟩),
    X.halfContour_radial_midpoint r k i f' p',true,
      congrArg Sum.inr (congrArg Sum.inl (Subtype.ext hj))⟩
  obtain ⟨v,hv'⟩ := (X.halfBoundaryVertexMap_bijective hc r k i hd he hv hconn).2 (midT,true)
  have hproj : (X.halfCut r k i).normalProjection v.1 = mid :=
    congrArg (fun a : X.HalfTouched r k i × Bool => a.1.1) hv'
  have hside : X.halfBoundaryVertexSide r k i he v = true := congrArg Prod.snd hv'
  have hupper : upperLevel (X.halfFanVertexLevels r k i mid)
      (X.vertexSlab r k i (X.endpoint e b)) = true := by
    unfold upperLevel
    apply decide_eq_true
    refine ⟨X.vertexSlab r k i (X.endpoint e (!b)),?_,hlt⟩
    cases b <;> simp [mid,halfFanVertexLevels,E']
  have hside' : upperLevel (X.halfFanVertexLevels r k i mid)
      (X.halfCutVertexSlab r k i he v.1) = true := by
    unfold halfBoundaryVertexSide at hside
    rwa [hproj] at hside
  have hmem := X.halfCutVertexSlab_mem r k i he v.1
  rw [hproj] at hmem
  have hmem' := X.halfCutVertexSlab_mem r k i he z
  change X.halfCutVertexSlab r k i he z ∈ X.halfFanVertexLevels r k i mid at hmem'
  rw [hz] at hmem'
  have hlevel := upperLevel_two_injective (X.halfMid_labels_card r k i E') hmem hmem' (hside'.trans hupper.symm)
  have hEq : z=v.1 := by
    apply (X.halfCutVertexMap_bijective hc r k i he hd hv hconn).1
    have H : (X.halfCutVertexMap r k i he z).1 = (X.halfCutVertexMap r k i he v.1).1 := hproj.symm
    apply Sigma.ext H
    exact (Subtype.heq_iff_coe_eq (fun t => by
      change t ∈ X.halfFanVertexLevels r k i mid ↔
        t ∈ X.halfFanVertexLevels r k i ((X.halfCut r k i).normalProjection v.1)
      rw [hproj])).mpr (hz.trans hlevel.symm)
  refine ⟨v,hside,[(q,false)],?_,rfl⟩
  exact h₀ ▸ hEq ▸ Walk.single (X:=X.HalfNormal r k i) (q,false)


/-- Every actual old vertex reaches the global root or the upper copy
of the preceding contour by at most its lower-step bound (≤k). -/
theorem halfCut_old_root_path (v : V) :
    ∃ a : (X.halfCut r k i).NormalVertex,
      (a = X.halfCutOldVertex hc r k i hd he hv hconn r ∨
        ∃ b : X.HalfBoundaryVertex r k i, b.1=a ∧ X.halfBoundaryVertexSide r k i he b=true) ∧
      ∃ w : List (Dart (X.HalfCutE r k i)),
        (X.HalfNormal r k i).Walk (X.halfCutOldVertex hc r k i hd he hv hconn v) a w ∧
          w.length ≤ lowerSteps k i (X.walkDistance r v) := by
  classical
  induction h : X.walkDistance r v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hvr : v=r
    · subst v
      exact ⟨_,Or.inl rfl,[],Walk.nil _,Nat.zero_le _⟩
    · let d := X.treeParent hc r v hvr
      let u := X.start d
      have hfin : X.finish d=v := X.treeParent_finish hc r v hvr
      have hdist' : X.walkDistance r u +1=X.walkDistance r v := X.treeParent_dist hc r v hvr
      have hlt : X.walkDistance r u < n := by omega
      have hstep : X.vertexSlab r k i v = X.vertexSlab r k i u +
          if X.walkDistance r u % k=i.1 then 1 else 0 := by
        unfold vertexSlab
        rw [← hdist',slabNumber_succ]
      have hcross : d.1 ∈ X.halfSlabEdges r k i ↔ X.vertexSlab r k i u ≠ X.vertexSlab r k i v := by
        change _ ↔ X.vertexSlab r k i (X.start d) ≠ X.vertexSlab r k i v
        rw [← hfin]
        rcases hh : d with ⟨e,b⟩
        cases b
        · rfl
        · exact ne_comm
      by_cases H : d.1 ∈ X.halfSlabEdges r k i
      · have hr : X.walkDistance r u % k=i.1 := by
          by_contra hh
          rw [ite_eq_right hh,add_zero] at hstep
          exact (hcross.mp H) hstep.symm
        have hstrict : X.vertexSlab r k i u < X.vertexSlab r k i v := by
          rw [ite_eq_left hr] at hstep
          omega
        have hB := X.halfCut_upper_mid_step hc r k i hd he hv hconn d.1 (!d.2) H (by
          change X.vertexSlab r k i (X.endpoint d.1 (!(!d.2))) <
            X.vertexSlab r k i (X.finish d)
          rw [Bool.not_not,hfin]
          exact hstrict)
        obtain ⟨b,hb,w,hw,hlen⟩ := hB
        change (X.HalfNormal r k i).Walk
          (X.halfCutOldVertex hc r k i hd he hv hconn (X.finish d)) b.1 w at hw
        rw [hfin] at hw
        refine ⟨b.1,Or.inr ⟨b,rfl,hb⟩,w,hw,?_⟩
        rw [← h,← hdist',lowerSteps_succ,ite_eq_left hr,hlen]
      · have hr : X.walkDistance r u % k≠i.1 := by
          intro hh
          rw [ite_eq_left hh] at hstep
          exact H (hcross.mpr (by omega))
        obtain ⟨w,hw,hlen⟩ := X.halfCut_old_edge_step hc r k i hd he hv hconn d.1 (!d.2) H
        have hw' : (X.HalfNormal r k i).Walk
            (X.halfCutOldVertex hc r k i hd he hv hconn v)
            (X.halfCutOldVertex hc r k i hd he hv hconn u) w := by
          rw [← hfin]
          simpa [finish,start,Dart.rev,Bool.not_not,u] using hw
        obtain ⟨a,ha,p,hp,hplen⟩ := ih _ hlt u rfl
        refine ⟨a,ha,w++p,hw'.append hp,?_⟩
        rw [← h,← hdist',lowerSteps_succ,ite_eq_right hr,List.length_append,hlen]
        omega


theorem corners_short_walk {A B C : Type} (Y : TriComplex A B C)
    (f : C) (j l : Fin 3) :
    ∃ w : List (Dart B), Y.Walk (Y.corner f j) (Y.corner f l) w ∧ w.length≤1 := by
  by_cases h : j=l
  · subst l
    exact ⟨[],Walk.nil _,by simp⟩
  · have H : l=j+1 ∨ j=l+1 := by
      fin_cases j <;> fin_cases l <;> simp_all
    rcases H with H|H
    · subst l
      rw [← Y.corner_finish_eq_next]
      exact ⟨[Y.boundary f j],Walk.single _,by simp⟩
    · subst j
      rw [← Y.corner_finish_eq_next]
      exact ⟨[(Y.boundary f l).rev],by simpa only [Y.start_rev,Y.finish_rev,corner] using Walk.single (X:=Y) (Y.boundary f l).rev,by simp⟩

/-- Any actual normalized slab vertex lies within k+1 steps of
the global root or an upper-copy contour vertex. -/
theorem halfCut_all_root_path (v : (X.halfCut r k i).NormalVertex) :
    ∃ a : (X.halfCut r k i).NormalVertex,
      (a = X.halfCutOldVertex hc r k i hd he hv hconn r ∨
        ∃ b : X.HalfBoundaryVertex r k i, b.1=a ∧ X.halfBoundaryVertexSide r k i he b=true) ∧
      ∃ w : List (Dart (X.HalfCutE r k i)),
        (X.HalfNormal r k i).Walk v a w ∧ w.length ≤ k+1 := by
  obtain ⟨f,j,hj⟩ := X.halfCut_vertex_is_corner r k i he v
  obtain ⟨l,hl⟩ := X.halfFanOldVertex_corner r k i f
  have hproj : (X.halfCut r k i).normalProjection ((X.halfCut r k i).normalize.corner f l) =
      Sum.inl (X.halfFanOldVertex r k i f) := (X.halfCut_vertex_projection_corner r k i f l).trans hl
  have Hold := X.halfCutOldVertex_unique hc r k i hd he hv hconn _ _ hproj
  obtain ⟨w,hw,hlen⟩ := (X.HalfNormal r k i).corners_short_walk f j l
  rw [hj,Hold] at hw
  obtain ⟨a,ha,p,hp,hplen⟩ := X.halfCut_old_root_path hc r k i hd he hv hconn (X.halfFanOldVertex r k i f)
  refine ⟨a,ha,w++p,hw.append hp,?_⟩
  rw [List.length_append]
  have hL := lowerSteps_le k i (X.walkDistance r (X.halfFanOldVertex r k i f))
  omega

end TriComplex
end RandomThresholds
