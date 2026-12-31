import RandomThresholds.LMRelativeCodeExclusion
import RandomThresholds.LMRelativeFamilies
namespace RandomThresholds
open Finset PlanarEnumeration Pruning LocalGlobal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} {κ : Type}
variable (Y : Set (Finset (Fin n)))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
theorem lmSmallRelativeFamily_of_realized (L q j H : ℕ) (ρ : ℝ)
    (hcut : smallBoundaryCut ρ (Real.log (n:ℝ)) q j)
    (hj : j+2≤2*q)
    (h : LMRelativeBinRealized Y F C q (lmSmallActualAtlasBudget q j H) L (2*q-j-2+H)) :
    ∃ x∈lmSmallRelativeFamily L ρ F C q j H,Y∈testEvent (lmSmallRelativeTests L C x) := by
  obtain ⟨a,x,hv,ht⟩:=h
  letI : Fintype (LMSmallAlphabet L q j H) := Fintype.ofFinite _
  change RelativeValid _ _ _ _ _ _ _ _ _ at hv
  let t := relativeGridInjection (η:=LMSmallAlphabet L) q j H (a,x)
  refine ⟨t,?_,ht⟩
  unfold lmSmallRelativeFamily
  dsimp [t]
  refine relativeGridFamily_mem (η:=LMSmallAlphabet L)
    (fun q j H=>2*q+H-(j+2))
    (fun q j H=>smallBoundaryCut ρ (Real.log (n:ℝ)) q j ∧ j+2 ≤ 2*q+H)
    id {t | t.card=3} (firstRoleCandidates F C) (fun _ _ _=>@Finset.univ _ (Fintype.ofFinite _))
    (firstRoleCandidate C) (lmSmallTopTests L C) (q:=q) (j:=j) (H:=H)
    ⟨hcut,by omega⟩ (a,x) ?_
  rcases hv with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  refine ⟨mem_univ _,h2,h3,h4,h5,?_,?_,?_⟩
  · exact fun i t ht=>sparseLMUniverse_card t (h6 i ht)
  · exact fun t ht=>sparseLMUniverse_card t (h7 ht)
  · change 2*q+H-(j+2)≤(relativeOrdinaryAtlasTriangles a C x).card
    change 2*q-j-2+H≤(relativeOrdinaryAtlasTriangles a C x).card at h8
    omega

theorem lmNearRelativeFamily_of_realized (L R q U : ℕ) (δ B : ℝ)
    (hcut : B*Real.log (n:ℝ)≤q)
    (hden : (2-δ/Real.log (n:ℝ))*(q:ℝ)≤(U:ℝ))
    (h : LMRelativeBinRealized Y F C q (lmNearActualAtlasBudget q U R) L U) :
    let H:=U-nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q
    ∃ x∈lmNearRelativeFamily L R δ B F C q H,Y∈testEvent (lmNearRelativeTests L R δ C x) := by
  let H:=U-nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q
  have hbase : nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q≤U := by
    unfold nearSurfaceBudget
    apply Nat.ceil_le.mpr
    norm_num
    exact hden
  have hr : nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+H=U := by omega
  obtain ⟨a,x,hv,ht⟩:=h
  have hb : LMNearAlphabet L R δ (Real.log (n:ℝ)) q H =
      RelativeOrdinaryAtlas q (lmNearActualAtlasBudget q U R) L 0 := by
    unfold LMNearAlphabet
    rw [hr]
    rfl
  letI : Fintype (LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) := Fintype.ofFinite _
  let a' := cast hb.symm a
  let t := relativeGridInjection (η:=fun q _ H=>LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) q 0 H (a',x)
  -- Transport through the dependent alphabet equality.
  have castLemma {D D' : ℕ} (he : D=D') (a : RelativeOrdinaryAtlas q D L 0) :
      relativeOrdinaryAtlasTriangles
        (cast (congrArg (fun d=>RelativeOrdinaryAtlas q d L 0) he) a) C x=
      relativeOrdinaryAtlasTriangles a C x := by subst D'; rfl
  have he : lmNearActualAtlasBudget q U R=
      lmNearCodeBudget q (nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+H) R := by rw [hr]; rfl
  have hcast : relativeOrdinaryAtlasTriangles a' C x=relativeOrdinaryAtlasTriangles a C x :=
    castLemma he a
  refine ⟨t,?_,?_⟩
  · unfold lmNearRelativeFamily
    dsimp [t]
    refine relativeGridFamily_mem (η:=fun q _ H=>LMNearAlphabet L R δ (Real.log (n:ℝ)) q H)
      (fun q _ H=>nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+H)
      (fun q _ _=>B*Real.log (n:ℝ) ≤ (q:ℝ))
      id {t | t.card=3} (firstRoleCandidates F C) (fun _ _ _=>@Finset.univ _ (Fintype.ofFinite _))
      (firstRoleCandidate C) (fun q _ H=>lmNearTopTests L R δ (Real.log (n:ℝ)) C q H)
      (q:=q) (j:=0) (H:=H) hcut (a',x) ?_
    rcases hv with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    refine ⟨mem_univ _,h2,h3,h4,?_,?_,?_,?_⟩
    · intro t ht i
      change t∈relativeOrdinaryAtlasTriangles a' C x at ht
      rw [hcast] at ht
      exact h5 t ht i
    · exact fun i t ht=>sparseLMUniverse_card t (h6 i ht)
    · intro t ht
      change t∈relativeOrdinaryAtlasTriangles a' C x at ht
      rw [hcast] at ht
      exact sparseLMUniverse_card t (h7 ht)
    · change nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+H≤(relativeOrdinaryAtlasTriangles a' C x).card
      rw [hcast,hr]
      exact h8
  · change Y∈testEvent ((mergeCandidate (fun i=>firstRoleCandidate C (x i)) (relativeOrdinaryAtlasTriangles a' C x)).tests)
    rw [hcast]
    exact ht
theorem lmSmallCodeExcluded_of_grid (P : MergePartition (Fin n))
    [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]
    (M B L Q J Hmax : ℕ) (ρ : ℝ)
    (hB : 1≤B) (hcover : LMSparseCovered Y P F C L)
    (hQ : M<Q) (hJ : M<J) (hH : (M*L)^3+M+2<Hmax)
    (hcut : ∀ q j:ℕ, B*(j+1)<q→smallBoundaryCut ρ (Real.log (n:ℝ)) q j)
    (habs : ∀ q<Q,∀ j<J,∀ H<Hmax,∀ x∈lmSmallRelativeFamily L ρ F C q j H,
      Y∉testEvent (lmSmallRelativeTests L C x)) :
    LMSmallBoundaryCodeExcluded Y P M B := by
  apply lmSmallCodeExcluded_of_relative Y P F C M B L hB hcover
  intro q j H hj hq hBq hh h
  have hjq : j+1≤B*(j+1) := by nlinarith
  have hqL : q*L≤M*L := Nat.mul_le_mul_right L hq
  have hpow : (q*L)^3≤(M*L)^3 := Nat.pow_le_pow_left hqL _
  obtain ⟨x,hx,ht⟩:=lmSmallRelativeFamily_of_realized Y F C L q j H ρ
      (hcut q j hBq) (by omega) h
  exact habs q (by omega) j (by omega) H (by omega) x hx ht

theorem lmNearCodeExcluded_of_grid (P : MergePartition (Fin n))
    [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]
    (M q0 R L Q Hmax : ℕ) (δ B : ℝ)
    (hcover : LMSparseCovered Y P F C L)
    (hQ : M<Q) (hH : (M*L)^3<Hmax)
    (hcut : ∀ q : ℕ,q0<q→B*Real.log (n:ℝ)≤q)
    (habs : ∀ q<Q,∀ H<Hmax,∀ x∈lmNearRelativeFamily L R δ B F C q H,
      Y∉testEvent (lmNearRelativeTests L R δ C x)) :
    LMNearSurfaceCodeExcluded Y P M q0 R (δ/Real.log (n:ℝ)) := by
  apply lmNearCodeExcluded_of_relative Y P F C M q0 R L _ hcover
  intro q U hq hq0 hden hU h
  have hqL : q*L≤M*L := Nat.mul_le_mul_right L hq
  have hpow : (q*L)^3≤(M*L)^3 := Nat.pow_le_pow_left hqL _
  obtain ⟨x,hx,ht⟩:=lmNearRelativeFamily_of_realized Y F C L R q U δ B (hcut q hq0) hden h
  exact habs q (by omega) _ (by omega) x hx ht

#print axioms lmSmallCodeExcluded_of_grid
#print axioms lmNearCodeExcluded_of_grid
#print axioms lmSmallRelativeFamily_of_realized
#print axioms lmNearRelativeFamily_of_realized
end
end RandomThresholds
