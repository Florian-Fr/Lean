import RandomThresholds.LMAtlasRegimes
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

theorem lm_role_budget_absorb (q H : ℕ) (hH : 2≤H) :
    nearSurfaceRoleBound q (3*H+6) ≤ 12*(H+Nat.sqrt (H*q)) := by
  have hs := Nat.succ_le_succ_sqrt' (H*q)
  have hm : (3*H+6)*q < (6*(Nat.sqrt (H*q)+1))^2 := by
    have hR : (3*H+6)*q ≤ 6*(H*q) := by
      nlinarith
    nlinarith
  have hh := Nat.sqrt_lt'.mpr hm
  unfold nearSurfaceRoleBound
  omega

/-- Literal ordinary-sphere atlas for an actual strict LM merger.
Its entire test family is reconstructed by original trigon tests plus
the genuine paid digon tests, with all defects charged to surplus. -/
theorem lm_strict_literal_atlas {n M : ℕ} (Y : Set (Finset (Fin n)))
    {F : Finset (Finset (Fin n))} {T : Finset (LMTestCoord n)}
    (h : LMTopEligible Y M (fun _=>0) F T) :
    let q := F.card
    let H := T.card-2*(q-1)
    let V := T.biUnion Subtype.val
    let D0 := 2000000*(H+Nat.sqrt (H*q))
    ∃ (I : Type) (_ : Fintype I) (test : I→Finset (Fin n))
      (U : LiteralSphereAtlas test) (extraTests : Finset (Finset (Fin n))),
      1≤H ∧ q≤V.card ∧
      Nat.card U.Index≤D0 ∧ U.vertexCount test+3*extraTests.card≤q+D0 ∧ 3*extraTests.card≤D0 ∧
      Nat.card U.lost+extraTests.card≤D0 ∧ U.auxCount test+Nat.card U.lost+extraTests.card≤D0 ∧
      ((univ.image test)∪extraTests)=(T.image Subtype.val) ∧
      (∀ a,(test a).card=3) ∧
      (∀ e∈extraTests,e.card=3) ∧
      U.labelRange test=↑((univ.image test).biUnion id) ∧
      (V\(univ.image test).biUnion id).card≤3*extraTests.card ∧
      U.vertexCount test+((V\(univ.image test).biUnion id).card)≤q+D0 := by
  have hprop := lmTopEligible_properties h
  have hqW := lmTopEligible_arity_le_labels h
  obtain ⟨P,S,D,hS,hF,hT,hrole,hloc,hseam⟩ := h
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  letI : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
  let X := LMSupport Y P S
  let q := F.card
  let H := T.card-2*(q-1)
  let V := T.biUnion Subtype.val
  let R := 3*H+6
  let D0 := 2000000*(H+Nat.sqrt (H*q))
  have hq : q=((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P))).card := by
    dsimp [q]; rw [hF]
    apply P.blocksUsed_card
    intro v hv
    obtain ⟨e,b,rfl⟩ := ((LMQ Y P).supportLabels_mem_iff _ _).mp hv
    exact lm_folded_endpoint_fixed Y P e.val b
  have hH : 2≤H := by dsimp [H,q]; have := hprop.2.2.1; omega
  have hq3 : 3≤q := by rw [hq]; exact (LMQ Y P).supportLabels_card_ge_three _ hS.2.1.1
  have hf : Nat.card (↑S : Set (LMTrigon Y P))=S.card := by simp
  have hk : q≤Nat.card X.NormalVertex := by rw [hq]; exact (LMQ Y P).supportLabels_le_normalized _
  have hlo : 2*Nat.card X.NormalVertex≤S.card := by
    have hx := hS.2.2.2.2
    rw [hf] at hx
    exact_mod_cast hx
  have hcard : T.card=S.card+D.card := by
    rw [←card_image_of_injective _ (show Function.Injective (Subtype.val : LMTestCoord n→Finset (Fin n))
      from Subtype.val_injective),hT,lmActualTests_card]
  have hsum : S.card+D.card≤2*q+H := by dsimp [H]; omega
  have hD : D.card≤H := by omega
  have hseam' : Nat.card ((LMSupport Y P S).ExtraSeams (LMSeams Y P S))≤D.card := by
    unfold LMSeams
    convert hseam using 1
    unfold LMSupport
    congr 3 <;> apply Subsingleton.elim
  obtain ⟨U,hV,hUface,hLost,hAux,hRange⟩ := lm_actual_margin_atlas Y P S D q 0 H 0 hq
    hS.2.1 hS.2.2.2.1 hS.2.2.1 hseam' (by simpa using hlo) hsum
  let test := fun f : (↑S : Set (LMTrigon Y P))=>lmTrigonTest Y P f.val
  let E := D.image (lmDigonTest Y P)
  have hTests : univ.image test=S.image (lmTrigonTest Y P) := by
    ext t
    constructor
    · intro ht
      obtain ⟨f,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨f.val,f.property,rfl⟩
    · intro ht
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨⟨f,hf⟩,mem_univ _,rfl⟩
  have hTestUnion : univ.image test∪E=T.image Subtype.val := by rw [hTests,hT]; rfl
  have hRange' : U.labelRange test=↑((univ.image test).biUnion id) := by rw [hTests]; exact hRange
  have hY : V=(lmActualTests Y P S D).biUnion id := by dsimp [V]; rw [lmTestCoords_labels,hT]
  have hExtra : (V\(univ.image test).biUnion id).card≤3*E.card := by
    rw [hY,hTests,lm_literal_total_labels Y P S D]
    unfold lmTrigonLabels
    have hsub : ((S.image (lmTrigonTest Y P)).biUnion id∪E.biUnion id)\
        (S.image (lmTrigonTest Y P)).biUnion id ⊆ E.biUnion id := by
      intro v hv
      rcases mem_union.mp (mem_sdiff.mp hv).1 with h|h
      · exact ((mem_sdiff.mp hv).2 h).elim
      · exact h
    calc
      _≤_ := card_le_card hsub
      _≤∑ t∈E,t.card := card_biUnion_le
      _=∑ _t∈E,3 := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
        exact lmDigonTest_card Y P f
      _=_ := by simp [mul_comm]
  have he : E.card≤H := card_image_le.trans hD
  have hEuler := U.sphere_atlas_euler test
  have hLower := U.auxCount_bound test
  change U.auxCount test + Nat.card (↑S : Set (LMTrigon Y P))≤U.faceCount test+Nat.card U.lost at hLower
  rw [hf] at hLower
  change U.vertexCount test≤q+21200*nearSurfaceRoleBound q R at hV
  change Nat.card U.lost≤1800*nearSurfaceRoleBound q R at hLost
  change U.auxCount test≤78000*nearSurfaceRoleBound q R at hAux
  have hAbs := lm_role_budget_absorb q H hH
  change nearSurfaceRoleBound q R≤12*(H+Nat.sqrt (H*q)) at hAbs
  refine ⟨_,inferInstance,test,U,E,by omega,hqW,?_,?_,?_,?_,?_,hTestUnion,?_,?_,hRange',hExtra,?_⟩
  · change Nat.card U.Index≤2000000*(H+Nat.sqrt (H*q)); omega
  · change U.vertexCount test+3*E.card≤q+2000000*(H+Nat.sqrt (H*q)); omega
  · change 3*E.card≤2000000*(H+Nat.sqrt (H*q)); omega
  · change Nat.card U.lost+E.card≤2000000*(H+Nat.sqrt (H*q)); omega
  · change U.auxCount test+Nat.card U.lost+E.card≤2000000*(H+Nat.sqrt (H*q)); omega
  · intro a
    exact lmTrigonTest_card Y P a.val
  · intro t ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact lmDigonTest_card Y P f
  · change U.vertexCount test+(V\(univ.image test).biUnion id).card≤q+2000000*(H+Nat.sqrt (H*q)); omega

end RandomThresholds
