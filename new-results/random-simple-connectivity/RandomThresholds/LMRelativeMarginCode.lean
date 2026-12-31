import RandomThresholds.LMRelativeLiteralCode
import RandomThresholds.LMAtlasRegimes
import RandomThresholds.TopologyLMAtlasRoles
namespace RandomThresholds
open Finset TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P))
noncomputable local instance lmMarginFoldFinite : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance lmMarginFoldFintype : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance lmMarginTrigonFintype : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance lmMarginDigonFintype : Fintype (LMDigon Y P) := Fintype.ofFinite _
noncomputable local instance lmMarginSFintype : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
noncomputable local instance lmMarginEFintype : Fintype ((LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
noncomputable local instance lmMarginVFintype : Fintype ((LMQ Y P).SupportVertex (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _

theorem lm_relative_margin_code_crossing (j J : ℕ)
    (hc : (LMSupport Y P S).DualConnected)
    (hχ : (LMSupport Y P S).normalizedChi≤2)
    (hd : (LMSupport Y P S).freeEdges.card≤j)
    (hlo : 2*Nat.card (LMSupport Y P S).NormalVertex≤S.card+J) :
    let q := (lmRelativeClasses Y P S).card
    ∃ D : Finset (LMDigon Y P),
      let U := lmActualTests Y P S D
      let W := lmRelativeLabels Y P S D
      let H := ((U.card:ℤ)-2*q+J).toNat
      let R := 3*(H+J)+j+6
      let B := 200000*(R+1+nearSurfaceRoleBound q R)
      ∃ (a : BoundedOrdinaryAtlas q W.card B) (l : Fin W.card→Fin n),
        Y∈testEvent U ∧ (∀ t∈U,t.card=3) ∧
        (U.card:ℤ)=2*q-J+H ∧ q≤W.card ∧ W.card≤q+H ∧
        W.image P.classLabel=lmRelativeClasses Y P S ∧
        univ.image l=W ∧ boundedOrdinaryTriangles a l=U ∧
        (∀ t∈U,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S)) ∧
          ∀ A∈P.blocksUsed (lmRelativeClasses Y P S),¬t⊆A) := by
  let q := (lmRelativeClasses Y P S).card
  obtain ⟨D,hW,hcard,hreal,hvalid,hloc,hseam⟩ := lm_actual_role_budget Y P S
  let U := lmActualTests Y P S D
  let W := lmRelativeLabels Y P S D
  let H := ((U.card:ℤ)-2*q+J).toNat
  let R := 3*(H+J)+j+6
  let B := 200000*(R+1+nearSurfaceRoleBound q R)
  let X := LMSupport Y P S
  have hk : q≤Nat.card X.NormalVertex := (LMQ Y P).supportLabels_le_normalized _
  change 2*Nat.card X.NormalVertex≤S.card+J at hlo
  change U.card=S.card+D.card at hcard
  have hpos : 0≤(U.card:ℤ)-2*q+J := by omega
  have hH : (H:ℤ)=(U.card:ℤ)-2*q+J := Int.toNat_of_nonneg hpos
  have hD : D.card≤H := by omega
  have hWq : W.card≤q+H := by change W.card≤Nat.card X.NormalVertex+D.card at hW;omega
  have hProj : W.image P.classLabel=lmRelativeClasses Y P S :=
    lmRelativeLabels_project Y P S D (fun t ht=>(hloc t ht).1)
  have hqW : q≤W.card := by rw [show q=(lmRelativeClasses Y P S).card from rfl,←hProj];exact card_image_le
  have hseam' : Nat.card (X.ExtraSeams (LMSeams Y P S))≤D.card := by
    unfold LMSeams
    convert hseam using 1
    unfold X LMSupport
    congr 3 <;> apply Subsingleton.elim
  obtain ⟨A,hV,hF,hLost,hAux,hRange⟩:=lm_actual_margin_atlas Y P S D q j H J rfl hc hχ hd hseam' hlo (by omega)
  have hlo' : 2*q≤S.card+R+2 := by omega
  obtain ⟨a,l,ha,hl⟩:=lm_bounded_of_literal Y P S D q R B (by omega) (by omega) rfl A hV hF hLost hAux hRange le_rfl hlo'
    (fun t ht=>(hloc t ht).1)
  refine ⟨D,a,l,hreal,hvalid,?_,hqW,hWq,hProj,ha,hl,hloc⟩
  change (U.card:ℤ)=2*q-J+H
  omega

theorem lm_relative_margin_code (j J : ℕ)
    (hc : (LMSupport Y P S).DualConnected)
    (hχ : (LMSupport Y P S).normalizedChi≤2)
    (hd : (LMSupport Y P S).freeEdges.card≤j)
    (hlo : 2*Nat.card (LMSupport Y P S).NormalVertex≤S.card+J) :
    let q := (lmRelativeClasses Y P S).card
    ∃ D : Finset (LMDigon Y P),
      let U := lmActualTests Y P S D
      let W := lmRelativeLabels Y P S D
      let H := ((U.card:ℤ)-2*q+J).toNat
      let R := 3*(H+J)+j+6
      let B := 200000*(R+1+nearSurfaceRoleBound q R)
      ∃ (a : BoundedOrdinaryAtlas q W.card B) (l : Fin W.card→Fin n),
        Y∈testEvent U ∧ (∀ t∈U,t.card=3) ∧
        (U.card:ℤ)=2*q-J+H ∧ q≤W.card ∧ W.card≤q+H ∧
        W.image P.classLabel=lmRelativeClasses Y P S ∧
        univ.image l=W ∧ boundedOrdinaryTriangles a l=U := by
  obtain ⟨D,a,l,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := lm_relative_margin_code_crossing Y P S j J hc hχ hd hlo
  exact ⟨D,a,l,h1,h2,h3,h4,h5,h6,h7,h8⟩

#print axioms lm_relative_margin_code
end
end RandomThresholds

#print axioms RandomThresholds.lm_relative_margin_code_crossing
