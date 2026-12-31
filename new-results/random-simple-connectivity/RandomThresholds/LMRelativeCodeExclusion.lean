import RandomThresholds.LMRelativeValidCode
import RandomThresholds.PruningLMCodeBounds
namespace RandomThresholds
open Finset PlanarEnumeration Pruning LocalGlobal TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} {κ : Type}
def lmSmallActualAtlasBudget (q j H : ℕ) : ℕ :=
  let R := 3*H+j+1
  200000*(R+1+nearSurfaceRoleBound q R)
def lmNearActualAtlasBudget (q U R : ℕ) : ℕ :=
  let j := 9*q/R
  let J := j+2
  let H := U+J-2*q
  let R' := 3*(H+J)+j+6
  200000*(R'+1+nearSurfaceRoleBound q R')
def LMRelativeBinRealized
    (Y : Set (Finset (Fin n)))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (q D L r : ℕ) : Prop :=
  ∃ (a : RelativeOrdinaryAtlas q D L 0) (x : Fin q→κ×Fin n),
    RelativeValid q r id (↑(sparseLMUniverse n):Set _) (firstRoleCandidates F C)
        (@Finset.univ _ (Fintype.ofFinite _)) (firstRoleCandidate C)
        (fun a x=>relativeOrdinaryAtlasTriangles a C x) (a,x) ∧
    Y∈testEvent (relativeGoodTests (firstRoleCandidate C) (fun a x=>relativeOrdinaryAtlasTriangles a C x) (a,x))

theorem lmRelativeCrossing_card_le (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (L : ℕ)
    (hcover : LMSparseCovered Y P F C L) (T : Finset (Fin n))
    (U : Finset (Finset (Fin n))) (hcard : ∀ t∈U,t.card=3)
    (hcross : ∀ t∈U,t⊆mergeUnion (P.blocksUsed T)) :
    U.card≤(T.card*L)^3 := by
  let A := P.blocksUsed T
  have hA : A.card≤T.card := card_image_le
  have hB : (mergeUnion A).card≤T.card*L := by
    unfold mergeUnion
    calc
      _≤∑ a∈A,a.card := card_biUnion_le
      _≤∑ _a∈A,L := sum_le_sum (fun a ha=>hcover.1 a (P.blocksUsed_subset T ha))
      _=A.card*L := by simp
      _≤_ := Nat.mul_le_mul_right L hA
  have hsub : U⊆(mergeUnion A).powersetCard 3 := by
    intro t ht
    exact mem_powersetCard.mpr ⟨hcross t ht,hcard t ht⟩
  calc
    U.card≤_ := card_le_card hsub
    _=(mergeUnion A).card.choose 3 := card_powersetCard _ _
    _≤(mergeUnion A).card^3 := Nat.choose_le_pow _ _
    _≤_ := Nat.pow_le_pow_left hB _
theorem lmSmallCodeExcluded_of_relative
    (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]
    (M B L : ℕ) (hB : 1≤B) (hcover : LMSparseCovered Y P F C L)
    (habs : ∀ q j H,0<j→q≤M→B*(j+1)<q→
      H≤(q*L)^3+j+2→
      ¬LMRelativeBinRealized Y F C q (lmSmallActualAtlasBudget q j H) L (2*q-j-2+H)) :
    LMSmallBoundaryCodeExcluded Y P M B := by
  classical
  intro S j q hj hq hBq DD U W H R A
  rintro ⟨a,l,hreal,hval,hcard,hqW,hWq,hproj,hl,he,hcross⟩
  have hW' : W.card≤q+A := by
    have hHA : H≤A := by dsimp [A,R]; omega
    omega
  have hq' : (univ.image (P.classLabel ∘ l)).card=q := by
    rw [←image_image,hl,hproj]
  have hcross' : ∀ t∈U,∀ B∈P.blocksUsed (univ.image (P.classLabel ∘ l)),¬t⊆B := by
    rw [←image_image,hl,hproj]
    exact fun t ht=>(hcross t ht).2
  have hjq : j+2≤2*q := by
    have h1 : j+1≤B*(j+1) := by nlinarith
    omega
  have hr : 2*q-j-2+H≤U.card := by omega
  obtain ⟨a',x,hv,htrue,_⟩:=lm_actual_relative_valid_code Y P F C hcover a l U
    (Fin.elim0 : Fin 0→Fin n) hqW hW' hq' he (fun i=>Fin.elim0 i) hcross' hreal hval hr
  have hU := lmRelativeCrossing_card_le Y P F C L hcover _ U hval (fun t ht=>(hcross t ht).1)
  change U.card≤(q*L)^3 at hU
  have hH : H≤(q*L)^3+j+2 := by omega
  exact habs q j H hj hq hBq hH ⟨a',x,hv,htrue⟩

theorem lmNearCodeExcluded_of_relative
    (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    [Nonempty (Fin n)] [Nonempty (LMEdge Y P)]
    (M q0 R L : ℕ) (ε : ℝ) (hcover : LMSparseCovered Y P F C L)
    (habs : ∀ (q U : ℕ), q ≤ M → q0 < q →
      (2-ε)*(q:ℝ) ≤ (U:ℝ) → U≤(q*L)^3 →
      ¬LMRelativeBinRealized Y F C q (lmNearActualAtlasBudget q U R) L U) :
    LMNearSurfaceCodeExcluded Y P M q0 R ε := by
  classical
  intro S q hq hq0 DD U W j J H R' A hden
  rintro ⟨a,l,hreal,hval,hcard,hqW,hWq,hproj,hl,he,hcross⟩
  have hW' : W.card≤q+A := by
    have hHR : H≤R' := by
      change H≤3*(H+J)+j+6
      calc
        H≤H+J := Nat.le_add_right _ _
        _≤3*(H+J) := by simpa using Nat.mul_le_mul_right (H+J) (show 1≤3 by decide)
        _≤3*(H+J)+j := Nat.le_add_right _ _
        _≤_ := Nat.le_add_right _ _
    have hHA : H≤A := by
      change H≤200000*(R'+1+nearSurfaceRoleBound q R')
      omega
    omega
  have hq' : (univ.image (P.classLabel ∘ l)).card=q := by
    rw [←image_image,hl,hproj]
  have hcross' : ∀ t∈U,∀ B∈P.blocksUsed (univ.image (P.classLabel ∘ l)),¬t⊆B := by
    rw [←image_image,hl,hproj]
    exact fun t ht=>(hcross t ht).2
  have hr : U.card≤U.card := le_rfl
  obtain ⟨a',x,hv,htrue,_⟩:=lm_actual_relative_valid_code Y P F C hcover a l U
    (Fin.elim0 : Fin 0→Fin n) hqW hW' hq' he (fun i=>Fin.elim0 i) hcross' hreal hval hr
  have hHA : H=U.card+(9*q/R+2)-2*q := by omega
  have hA : A=lmNearActualAtlasBudget q U.card R := by
    unfold A R' J j lmNearActualAtlasBudget
    rw [hHA]
  have hU := lmRelativeCrossing_card_le Y P F C L hcover _ U hval (fun t ht=>(hcross t ht).1)
  apply habs q U.card hq hq0 hden hU
  rw [←hA]
  exact ⟨a',x,hv,htrue⟩
#print axioms lmRelativeCrossing_card_le
#print axioms lmSmallCodeExcluded_of_relative
#print axioms lmNearCodeExcluded_of_relative
end
end RandomThresholds
