import RandomThresholds.OrdinaryLiteralCatalogue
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
noncomputable local instance lmRelativeFoldFinite : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance lmRelativeFoldFintype : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance lmRelativeTrigonFintype : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance lmRelativeDigonFintype : Fintype (LMDigon Y P) := Fintype.ofFinite _
noncomputable local instance lmRelativeSFintype : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
noncomputable local instance lmRelativeEFintype : Fintype ((LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
noncomputable local instance lmRelativeVFintype : Fintype ((LMQ Y P).SupportVertex (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _

def lmRelativeLabels := ((lmActualTests Y P S D).biUnion id)
def lmRelativeClasses := (LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P))

theorem lmRelativeLabels_project
    (hloc : ∀ t∈lmActualTests Y P S D,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S))) :
    (lmRelativeLabels Y P S D).image P.classLabel=lmRelativeClasses Y P S := by
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
    obtain ⟨t,ht,hu⟩:=mem_biUnion.mp hu
    obtain ⟨A,hA,huA⟩:=mem_biUnion.mp (hloc t ht hu)
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hA
    have hwfix : P.classLabel w=w := by
      obtain ⟨e,b,rfl⟩:=((LMQ Y P).supportLabels_mem_iff _ _).mp hw
      exact lm_folded_endpoint_fixed Y P e.val b
    have hB := P.block_unique (P.block_mem w) huA
    have he := (P.classLabel_eq_iff u w).mpr hB
    rwa [he,hwfix]
  · intro hv
    change v∈(LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)) at hv
    rw [←lmTrigonLabels_projected Y P S] at hv
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
    exact mem_image.mpr ⟨u,by rw [lmRelativeLabels,lm_literal_total_labels];exact mem_union_left _ hu,rfl⟩

/-- Generic exact conversion from a genuine literal trigon atlas with
the correct role/face overhead to its full LM test code, including
every paid digon. -/
theorem lm_bounded_of_literal (q R B : ℕ) (hR : 1≤R) (hD : D.card≤R)
    (hq : q=(lmRelativeClasses Y P S).card)
    (U : LiteralSphereAtlas (fun f : (↑S : Set (LMTrigon Y P))=>lmTrigonTest Y P f.val))
    (hV : U.vertexCount _≤q+21200*nearSurfaceRoleBound q R)
    (hF : U.faceCount _≤2*q+76000*nearSurfaceRoleBound q R)
    (hLost : Nat.card U.lost≤1800*nearSurfaceRoleBound q R)
    (hAux : U.auxCount _≤78000*nearSurfaceRoleBound q R)
    (hRange : U.labelRange _=↑(lmTrigonLabels Y P S))
    (hB : 200000*(R+1+nearSurfaceRoleBound q R)≤B)
    (hlo : 2*q≤S.card+R+2)
    (hloc : ∀ t∈lmActualTests Y P S D,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S))) :
    ∃ (a : BoundedOrdinaryAtlas q (lmRelativeLabels Y P S D).card B)
      (l : Fin (lmRelativeLabels Y P S D).card→Fin n),
      univ.image l=lmRelativeLabels Y P S D ∧ boundedOrdinaryTriangles a l=lmActualTests Y P S D := by
  let test := fun f : (↑S : Set (LMTrigon Y P))=>lmTrigonTest Y P f.val
  let E := D.image (lmDigonTest Y P)
  let W := lmRelativeLabels Y P S D
  have hTests : univ.image test=S.image (lmTrigonTest Y P) := by
    ext t
    constructor
    · intro ht
      obtain ⟨f,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨f.val,f.property,rfl⟩
    · intro ht
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨⟨f,hf⟩,mem_univ _,rfl⟩
  have hTestUnion : univ.image test∪E=lmActualTests Y P S D := by rw [hTests];rfl
  have hRange' : U.labelRange test=↑((univ.image test).biUnion id) := by rw [hTests];exact hRange
  have hW : W=(univ.image test∪E).biUnion id := by rw [hTestUnion];rfl
  have hWq : q≤W.card := by
    rw [hq,←lmRelativeLabels_project Y P S D hloc]
    exact card_image_le
  have he : E.card≤R := card_image_le.trans hD
  have hEuler := U.sphere_atlas_euler test
  have hLower := U.auxCount_bound test
  change U.auxCount test + Nat.card (↑S : Set (LMTrigon Y P))≤U.faceCount test+Nat.card U.lost at hLower
  have hf : Nat.card (↑S : Set (LMTrigon Y P))=S.card := by simp
  rw [hf] at hLower
  change U.vertexCount test≤q+21200*nearSurfaceRoleBound q R at hV
  change U.faceCount test≤2*q+76000*nearSurfaceRoleBound q R at hF
  change U.auxCount test≤78000*nearSurfaceRoleBound q R at hAux
  change U.auxCount test + S.card≤U.faceCount test+Nat.card U.lost at hLower
  have hindex : Nat.card U.Index≤B := by omega
  have hsize : U.vertexCount test+3*E.card≤q+B := by omega
  have hrep : U.vertexCount test+3*E.card-W.card≤B := by omega
  have herase : U.auxCount test+Nat.card U.lost+E.card≤B := by omega
  obtain ⟨a,l,hl,hd⟩:=ordinary_literal_bounded_atlas test U E
    (fun a=>lmTrigonTest_card Y P a.val)
    (fun t ht=>by obtain ⟨f,_,rfl⟩:=mem_image.mp ht;exact lmDigonTest_card Y P f)
    W hW hRange' q B hindex (by omega) hsize hrep herase
  exact ⟨a,l,hl,hd.trans hTestUnion⟩

/-- Actual small-boundary (in particular simple-root) support yields an
exact bounded ordinary chart with surplus measured by total true tests. -/
theorem lm_relative_small_code_crossing (j : ℕ)
    (hc : (LMSupport Y P S).DualConnected)
    (hχ : (LMSupport Y P S).normalizedChi≤1)
    (hd : (LMSupport Y P S).freeEdges.card≤j) :
    let q := (lmRelativeClasses Y P S).card
    ∃ D : Finset (LMDigon Y P),
      let U := lmActualTests Y P S D
      let W := lmRelativeLabels Y P S D
      let H := ((U.card:ℤ)-2*q+j+2).toNat
      let R := 3*H+j+1
      let B := 200000*(R+1+nearSurfaceRoleBound q R)
      ∃ (a : BoundedOrdinaryAtlas q W.card B) (l : Fin W.card→Fin n),
        Y∈testEvent U ∧ (∀ t∈U,t.card=3) ∧
        (U.card:ℤ)=2*q-j-2+H ∧ q≤W.card ∧ W.card≤q+H ∧
        W.image P.classLabel=lmRelativeClasses Y P S ∧
        univ.image l=W ∧ boundedOrdinaryTriangles a l=U ∧
        (∀ t∈U,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S)) ∧
          ∀ A∈P.blocksUsed (lmRelativeClasses Y P S),¬t⊆A) := by
  let q := (lmRelativeClasses Y P S).card
  obtain ⟨D,hW,hcard,hreal,hvalid,hloc,hseam⟩ := lm_actual_role_budget Y P S
  let U := lmActualTests Y P S D
  let W := lmRelativeLabels Y P S D
  let H := ((U.card:ℤ)-2*q+j+2).toNat
  let R := 3*H+j+1
  let B := 200000*(R+1+nearSurfaceRoleBound q R)
  let X := LMSupport Y P S
  have hp : ∀ e,1≤X.degree e := by
    intro e
    obtain ⟨f,i,hi⟩ := (LMQ Y P).support_every_edge _ e
    unfold TriComplex.degree
    exact Finset.card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩⟩⟩
  have hk : q≤Nat.card X.NormalVertex := (LMQ Y P).supportLabels_le_normalized _
  have hh := X.lm_small_boundary_defect_identity j q hp
  have hf : Nat.card (↑S : Set (LMTrigon Y P))=S.card := by simp
  rw [hf] at hh
  change U.card=S.card+D.card at hcard
  change X.normalizedChi≤1 at hχ
  change X.freeEdges.card≤j at hd
  have hpos : 0≤(U.card:ℤ)-2*q+j+2 := by omega
  have hH : (H:ℤ)=(U.card:ℤ)-2*q+j+2 := Int.toNat_of_nonneg hpos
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
  obtain ⟨A,hV,hF,hLost,hAux,hRange⟩:=lm_actual_small_boundary_atlas Y P S D q j H rfl hc hχ hd hseam' (by omega)
  have hlo : 2*q≤S.card+R+2 := by omega
  obtain ⟨a,l,ha,hl⟩:=lm_bounded_of_literal Y P S D q R B (by omega) (by omega) rfl A hV hF hLost hAux hRange le_rfl hlo
    (fun t ht=>(hloc t ht).1)
  refine ⟨D,a,l,hreal,hvalid,?_,hqW,hWq,hProj,ha,hl,hloc⟩
  change (U.card:ℤ)=2*q-j-2+H
  omega

#print axioms lm_bounded_of_literal
theorem lm_relative_small_code (j : ℕ)
    (hc : (LMSupport Y P S).DualConnected)
    (hχ : (LMSupport Y P S).normalizedChi≤1)
    (hd : (LMSupport Y P S).freeEdges.card≤j) :
    let q := (lmRelativeClasses Y P S).card
    ∃ D : Finset (LMDigon Y P),
      let U := lmActualTests Y P S D
      let W := lmRelativeLabels Y P S D
      let H := ((U.card:ℤ)-2*q+j+2).toNat
      let R := 3*H+j+1
      let B := 200000*(R+1+nearSurfaceRoleBound q R)
      ∃ (a : BoundedOrdinaryAtlas q W.card B) (l : Fin W.card→Fin n),
        Y∈testEvent U ∧ (∀ t∈U,t.card=3) ∧
        (U.card:ℤ)=2*q-j-2+H ∧ q≤W.card ∧ W.card≤q+H ∧
        W.image P.classLabel=lmRelativeClasses Y P S ∧
        univ.image l=W ∧ boundedOrdinaryTriangles a l=U := by
  obtain ⟨D,a,l,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := lm_relative_small_code_crossing Y P S j hc hχ hd
  exact ⟨D,a,l,h1,h2,h3,h4,h5,h6,h7,h8⟩

#print axioms lm_relative_small_code
end
end RandomThresholds

#print axioms RandomThresholds.lm_relative_small_code_crossing
