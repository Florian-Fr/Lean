import RandomThresholds.LocalGlobalArcGlueTopology

/-! Actual simplicial union of two finite disks along a specified
common boundary arc. The exact common-realization fibers are derived
from injective labels and the explicit arc parametrization. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Set
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

def arcVertex (k : ℕ) (hk : k<b+3) (j : Fin (k+1)) : Fin D.n :=
  D.boundaryVertex ⟨j.val,by omega⟩

theorem arcVertex_injective (k : ℕ) (hk : k<b+3) : Function.Injective (D.arcVertex k hk) := by
  intro i j h
  exact Fin.ext (congrArg (fun j : Fin (b+3) => j.val) (D.boundary_inj h))

def arcSide (k : ℕ) (hk : k<b+3) (i : Fin k) : Finset (Fin D.n) :=
  D.rim ⟨i.val,by omega⟩

theorem arcSide_eq (k : ℕ) (hk : k<b+3) (i : Fin k) :
    D.arcSide k hk i = {D.arcVertex k hk i.castSucc,D.arcVertex k hk i.succ} := by
  unfold arcSide arcVertex rim
  have he : (⟨i.val,by omega⟩ : Fin (b+3))+1=⟨i.succ.val,by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add_one]
    have h : (⟨i.val,by omega⟩:Fin (b+3))≠Fin.last (b+2) := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_last] at hv
      omega
    rw [ite_eq_right h]
    rfl
  rw [he]
  rfl

end DiskDomain

structure ArcGlue {b c : ℕ} (D : DiskDomain b) (E : DiskDomain c) (V : Type*) (k : ℕ) where
  positive : 0<k
  kD : k<b+3
  kE : k<c+3
  left : Fin D.n ↪ V
  right : Fin E.n ↪ V
  vertices : ∀ v, v∈Set.range left ∨ v∈Set.range right
  common_vertex : ∀ v w, left v=right w ↔
    ∃ j : Fin (k+1), v=D.arcVertex k kD j ∧ w=E.arcVertex k kE j
  common_faces : ∀ s∈E.complex, (∀ w∈s, ∃ v, left v=right w) → ∃ i, s⊆E.arcSide k kE i

namespace ArcGlue
variable {b c k : ℕ} {D : DiskDomain b} {E : DiskDomain c} {V : Type*}
  [DecidableEq V] (G : ArcGlue D E V k)

omit [DecidableEq V] in
theorem common_label (i : Fin (k+1)) : G.left (D.arcVertex k G.kD i)=G.right (E.arcVertex k G.kE i) :=
  (G.common_vertex _ _).mpr ⟨i,rfl,rfl⟩

def leftPre : PreAbstractSimplicialComplex V := D.complex.toPreAbstractSimplicialComplex.map G.left
def rightPre : PreAbstractSimplicialComplex V := E.complex.toPreAbstractSimplicialComplex.map G.right

def complex : AbstractSimplicialComplex V :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {s | s∈G.leftPre ∨ s∈G.rightPre} (by
    intro v
    rcases G.vertices v with ⟨u,rfl⟩|⟨u,rfl⟩
    · refine ⟨{G.left u},Or.inl ?_,mem_singleton_self _⟩
      exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{u},D.complex.singleton_mem u,by simp⟩
    · refine ⟨{G.right u},Or.inr ?_,mem_singleton_self _⟩
      exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{u},E.complex.singleton_mem u,by simp⟩)

theorem mem_complex {s : Finset V} : s∈G.complex ↔ s∈G.leftPre ∨ s∈G.rightPre := by
  constructor
  · intro h
    obtain ⟨hne,t,ht,hsub⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp h
    rcases ht with ht|ht
    · exact Or.inl ((G.leftPre.isRelLowerSet_faces ht).2 hsub hne)
    · exact Or.inr ((G.rightPre.isRelLowerSet_faces ht).2 hsub hne)
  · intro h
    apply TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem h
    exact h.elim (fun h => (G.leftPre.isRelLowerSet_faces h).1) (fun h => (G.rightPre.isRelLowerSet_faces h).1)

theorem leftPre_le : G.leftPre≤G.complex.toPreAbstractSimplicialComplex := fun _ h => G.mem_complex.mpr (Or.inl h)
theorem rightPre_le : G.rightPre≤G.complex.toPreAbstractSimplicialComplex := fun _ h => G.mem_complex.mpr (Or.inr h)

def leftHomeo : D.complex.Realization ≃ₜ {x : G.complex.Realization // x.val.support∈G.leftPre} :=
  D.complex.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph G.left rfl rfl G.leftPre_le
def rightHomeo : E.complex.Realization ≃ₜ {x : G.complex.Realization // x.val.support∈G.rightPre} :=
  E.complex.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph G.right rfl rfl G.rightPre_le

def leftReal (x : D.complex.Realization) : G.complex.Realization := (G.leftHomeo x).val
def rightReal (x : E.complex.Realization) : G.complex.Realization := (G.rightHomeo x).val

theorem leftReal_val (x : D.complex.Realization) : (G.leftReal x).val=Finsupp.mapDomain G.left x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ rfl rfl G.leftPre_le x
theorem rightReal_val (x : E.complex.Realization) : (G.rightReal x).val=Finsupp.mapDomain G.right x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ rfl rfl G.rightPre_le x

theorem leftReal_injective : Function.Injective G.leftReal := Subtype.val_injective.comp G.leftHomeo.injective
theorem rightReal_injective : Function.Injective G.rightReal := Subtype.val_injective.comp G.rightHomeo.injective
theorem continuous_leftReal : Continuous G.leftReal := continuous_subtype_val.comp G.leftHomeo.continuous
theorem continuous_rightReal : Continuous G.rightReal := continuous_subtype_val.comp G.rightHomeo.continuous

theorem real_cover (x : G.complex.Realization) : x∈Set.range G.leftReal ∨ x∈Set.range G.rightReal := by
  rcases G.mem_complex.mp (G.complex.support_mem x) with h|h
  · exact Or.inl ⟨G.leftHomeo.symm ⟨x,h⟩,congrArg Subtype.val (G.leftHomeo.apply_symm_apply ⟨x,h⟩)⟩
  · exact Or.inr ⟨G.rightHomeo.symm ⟨x,h⟩,congrArg Subtype.val (G.rightHomeo.apply_symm_apply ⟨x,h⟩)⟩

theorem arcTime_segment (hk : 0<k) (t : ArcTime k) :
    ∃ i : Fin k, ∃ r : ℝ, 0≤r ∧ r≤1 ∧ t.val=i.val+r := by
  rcases eq_or_lt_of_le t.property.2 with h|h
  · refine ⟨⟨k-1,by omega⟩,1,zero_le_one,le_rfl,?_⟩
    change t.val=((k-1:ℕ):ℝ)+1
    rw [h,Nat.cast_sub (by omega),Nat.cast_one]
    ring
  · obtain ⟨i,hi,r,hr0,hr1,he⟩ := Planar.exists_floor_decomp (show t.val∈Ico (0:ℝ) k from ⟨t.property.1,h⟩)
    exact ⟨⟨i,hi⟩,r,hr0,hr1.le,he⟩

/-- The two embedded realizations agree at every common arc parameter.
The equality follows directly from the two matched endpoint labels
on each individual arc segment. -/
theorem common_param (t : ArcTime k) :
    G.leftReal (D.initialArcParam k G.kD t)=G.rightReal (E.initialArcParam k G.kE t) := by
  obtain ⟨i,r,hr0,hr1,he⟩ := arcTime_segment G.positive t
  let jD : Fin (b+3) := ⟨i.val,by have := G.kD; omega⟩
  let jE : Fin (c+3) := ⟨i.val,by have := G.kE; omega⟩
  have hjD : jD+1 = ⟨i.val+1,by have := G.kD; omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add_one]
    have h : jD≠Fin.last (b+2) := by
      intro h
      have hh := congrArg Fin.val h
      change i.val=b+2 at hh
      have := G.kD
      omega
    rw [ite_eq_right h]
  have hjE : jE+1 = ⟨i.val+1,by have := G.kE; omega⟩ := by
    apply Fin.ext
    rw [Fin.val_add_one]
    have h : jE≠Fin.last (c+2) := by
      intro h
      have hh := congrArg Fin.val h
      change i.val=c+2 at hh
      have := G.kE
      omega
    rw [ite_eq_right h]
  have hD : (cycleParam b (arcTimeInCycle b k G.kD t)).val =
      (1-r) • Finsupp.single jD 1 + r • Finsupp.single (jD+1) 1 := by
    have h' : arcTimeInCycle b k G.kD t=⟨jD.val+r,by
      constructor
      · positivity
      · have h' : (jD.val:ℝ)+1≤(b+3:ℕ) := by exact_mod_cast jD.isLt
        linarith⟩ := Subtype.ext he
    rw [h',cycleParam_segment b jD r hr0 hr1]
  have hE : (cycleParam c (arcTimeInCycle c k G.kE t)).val =
      (1-r) • Finsupp.single jE 1 + r • Finsupp.single (jE+1) 1 := by
    have h' : arcTimeInCycle c k G.kE t=⟨jE.val+r,by
      constructor
      · positivity
      · have h' : (jE.val:ℝ)+1≤(c+3:ℕ) := by exact_mod_cast jE.isLt
        linarith⟩ := Subtype.ext he
    rw [h',cycleParam_segment c jE r hr0 hr1]
  apply Subtype.ext
  rw [G.leftReal_val,G.rightReal_val,DiskDomain.initialArcParam,DiskDomain.initialArcParam,
    DiskDomain.domainRimHomeo_val,DiskDomain.domainRimHomeo_val,hD,hE,
    ← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp,Finsupp.mapDomain_add,Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul,Finsupp.mapDomain_smul,Finsupp.mapDomain_smul,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,Finsupp.mapDomain_single,Finsupp.mapDomain_single,Finsupp.mapDomain_single]
  have h₁ : (G.left ∘ D.rimEmbedding) jD = (G.right ∘ E.rimEmbedding) jE := G.common_label i.castSucc
  have h₂ : (G.left ∘ D.rimEmbedding) (jD+1)=(G.right ∘ E.rimEmbedding) (jE+1) := by
    rw [hjD,hjE]
    exact G.common_label i.succ
  rw [h₁,h₂]

/-- The common fibers of the two actual simplicial realization maps
are exactly the shared boundary arc parameters. -/
theorem actual_seam (x : D.complex.Realization) (y : E.complex.Realization) :
    G.leftReal x=G.rightReal y ↔
      ∃ t : ArcTime k, x=D.initialArcParam k G.kD t ∧ y=E.initialArcParam k G.kE t := by
  constructor
  · intro h
    have hs := congrArg (fun z : G.complex.Realization => z.val.support) h
    rw [G.leftReal_val,G.rightReal_val,Finsupp.mapDomain_support_of_injective G.left.injective,
      Finsupp.mapDomain_support_of_injective G.right.injective] at hs
    have hface := G.common_faces y.val.support (E.complex.support_mem y) (by
      intro w hw
      have hm := Finset.mem_image_of_mem G.right hw
      rw [← hs] at hm
      obtain ⟨v,_,hv⟩ := mem_image.mp hm
      exact ⟨v,hv⟩)
    obtain ⟨i,hi⟩ := hface
    let j : Fin (c+3) := ⟨i.val,by have := G.kE; omega⟩
    have hbd : y∈cycleCarrier E.complex (E.incidence.boundary E.incidence.faces) :=
      ⟨E.rim j,E.rim_in_boundary j,hi⟩
    let u := E.domainRimHomeo.symm ⟨y,hbd⟩
    have hu : (E.domainRimHomeo u).val=y :=
      congrArg Subtype.val (E.domainRimHomeo.apply_symm_apply ⟨y,hbd⟩)
    have hu' : y.val.support=u.val.support.image E.rimEmbedding := by
      rw [← hu,E.domainRimHomeo_val,Finsupp.mapDomain_support_of_injective E.rimEmbedding.injective]
    have hsub : u.val.support⊆indexEdge j := by
      apply (Finset.image_subset_image_iff E.rimEmbedding.injective).mp
      rw [← hu']
      simpa [indexEdge,DiskDomain.rimEmbedding,DiskDomain.rim,DiskDomain.arcSide,j] using hi
    have hmem : u∈initialArc c k := ⟨j,i.isLt,hsub⟩
    obtain ⟨t,ht⟩ := (show y∈Set.range (E.initialArcParam k G.kE) from
      (E.initialArcParam_range k G.positive G.kE).symm ▸ ⟨u,hmem,hu.symm⟩)
    exact ⟨t,G.leftReal_injective (h.trans ((congrArg G.rightReal ht.symm).trans (G.common_param t).symm)),ht.symm⟩
  · rintro ⟨t,rfl,rfl⟩
    exact G.common_param t

/-- Actual abstract simplicial union along a marked rim arc is a
topological disk, with no assumed seam identification. -/
def diskHomeo : G.complex.Realization ≃ₜ DiskBall :=
  glueAlongArcHomeo D E k G.positive G.kD G.kE G.leftReal G.rightReal G.continuous_leftReal
    G.continuous_rightReal G.leftReal_injective G.rightReal_injective G.real_cover G.actual_seam

end ArcGlue
end
end RandomThresholds.LocalGlobal
