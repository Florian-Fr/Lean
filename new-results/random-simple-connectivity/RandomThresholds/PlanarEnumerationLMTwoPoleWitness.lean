import RandomThresholds.PlanarEnumerationLMFaceBalance
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

def lmPoleFace (z w : V) : Finset (Option V) := {none,some z,some w}

def lmDiskTwoPoleFaces (K : PC V) (root : Finset V) (z w : V) :
    Finset (Finset (Option V)) :=
  insert (lmPoleFace z w) (((sphereTriangles K).erase root).image (fun f => f.image some))

omit [Fintype V] in theorem lmPoleFace_card {z w : V} (h : z≠w) : (lmPoleFace z w).card=3 := by
  simp [lmPoleFace,h]

omit [Fintype V] in theorem lmPoleFace_not_old (A : Finset (Finset V)) (z w : V) :
    lmPoleFace z w∉A.image (fun f => f.image some) := by
  intro h
  obtain ⟨f,hf,he⟩ := mem_image.mp h
  have hh : (none : Option V)∈f.image some := he.symm ▸ (by simp [lmPoleFace])
  obtain ⟨v,_,hv⟩ := mem_image.mp hh
  cases hv

theorem lmDiskTwoPoleFaces_card (K : PC V) (root : Finset V) (z w : V)
    (hS : K.IsCombinatorialSphere 2) (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (hr : root∈K) (hc : root.card=3) :
    (lmDiskTwoPoleFaces K root z w).card+4=2*Fintype.card V := by
  have he := sphereTriangles_card K hS hfull
  have hroot : root∈sphereTriangles K := (mem_sphereTriangles K root).mpr ⟨hr,hc⟩
  rw [lmDiskTwoPoleFaces,card_insert_of_notMem (lmPoleFace_not_old _ _ _),
    card_image_of_injective _ (Finset.image_injective (Option.some_injective V)),card_erase_of_mem hroot]
  have hp : 0<(sphereTriangles K).card := card_pos.mpr ⟨root,hroot⟩
  omega

/-- Actual two-pole hypergraph built from a full ordinary triangular
disk: one additional face contains the fresh pole, every other face
is an actual disk facet. The strict balance is checked on every choice
of allowed vertices and triangle tests. -/
theorem lmDiskTwoPoleFaces_strict (K : PC V)
    (hS : K.IsCombinatorialSphere 2) (hfull : ∀ v : V, ({v}:Finset V)∈K)
    {x z w : V} (hxz : x≠z) (hxw : x≠w) (hzw : z≠w)
    (hr : ({x,z,w}:Finset V)∈K)
    (W : Finset (Option V)) (hx : some x∈W) (hy : none∈W) (hz : some z∈W)
    (T : Finset (Finset (Option V)))
    (hT : T⊆lmDiskTwoPoleFaces K {x,z,w} z w)
    (hTW : ∀ f∈T, f⊆W) :
    T.card≤2*(W.card-3) ∧
      (T.card=2*(W.card-3) →
        (W={some x,none,some z} ∧ T=∅) ∨
        (W=Finset.univ ∧ T=lmDiskTwoPoleFaces K {x,z,w} z w)) := by
  classical
  let root : Finset V := {x,z,w}
  let old := (sphereTriangles K).erase root
  let pole := lmPoleFace z w
  let B : Finset V := Finset.univ.filter (fun v => some v∈W)
  let A : Finset (Finset V) := old.filter (fun f => f.image some∈T)
  let b : Bool := decide (pole∈T)
  have hB (v : V) : v∈B ↔ some v∈W := by simp [B]
  have hBim : B.image some=W.erase none := by
    ext v
    cases v <;> simp [B]
  have hBc : B.card+1=W.card := by
    have hh := congrArg Finset.card hBim
    rw [card_image_of_injective _ (Option.some_injective V),card_erase_of_mem hy] at hh
    have hp : 0<W.card := card_pos.mpr ⟨none,hy⟩
    omega
  have hB2 : 2≤B.card := by
    have hh := card_le_card (show ({x,z}:Finset V)⊆B from insert_subset_iff.mpr
      ⟨(hB x).mpr hx,singleton_subset_iff.mpr ((hB z).mpr hz)⟩)
    rwa [card_pair hxz] at hh
  have hAc : (A.image (fun f => f.image some)).card=A.card :=
    card_image_of_injective _ (Finset.image_injective (Option.some_injective V))
  have hTdecomp : T= if pole∈T then insert pole (A.image (fun f => f.image some))
        else A.image (fun f => f.image some) := by
    ext f
    by_cases hh : pole∈T
    · rw [ite_eq_left hh,mem_insert]
      constructor
      · intro hf
        have ht := hT hf
        change f∈insert pole (old.image (fun f => f.image some)) at ht
        rcases mem_insert.mp ht with h|h
        · exact Or.inl h
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
          exact Or.inr (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hf⟩,rfl⟩)
      · rintro (rfl|h)
        · exact hh
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
          exact (mem_filter.mp hu).2
    · rw [ite_eq_right hh]
      constructor
      · intro hf
        have ht := hT hf
        change f∈insert pole (old.image (fun f => f.image some)) at ht
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ((mem_insert.mp ht).resolve_left (fun he => hh (he ▸ hf)))
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hf⟩,rfl⟩
      · intro hf
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
        exact (mem_filter.mp hu).2
  have hTc : T.card=A.card+b.toNat := by
    by_cases hp : pole∈T
    · rw [hTdecomp,ite_eq_left hp,card_insert_of_notMem (lmPoleFace_not_old _ _ _),hAc]
      simp [b,hp]
    · rw [hTdecomp,ite_eq_right hp,hAc]
      simp [b,hp]
  have hA : ∀ f∈A, f∈K ∧ f.card=3 ∧ f⊆B := by
    intro f hf
    obtain ⟨hfO,hfT⟩ := mem_filter.mp hf
    obtain ⟨hfn,hfm⟩ := mem_erase.mp hfO
    have hh := (mem_sphereTriangles K f).mp hfm
    refine ⟨hh.1,hh.2,?_⟩
    intro v hv
    exact (hB v).mpr (hTW _ hfT (mem_image_of_mem _ hv))
  have hrA : root∉A := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hb : b=true → root⊆B := by
    intro h
    have hp : pole∈T := by simpa [b] using h
    have hpW := hTW pole hp
    exact insert_subset_iff.mpr ⟨(hB x).mpr hx,insert_subset_iff.mpr
      ⟨(hB z).mpr hz,singleton_subset_iff.mpr ((hB w).mpr (hpW (by simp [pole,lmPoleFace])))⟩⟩
  have hc : root.card=3 := by simp [root,hxz,hxw,hzw]
  have H := triangular_disk_two_pole_balance K hS hfull root hr hc A B hB2 hA hrA b hb
  refine ⟨by omega,?_⟩
  intro heq
  rcases H.2 (by omega) with ⟨hBcard,hAe,hbf⟩|⟨hBfull,hAe,hbt⟩
  · left
    have hTf : T=∅ := by
      have hp : pole∉T := by simpa [b] using hbf
      rw [hTdecomp,ite_eq_right hp,hAe,image_empty]
    refine ⟨?_,hTf⟩
    have hWc : W.card=3 := by omega
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩
    · rw [hWc]
      simp [hxz]
  · right
    have hWfull : W=Finset.univ := by
      apply eq_univ_of_forall
      intro v
      cases v with
      | none => exact hy
      | some v => exact (hB v).mp (hBfull ▸ mem_univ _)
    have hp : pole∈T := by simpa [b] using hbt
    exact ⟨hWfull,by rw [hTdecomp,ite_eq_left hp,hAe]; rfl⟩

#print axioms lmDiskTwoPoleFaces_card
#print axioms lmDiskTwoPoleFaces_strict
end
end RandomThresholds.PlanarEnumeration
