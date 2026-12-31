import RandomThresholds.PlanarEnumerationRootThird
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def RootPositionClass (V : Type) [LinearOrder V] (m n : ℕ) (pos : Option (Fin (m+3))) :=
  {q : RootedDiskClass V m // diskClassInterior q=n ∧ diskClassPosition q=pos}

instance finiteRootPositionClass (m n : ℕ) (pos : Option (Fin (m+3))) :
    Finite (RootPositionClass V m n pos) :=
  inferInstanceAs (Finite {q : RootedDiskClass V m // diskClassInterior q=n ∧ diskClassPosition q=pos})

noncomputable def rootPositionEquiv (m n : ℕ) :
    RootedDiskSizeClass V m n ≃ Σ pos : Option (Fin (m+3)), RootPositionClass V m n pos :=
  (Equiv.sigmaFiberEquiv (fun q : RootedDiskSizeClass V m n => diskClassPosition q.val)).symm.trans
    (Equiv.sigmaCongrRight fun _ => {
      toFun := fun q => ⟨q.val.val,q.val.property,q.property⟩
      invFun := fun q => ⟨⟨q.val,q.property.1⟩,q.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

theorem rootPosition_card (m n : ℕ) :
    rootedDiskCount V m n = ∑ pos : Option (Fin (m+3)), Nat.card (RootPositionClass V m n pos) := by
  rw [rootedDiskCount,Nat.card_congr (rootPositionEquiv (V:=V) m n),Nat.card_sigma]

omit [Finite V] in theorem diskShape_rootPosition {m : ℕ} (K : OrderedDisk V m) :
    diskClassPosition (diskShape K)=rootPosition K := rfl

theorem rootedDisk_exists_spare {m n : ℕ} (K : OrderedDisk V m)
    (hcount : K.interiorCount=n) (hsize : n+m+4 ≤ Nat.card V) :
    ∃ a : V, ({a}:Finset V)∉K.disk := by
  have hle := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
  rw [orderedDisk_boundary_card K] at hle
  have hc : (K.disk.verticesᶜ).ncard > 0 := by
    rw [Set.ncard_compl]
    unfold OrderedDisk.interiorCount at hcount
    omega
  have hn : (K.disk.verticesᶜ).Nonempty := by
    by_contra! h
    rw [h,Set.ncard_empty] at hc
    omega
  obtain ⟨a,ha⟩ := hn
  exact ⟨a,ha⟩

omit [Finite V] in theorem rootPosition_some_recognize {m : ℕ} (K : OrderedDisk V m)
    (i : Fin (m+3)) (h0 : i≠0) (h1 : i≠1) :
    rootPosition K=some i ↔ ({K.order 0,K.order 1,K.order i}:Finset V)∈K.disk := by
  rw [rootPosition_some]
  constructor
  · intro h
    rw [h]
    exact (rootThird_spec K).2.2
  · intro h
    exact (rootThird_unique K (fun he => h0 (K.injective he)) (fun he => h1 (K.injective he)) h).symm

omit [Finite V] in theorem rootPosition_none_recognize {m : ℕ} (K : OrderedDisk V m) :
    rootPosition K=none ↔ ∃ z : V, ({K.order 0,K.order 1,z}:Finset V)∈K.disk ∧
      z∉(K.disk.pseudomanifoldBoundary 2).vertices := by
  rw [rootPosition_none]
  constructor
  · intro h
    exact ⟨rootThird K,(rootThird_spec K).2.2,h⟩
  · rintro ⟨z,hz,hN⟩
    have hn (i : Fin (m+3)) : K.order i∈(K.disk.pseudomanifoldBoundary 2).vertices := by
      change ({K.order i}:Finset V)∈K.disk.pseudomanifoldBoundary 2
      rw [K.boundary]; exact ⟨by simp,i,by simp⟩
    have h0 : z≠K.order 0 := fun he => hN (he.symm ▸ hn 0)
    have h1 : z≠K.order 1 := fun he => hN (he.symm ▸ hn 1)
    rwa [rootThird_unique K h0 h1 hz]

omit [Finite V] in theorem rootPosition_zero_card (m n : ℕ) : Nat.card (RootPositionClass V m n (some 0))=0 := by
  apply Nat.card_eq_zero.mpr
  apply Or.inl
  constructor
  intro q
  let K := q.val.out
  have hK : diskShape K=q.val := Quotient.out_eq _
  have hh := q.property.2
  rw [← hK,diskShape_rootPosition,rootPosition_some] at hh
  exact (rootThird_spec K).1 hh.symm

omit [Finite V] in theorem rootPosition_one_card (m n : ℕ) : Nat.card (RootPositionClass V m n (some 1))=0 := by
  apply Nat.card_eq_zero.mpr
  apply Or.inl
  constructor
  intro q
  let K := q.val.out
  have hK : diskShape K=q.val := Quotient.out_eq _
  have hh := q.property.2
  rw [← hK,diskShape_rootPosition,rootPosition_some] at hh
  exact (rootThird_spec K).2.1 hh.symm

theorem rootPosition_none_zero_card (m : ℕ) : Nat.card (RootPositionClass V m 0 none)=0 := by
  apply Nat.card_eq_zero.mpr
  apply Or.inl
  constructor
  intro q
  let K := q.val.out
  have hK : diskShape K=q.val := Quotient.out_eq _
  have hh := q.property.2
  rw [← hK,diskShape_rootPosition,rootPosition_none] at hh
  have hm : rootThird K∈K.disk.vertices :=
    (K.disk.isRelLowerSet_faces (rootThird_spec K).2.2).2 (by simp) (by simp)
  have hc := q.property.1
  rw [← hK] at hc
  change K.interiorCount=0 at hc
  unfold OrderedDisk.interiorCount at hc
  have hsub := vertices_mono (pseudomanifoldBoundary_le K.disk 2)
  have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hh (he.symm ▸ hm)⟩)
  rw [orderedDisk_boundary_card K] at hlt
  omega

#print axioms rootPosition_card
#print axioms rootPosition_none_zero_card
end RandomThresholds.PlanarEnumeration
