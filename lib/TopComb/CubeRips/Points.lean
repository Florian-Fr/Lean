module

public import TopComb.CubeRips.Matching
public import TopComb.CubeRips.Bits

/-! # The discrete case of arXiv:2103.01040

At scale zero there are exactly the singleton faces, with one
vertex per binary string. The same matching applies to the discrete
links at scale one.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset HammingVR TauCeti.SetLike PosetMatching
open scoped ContinuousMap

theorem point_matching {V : Type} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {s : Finset V} (hs : s.Nonempty)
    (h : ∀ σ : Finset V, σ ∈ K ↔ ∃ v ∈ s, σ = {v}) :
    HasSphereMatching K 0 (#s - 1) := by
  obtain ⟨v,hv⟩ := hs
  let C := (s.erase v).image fun w => ({w} : Finset V)
  refine ⟨default,isAcyclic_of_strictMono_step (fun _ => (0:ℕ)) (fun _ _ h => h.1.elim),
    v,C,(h _).mpr ⟨v,hv,rfl⟩,?_,?_,?_,?_⟩
  · simp [C]
  · intro σ hσ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hσ
    exact ⟨(h _).mpr ⟨x,(mem_erase.mp hx).2,rfl⟩,card_singleton _⟩
  · exact (card_image_of_injective _ (fun _ _ he => singleton_injective he)).trans
      (card_erase_of_mem hv)
  intro σ
  refine iff_of_true ⟨fun h => h.elim,by rintro ⟨_,h,_⟩; exact h.elim⟩ ?_
  intro hσ
  obtain ⟨x,hx,rfl⟩ := (h _).mp hσ
  rcases eq_or_ne x v with rfl|hne
  · exact .inl rfl
  exact .inr (mem_image.mpr ⟨x,mem_erase.mpr ⟨hne,hx⟩,rfl⟩)

/-- At scale zero the Hamming cube consists of the singleton faces. -/
theorem zero_faces {n : ℕ} (σ : Finset (Word n)) :
    σ ∈ vr n 0 ↔ ∃ v, σ = {v} := by
  rw [mem_vr]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
    intro y hy
    exact mem_singleton.mpr (eq_of_hammingDist_eq_zero (Nat.eq_zero_of_le_zero (h y hy x hx)))
  rintro ⟨v,rfl⟩
  simp

/-- The scale-zero observation from the abstract of arXiv:2103.01040. -/
theorem zero_homotopyEquiv (n : ℕ) :
    Nonempty ((vr n 0).Realization ≃ₕ TopCat.sphereBouquet (2^n - 1) 0) := by
  have hm := point_matching (K := (vr n 0).toPreAbstractSimplicialComplex)
    (univ_nonempty (α := Word n)) (fun σ => by simpa using zero_faces σ)
  have hc : #(univ : Finset (Word n)) = 2^n := by simp [Word]
  rw [hc] at hm
  obtain ⟨e⟩ := hm.nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans e⟩

end TopComb.CubeRips
