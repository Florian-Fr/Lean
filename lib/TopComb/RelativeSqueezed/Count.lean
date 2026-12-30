module

public import TopComb.RelativeSqueezed.Main
public import TopComb.Kneser.StableCount

/-!
# Counting facets by translation orbits
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

open StableKneser

/-- Every orbit has an initial and a terminal configuration. -/
theorem layer_count (hi : Lower n k I) :
    (layer I).card = (I.filter fun X => 0 ∈ X).card := by
  have hE : (I.filter fun X => up X ∈ I).image up = I.filter fun X => 0 ∉ X := by
    ext Y
    constructor
    · intro h
      obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,zero_notMem_up⟩
    intro h
    obtain ⟨hy,h₀⟩ := mem_filter.mp h
    obtain ⟨X,rfl⟩ := decr h₀
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hi.weaker hy,hy⟩,rfl⟩
  have he := congrArg card hE
  have hinj : Function.Injective up := image_injective Nat.succ_injective
  rw [card_image_of_injective _ hinj] at he
  have hx := card_filter_add_card_filter_not (s := I) (fun X => up X ∈ I)
  have hy := card_filter_add_card_filter_not (s := I) (fun X => 0 ∈ X)
  unfold layer
  omega

theorem layer_faces (hi : Lower n k I) (hk : 1 ≤ k) :
    (relative I).faceCount (2*k-1) = (layer I).card := by
  have he : {T | T ∈ relative I ∧ T.card = 2*k-1+1} =
      ((layer I).image facet : Set (Finset ℕ)) := by
    ext T
    rw [mem_coe,mem_image,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm,hc⟩
      obtain ⟨X,hx,he⟩ := (top_relative hi hk (by omega : T.card = 2*k)).mp hm
      exact ⟨X,hx,he.symm⟩
    rintro ⟨X,hx,rfl⟩
    have hg := hi.tag _ (mem_layer.mp hx).1
    exact ⟨(facet_mem hi hk hg).mpr hx,by rw [facet_size hg]; omega⟩
  rw [faceCount_def,he,Set.ncard_coe_finset]
  exact card_image_of_injOn (fun _ h _ g => facet_inj (hi.tag _ (mem_layer.mp h).1)
    (hi.tag _ (mem_layer.mp g).1))

theorem first_count (hi : Lower n k I) (hw : Wide n k I) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (I.filter fun X => 0 ∈ X).card = (pathSets 2 2 (n-3) (k-1)).card := by
  have hX {X : Finset ℕ} (hx : X ∈ I.filter fun X => 0 ∈ X) :
      X.erase 0 ∈ pathSets 2 2 (n-3) (k-1) := by
    obtain ⟨hx,h₀⟩ := mem_filter.mp hx
    have hg := hi.tag _ hx
    refine mem_pathSets.mpr ⟨⟨?_,by rw [card_erase_of_mem h₀,hg.card]⟩,?_⟩
    · intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have : i ≠ 1 := ne_of_mem_of_not_mem hi (hg.spaced _ h₀)
      have := hg.lt _ hi
      omega
    intro i hi j hj hij
    have : j ≠ i+1 := ne_of_mem_of_not_mem (mem_of_mem_erase hj)
      (hg.spaced _ (mem_of_mem_erase hi))
    omega
  refine card_bij (fun X _ => X.erase 0) (fun _ hx => hX hx) ?_ ?_
  · intro X hx Y hy he
    exact (insert_erase (mem_filter.mp hx).2).symm.trans
      ((congrArg (insert 0) he).trans (insert_erase (mem_filter.mp hy).2))
  intro Y hy
  obtain ⟨⟨hb,hc⟩,hg⟩ := mem_pathSets.mp hy
  have h₀ : 0 ∉ Y := fun h => by have := hb _ h; omega
  have ht : Tag n k (insert 0 Y) := by
    refine ⟨by rw [card_insert_of_notMem h₀]; omega,?_,?_⟩
    · intro i hi hi'
      have hp := (mem_insert.mp hi').resolve_left (by omega)
      rcases mem_insert.mp hi with rfl|hi
      · have := hb _ hp
        omega
      · have := hg _ hi _ hp (Nat.lt_succ_self i)
        omega
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · omega
    have := hb _ hi
    omega
  exact ⟨_,mem_filter.mpr ⟨hw _ ht (mem_insert_self _ _),mem_insert_self _ _⟩,erase_insert h₀⟩

/-- **Lemma 3.13**. The exact number of facets with the prescribed maximal element. -/
theorem count {S : Finset (Finset ℕ)} (hs : Family n k S) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : ∃ X ∈ S, Cap n k X) :
    (ball n k S).faceCount (2*k-1) = (n-k-1).choose (k-1) := by
  have hi := ideal_lower n k S
  rw [hs.difference hk,layer_faces hi hk,layer_count hi,first_count hi (hs.wide hn h) hk hn]
  rcases hk.eq_or_lt with hh|hh
  · subst k
    simp [card_pathSets_zero]
  have he := card_pathSets 1 2 (n-3) (k-2)
  rw [show k-2+1 = k-1 by omega,show n-3-1*(k-2) = n-k-1 by omega] at he
  exact he

end TopComb.RelativeSqueezed
