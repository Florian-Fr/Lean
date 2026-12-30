module

public import TopComb.RelativeSqueezed.Trim

/-!
# Relative balls in every final interval of labels

For each `a`, the paper's lower endpoint is `a+1`.
Nonemptiness forces the remaining interval to support at least `k` dominoes.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {L S S' : Finset (Finset ℕ)} {a : ℕ}

/-- The sliced squeezed ball `B(S,a+1)`. -/
def restricted (n k a : ℕ) (S : Finset (Finset ℕ)) := body (slice a (ideal n k S))

/-- The stacked PL ball condition with skeleton specified by the maximum face size. -/
def Stacked (k b : ℕ) (K : PreAbstractSimplicialComplex ℕ) :=
  K.IsCombinatorialBall (2*k-1) ∧
    ∀ T ∈ K, T.card ≤ b → T ∈ K.pseudomanifoldBoundary (2*k-1)

theorem Stacked.shifted {K : PreAbstractSimplicialComplex ℕ} {b : ℕ} (h : Stacked k b K)
    (a : ℕ) : Stacked k b (K.map (· + a)) := by
  have ha : Function.Injective (· + a : ℕ → ℕ) := add_left_injective a
  refine ⟨h.1.map _ ha,fun T ht hc => ?_⟩
  rw [← map_pseudomanifoldBoundary _ _ ha]
  obtain ⟨U,hu,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp ht
  rw [card_image_of_injective _ ha] at hc
  exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨U,h.2 U hu hc,rfl⟩

theorem room (hi : Lower n k I) (he : body (slice a I) ≠ ⊥) :
    (trim a I).Nonempty ∧ 2*k ≤ n-a := by
  have hh : (slice a I).Nonempty := by
    by_contra! hx
    apply he
    rw [hx]
    apply SetLike.ext
    simp [mem_body]
    exact fun _ h => h
  obtain ⟨X,hx⟩ := hh
  have hm : X.image (· - a) ∈ trim a I := mem_image_of_mem _ hx
  have ht := (hi.trimmed a).tag _ hm
  have hsub : facet (X.image (· - a)) ⊆ Icc 1 (n-a) :=
    fun _ hv => mem_Icc.mpr (ground ht hv)
  have hc := card_le_card hsub
  rw [facet_size ht,Nat.card_Icc] at hc
  exact ⟨⟨_,hm⟩,by omega⟩

/-- **Lemma 3.11**, the general case. -/
theorem separated_interval (hs : Family n k S) (h : Before S' S) (hk : 1 ≤ k)
    (he : restricted n k a S ≠ ⊥) :
    Stacked k (k-1) (sdiffFacets (restricted n k a S) (restricted n k a S') (2*k-1)) := by
  have hi := h.cut hs
  have h' := hi.trimmed a
  obtain ⟨hp,hn⟩ := room hi.outer he
  unfold restricted
  rw [← slice_map,← slice_map,← map_eraseFacets _ _ _ (add_left_injective a),
    difference h'.outer h'.inner hk]
  obtain ⟨hb,hs'⟩ := h'.result hp hk hn
  exact Stacked.shifted ⟨hb,fun T ht hc => hs' T ht (by omega)⟩ a

/-- **Lemma 3.11**, the sharper estimate for the unit translate. -/
theorem translated_interval (hs : Family n k S) (hk : 1 ≤ k)
    (he : restricted n k a S ≠ ⊥) :
    Stacked k k (sdiffFacets (restricted n k a S) (restricted n k a (moved S)) (2*k-1)) := by
  have hi := ideal_lower n k S
  have ht := hi.trimmed a
  obtain ⟨hp,hn⟩ := room hi he
  have hL : trim a (ideal n k S) \ trim a (ideal n k (moved S)) =
      layer (trim a (ideal n k S)) := by
    ext X
    rw [mem_sdiff,mem_layer,mem_trim,mem_trim,mem_trim,shift_up,hs.mem_smaller]
  unfold restricted
  rw [← slice_map,← slice_map,← map_eraseFacets _ _ _ (add_left_injective a),
    difference ht ((ideal_lower _ _ _).trimmed _) hk,hL]
  exact Stacked.shifted (ht.relative_ball hp hk hn) a

end TopComb.RelativeSqueezed
