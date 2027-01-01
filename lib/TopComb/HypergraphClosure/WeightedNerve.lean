module

public import TopComb.HypergraphClosure.Homology

/-!
# Weighted nerve and its persistence module

Definitions 36 and 44 of arXiv:2409.18310v2. The weight of a family of labels
counts the vertices common to all their edges. A label for an empty edge
occurs as a vertex of weight zero. The filtration runs in descending order.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace TopComb.HypergraphClosure.MHyp

variable (H : MHyp)

/-- The intersection cardinality of Definition 36. -/
def mass (σ : Finset H.E) : ℕ :=
  Nat.card {v : H.V // ∀ e ∈ σ, v ∈ H.inc e}

theorem mass_antitone : Antitone H.mass := by
  intro σ τ h
  exact Nat.card_mono (s := {v : H.V | ∀ e ∈ τ, v ∈ H.inc e})
    (Set.toFinite {v : H.V | ∀ e ∈ σ, v ∈ H.inc e})
    (fun _ hv e he => hv e (h he))

theorem mem_nerve (σ : Finset H.E) :
    σ ∈ H.nerve.faces ↔ σ.Nonempty ∧ 0 < H.mass σ := by
  change σ.Nonempty ∧ (⋂ e ∈ σ, H.inc e).Nonempty ↔ _
  rw [mass, Nat.card_pos_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨⟨x,Set.mem_iInter₂.mp hx⟩⟩,inferInstance⟩
  · rintro ⟨⟨x⟩,_⟩
    exact ⟨x.val,Set.mem_iInter₂.mpr x.property⟩

/-- The weighted nerve at threshold `a`, retaining a singleton of weight
zero precisely at threshold zero. -/
def superlevel (a : ℕ) : PreAbstractSimplicialComplex H.E where
  faces := {σ | σ.Nonempty ∧ (σ.card ≤ 1 ∨ 0 < H.mass σ) ∧ a ≤ H.mass σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hn,hw,ha⟩
    refine ⟨hn, fun τ h ht => ⟨ht,?_,ha.trans (H.mass_antitone h)⟩⟩
    exact hw.imp (fun hc => (Finset.card_le_card h).trans hc)
      (fun hp => hp.trans_le (H.mass_antitone h))

/-- Underlying complex of the weighted nerve, including weight-zero vertices. -/
def weightedNerve := H.superlevel 0

theorem mem_weightedNerve (σ : Finset H.E) :
    σ ∈ H.weightedNerve ↔ σ ∈ H.nerve.faces ∨ σ.card = 1 := by
  rw [mem_nerve]
  change σ.Nonempty ∧ (σ.card ≤ 1 ∨ 0 < H.mass σ) ∧ 0 ≤ H.mass σ ↔ _
  rw [← Finset.card_pos]
  omega

theorem mem_superlevel (a : ℕ) (σ : Finset H.E) :
    σ ∈ H.superlevel a ↔ σ ∈ H.weightedNerve ∧ a ≤ H.mass σ :=
  ⟨fun h => ⟨⟨h.1,h.2.1,Nat.zero_le _⟩,h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩

theorem superlevel_antitone : Antitone H.superlevel := by
  intro a b hab σ hs
  exact ⟨hs.1,hs.2.1,hab.trans hs.2.2⟩

/-- The filtration in Definition 44, indexed by all nonnegative integer thresholds
from high to low. -/
def nerveFiltration : ℕᵒᵈ ⥤ Simp where
  obj a := ⟨H.E, H.superlevel (OrderDual.ofDual a)⟩
  map {a b} f := ⟨id,fun _ hs => by
    rw [Finset.image_id]
    exact H.superlevel_antitone (show OrderDual.ofDual b ≤ OrderDual.ofDual a from leOfHom f) hs⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definition 44, weighted nerve persistent homology in degree `p`. -/
def weightedPersistence (R : Type) [Ring R] (p : ℕ) : ℕᵒᵈ ⥤ ModuleCat R :=
  H.nerveFiltration ⋙ homology R p

/-- An isomorphism of weighted nerves matches edge labels, faces and their weights. -/
structure WeightedIso (K : MHyp) where
  /-- Bijection on labels, including labels of empty edges. -/
  labels : H.E ≃ K.E
  faces (σ : Finset H.E) :
    σ ∈ H.weightedNerve ↔ σ.map labels.toEmbedding ∈ K.weightedNerve
  weights (σ : Finset H.E) (h : σ ∈ H.weightedNerve) :
    H.mass σ = K.mass (σ.map labels.toEmbedding)

variable {H K : MHyp}

/-- On a nonface the intersection is empty. -/
theorem mass_eq_zero {σ : Finset H.E} (hn : σ.Nonempty) (h : σ ∉ H.weightedNerve) :
    H.mass σ = 0 :=
  Nat.eq_zero_of_not_pos fun hp => h ((H.mem_weightedNerve _).mpr
    (.inl ((H.mem_nerve _).mpr ⟨hn,hp⟩)))

theorem WeightedIso.mass_eq (i : H.WeightedIso K) (σ : Finset H.E) (hn : σ.Nonempty) :
    H.mass σ = K.mass (σ.map i.labels.toEmbedding) := by
  by_cases h : σ ∈ H.weightedNerve
  · exact i.weights σ h
  · rw [mass_eq_zero hn h,
      mass_eq_zero (Finset.map_nonempty.mpr hn) (mt (i.faces σ).mpr h)]

end TopComb.HypergraphClosure.MHyp
