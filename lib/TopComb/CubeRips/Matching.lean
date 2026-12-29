module

public import TopComb.CubeRips.Triangles
public import TopComb.Morse.LinkDeletion

/-! # The matching of an intersecting-pair complex

The star-cluster matching on the complex of Lemma 7 of arXiv:2103.01040
has one critical vertex and one critical face for each triangle indexed
by two marked coordinates below the leading bit and a lower coordinate.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips.Labels

open Finset TauCeti.SetLike
variable {V : Type} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  {s : Finset ℕ} {t : ℕ}

theorem matching (D : Labels K s t) : HasSphereMatching K 2
    (∑ a ∈ s with a < t, ∑ b ∈ s with b < a, b) := by
  have hn : D.roots.Nonempty :=
    ⟨D.edge t 0,mem_image.mpr ⟨0,mem_range.mpr D.pos,rfl⟩⟩
  obtain ⟨M,hM,v,hv,h⟩ := cluster D.compatible (fun _ => D.root_single) hn
  have eq (σ : Finset V) :
      σ ∈ (triples s t).image D.tri ↔ σ ∈ K ∧ options K D.roots σ = ∅ ∧ #σ = 3 := by
    constructor
    · rintro hm
      obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := mem_image.mp hm
      exact D.tri_out ht
    exact fun hh => D.out_tri hh.1 hh.2.1
  refine ⟨M,hM,v,(triples s t).image D.tri,D.root_single hv,?_,
    fun σ hσ => ⟨((eq σ).mp hσ).1,((eq σ).mp hσ).2.2⟩,?_,?_⟩
  · simp [eq]
  · rw [card_image_iff.mpr D.tri_injective,card_triples]
  intro σ
  rw [h]
  exact ⟨fun f hσ => (f hσ).imp_right (D.out_tri hσ),fun f hσ =>
    (f hσ).imp_right fun hm => ((eq σ).mp hm).2.1⟩

end TopComb.CubeRips.Labels
