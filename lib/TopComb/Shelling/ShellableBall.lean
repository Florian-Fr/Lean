module

public import TopComb.Shelling.RelativeShelling
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarShelling
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Shellable proper subcomplexes of spheres are balls

A shellable `d`-dimensional complex that is a proper subcomplex of a combinatorial `d`-sphere is a
combinatorial `d`-ball (`TopComb.ShellingExtends.isCombinatorialBall`). This is one half of a
theorem of Danaraj and Klee: a shellable pseudomanifold is a sphere if its boundary is empty, and a
ball otherwise.

## References

* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
-/

public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {d : ℕ} {L L' S : PreAbstractSimplicialComplex ι}
  {F : Finset ι}

/-- In dimension `0` the first two vertices of a shelling exhaust the sphere. -/
private theorem eq_of_step_zero (hS : IsCombinatorialSphere S 0) (hL0 : L ≠ ⊥) (hF : F.card = 1)
    (hFL : F ∉ L) (hL : ∀ σ, σ ∈ L' ↔ σ ∈ L ∨ σ.Nonempty ∧ σ ⊆ F) (hLS : L' ≤ S) : L' = S := by
  obtain ⟨U, hU, rfl⟩ := IsCombinatorialSphere.zero_iff.mp hS
  refine le_antisymm hLS fun σ hσ => ?_
  obtain ⟨τ, hτ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hL0)
  have h1 := mem_simplexBoundary.mp (hLS ((hL τ).mpr (Or.inl hτ)))
  have h2 := mem_simplexBoundary.mp
    (hLS ((hL F).mpr (Or.inr ⟨card_pos.mp (by omega), subset_rfl⟩)))
  have h3 := mem_simplexBoundary.mp hσ
  have c1 := card_lt_card h1.2
  have c3 := card_lt_card h3.2
  have p1 := h1.1.card_pos
  have p3 := h3.1.card_pos
  obtain ⟨a, rfl⟩ := card_eq_one.mp (show τ.card = 1 by omega)
  obtain ⟨b, rfl⟩ := card_eq_one.mp hF
  obtain ⟨c, rfl⟩ := card_eq_one.mp (show σ.card = 1 by omega)
  have hab : a ≠ b := fun h => hFL (h ▸ hτ)
  have hUab : ({a, b} : Finset ι) = U := by
    refine eq_of_subset_of_card_le ?_ (by rw [hU, card_pair hab])
    exact insert_subset (singleton_subset_iff.mp h1.2.1) h2.2.1
  have hc : c ∈ ({a, b} : Finset ι) := hUab ▸ singleton_subset_iff.mp h3.2.1
  rcases mem_insert.mp hc with rfl | hc
  · exact (hL _).mpr (Or.inl hτ)
  · rw [mem_singleton.mp hc]
    exact (hL _).mpr (Or.inr ⟨singleton_nonempty _, subset_rfl⟩)

/-- One step of a shelling inside a sphere. -/
private theorem isCombinatorialBall_step (hS : IsCombinatorialSphere S d)
    (hB : IsCombinatorialBall L d) (hF : F.card = d + 1) (hFL : F ∉ L)
    (hL : ∀ σ, σ ∈ L' ↔ σ ∈ L ∨ σ.Nonempty ∧ σ ⊆ F)
    (hv : ∀ σ ∈ L, ∃ v ∈ F, v ∉ σ ∧ ∀ τ ⊆ F, v ∉ τ → τ.Nonempty → τ ∈ L) (hLS : L' ≤ S)
    (hne : L' ≠ S) : IsCombinatorialBall L' d := by
  classical
  have hFne : F.Nonempty := card_pos.mp (by omega)
  have hL0 := hB.ne_bot
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (eq_of_step_zero hS hL0 hF hFL hL hLS) hne
  have hLL' : L ≤ L' := fun σ h => (hL σ).mpr (Or.inl h)
  have hFL' : F ∈ L' := (hL F).mpr (Or.inr ⟨hFne, subset_rfl⟩)
  have hL' : L' = L ⊔ simplex F := SetLike.ext fun σ =>
    (hL σ).trans (by rw [mem_sup, mem_simplex])
  have herase : ∀ x ∈ F, (F.erase x).card = d := fun x hx => by
    rw [card_erase_of_mem hx, hF, Nat.add_sub_cancel]
  have herne : ∀ x ∈ F, (F.erase x).Nonempty := fun x hx => card_pos.mp (by rw [herase x hx]; omega)
  have hSw := (isWeakPseudomanifold_iff.mp
    (isClosedWeakPseudomanifold_iff.mp hS.isClosedWeakPseudomanifold).1).2
  let R := F.filter fun x => F.erase x ∈ L
  have hR : ∀ {x}, x ∈ R ↔ x ∈ F ∧ F.erase x ∈ L := by simp [R]
  have hvR : ∀ σ ∈ L, ∃ v ∈ R, v ∉ σ := fun σ hσ => by
    obtain ⟨v, h1, h2, h3⟩ := hv σ hσ
    exact ⟨v, hR.mpr ⟨h1, h3 _ (erase_subset _ _) (notMem_erase _ _) (herne v h1)⟩, h2⟩
  -- the faces of `F` in `L` that lie in `F` with one vertex removed are boundary ridges of `L`
  have hbd : ∀ x ∈ R, L.IsBoundaryRidge d (F.erase x) := fun x hx => by
    obtain ⟨hxF, hxL⟩ := hR.mp hx
    have hrid : L.IsRidge d (F.erase x) := isRidge_iff.mpr ⟨hxL, herase x hxF⟩
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := hB.isPure.exists_coface hxL
    refine isBoundaryRidge_iff_existsUnique.mpr ⟨hrid, σ,
      mem_incidentFacets_iff.mpr ⟨hσ, hσ1, hσ2⟩, fun τ hτ => ?_⟩
    obtain ⟨hτ, hτ1, hτ2⟩ := mem_incidentFacets_iff.mp hτ
    by_contra hστ
    have h3 : ({F, σ, τ} : Set (Finset ι)) ⊆ S.incidentFacets d (F.erase x) := by
      rintro _ (rfl | rfl | rfl)
      exacts [mem_incidentFacets_iff.mpr ⟨hLS hFL', erase_subset _ _, hF⟩,
        mem_incidentFacets_iff.mpr ⟨hLS (hLL' hσ), hσ1, hσ2⟩,
        mem_incidentFacets_iff.mpr ⟨hLS (hLL' hτ), hτ1, hτ2⟩]
    have h4 : ({F, σ, τ} : Set (Finset ι)).encard = 3 := by
      rw [Set.encard_insert_of_notMem, Set.encard_pair (Ne.symm hστ)]
      · norm_num
      · rintro (h | h)
        exacts [hFL (h ▸ hσ), hFL ((show F = τ from h) ▸ hτ)]
    have h5 := (Set.encard_mono h3).trans (hSw (isRidge_iff.mpr
      ⟨hLS (hLL' hxL), herase x hxF⟩))
    rw [h4] at h5
    exact absurd h5 (by decide)
  have hinf : ∀ {σ}, σ ∈ L ⊓ simplex F → ∃ x ∈ R, σ ⊆ F.erase x := fun {σ} h => by
    obtain ⟨h1, h2⟩ := mem_inf.mp h
    replace h2 := mem_simplex.mp h2
    obtain ⟨v, hv1, hv2⟩ := hvR σ h1
    exact ⟨v, hv1, fun y hy => mem_erase.mpr ⟨fun h => hv2 (h ▸ hy), h2.2 hy⟩⟩
  by_cases hRF : R = F
  · -- the simplex `F` closes the sphere
    exfalso
    have hsub : simplexBoundary F ≤ L.pseudomanifoldBoundary d := fun σ hσ => by
      obtain ⟨h1, h2⟩ := mem_simplexBoundary.mp hσ
      obtain ⟨x, hx, hxσ⟩ := Finset.exists_of_ssubset h2
      exact mem_pseudomanifoldBoundary_iff.mpr ⟨h1, _, hbd x (hRF.symm ▸ hx), fun y hy =>
        mem_erase.mpr ⟨fun h => hxσ (h ▸ hy), h2.1 hy⟩⟩
    have heq := eq_of_le_of_isCombinatorialSphere hsub
      (isCombinatorialSphere_simplexBoundary (n := d - 1) (by omega))
      (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hB hd)
    refine hne (eq_of_le_of_isClosedWeakPseudomanifold_of_isPseudomanifold hd hLS
      (fun h => (h ▸ hFL' : F ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim)
      (isClosedWeakPseudomanifold_iff.mpr
        ⟨isWeakPseudomanifold_iff.mpr ⟨?_, ?_⟩, ?_⟩)
      hS.isPseudomanifold)
    · refine isPure_iff.mpr fun σ hσ => ?_
      rcases (hL σ).mp hσ with h | h
      · obtain ⟨τ, h1, h2⟩ := hB.isPure.exists_coface h
        exact ⟨τ, hLL' h1, h2⟩
      · exact ⟨F, hFL', h.2, hF⟩
    · intro ρ hρ
      refine le_trans (Set.encard_mono fun σ hσ => ?_)
        (hSw (isRidge_iff.mpr ⟨hLS (isRidge_iff.mp hρ).1, (isRidge_iff.mp hρ).2⟩))
      exact mem_incidentFacets_iff.mpr
        ⟨hLS (mem_incidentFacets_iff.mp hσ).1, (mem_incidentFacets_iff.mp hσ).2⟩
    · refine pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ => ?_
      obtain ⟨hρ, σ, hσ, huniq⟩ := isBoundaryRidge_iff_existsUnique.mp hρ
      obtain ⟨hρL, hρc⟩ := isRidge_iff.mp hρ
      replace huniq := fun τ h1 h2 h3 => huniq τ (mem_incidentFacets_iff.mpr ⟨h1, h2, h3⟩)
      have hcase : ρ ∈ L := by
        rcases (hL ρ).mp hρL with h | h
        · exact h
        · obtain ⟨x, hx, hxρ⟩ := Finset.exists_of_ssubset
            (h.2.ssubset_of_ne fun h' => by rw [h'] at hρc; omega)
          have h1 : ρ = F.erase x := eq_of_subset_of_card_le
            (fun y hy => mem_erase.mpr ⟨fun h => hxρ (h ▸ hy), h.2 hy⟩)
            (by rw [herase x hx, hρc])
          exact h1 ▸ (hR.mp (hRF.symm ▸ hx)).2
      -- `ρ` is a boundary ridge of `L`, hence contained in `F`
      have h1 : L.IsBoundaryRidge d ρ := by
        obtain ⟨τ, h2, h3, h4⟩ := hB.isPure.exists_coface hcase
        refine isBoundaryRidge_iff_existsUnique.mpr ⟨isRidge_iff.mpr ⟨hcase, hρc⟩, τ,
          mem_incidentFacets_iff.mpr ⟨h2, h3, h4⟩, fun τ' h' => ?_⟩
        obtain ⟨h5, h6, h7⟩ := mem_incidentFacets_iff.mp h'
        exact (huniq τ' (hLL' h5) h6 h7).trans (huniq τ (hLL' h2) h3 h4).symm
      have h2 : ρ ∈ simplexBoundary F := heq ▸ mem_pseudomanifoldBoundary_iff.mpr
        ⟨(L.isRelLowerSet_faces hcase).1, ρ, h1, subset_rfl⟩
      have h3 : ρ ⊆ F := (mem_simplexBoundary.mp h2).2.1
      obtain ⟨τ, h4, h5, h6⟩ := hB.isPure.exists_coface hcase
      have h7 := huniq τ (hLL' h4) h5 h6
      have h8 := huniq F hFL' h3 hF
      exact hFL (h8.trans h7.symm ▸ h4)
  · rw [hL']
    have hRsub : R ⊆ F := filter_subset _ _
    refine hB.sup_simplex_of_inter_eq_biUnion_erase hd hF hFL hRsub ?_ ?_ ?_ ?_
    · obtain ⟨τ, hτ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hL0)
      obtain ⟨v, hv1, -⟩ := hvR τ hτ
      exact card_pos.mpr ⟨v, hv1⟩
    · have := card_lt_card (hRsub.ssubset_of_ne hRF)
      omega
    · refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, hx, h1⟩ := hinf h
        have h2 : simplex (F.erase x) ≤ ⨆ x ∈ R, simplex (F.erase x) := le_iSup₂_of_le x hx le_rfl
        exact h2 (mem_simplex.mpr ⟨(L.isRelLowerSet_faces (mem_inf.mp h).1).1, h1⟩)
      · have h2 : ⨆ x ∈ R, simplex (F.erase x) ≤ L ⊓ simplex F := iSup₂_le fun x hx τ hτ => by
          obtain ⟨h3, h4⟩ := mem_simplex.mp hτ
          exact mem_inf.mpr ⟨(L.isRelLowerSet_faces (hR.mp hx).2).2 h4 h3,
            mem_simplex.mpr ⟨h3, h4.trans (erase_subset _ _)⟩⟩
        exact h2 h
    · intro σ h
      obtain ⟨x, hx, h1⟩ := hinf h
      exact mem_pseudomanifoldBoundary_iff.mpr ⟨(L.isRelLowerSet_faces (mem_inf.mp h).1).1, _,
        hbd x hx, h1⟩

/-- **A shellable proper subcomplex of a sphere is a ball.** If a complex `L` of dimension `d` has a
shelling and is a proper subcomplex of a combinatorial `d`-sphere, then `L` is a combinatorial
`d`-ball. -/
theorem ShellingExtends.isCombinatorialBall (h : ShellingExtends (d + 1) ⊥ L)
    (hS : IsCombinatorialSphere S d) (hLS : L < S) (hL0 : L ≠ ⊥) : IsCombinatorialBall L d := by
  induction h with
  | refl => exact absurd rfl hL0
  | @step L L' F _ hF hL hv ih =>
    have hLL' : L ≤ L' := fun σ h => (hL σ).mpr (Or.inl h)
    by_cases hFL : F ∈ L
    · have h1 : L' = L := le_antisymm (fun σ hσ => ((hL σ).mp hσ).elim id fun h =>
        (L.isRelLowerSet_faces hFL).2 h.2 h.1) hLL'
      rw [h1] at hLS hL0 ⊢
      exact ih hLS hL0
    by_cases h0 : L = ⊥
    · have h1 : L' = simplex F := SetLike.ext fun σ => ((hL σ).trans
        (or_iff_right fun h => (h0 ▸ h : σ ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim)).trans
        mem_simplex.symm
      rw [h1]
      exact isCombinatorialBall_simplex hF
    · exact isCombinatorialBall_step hS (ih (hLL'.trans_lt hLS) h0) hF hFL hL hv hLS.le hLS.ne

end TopComb
