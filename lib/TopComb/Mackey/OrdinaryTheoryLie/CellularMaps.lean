module

public import TopComb.EquivariantHomotopy.FamilyHomology.Pairs
public import TopComb.GCW.Whitehead

/-!
# Cellular approximation for maps of relative `G`-complexes

Let `(X, A)` and `(Y, B)` be relative `G`-complexes for a topological group `G`, where `A` and `B`
are arbitrary closed `G`-subspaces. Every `G`-map of pairs `f : (X, A) → (Y, B)` is `G`-homotopic,
relative to `A`, to a `G`-map of pairs which maps `X_{<n}` into `Y_{<n}` for all `n`
(`GTopPair.exists_cellular`; compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II (2.1), for complexes without base).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval

namespace TopComb

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Cellular approximation.** A `G`-map of pairs `f : (X, A) → (Y, B)` between relative
`G`-complexes is `G`-homotopic, as a map of pairs, to a map `f'` with `f'(X_{<n}) ⊆ Y_{<n}` for all
`n`, which agrees with `f` on `A`. -/
theorem GTopPair.exists_cellular [IsTopologicalGroup G] {P Q : GTopPair G}
    (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier))
    (K' : RelGCWComplex.{u, u} G (univ : Set Q.carrier) (Q.sub : Set Q.carrier)) (f : P ⟶ Q) :
    ∃ f' : P ⟶ Q, GHomotopic f f' ∧ (∀ a ∈ P.sub, f'.toMap a = f.toMap a) ∧
      ∀ n, ∀ x ∈ K.skeletonLT n, f'.toMap x ∈ K'.skeletonLT n := by
  have hf := f.toMap.continuous
  obtain ⟨H, L, hHc, hHG, hHh, hLc, hLG, hLD, hLS, hLH⟩ := K.exists_extend_lift
    (ContinuousMap.id Q.carrier) (fun _ _ ↦ rfl) (S := fun n ↦ K'.skeletonLT (n + 1))
    (fun m n hmn ↦ K'.skeletonLT_mono (Nat.succ_le_succ hmn))
    (fun n g y hy ↦ K'.smul_mem_skeletonLT g hy) (fun n j ↦ by
      have hST : K'.skeletonLT (n + 1) ∩ MulAction.fixedPoints (K.isotropy n j) Q.carrier ⊆
          univ ∩ MulAction.fixedPoints (K.isotropy n j) Q.carrier :=
        inter_subset_inter_left _ (subset_univ _)
      exact ((K'.isNConnectedPair_fixedPoints (K.isotropy n j) n).hasDiskLifting hST le_rfl
        ).homeomorph_comp (Homeomorph.refl _) (Homeomorph.setCongr (univ_inter _)))
    (fun p ↦ f.toMap p.2) (hf.comp continuous_snd).continuousOn
    (fun g t x _ ↦ f.toMap.map_smul g x) f.toMap hf.continuousOn
    (fun g a _ ↦ f.toMap.map_smul g a)
    (fun a ha ↦ K'.base_subset_skeletonLT _ (f.mapsTo a ha)) (fun _ _ ↦ rfl)
  have hHcont : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  refine ⟨⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x ↦ hLG g x (mem_univ x)⟩, fun a ha ↦ ?_⟩,
    ⟨⟨H, hHcont⟩, fun x ↦ hHh (0, x) (.inl ⟨rfl, mem_univ x⟩),
      fun x ↦ (hLH x (mem_univ x)).symm, fun t g x ↦ hHG g t x (mem_univ x), fun t x hx ↦ ?_⟩,
    hLD, fun n x hx ↦ ?_⟩
  · exact (congrArg (· ∈ Q.sub) (hLD a ha)).mpr (f.mapsTo a ha)
  · exact (congrArg (· ∈ Q.sub) (hHh (t, x) (.inr ⟨mem_univ _, hx⟩))).mpr (f.mapsTo x hx)
  · cases n with
    | zero =>
      have hx : x ∈ P.sub := K.skeletonLT_zero.subset hx
      exact K'.base_subset_skeletonLT 0
        ((congrArg (· ∈ Q.sub) (hLD x hx)).mpr (f.mapsTo x hx))
    | succ n => exact hLS n x hx

end TopComb
