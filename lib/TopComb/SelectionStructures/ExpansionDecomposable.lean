module

public import TopComb.SelectionStructures.LinkCriterion
public import TopComb.CohenMacaulay.Shellable
public import TopComb.StellarMoves.VertexDecomposable

/-!
# Parallel expansions of vertex-decomposable complexes

Let `K` be a pure vertex-decomposable complex of dimension `d`. All its parallel expansions are pure
of dimension `d` and vertex-decomposable, hence `(d - 1)`-connected. Purity is part of the
definition of `IsVertexDecomposable`.

* `isPure_parallelExpansion`: parallel expansions of pure complexes are pure.
* `isVertexDecomposable_parallelExpansion`: the expansions are vertex-decomposable.
* `isConnBelow_parallelExpansion_of_isVertexDecomposable`: they are `(d - 1)`-connected.
* `IsVertexDecomposable.isLinkConnected`: pure vertex-decomposable complexes of dimension `d` are
  link-connected up to `d`, so that the criterion of
  `TopComb.SelectionStructures.LinkCriterion` applies to them.

The statements are Lemma 3 of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832. The proof is the one given there: a vertex `(w, i)` that is added in parallel to
another vertex is a shedding vertex.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopologicalSpace TopComb.StellarMoves

namespace TopComb.SelectionStructures

theorem isVertexDecomposable_map {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : PreAbstractSimplicialComplex V} {f : V → V'} (hf : Function.Injective f)
    (h : IsVertexDecomposable K) : IsVertexDecomposable (K.map f) := by
  induction h using IsVertexDecomposable.induction with
  | bot =>
    have : (⊥ : PreAbstractSimplicialComplex V).map f = ⊥ := eq_bot_iff.2 fun _ hσ => by
      obtain ⟨_, h, -⟩ := mem_map_iff.1 hσ
      exact h.elim
    exact this ▸ .bot
  | step K v hpure hv _ _ ih₁ ih₂ =>
    refine .of_link_deletion (v := f v) (hpure.imp fun d => (isPure_map_iff f hf).2)
      (mem_map_iff.2 ⟨{v}, hv, image_singleton f v⟩) ?_ ?_
    · rwa [map_link f hf, image_singleton] at ih₁
    · rwa [map_deletion f hf, image_singleton] at ih₂

variable {W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex W} {d : ℕ}

/-- Pure vertex-decomposable complexes of dimension `d` are link-connected up to `d`: the link of
every face `σ` with at most `d` vertices is `(d - 1 - |σ|)`-connected. -/
theorem IsVertexDecomposable.isLinkConnected (h : IsVertexDecomposable K) (hd : K.IsPure d)
    (hne : K ≠ ⊥) : IsLinkConnected d K :=
  (isLinkConnected_iff_isHomotopyCohenMacaulay hd hne).2
    (isHomotopyCohenMacaulay_of_isShellable (h.isShellable hd))

/-- **Parallel expansions of pure complexes are pure.** -/
theorem isPure_parallelExpansion {D : W → Finset ℕ} (hD : ∀ w, {w} ∈ K → (D w).Nonempty)
    (hd : K.IsPure d) : (parallelExpansion K D).IsPure d := by
  classical
  refine isPure_iff.2 ?_
  rintro τ ⟨hτ, hinj, hτD⟩
  obtain ⟨ρ, hρ, hτρ, hcard⟩ := hd.exists_coface hτ
  have hsub : ∀ w ∈ ρ, ∃ i, i ∈ D w := fun w hw => hD w (singleton_mem_of_mem hρ hw)
  choose! g hg using hsub
  let S := (ρ \ τ.image Prod.fst).image fun w => (w, g w)
  have himg : S.image Prod.fst = ρ \ τ.image Prod.fst := by
    rw [image_image]
    exact image_id
  have hS : ∀ v ∈ S, v.1 ∈ ρ ∧ v.1 ∉ τ.image Prod.fst ∧ v.2 = g v.1 := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    exact ⟨(mem_sdiff.1 hw).1, (mem_sdiff.1 hw).2, rfl⟩
  have hU : (τ ∪ S).image Prod.fst = ρ := by
    rw [image_union, himg, union_sdiff_of_subset hτρ]
  have hinj' : Set.InjOn Prod.fst ((τ ∪ S : Finset (W × ℕ)) : Set (W × ℕ)) := by
    intro v hv v' hv' he
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hv' with hv' | hv'
    · exact hinj hv hv' he
    · exact ((hS _ hv').2.1 (he ▸ mem_image_of_mem _ hv)).elim
    · exact ((hS _ hv).2.1 (he ▸ mem_image_of_mem _ hv')).elim
    · exact Prod.ext he (by rw [(hS _ hv).2.2, (hS _ hv').2.2, he])
  refine ⟨τ ∪ S, ⟨by rwa [hU], hinj', fun v hv => ?_⟩, subset_union_left, ?_⟩
  · rcases mem_union.1 hv with hv | hv
    · exact hτD v hv
    · rw [(hS v hv).2.2]
      exact hg _ (hS v hv).1
  · rw [← hcard, ← hU, card_image_of_injOn hinj']

/-- **Parallel expansions of vertex-decomposable complexes** (Lemma 3 of arXiv:2606.16832). Let `K`
be vertex-decomposable and pure of dimension `d`. If the set `D w` is not empty for every vertex `w`
of `K`, then the parallel expansion of `K` by the sets `D w` is again pure of dimension `d` and
vertex-decomposable. -/
theorem isVertexDecomposable_parallelExpansion [Finite W] {D : W → Finset ℕ}
    (hD : ∀ w, {w} ∈ K → (D w).Nonempty) (hd : K.IsPure d) (h : IsVertexDecomposable K) :
    (parallelExpansion K D).IsPure d ∧ IsVertexDecomposable (parallelExpansion K D) := by
  classical
  have := Fintype.ofFinite W
  refine ⟨isPure_parallelExpansion hD hd, ?_⟩
  let U : Finset W := univ.filter fun w => (D w).Nonempty
  have hU : ∀ w, {w} ∈ K → w ∈ U := fun w hw => mem_filter.2 ⟨mem_univ w, hD w hw⟩
  refine parallelExpansion_induction (U := U)
    (p := fun D => IsVertexDecomposable (parallelExpansion K D))
    (fun D hDU hD1 => ?_) (fun D w i j hDU hi hj hij ih => ?_) D (fun w => by simp [U])
  · obtain ⟨f, hf, he⟩ := parallelExpansion_eq_map (K := K) hDU hD1
    have hK : inducedComplex K U = K := le_antisymm (inducedComplex_le K U) fun σ hσ =>
      ⟨hσ, fun w hw => hU w (singleton_mem_of_mem hσ hw)⟩
    rw [he, hK]
    exact isVertexDecomposable_map hf h
  · by_cases hw : {w} ∈ K
    · refine .of_link_deletion (v := (w, i))
        ⟨d, isPure_parallelExpansion (fun v hv => (hDU v).2 (hU v hv)) hd⟩
        (singleton_mem_parallelExpansion.2 ⟨hw, hi⟩) ?_ (by rwa [deletion_parallelExpansion])
      rw [← link_parallelExpansion_update hi hj hij]
      exact isVertexDecomposable_link ih (singleton_nonempty _)
    · rwa [parallelExpansion_congr fun v hv => ?_] at ih
      exact Function.update_of_ne (fun h : v = w => hw (h ▸ hv)) _ _

/-- **Connectivity of parallel expansions of vertex-decomposable complexes** (Lemma 3 of
arXiv:2606.16832): they are `(d - 1)`-connected, if the complex is pure of dimension `d`. -/
theorem isConnBelow_parallelExpansion_of_isVertexDecomposable [Finite W] {D : W → Finset ℕ}
    (hD : ∀ w, {w} ∈ K → (D w).Nonempty) (hd : K.IsPure d) (hne : K ≠ ⊥)
    (h : IsVertexDecomposable K) : IsConnBelow d (Nerve.Poly (parallelExpansion K D)) := by
  obtain ⟨h₁, h₂⟩ := isVertexDecomposable_parallelExpansion hD hd h
  refine (IsVertexDecomposable.isLinkConnected h₂ h₁ fun hbot => ?_).isConnBelow
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces hσ).1
  have hwK := singleton_mem_of_mem hσ hw
  obtain ⟨i, hi⟩ := hD w hwK
  have := singleton_mem_parallelExpansion.2 ⟨hwK, hi⟩
  rw [hbot] at this
  exact notMem_bot this

end TopComb.SelectionStructures
