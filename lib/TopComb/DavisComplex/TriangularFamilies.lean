module

public import TopComb.DavisComplex.GroupRingCochains
public import TopComb.Nerve.MappingCylinder

/-!
# Families of local maps of simplicial complexes

Let `f : K → K'` be a simplicial map that is increasing on the simplices of `K`, let `A` be a set of
vertices of `K` and `M` a set of vertices of `K'`. If `f` maps the vertices in `A` of every simplex
that is not contained in `A` to `M`, then `f` induces a chain map from the chains of `K` to the
chains of `K'` relative to the full subcomplex on `M`, which vanishes on the simplices contained in
`A` (`TopComb.DavisComplex.localChainMap`). A family of such maps that is triangular with
respect to a rank function presents the functions with finite support on the simplices of `K` as a
direct sum (`TopComb.DavisComplex.bijective_toModule_of_triangular`).

These are the two steps in the computation of the cohomology with compact supports of the Davis
complex by M. W. Davis, in a general form.

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open Finsupp DirectSum TopComb.Nerve

universe u

namespace TopComb.DavisComplex

/-! ### Triangular families -/

section Triangular

variable {k I X : Type u} [CommRing k] [DecidableEq I] {Y : I → Type u}

/-- **Triangular families of partial maps.** Let `p i` be partial maps from `X` to `Y i`, each
defined on a finite set, with sections `s i : Y i → X`. Let `rank` be a function on the indices such
that `p j` is defined on `s i y` only if `j = i` or `rank i < rank j`, that every element of `X` has
the form `s i y`, and that an element `x` with `p i x = y` is `s i y` or has the form `s j y'` with
`rank j < rank i`. Then the functions with finite support on `X` are the direct sum of the duals of
the free modules on the sets `Y i`. -/
theorem bijective_toModule_of_triangular (e : ∀ i, (X →₀ k) →ₗ[k] (Y i →₀ k))
    (he : ∀ i, {x | e i (single x 1) ≠ 0}.Finite) (p : ∀ i, X → Option (Y i))
    (hsome : ∀ i x y, p i x = some y → e i (single x 1) = single y 1)
    (hnone : ∀ i x, p i x = none → e i (single x 1) = 0)
    (s : ∀ i, Y i → X) (hs : ∀ i y, p i (s i y) = some y) (rank : I → ℕ)
    (h₁ : ∀ i y j, j ≠ i → rank j ≤ rank i → p j (s i y) = none)
    (h₂ : ∀ x, ∃ i y, x = s i y)
    (h₃ : ∀ i x y, p i x = some y → x = s i y ∨ ∃ j y', rank j < rank i ∧ x = s j y')
    {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    (L : ∀ i, N i ≃ₗ[k] ((Y i →₀ k) →ₗ[k] k)) :
    Function.Bijective (DirectSum.toModule k I (X →₀ k) fun i =>
      pullbackFinsupp (e i) (he i) ∘ₗ (L i).toLinearMap) := by
  classical
  set T := DirectSum.toModule k I (X →₀ k) fun i =>
      pullbackFinsupp (e i) (he i) ∘ₗ (L i).toLinearMap with hT
  have hTlof (i : I) (f : N i) (x : X) :
      T (DirectSum.lof k I N i f) x = L i f (e i (single x 1)) := by
    rw [hT, DirectSum.toModule_lof]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hsupp : (DFinsupp.support x).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
      hne (DFinsupp.support_eq_empty.mp h)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ rank hsupp
    have hi' : L i (x i) ≠ 0 := fun h => DFinsupp.mem_support_iff.mp hi (by simpa using h)
    obtain ⟨y, hy⟩ : ∃ y, L i (x i) (single y 1) ≠ 0 := by
      by_contra! h
      exact hi' (functional_ext fun y => by simpa using h y)
    refine hy ?_
    have h : T x (s i y) = ∑ j ∈ DFinsupp.support x, L j (x j) (e j (single (s i y) 1)) := by
      conv_lhs => rw [← DirectSum.sum_support_of x]
      rw [map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun j _ => hTlof j (x j) (s i y)
    rw [hx, Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      rw [hnone _ _ (h₁ i y j hji (hmax j hj)), map_zero], hsome _ _ _ (hs i y)] at h
    exact h.symm
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    have key (n : ℕ) : ∀ i, rank i = n → ∀ y, single (s i y) (1 : k) ∈ LinearMap.range T := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro i rfl y
        let g : X →₀ k := T (DirectSum.lof k I N i ((L i).symm (Finsupp.lapply y)))
        have hg (x : X) : g x = e i (single x 1) y := by
          rw [hTlof, LinearEquiv.apply_symm_apply]
          rfl
        let g' : X →₀ k := g - single (s i y) 1
        have h : g' ∈ LinearMap.range T := by
          rw [← Finsupp.sum_single g']
          refine Submodule.sum_mem _ fun x hx => ?_
          have hx' : g x - single (s i y) (1 : k) x ≠ 0 := Finsupp.mem_support_iff.mp hx
          have h₄ : single x (g' x) = g' x • single x (1 : k) := by simp
          rw [h₄]
          refine Submodule.smul_mem _ _ ?_
          rw [hg] at hx'
          rcases hp : p i x with _ | y'
          · have hne : s i y ≠ x := fun h => by
              rw [← h, hs] at hp
              cases hp
            rw [hnone _ _ hp, single_eq_of_ne' hne] at hx'
            simp at hx'
          · rcases h₃ i x y' hp with rfl | ⟨j, y'', hj, rfl⟩
            · rw [hsome _ _ _ hp] at hx'
              rcases eq_or_ne y' y with rfl | hne
              · simp at hx'
              · have hne' : s i y ≠ s i y' := fun h => by
                  have := hs i y
                  rw [h, hs] at this
                  exact hne (Option.some_injective _ this)
                rw [single_eq_of_ne' hne, single_eq_of_ne' hne'] at hx'
                simp at hx'
            · exact ih _ hj j rfl y''
        have h' := Submodule.sub_mem _ (LinearMap.mem_range_self T
          (DirectSum.lof k I N i ((L i).symm (Finsupp.lapply y)))) h
        rwa [sub_sub_cancel] at h'
    intro φ _
    rw [← Finsupp.sum_single φ]
    refine Submodule.sum_mem _ fun x _ => ?_
    have h₄ : single x (φ x) = φ x • single x (1 : k) := by simp
    obtain ⟨i, y, rfl⟩ := h₂ x
    rw [h₄]
    exact Submodule.smul_mem _ _ (key _ i rfl y)

end Triangular

/-! ### Local chain maps -/

section Local

variable {V S : Type u} [LinearOrder V] [LinearOrder S] {K : AbstractSimplicialComplex V}
  {K' : AbstractSimplicialComplex S}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex)
  (hf : ∀ σ ∈ K, StrictMonoOn f (σ : Set V)) (A : Set V) (M : Set S)

variable {f} in
/-- The image of a cell. -/
def cellMap {n : ℕ} (c : RealizationCell K n) : RealizationCell K' n :=
  c.map f (hf _ c.1.2).injOn

theorem cellMap_val {n : ℕ} (c : RealizationCell K n) :
    (cellMap hf c).1.1 = c.1.1.image f := by
  rw [cellMap, RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]

variable (k : Type u) [CommRing k]

open Classical in
/-- The local map on chains: a cell that is not contained in `A` goes to its image, and the cells
contained in `A` go to zero. -/
def localMap (n : ℕ) : RelChain K ⊥ k n →ₗ[k]
    RelChain K' (fullSub K'.toPreAbstractSimplicialComplex M) k n :=
  Finsupp.lsum k fun c : RelCell K ⊥ n =>
    if (c.cell.1.1 : Set V) ⊆ A then 0
    else RelChain.proj k _ n ∘ₗ Finsupp.lsingle (cellMap hf c.cell)

theorem localMap_single_of_subset {n : ℕ} {c : RelCell K ⊥ n} (hc : (c.cell.1.1 : Set V) ⊆ A)
    (r : k) : localMap f hf A M k n (single c r) = 0 := by
  simp [localMap, hc]

theorem localMap_single_of_not_subset {n : ℕ} {c : RelCell K ⊥ n}
    (hc : ¬ (c.cell.1.1 : Set V) ⊆ A) (r : k) : localMap f hf A M k n (single c r) =
      RelChain.proj k _ n (single (cellMap hf c.cell) r) := by
  simp [localMap, hc]

variable {f A M} in
theorem localMap_boundary
    (hA : ∀ σ ∈ K, ¬ (σ : Set V) ⊆ A → ∀ v ∈ σ, v ∈ A → f v ∈ M) (n : ℕ) :
    RelChain.boundary k n ∘ₗ localMap f hf A M k (n + 1) =
      localMap f hf A M k n ∘ₗ RelChain.boundary k n := by
  refine lhom_ext fun c r => ?_
  have hface (j : Fin (n + 2)) :
      RelChain.proj k (⊥ : PreAbstractSimplicialComplex V) n (single (c.cell.face j) r) =
        single ⟨c.cell.face j, fun h => h.elim⟩ r := RelChain.proj_single_of_notMem _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RelChain.boundary_single, map_sum]
  by_cases hc : (c.cell.1.1 : Set V) ⊆ A
  · rw [localMap_single_of_subset _ _ _ _ _ hc, map_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [map_smul, hface, localMap_single_of_subset, smul_zero]
    exact (Finset.coe_subset.mpr (RealizationCell.face_val_subset c.cell j)).trans hc
  · rw [localMap_single_of_not_subset _ _ _ _ _ hc]
    have h := LinearMap.congr_fun (RelChain.boundary_comp_proj (K := K')
      (L := fullSub K'.toPreAbstractSimplicialComplex M) k n) (single (cellMap hf c.cell) r)
    refine h.trans ?_
    rw [LinearMap.comp_apply, OrderedSimplicialChain.boundary_single, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hface]
    congr 1
    have h₁ : (cellMap hf c.cell).face j = cellMap hf (c.cell.face j) :=
      (RealizationCell.face_map _ _ (hf _ c.cell.1.2) j).symm
    rw [h₁]
    by_cases hj : ((c.cell.face j).1.1 : Set V) ⊆ A
    · rw [localMap_single_of_subset _ _ _ _ _ hj]
      refine RelChain.proj_single_of_mem (mem_fullSub.mpr
        ⟨(cellMap hf (c.cell.face j)).1.2, ?_⟩) r
      rw [cellMap_val, Finset.coe_image]
      rintro _ ⟨v, hv, rfl⟩
      exact hA _ c.cell.1.2 hc v (RealizationCell.face_val_subset c.cell j hv) (hj hv)
    · rw [localMap_single_of_not_subset _ _ _ _ _ hj]

variable {f A M} in
/-- **The local chain map** from the chains of `K` to the chains of `K'` relative to the full
subcomplex on `M`. -/
def localChainMap (hA : ∀ σ ∈ K, ¬ (σ : Set V) ⊆ A → ∀ v ∈ σ, v ∈ A → f v ∈ M) :
    relChainComplex K ⊥ k ⟶
      relChainComplex K' (fullSub K'.toPreAbstractSimplicialComplex M) k where
  f n := ModuleCat.ofHom (localMap f hf A M k n)
  comm' := by
    rintro _ n rfl
    apply ModuleCat.hom_ext
    simp only [relChainComplex_d]
    exact localMap_boundary hf k hA n

end Local

end TopComb.DavisComplex
