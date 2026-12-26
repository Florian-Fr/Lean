module

public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TopComb.CohenMacaulay.Basic
public import TopComb.Examples.MatroidComplex

/-!
# Shellable complexes are Cohen–Macaulay

* `TopComb.isShellable_link`: the link of a face with `k ≤ d` vertices in a pure shellable complex
  of dimension `d` is shellable of dimension `d - k`.
* `TopComb.isConnBelow_poly_of_isShellable`: a shellable complex of dimension `d` is
  `(d - 1)`-connected.
* `TopComb.isHomotopyCohenMacaulay_of_isShellable`, `TopComb.isCohenMacaulay_of_isShellable`: **pure
  shellable complexes are homotopy Cohen–Macaulay, and Cohen–Macaulay over every commutative
  ring**.
* `TopComb.isHomotopyCohenMacaulay_simplex`, `TopComb.isHomotopyCohenMacaulay_simplexBoundary`:
  simplices and their boundaries.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopologicalSpace

namespace TopComb

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Links in shellable complexes are shellable.** Let `K` be a pure shellable complex of dimension
`d` and `σ` a face or the empty set with at most `d` elements. The link of `σ` is shellable of
dimension `d - |σ|`. -/
theorem isShellable_link [DecidableEq ι] (hK : K.IsShellable d) {σ : Finset ι}
    (hσd : σ.card ≤ d) : (K.link σ).IsShellable (d - σ.card) := by
  obtain ⟨m, F, hF, rfl⟩ := (isShellable_def K d).1 hK
  rw [isShellingOrder_iff_finset] at hF
  let I : Finset (Fin m) := univ.filter fun i => σ ⊆ F i
  have hI : ∀ {i}, i ∈ I ↔ σ ⊆ F i := by simp [I]
  let e := I.orderIsoOfFin rfl
  have hid : ∀ A B : Finset ι, (A \ σ) ∩ (B \ σ) = (A ∩ B) \ σ := fun A B => by
    ext x
    simp only [mem_inter, mem_sdiff]
    tauto
  refine (isShellable_def _ _).2 ⟨I.card, fun i => F (e i) \ σ, isShellingOrder_iff_finset.2 ⟨fun i => ?_, fun i j hij => ?_⟩,
    SetLike.ext fun τ => ?_⟩
  · rw [card_sdiff_of_subset (hI.1 (e i).2), hF.1]
    omega
  · obtain ⟨k, x, hkj, hx, h₁, h₂⟩ := hF.2 (e i) (e j) (Subtype.coe_lt_coe.2 (e.lt_iff_lt.2 hij))
    have hσ : σ ⊆ F k ∩ F (e j) := (subset_inter (hI.1 (e i).2) (hI.1 (e j).2)).trans h₁
    have hk : k ∈ I := hI.2 (hσ.trans inter_subset_left)
    have hxσ : x ∉ σ := fun h => notMem_erase x _ (h₂ ▸ hσ h)
    refine ⟨e.symm ⟨k, hk⟩, x, ?_, mem_sdiff.2 ⟨hx, hxσ⟩, ?_, ?_⟩
    · rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]
      exact hkj
    · rw [OrderIso.apply_symm_apply, hid, hid]
      exact sdiff_subset_sdiff h₁ Subset.rfl
    · rw [OrderIso.apply_symm_apply, hid, h₂, erase_sdiff_comm]
  · rw [mem_link_nonempty, mem_ofFacets_iff, mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, hdis, -, i, hi⟩
      refine ⟨hne, e.symm ⟨i, hI.2 (subset_union_right.trans hi)⟩, ?_⟩
      rw [OrderIso.apply_symm_apply]
      exact subset_sdiff.2 ⟨subset_union_left.trans hi, hdis⟩
    · rintro ⟨hne, i, hi⟩
      obtain ⟨hi, hdis⟩ := subset_sdiff.1 hi
      exact ⟨hne, hdis, hne.mono subset_union_left, e i, union_subset hi (hI.1 (e i).2)⟩

/-- A wedge of spheres of dimension `d` is `(d - 1)`-connected. -/
theorem isConnBelow_sphereBouquet (k d : ℕ) : IsConnBelow d (TopCat.sphereBouquet k d) := by
  rcases d with _ | d
  · exact ⟨inferInstance, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · exact isConnBelow_succ_iff_isNConnected'.2 (TopCat.isNConnected_sphereBouquet k d.succ_pos)

/-- A shellable complex of dimension `d` is `(d - 1)`-connected. -/
theorem isConnBelow_poly_of_isShellable (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    IsConnBelow d (Nerve.Poly K) := by
  obtain ⟨k, ⟨e⟩⟩ := IsShellable.exists_homotopyEquiv_sphereBouquet_poly hK hne
  exact (IsConnBelow.homotopyEquiv_iff e d).2 (isConnBelow_sphereBouquet k d)

variable [DecidableEq ι]

/-- **Pure shellable complexes are homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_of_isShellable (hK : K.IsShellable d) : IsHomotopyCohenMacaulay K := by
  intro σ hσ τ hτ
  have hd := card_le_of_mem_link hK.isPure hτ
  have hpos := card_pos.2 ((K.link σ).isRelLowerSet_faces hτ).1
  refine (isConnBelow_poly_of_isShellable (isShellable_link hK (by omega : σ.card ≤ d)) fun h => ?_).mono
    (by omega)
  rw [h] at hτ
  exact notMem_bot hτ

/-- **Pure shellable complexes are Cohen–Macaulay** over every commutative ring. -/
theorem isCohenMacaulay_of_isShellable {R : Type*} [CommRing R] (hK : K.IsShellable d) :
    IsCohenMacaulay R K := by
  classical
  -- a shellable complex is finite, so it is the image of a complex on a finite set of vertices
  let f : {a : ι // ({a} : Finset ι) ∈ K} ↪ ι := Function.Embedding.subtype _
  have hfin : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.finite_faces.preimage singleton_injective.injOn).to_subtype
  have h := isHomotopyCohenMacaulay_of_isShellable hK
  rw [← PreCx.toCx_map K] at h ⊢
  exact (isCohenMacaulay_map_iff f.injective).2
    ((isHomotopyCohenMacaulay_map_iff f.injective).1 h).isCohenMacaulay

/-- A simplex is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_simplex (V : Finset ι) : IsHomotopyCohenMacaulay (simplex V) := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · refine fun _ _ τ hτ => ?_
    obtain ⟨hne, hsub⟩ := mem_simplex.1 (mem_link.1 hτ).1
    exact absurd (subset_empty.1 hsub) hne.ne_empty
  · exact isHomotopyCohenMacaulay_of_isShellable (isShellable_simplex (V := V) (d := V.card - 1)
      (Nat.sub_add_cancel (card_pos.2 hV)).symm)

/-- The boundary of a simplex is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_simplexBoundary {V : Finset ι} (hV : V.card = d + 2) :
    IsHomotopyCohenMacaulay (simplexBoundary V) :=
  isHomotopyCohenMacaulay_of_isShellable (isShellable_simplexBoundary hV)

end TopComb
