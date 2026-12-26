module

public import TopComb.CohenMacaulay.Purity
public import TopComb.FaceRing.PartitionComplex
public import TopComb.Leray.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Links, restrictions and cochains

Three facts on the reduced homology of a complex and its links:

* `TopComb.FaceRing.acyc_of_cochains`: over a field, the homology vanishes in a degree if the
  cohomology does.
* `TopComb.FaceRing.acyc_link_of_forall_disjoint`: if for every finite set `U` of vertices the
  homology of the subcomplex of the faces that are disjoint from `U` vanishes on the chains with fewer
  than `r - |U|` vertices, the homology of the link of every set `σ` vanishes on the chains with fewer
  than `r - |σ|` vertices.
* `TopComb.FaceRing.isPure_of_isAcyclicBelow_link`,
  `TopComb.FaceRing.isCohenMacaulay_of_isAcyclicBelow_link`: if the faces of a finite complex have at
  most `d + 1` vertices and the homology of the link of every face `σ` vanishes in the degrees below
  `d - |σ|`, the complex is pure of dimension `d` and Cohen–Macaulay.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain

namespace TopComb.FaceRing

section Chains

variable {α : Type*} [LinearOrder α]

/-- **Homology and cohomology over a field.** If every cochain whose coboundary vanishes on the faces
with `n + 1` vertices agrees on the faces with `n` vertices with a coboundary, the homology vanishes
on the chains with `n` vertices. -/
theorem acyc_of_cochains {k : Type*} [Field k] {S : Set (Finset α)} {n : ℕ}
    (h : ∀ c : Finset α → k, (∀ ρ ∈ S, ρ.card = n + 1 → cobdry k k k c ρ = 0) →
      ∃ b : Finset α → k, ∀ ρ ∈ S, ρ.card = n → c ρ = cobdry k k k b ρ) : Acyc k S n := by
  intro z hz hbz
  let B : Submodule k (Finset α →₀ k) := (Finsupp.supported k k (faces S (n + 1))).map (bd k)
  by_contra hne
  have hzB : z ∉ B := by
    rintro ⟨y, hy, hyz⟩
    exact hne ⟨y, hy, hyz⟩
  obtain ⟨φ, hφz, hφB⟩ := Submodule.exists_le_ker_of_notMem hzB
  have hφ : ∀ y, Finsupp.linearCombination k (fun ρ => φ (Finsupp.single ρ 1)) y = φ y := by
    intro y
    have : Finsupp.linearCombination k (fun ρ => φ (Finsupp.single ρ 1)) = φ :=
      Finsupp.lhom_ext' fun ρ => LinearMap.ext_ring (by simp)
    rw [this]
  obtain ⟨b, hb⟩ := h (fun ρ => φ (Finsupp.single ρ 1)) fun ρ hρ hc => by
    have h1 := linearCombination_cobdry (R := k) (A := k) (fun ρ => φ (Finsupp.single ρ 1))
      (Finsupp.single ρ 1)
    rw [Finsupp.linearCombination_single, one_smul, hφ] at h1
    rw [h1]
    exact hφB ⟨Finsupp.single ρ 1, Finsupp.single_mem_supported k 1 ⟨hρ, hc⟩, rfl⟩
  refine hφz ?_
  have h2 : Finsupp.linearCombination k (fun ρ => φ (Finsupp.single ρ 1)) z =
      Finsupp.linearCombination k (cobdry k k k b) z := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h3, h4⟩ := (supp_iff k).mp hz ρ (Finsupp.mem_support_iff.mp hρ)
    dsimp only
    rw [hb ρ h3 h4]
  rw [← hφ, h2, linearCombination_cobdry, hbz, map_zero]

theorem link_insert_eq_link_vertexLink (S : Set (Finset α)) {v : α} {σ : Finset α} (hv : v ∉ σ) :
    Leray.link S (insert v σ) = Leray.link (Leray.vertexLink S v) σ := by
  ext s
  rw [Leray.mem_link, Leray.mem_link, Leray.mem_vertexLink, Finset.disjoint_insert_right,
    Finset.mem_union, not_or, Finset.union_insert]
  tauto

variable (R : Type*) [CommRing R]

/-- **From restrictions to links.** -/
theorem acyc_link_of_forall_disjoint (σ : Finset α) : ∀ {S : Set (Finset α)} (_ : IsLowerSet S)
    {r : ℕ} (_ : ∀ (U : Finset α) (j : ℕ), j + U.card < r → Acyc R {s | s ∈ S ∧ Disjoint s U} j)
    {j : ℕ}, j + σ.card < r → Acyc R (Leray.link S σ) j := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    intro S hS r h j hj
    have := h ∅ j hj
    rw [Leray.link_empty]
    simpa using this
  | insert v σ hv ih =>
    intro S hS r h j hj
    rw [Finset.card_insert_of_notMem hv] at hj
    rw [link_insert_eq_link_vertexLink S hv]
    -- The restrictions of the link of `v`, for sets that do not contain `v`.
    have key : ∀ (U : Finset α) (i : ℕ), v ∉ U → i + U.card < r - 1 →
        Acyc R {s | s ∈ Leray.vertexLink S v ∧ Disjoint s U} i := by
      intro U i hvU hi
      have hlow : IsLowerSet {s | s ∈ S ∧ Disjoint s U} := fun s t hts hs =>
        ⟨hS hts hs.1, Finset.disjoint_of_subset_left hts hs.2⟩
      have h1 : Leray.vertexLink {s | s ∈ S ∧ Disjoint s U} v =
          {s | s ∈ Leray.vertexLink S v ∧ Disjoint s U} := by
        ext s
        change v ∉ s ∧ (insert v s ∈ S ∧ Disjoint (insert v s) U) ↔
          (v ∉ s ∧ insert v s ∈ S) ∧ Disjoint s U
        rw [Finset.disjoint_insert_left]
        tauto
      have h2 : Leray.vertexDeletion {s | s ∈ S ∧ Disjoint s U} v =
          {s | s ∈ S ∧ Disjoint s (insert v U)} := by
        ext s
        change (s ∈ S ∧ Disjoint s U) ∧ v ∉ s ↔ s ∈ S ∧ Disjoint s (insert v U)
        rw [Finset.disjoint_insert_right]
        tauto
      rw [← h1]
      refine Leray.acyc_vertexLink hlow (h U (i + 1) (by omega)) ?_
      rw [h2]
      exact h _ i (by rw [Finset.card_insert_of_notMem hvU]; omega)
    refine ih (Leray.isLowerSet_vertexLink hS) (r := r - 1) (fun U i hi => ?_) (by omega)
    have h1 := key (U.erase v) i (Finset.notMem_erase v U)
      (lt_of_le_of_lt (Nat.add_le_add_left (Finset.card_erase_le) i) hi)
    have h2 : {s | s ∈ Leray.vertexLink S v ∧ Disjoint s U} =
        {s | s ∈ Leray.vertexLink S v ∧ Disjoint s (U.erase v)} := by
      ext s
      refine and_congr_right fun hs => ⟨fun h' => Finset.disjoint_of_subset_right
        (Finset.erase_subset v U) h', fun h' => Finset.disjoint_left.mpr fun x hx hxU => ?_⟩
      exact Finset.disjoint_left.mp h' hx (Finset.mem_erase.mpr ⟨fun h0 => hs.1 (h0 ▸ hx), hxU⟩)
    rwa [h2]

end Chains

/-! ### Purity -/

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- If the homology of the link of every face `σ` vanishes in the degrees below `d - |σ|`, a finite
complex of dimension at most `d` is pure of dimension `d`. -/
theorem isPure_of_isAcyclicBelow_link [Nontrivial R] (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (h : ∀ σ ∈ augFaces K, IsAcyclicBelow R (link K σ) (d + 1 - σ.card)) : K.IsPure d := by
  refine isPure_iff.mpr fun ρ hρ => ?_
  obtain ⟨σ, hρσ, hσ⟩ := hK.exists_le_maximal hρ
  have hσK : σ ∈ K := hσ.prop
  refine ⟨σ, hσK, hρσ, le_antisymm (hd σ hσK) ?_⟩
  by_contra! hlt
  obtain ⟨v, hv⟩ := ((h σ (.inr hσK)).mono (by omega : 1 ≤ d + 1 - σ.card)).exists_mem
  obtain ⟨hdis, hvσ⟩ := (mem_link_iff_of_nonempty (Finset.singleton_nonempty v)).mp hv
  have := hσ.2 hvσ Finset.subset_union_right (Finset.mem_union_left _ (Finset.mem_singleton_self v))
  exact Finset.disjoint_singleton_left.mp hdis this

/-- If the homology of the link of every face `σ` vanishes in the degrees below `d - |σ|`, a finite
complex of dimension at most `d` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_isAcyclicBelow_link (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (h : ∀ σ ∈ augFaces K, IsAcyclicBelow R (link K σ) (d + 1 - σ.card)) : IsCohenMacaulay R K := by
  intro σ hσ τ hτ
  refine (h σ hσ).mono ?_
  obtain ⟨hdis, hτσ⟩ := (mem_link_iff_of_nonempty ((link K σ).isRelLowerSet_faces hτ).1).mp hτ
  have := hd _ hτσ
  rw [Finset.card_union_of_disjoint hdis] at this
  omega

end TopComb.FaceRing
