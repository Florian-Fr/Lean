module

public import NeuralCodes.CellBasis
public import NeuralCodes.CollapseCycles
public import NeuralCodes.TetraChains

/-!
# Transporting a cycle basis through expansions

After a collapse to a two-dimensional complex, each two-cycle is homologous
to a cycle on that complex. No nonzero cycle on the smaller complex can be
a boundary in the expansion. Thus tetrahedra exposing a basis give a basis
of boundaries for the attachment.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finsupp

variable {X Y : Cx} {n : ℕ} {b : Fin n → Chains}

private theorem sum_supp {S : Set (Finset ℕ)} {k : ℕ} (g : Fin n → ℤ)
    (hb : ∀ i, supp ℤ S k (b i)) : supp ℤ S k (∑ i, g i • b i) :=
  (supported ℤ ℤ (faces S k)).sum_mem fun i _ =>
    (supported ℤ ℤ (faces S k)).smul_mem _ (hb i)

/-- Any chain on the specified faces is a combination of the signed generators,
even if several indices describe the same face. -/
private theorem signed_span (f : Fin n → Finset ℕ) (a : Fin n → ℤ)
    (ha : ∀ i, a i * a i = 1) {c : Chains} (hc : supp ℤ (Set.range f) 4 c) :
    ∃ g : Fin n → ℤ, ∑ i, g i • (a i • single (f i) (1 : ℤ)) = c := by
  let m : Fin n → Chains := fun i => a i • single (f i) (1 : ℤ)
  have hle : supported ℤ ℤ (faces (Set.range f) 4) ≤ Submodule.span ℤ (Set.range m) := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨⟨i, rfl⟩, -⟩, rfl⟩
    change single (f i) (1 : ℤ) ∈ Submodule.span ℤ (Set.range m)
    have hx : m i ∈ Submodule.span ℤ (Set.range m) :=
      Submodule.subset_span (Set.mem_range_self i)
    simpa only [m, smul_smul, ha, one_smul] using
      (Submodule.span ℤ (Set.range m)).smul_mem (a i) hx
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hle hc)

private theorem no_tetra (hd : ∀ t ∈ X, t.card ≤ 3) {u : Chains}
    (hu : supp ℤ (aug X) 4 u) : u = 0 := by
  ext t
  by_contra hn
  obtain ⟨rfl | ht, he⟩ := (supp_iff ℤ).mp hu t hn
  · simp at he
  have := hd t ht
  omega

/-- The tetrahedra exposing a basis of two-cycles on the collapsed complex give
a boundary basis on the expansion. -/
theorem boundary_basis (h : BasisOn X b) (hd : ∀ t ∈ X, t.card ≤ 3) (hy : Small Y)
    (hc : Y.CollapsesTo X) (f : Fin n → Finset ℕ) (he : ∀ i, Exposes Y (b i) (f i)) :
    BoundaryBasis (aug Y) (Set.range f) := by
  choose a u ha hu heq using fun i => (he i).homologous
  let m : Fin n → Chains := fun i => a i • single (f i) (1 : ℤ)
  have hm (i : Fin n) : supp ℤ (Set.range f) 4 (m i) :=
    (supported ℤ ℤ (faces (Set.range f) 4)).smul_mem _
      (single_mem_supported ℤ _ ⟨Set.mem_range_self i, (he i).card⟩)
  have transfer (g : Fin n → ℤ) :
      bd ℤ (∑ i, g i • m i) = (∑ i, g i • b i) + bd ℤ (∑ i, g i • u i) := by
    simp only [m, map_sum, map_smul, bd_single_one, heq, smul_add, Finset.sum_add_distrib]
  constructor
  · intro z hz hb
    obtain ⟨x, v, hx, hbx, hv, ez⟩ := descend_cycle hc hy.2 z hz hb
    obtain ⟨g, eg⟩ := h.span x hx hbx
    refine ⟨v - ∑ i, g i • u i, ∑ i, g i • m i,
      (supported ℤ ℤ (faces (aug Y) 4)).sub_mem hv (sum_supp g hu), sum_supp g hm, ?_⟩
    rw [map_sub, transfer, eg, ez]
    abel
  · intro v c hv hcs e
    obtain ⟨g, rfl⟩ := signed_span f a ha hcs
    rw [transfer] at e
    let w := v + ∑ i, g i • u i
    have hw : supp ℤ (aug Y) 4 w :=
      (supported ℤ ℤ (faces (aug Y) 4)).add_mem hv (sum_supp g hu)
    have ew : bd ℤ w + (∑ i, g i • b i) = 0 := by
      unfold w
      rw [map_add, add_assoc, add_comm (bd ℤ (∑ i, g i • u i))]
      exact e
    have hbw : supp ℤ (aug X) 3 (bd ℤ w) := by
      rw [eq_neg_of_add_eq_zero_left ew]
      exact (supported ℤ ℤ (faces (aug X) 3)).neg_mem (sum_supp g fun i => (h.cycle i).1)
    have hw0 := no_tetra hd (descend_boundary hc hy.2 w hw hbw)
    rw [hw0, map_zero, zero_add] at ew
    have hg := Fintype.linearIndependent_iff.mp h.independent g ew
    simp [hg]

end NeuralCodes.Cells
