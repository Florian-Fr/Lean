module

public import TopComb.Smith.Naturality
public import TopComb.Smith.Cochains
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import TauCeti.Algebra.Homology.Homotopy

@[expose] public section

/-!
# Contiguous simplicial maps induce chain-homotopic maps

Bredon, *Introduction to Compact Transformation Groups*, the remark at the end of Section III.3
(p. 126). Two simplicial maps `f, g : K → K'` are *contiguous* if for every face `s` of `K` the
vertices of `f(s) ∪ g(s)` span a face of `K'` (PaperLib's
`PreAbstractSimplicialComplex.AreContiguous`). Then the prism operator
`D[v₀, …, vₙ] = Σᵢ (−1)ⁱ [f v₀, …, f vᵢ, g vᵢ, …, g vₙ]` satisfies `∂D + D∂ = g − f` on chains, so
`f` and `g` induce the same maps in homology and in cohomology.

* `Smith.prismTuple f g v i` is the vertex tuple `[f v₀, …, f vᵢ, g vᵢ, …, g vₙ]`, and
  `Smith.prism_identity` is the prism identity for an arbitrary function `T` of tuples into an
  abelian group (no complexes involved). The chains of tuples are TauCeti's
  `OrderedSimplicialChain.tupleChain`, which allows repeated vertices, so the identity passes to
  chains (`Smith.boundary_comp_prism_add_prism_comp_boundary`, `Smith.boundary_comp_prism_zero`).
* Relative form: if moreover `f(s) ∪ g(s)` spans a face of `L'` for every face `s` of `L`, the
  prism operator passes to `C(K, L) → C(K', L')` (`Smith.RelChain.prism`) and gives a chain
  homotopy `Smith.relChainHomotopy` between the induced chain maps; hence
  `Smith.homologyMap_eq_of_areContiguous` and `Smith.cohomologyMap_eq_of_areContiguous`.
* Maps in one contiguity class (PaperLib's `PreAbstractSimplicialComplex.SameContiguityClass`)
  induce equal maps in homology and cohomology (`Smith.homologyMap_eq_of_sameContiguityClass`,
  `Smith.cohomologyMap_eq_of_sameContiguityClass`).

The vertex orders of `K` and `K'` are arbitrary: the prism operator is defined on increasing
enumerations of the cells of `K`.
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Tuple

variable {ι κ : Type*}

/-- The vertex tuple `[f v₀, …, f vᵢ, g vᵢ, …, g vₙ]` of the prism operator (Bredon, p. 126):
its entry `k` is `f v_k` for `k ≤ i` and `g v_{k−1}` for `k > i`. -/
def prismTuple (f g : ι → κ) {n : ℕ} (v : Fin (n + 1) → ι) (i : Fin (n + 1)) :
    Fin (n + 2) → κ :=
  fun k => if h : (k : ℕ) ≤ i then f (v ⟨k, lt_of_le_of_lt h i.isLt⟩)
    else g (v ⟨k - 1, by have := k.isLt; omega⟩)

/-- The value of `Fin.succAbove` as a natural number. -/
theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k : ℕ) = if (k : ℕ) < i then (k : ℕ) else (k : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl

variable (f g : ι → κ) {n : ℕ}

/-- The entries of a prism tuple up to position `i` are values of `f`. -/
theorem prismTuple_of_le {v : Fin (n + 1) → ι} {i : Fin (n + 1)} {k : Fin (n + 2)}
    (a : Fin (n + 1)) (ha : (a : ℕ) = k) (h : (k : ℕ) ≤ i) :
    prismTuple f g v i k = f (v a) := by
  unfold prismTuple
  split_ifs
  · congr 2; exact Fin.ext ha.symm

/-- The entries of a prism tuple after position `i` are values of `g`. -/
theorem prismTuple_of_lt {v : Fin (n + 1) → ι} {i : Fin (n + 1)} {k : Fin (n + 2)}
    (a : Fin (n + 1)) (ha : (a : ℕ) + 1 = k) (h : (i : ℕ) < k) :
    prismTuple f g v i k = g (v a) := by
  unfold prismTuple
  split_ifs with h'
  · omega
  · congr 2; exact Fin.ext (by simp; omega)

/-- Deleting the first entry of the first prism tuple leaves `g ∘ v`. -/
theorem prismTuple_zero_comp_succAbove_zero (v : Fin (n + 1) → ι) :
    prismTuple f g v 0 ∘ (0 : Fin (n + 2)).succAbove = g ∘ v := by
  funext k
  exact prismTuple_of_lt f g k (by simp) (by simp)

/-- Deleting the last entry of the last prism tuple leaves `f ∘ v`. -/
theorem prismTuple_last_comp_succAbove_last (v : Fin (n + 1) → ι) :
    prismTuple f g v (Fin.last n) ∘ (Fin.last (n + 1)).succAbove = f ∘ v := by
  funext k
  exact prismTuple_of_le f g k (by simp) (by simp; omega)

/-- Deleting an entry of the `f`-part of a prism tuple. -/
theorem prismTuple_succ_comp_succAbove_castSucc (v : Fin (n + 2) → ι) (i : Fin (n + 2))
    (j : Fin (n + 1)) (hij : i ≤ j.castSucc) :
    prismTuple f g v j.succ ∘ i.castSucc.succAbove = prismTuple f g (v ∘ i.succAbove) j := by
  rw [Fin.le_def, Fin.val_castSucc] at hij
  funext k
  have h1 := val_succAbove i.castSucc k
  rw [Fin.val_castSucc] at h1
  simp only [Function.comp_apply]
  rcases le_or_gt (k : ℕ) j with hk | hk
  · have h2 := val_succAbove i ⟨k, by omega⟩
    rw [prismTuple_of_le f g ⟨k, by omega⟩ rfl hk,
      prismTuple_of_le f g (i.succAbove ⟨k, by omega⟩)
        (by simp only at h2; split_ifs at h1 h2 <;> omega)
        (by simp only [Fin.val_succ]; split_ifs at h1 <;> omega)]
    rfl
  · have h2 := val_succAbove i ⟨k - 1, by omega⟩
    rw [prismTuple_of_lt f g ⟨k - 1, by omega⟩ (by simp; omega) hk,
      prismTuple_of_lt f g (i.succAbove ⟨k - 1, by omega⟩)
        (by simp only at h2; split_ifs at h1 h2 <;> omega)
        (by simp only [Fin.val_succ]; split_ifs at h1 <;> omega)]
    rfl

/-- Two consecutive prism tuples agree after deleting the entry where they differ. -/
theorem prismTuple_succ_comp_succAbove_eq (v : Fin (n + 2) → ι) (j : Fin (n + 1)) :
    prismTuple f g v j.succ ∘ j.castSucc.succ.succAbove =
      prismTuple f g v j.castSucc ∘ j.castSucc.succ.succAbove := by
  funext k
  have h1 := val_succAbove j.castSucc.succ k
  rw [Fin.val_succ, Fin.val_castSucc] at h1
  simp only [Function.comp_apply]
  rcases le_or_gt (k : ℕ) j with hk | hk
  · rw [prismTuple_of_le f g k (by split_ifs at h1 <;> omega)
        (by simp only [Fin.val_succ]; split_ifs at h1 <;> omega),
      prismTuple_of_le f g k (by split_ifs at h1 <;> omega)
        (by simp only [Fin.val_castSucc]; split_ifs at h1 <;> omega)]
  · rw [prismTuple_of_lt f g k (by split_ifs at h1 <;> omega)
        (by simp only [Fin.val_succ]; split_ifs at h1 <;> omega),
      prismTuple_of_lt f g k (by split_ifs at h1 <;> omega)
        (by simp only [Fin.val_castSucc]; split_ifs at h1 <;> omega)]

/-- Deleting an entry of the `g`-part of a prism tuple. -/
theorem prismTuple_castSucc_comp_succAbove_succ (v : Fin (n + 2) → ι) (i : Fin (n + 2))
    (j : Fin (n + 1)) (hji : j.castSucc < i) :
    prismTuple f g v j.castSucc ∘ i.succ.succAbove = prismTuple f g (v ∘ i.succAbove) j := by
  rw [Fin.lt_def, Fin.val_castSucc] at hji
  funext k
  have h1 := val_succAbove i.succ k
  rw [Fin.val_succ] at h1
  simp only [Function.comp_apply]
  rcases le_or_gt (k : ℕ) j with hk | hk
  · have h2 := val_succAbove i ⟨k, by omega⟩
    rw [prismTuple_of_le f g ⟨k, by omega⟩ rfl hk,
      prismTuple_of_le f g (i.succAbove ⟨k, by omega⟩)
        (by simp only at h2; split_ifs at h1 h2 <;> omega)
        (by simp only [Fin.val_castSucc]; split_ifs at h1 <;> omega)]
    rfl
  · have h2 := val_succAbove i ⟨k - 1, by omega⟩
    rw [prismTuple_of_lt f g ⟨k - 1, by omega⟩ (by simp; omega) hk,
      prismTuple_of_lt f g (i.succAbove ⟨k - 1, by omega⟩)
        (by simp only at h2; split_ifs at h1 h2 <;> omega)
        (by simp only [Fin.val_castSucc]; split_ifs at h1 <;> omega)]
    rfl

/-- **The prism identity** (Bredon, p. 126), at the level of vertex tuples: for every function
`T` from `(n + 1)`-tuples to an abelian group and every `(n + 1)`-tuple `v`,
`∂ D v + D ∂ v = T (g ∘ v) − T (f ∘ v)`, where `D v = Σᵢ (−1)ⁱ [prismTuple f g v i]` and
`∂ t = Σⱼ (−1)ʲ [t ∘ succAbove j]`, both extended through `T`. -/
theorem prism_identity {M : Type*} [AddCommGroup M] (T : (Fin (n + 2) → κ) → M)
    (v : Fin (n + 2) → ι) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin (n + 3),
        (-1 : ℤ) ^ (j : ℕ) • T (prismTuple f g v i ∘ j.succAbove)) +
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (n + 1),
        (-1 : ℤ) ^ (i : ℕ) • T (prismTuple f g (v ∘ j.succAbove) i) =
      T (g ∘ v) - T (f ∘ v) := by
  let α (x : Fin (n + 1) × Fin (n + 2)) : M :=
    (-1 : ℤ) ^ ((x.1 : ℕ) + x.2) • T (prismTuple f g (v ∘ x.2.succAbove) x.1)
  let β (x : Fin (n + 3) × Fin (n + 2)) : M :=
    (-1 : ℤ) ^ ((x.1 : ℕ) + x.2) • T (prismTuple f g v x.2 ∘ x.1.succAbove)
  have hα : ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (n + 1),
      (-1 : ℤ) ^ (i : ℕ) • T (prismTuple f g (v ∘ j.succAbove) i) = ∑ x, α x := by
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α, smul_smul, ← pow_add, add_comm (j : ℕ)]
  have hβ : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin (n + 3),
      (-1 : ℤ) ^ (j : ℕ) • T (prismTuple f g v i ∘ j.succAbove) = ∑ x, β x := by
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [β, smul_smul, ← pow_add, add_comm (i : ℕ)]
  rw [hα, hβ]
  -- The cancellation pattern of `CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy`.
  let S : Finset (Fin (n + 1) × Fin (n + 2)) := { x | x.1.castSucc < x.2 }
  let γ₁ (x : Fin (n + 1) × Fin (n + 2)) := (x.2.castSucc, x.1.succ)
  let γ₂ (x : Fin (n + 1) × Fin (n + 2)) := (x.2.succ, x.1.castSucc)
  let γ₃ (i : Fin (n + 1)) := (i.castSucc.succ, i.succ)
  let γ₄ (i : Fin (n + 1)) := (i.castSucc.succ, i.castSucc)
  have hγ₁ : Function.Injective γ₁ := fun _ _ ↦ by aesop
  have hγ₂ : Function.Injective γ₂ := fun _ _ ↦ by aesop
  have hγ₃ : Function.Injective γ₃ := fun _ _ ↦ by aesop
  have hγ₄ : Function.Injective γ₄ := fun _ _ ↦ by aesop
  have eq₁ : β (0, 0) = T (g ∘ v) := by
    simp only [β, Fin.val_zero, add_zero, pow_zero, one_smul]
    rw [prismTuple_zero_comp_succAbove_zero]
  have eq₂ : β (Fin.last _, Fin.last _) = - T (f ∘ v) := by
    simp only [β, Fin.val_last, prismTuple_last_comp_succAbove_last]
    rw [show n + 2 + (n + 1) = 2 * (n + 1) + 1 by ring, pow_succ, pow_mul]
    simp
  have eq₃ : ∑ x ∈ Sᶜ, α x = - ∑ y ∈ Finset.image γ₁ Sᶜ, β y := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image hγ₁.injOn]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    simp only [α, β, γ₁, Fin.val_castSucc, Fin.val_succ]
    rw [prismTuple_succ_comp_succAbove_castSucc f g v x.2 x.1 (by simpa [S] using hx),
      ← neg_smul]
    congr 1
    ring
  have eq₄ : ∑ x ∈ S, α x = - ∑ y ∈ Finset.image γ₂ S, β y := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image hγ₂.injOn]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    simp only [α, β, γ₂, Fin.val_castSucc, Fin.val_succ]
    rw [prismTuple_castSucc_comp_succAbove_succ f g v x.2 x.1 (by simpa [S] using hx),
      ← neg_smul]
    congr 1
    ring
  have eq₅ : ∑ x, β (γ₄ x) = - ∑ x, β (γ₃ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    simp only [β, γ₃, γ₄, Fin.val_castSucc, Fin.val_succ]
    rw [prismTuple_succ_comp_succAbove_eq f g v x, ← neg_smul]
    congr 1
    ring
  have h₁ : Disjoint (Finset.image γ₁ Sᶜ) (Finset.image γ₂ S) := by
    rw [Finset.disjoint_iff_ne]
    grind [Finset.mem_compl]
  have h₂ : Disjoint (Finset.image γ₃ .univ) (Finset.image γ₄ .univ) := by
    rw [Finset.disjoint_iff_ne]
    grind
  have h₃ : Disjoint (Finset.disjUnion _ _ h₂) {(0, 0), (Fin.last _, Fin.last _)} := by
    rw [Finset.disjoint_iff_ne]
    grind
  have h₄ : Disjoint (Finset.disjUnion _ _ h₁) (Finset.disjUnion _ _ h₃) := by
    rw [Finset.disjoint_iff_ne]
    simp only [Finset.compl_filter, not_lt, Finset.disjUnion_eq_union, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists, ne_eq,
      Finset.mem_insert, Finset.mem_singleton, Prod.forall, Prod.mk.injEq, not_and,
      S, γ₁, γ₂, γ₃, γ₄]
    rintro ⟨a, _⟩ ⟨b, _⟩ (⟨⟨j, _⟩, ⟨k, _⟩, h₁, h₂, h₃⟩ | ⟨⟨j, _⟩, ⟨k, _⟩, h₁, h₂, h₃⟩) _ _
      ((⟨⟨i, _⟩, h₄, h₅⟩ | ⟨⟨i, _⟩, h₄, h₅⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
        simp [Fin.ext_iff] at h₁ h₂ h₃ ⊢ <;> grind
  have H : (Finset.disjUnion _ _ h₁)ᶜ = Finset.disjUnion _ _ h₃ :=
    Finset.compl_eq_of_disjoint_of_card_add_eq h₄ (by
      rw [Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_disjUnion,
        Finset.card_image_of_injective _ hγ₁, Finset.card_image_of_injective _ hγ₂,
        Finset.card_image_of_injective _ hγ₃, Finset.card_image_of_injective _ hγ₄]
      simp
      ring)
  rw [← S.sum_add_sum_compl, eq₃, eq₄, ← (Finset.disjUnion _ _ h₁).sum_add_sum_compl, H,
    Finset.sum_disjUnion, Finset.sum_disjUnion, Finset.sum_disjUnion,
    Finset.sum_image hγ₃.injOn, Finset.sum_image hγ₄.injOn,
    Finset.sum_insert (by simp), Finset.sum_singleton, eq₅, eq₁, eq₂]
  abel

/-- The prism identity in degree `0`: `∂ D [v₀] = [g v₀] − [f v₀]`. -/
theorem prism_identity_zero {M : Type*} [AddCommGroup M] (T : (Fin 1 → κ) → M)
    (v : Fin 1 → ι) :
    ∑ i : Fin 1, (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin 2,
        (-1 : ℤ) ^ (j : ℕ) • T (prismTuple f g v i ∘ j.succAbove) =
      T (g ∘ v) - T (f ∘ v) := by
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have h0 := prismTuple_zero_comp_succAbove_zero f g v
  have h1 : prismTuple f g v 0 ∘ (1 : Fin 2).succAbove = f ∘ v :=
    prismTuple_last_comp_succAbove_last f g v
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, h0, h1,
    sub_eq_add_neg]

/-- The entries of a prism tuple are values of `f` and `g` on the entries of `v`. -/
theorem image_prismTuple_subset [DecidableEq κ] [DecidableEq ι] (v : Fin (n + 1) → ι)
    (i : Fin (n + 1)) :
    univ.image (prismTuple f g v i) ⊆ (univ.image v).image f ∪ (univ.image v).image g := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  unfold prismTuple
  split_ifs
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_image_of_mem v
      (Finset.mem_univ _)))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_image_of_mem v
      (Finset.mem_univ _)))

end Tuple

/-- `(−1)ⁱ` acts on a module over a ring as on an abelian group. -/
theorem neg_one_pow_smul_eq_zsmul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (k : ℕ) (x : M) : (-1 : R) ^ k • x = (-1 : ℤ) ^ k • x := by
  rw [← Int.cast_smul_eq_zsmul R]
  simp

section Absolute

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  (R : Type v) [Ring R]
  (f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex)

/-- **The prism operator** `D : C_n(K) → C_{n+1}(K')` of two simplicial maps `f, g : K → K'`
(Bredon, p. 126): on a cell with increasing vertices `[v₀, …, vₙ]` it is
`Σᵢ (−1)ⁱ [f v₀, …, f vᵢ, g vᵢ, …, g vₙ]`, each tuple read as an ordered chain. -/
def prism (n : ℕ) : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K' R (n + 1) :=
  linearCombination R fun c => ∑ i : Fin (n + 1),
    (-1 : R) ^ (i : ℕ) • OrderedSimplicialChain.tupleChain R (prismTuple f g c.vertexEmbedding i)

variable {R f g}

/-- The prism operator on a multiple of a cell. -/
theorem prism_single {n : ℕ} (c : RealizationCell K n) (r : R) :
    prism R f g n (single c r) = r • ∑ i : Fin (n + 1),
      (-1 : R) ^ (i : ℕ) • OrderedSimplicialChain.tupleChain R
        (prismTuple f g c.vertexEmbedding i) :=
  linearCombination_single R r c

/-- For contiguous maps the prism tuples of a cell span faces of `K'`. -/
theorem image_prismTuple_mem (hfg : PreAbstractSimplicialComplex.AreContiguous f g) {n : ℕ}
    (c : RealizationCell K n) (i : Fin (n + 1)) :
    univ.image (prismTuple f g c.vertexEmbedding i) ∈ K' := by
  have h := hfg c.1.2
  refine K'.isRelLowerSet_faces.mem_of_le h ?_ (Finset.univ_nonempty.image _)
  have hs := image_prismTuple_subset f g c.vertexEmbedding i
  rwa [c.image_vertexEmbedding] at hs

/-- **Contiguous maps are chain homotopic** (Bredon, p. 126): `∂ D + D ∂ = g − f` on
`C_{n+1}(K)`. -/
theorem boundary_comp_prism_add_prism_comp_boundary
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) (n : ℕ) :
    OrderedSimplicialChain.boundary R (n + 1) ∘ₗ prism R f g (n + 1) +
        prism R f g n ∘ₗ OrderedSimplicialChain.boundary R n =
      OrderedSimplicialChain.map R g (n + 1) - OrderedSimplicialChain.map R f (n + 1) := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, lsingle_apply,
    prism_single, one_smul, OrderedSimplicialChain.map_single,
    OrderedSimplicialChain.boundary_single, map_sum, map_smul]
  have hb : ∀ i : Fin (n + 2), OrderedSimplicialChain.boundary R (n + 1)
      (OrderedSimplicialChain.tupleChain R (prismTuple f g c.vertexEmbedding i)) =
      ∑ j : Fin (n + 3), (-1 : R) ^ (j : ℕ) • OrderedSimplicialChain.tupleChain R
        (prismTuple f g c.vertexEmbedding i ∘ j.succAbove) := fun i =>
    OrderedSimplicialChain.boundary_tupleChain (image_prismTuple_mem hfg c i)
  simp only [hb, RealizationCell.vertexEmbedding_face, neg_one_pow_smul_eq_zsmul]
  exact prism_identity f g (OrderedSimplicialChain.tupleChain R) c.vertexEmbedding

/-- The prism identity in degree `0`: `∂ D = g − f` on `C_0(K)`. -/
theorem boundary_comp_prism_zero (hfg : PreAbstractSimplicialComplex.AreContiguous f g) :
    OrderedSimplicialChain.boundary R 0 ∘ₗ prism R f g 0 =
      OrderedSimplicialChain.map R g 0 - OrderedSimplicialChain.map R f 0 := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, lsingle_apply, prism_single, one_smul,
    OrderedSimplicialChain.map_single, map_sum, map_smul]
  have hb : ∀ i : Fin 1, OrderedSimplicialChain.boundary R 0
      (OrderedSimplicialChain.tupleChain R (prismTuple f g c.vertexEmbedding i)) =
      ∑ j : Fin 2, (-1 : R) ^ (j : ℕ) • OrderedSimplicialChain.tupleChain R
        (prismTuple f g c.vertexEmbedding i ∘ j.succAbove) := fun i =>
    OrderedSimplicialChain.boundary_tupleChain (image_prismTuple_mem hfg c i)
  simp only [hb, neg_one_pow_smul_eq_zsmul]
  exact prism_identity_zero f g (OrderedSimplicialChain.tupleChain R) c.vertexEmbedding

end Absolute

section Relative

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  (R : Type v) [Ring R] {n : ℕ}
  {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}

namespace RelChain

variable {R} in
/-- The chain of a vertex tuple spanning a face of `L'` vanishes in `C(K', L')`. -/
theorem proj_tupleChain_of_mem {t : Fin (n + 1) → κ} (ht : univ.image t ∈ L') :
    proj R L' n (OrderedSimplicialChain.tupleChain (K := K') R t) = 0 := by
  by_cases hinj : Function.Injective t
  · by_cases hK : univ.image t ∈ K'
    · obtain ⟨d, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
      have hd : d.1.1 ∈ L' := by
        rwa [← Finset.image_image, Finset.image_univ_equiv, d.image_vertexEmbedding] at ht
      rw [OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
        proj_single_of_mem hd, smul_zero]
    · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hK, map_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]

omit [LinearOrder ι] in
/-- The relative contiguity condition gives the condition on `f` alone. -/
theorem mapsTo_left (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') :
    ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L' := fun _ hs =>
  L'.isRelLowerSet_faces.mem_of_le (hfgL hs) Finset.subset_union_left
    ((L.isRelLowerSet_faces hs).1.image _)

omit [LinearOrder ι] in
/-- The relative contiguity condition gives the condition on `g` alone. -/
theorem mapsTo_right (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') :
    ∀ ⦃s : Finset ι⦄, s ∈ L → s.image g ∈ L' := fun _ hs =>
  L'.isRelLowerSet_faces.mem_of_le (hfgL hs) Finset.subset_union_right
    ((L.isRelLowerSet_faces hs).1.image _)

variable {R} in
/-- The prism operator sends the cells of `L` to chains on cells of `L'`. -/
theorem proj_prism_single_of_mem (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L')
    {c : RealizationCell K n} (hc : c.1.1 ∈ L) (r : R) :
    proj R L' (n + 1) (prism R f g n (single c r)) = 0 := by
  rw [prism_single, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [map_smul, proj_tupleChain_of_mem, smul_zero]
  refine L'.isRelLowerSet_faces.mem_of_le (hfgL hc) ?_ (Finset.univ_nonempty.image _)
  have hs := image_prismTuple_subset f g c.vertexEmbedding i
  rwa [c.image_vertexEmbedding] at hs

/-- **The relative prism operator** `D : C_n(K, L) → C_{n+1}(K', L')` of two simplicial maps
`f, g : K → K'` with `f(s) ∪ g(s)` spanning a face of `L'` for every face `s` of `L`. -/
def prism (f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex)
    (_hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') (n : ℕ) :
    RelChain K L R n →ₗ[R] RelChain K' L' R (n + 1) :=
  proj R L' (n + 1) ∘ₗ Smith.prism R f g n ∘ₗ incl R n

variable (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L')

/-- The relative prism operator commutes with the projections from absolute chains. -/
theorem prism_comp_proj :
    prism R f g hfgL n ∘ₗ proj R L n = proj R L' (n + 1) ∘ₗ Smith.prism R f g n := by
  have h := comp_incl_proj (K := K) (L := L) (proj R L' (n + 1) ∘ₗ Smith.prism R f g n)
    fun c hc r => proj_prism_single_of_mem hfgL hc r
  simpa only [prism, LinearMap.comp_assoc] using h

variable (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
include hfg

/-- **The relative prism identity**: `∂ D + D ∂ = g − f` on `C_{n+1}(K, L)`. -/
theorem boundary_comp_prism_add_prism_comp_boundary (n : ℕ) :
    boundary R (n + 1) ∘ₗ prism R f g hfgL (n + 1) + prism R f g hfgL n ∘ₗ boundary R n =
      map R g (mapsTo_right hfgL) (n + 1) - map R f (mapsTo_left hfgL) (n + 1) := by
  have h1 : boundary R (n + 1) ∘ₗ prism R f g hfgL (n + 1) = proj R L' (n + 1) ∘ₗ
      (OrderedSimplicialChain.boundary R (n + 1) ∘ₗ Smith.prism R f g (n + 1)) ∘ₗ
        incl R (n + 1) := by
    rw [prism, ← LinearMap.comp_assoc, boundary_comp_proj]
    simp only [LinearMap.comp_assoc]
  have h2 : prism R f g hfgL n ∘ₗ boundary R n = proj R L' (n + 1) ∘ₗ
      (Smith.prism R f g n ∘ₗ OrderedSimplicialChain.boundary R n) ∘ₗ incl R (n + 1) := by
    rw [boundary, ← LinearMap.comp_assoc, prism_comp_proj]
    simp only [LinearMap.comp_assoc]
  rw [h1, h2, ← LinearMap.comp_add, ← LinearMap.add_comp,
    Smith.boundary_comp_prism_add_prism_comp_boundary hfg, LinearMap.sub_comp,
    LinearMap.comp_sub]
  rfl

/-- The relative prism identity in degree `0`: `∂ D = g − f` on `C_0(K, L)`. -/
theorem boundary_comp_prism_zero :
    boundary R 0 ∘ₗ prism R f g hfgL 0 =
      map R g (mapsTo_right hfgL) 0 - map R f (mapsTo_left hfgL) 0 := by
  rw [prism, ← LinearMap.comp_assoc, boundary_comp_proj, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (incl R 0) (Smith.prism R f g 0), Smith.boundary_comp_prism_zero hfg,
    LinearMap.sub_comp, LinearMap.comp_sub]
  rfl

end RelChain

variable (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L')
  (hfg : PreAbstractSimplicialComplex.AreContiguous f g)

/-- **Contiguous maps induce chain-homotopic maps** (Bredon, p. 126): for contiguous
`f, g : K → K'` with `f(s) ∪ g(s)` spanning a face of `L'` for every face `s` of `L`, the
relative prism operator is a chain homotopy between the chain maps `C(K, L) → C(K', L')` of `g`
and `f`. -/
def relChainHomotopy :
    Homotopy (relChainComplexMap R g (RelChain.mapsTo_right hfgL))
      (relChainComplexMap R f (RelChain.mapsTo_left hfgL)) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _
    (fun n => ModuleCat.ofHom (RelChain.prism R f g hfgL n))
    (by
      rw [HomologicalComplex.sub_f_apply, relChainComplexMap_f, relChainComplexMap_f,
        relChainComplex_d]
      ext x
      exact (LinearMap.congr_fun (RelChain.boundary_comp_prism_zero R hfgL hfg) x).symm)
    (fun n => by
      rw [HomologicalComplex.sub_f_apply, relChainComplexMap_f, relChainComplexMap_f,
        relChainComplex_d, relChainComplex_d]
      ext x
      exact (LinearMap.congr_fun
        (RelChain.boundary_comp_prism_add_prism_comp_boundary R hfgL hfg n) x).symm.trans
          (add_comm _ _))

/-- The components of `Smith.relChainHomotopy` are the relative prism operators. -/
theorem relChainHomotopy_hom (n : ℕ) :
    (relChainHomotopy R hfgL hfg).hom n (n + 1) =
      ModuleCat.ofHom (RelChain.prism R f g hfgL n) := by
  exact Homotopy.mkChainComplex_hom_succ _ _ _ _ n

include hfg in
/-- **Contiguous maps induce equal maps in homology** (Bredon, p. 126):
`g_* = f_* : H_n(K, L; R) → H_n(K', L'; R)`. -/
theorem homologyMap_eq_of_areContiguous (n : ℕ) :
    HomologicalComplex.homologyMap (relChainComplexMap R g (RelChain.mapsTo_right hfgL)) n =
      HomologicalComplex.homologyMap (relChainComplexMap R f (RelChain.mapsTo_left hfgL)) n :=
  (relChainHomotopy R hfgL hfg).homologyMap_eq n

/-- **Contiguous maps induce equal maps in cohomology** (Bredon, p. 126):
`g^* = f^* : H^n(K', L'; A) → H^n(K, L; A)`. -/
theorem cohomologyMap_eq_of_areContiguous {R : Type v} [CommRing R]
    (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L')
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) (A : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyMap (relChainComplexMap R g (RelChain.mapsTo_right hfgL)) A n =
      cohomologyMap (relChainComplexMap R f (RelChain.mapsTo_left hfgL)) A n :=
  ((relChainHomotopy R hfgL hfg).linearYonedaFunctorMap R A).homologyMap_eq n

end Relative

section ContiguityClass

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}

/-- **Maps in one contiguity class induce equal maps in homology**: `g_* = f_* : H_n(K; R) →
H_n(K'; R)` when `f` and `g` are joined by a chain of contiguous maps. -/
theorem homologyMap_eq_of_sameContiguityClass (R : Type v) [Ring R]
    (h : PreAbstractSimplicialComplex.SameContiguityClass f g) (n : ℕ) :
    HomologicalComplex.homologyMap (relChainComplexMap (L := ⊥) (L' := ⊥) R g
        fun _ hs => hs.elim) n =
      HomologicalComplex.homologyMap (relChainComplexMap (L := ⊥) (L' := ⊥) R f
        fun _ hs => hs.elim) n := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    exact (homologyMap_eq_of_areContiguous R (L := ⊥) (L' := ⊥) (fun _ hs => hs.elim) hbc
      n).trans ih

/-- **Maps in one contiguity class induce equal maps in cohomology**: `g^* = f^* : H^n(K'; A) →
H^n(K; A)` when `f` and `g` are joined by a chain of contiguous maps. -/
theorem cohomologyMap_eq_of_sameContiguityClass {R : Type v} [CommRing R]
    (h : PreAbstractSimplicialComplex.SameContiguityClass f g) (A : ModuleCat.{max u v} R)
    (n : ℕ) :
    cohomologyMap (relChainComplexMap (L := ⊥) (L' := ⊥) R g fun _ hs => hs.elim) A n =
      cohomologyMap (relChainComplexMap (L := ⊥) (L' := ⊥) R f fun _ hs => hs.elim) A n := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    exact (cohomologyMap_eq_of_areContiguous (L := ⊥) (L' := ⊥) (fun _ hs => hs.elim) hbc A
      n).trans ih

end ContiguityClass

end TopComb.Smith
