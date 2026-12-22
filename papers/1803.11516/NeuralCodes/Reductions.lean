module

public import NeuralCodes.Decide
public import NeuralCodes.Mandatory
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# The cone codes of Theorems 4.3 and 5.18

For a complex `Δ`, the proofs of Theorems 4.3 and 5.18 consider the cone `Δ'` over `Δ` on a new
vertex `v` and the code `C = Δ' ∖ {v}`. Then `Δ(C) = Δ'`, the only nonempty face of `Δ(C)` that
is not a codeword is `v`, and `Lk_v(Δ') = Δ`. So `C` is locally good exactly when `Δ` is
contractible (Theorem 4.3, through Proposition 2.18) and locally great exactly when `Δ` is
collapsible (Theorem 5.18).

Here `Δ` is a precomplex on `Fin m` with at least one face, and the cone vertex is
`Fin.last m`; `Δ` sits in `Fin (m + 1)` through `Fin.castSucc`. The undecidability in Theorem 4.3
and the NP-hardness in Theorem 5.18 come from Lemmas 4.2 and 5.17 (Tancer), both proved in this
package (`NeuralCodes.RecognitionHardness`, `NeuralCodes.TableHardness`). For the effective
reductions see `NeuralCodes.Equivalence` and `NeuralCodes.PolynomialReduction`.

Theorem 4.3 is printed for `5`-sparse codes. The cone over a `4`-dimensional complex has faces with
`6` vertices, so its cone code is `6`-sparse (`NeuralCodes.coneCode_isSparse`). Starting from a
`3`-dimensional complex, the same reduction (`NeuralCodes.theorem_4_3_reduction`) gives the
printed sparsity five (`NeuralCodes.theorem_4_3`).

## Main definitions

* `NeuralCodes.coneCode`: the code `Δ' ∖ {v}`.

## Main results

* `NeuralCodes.mem_complex_coneCode_notMem_iff`: `v` is the only missing nonempty codeword.
* `NeuralCodes.link_coneCode`: `Lk_v(Δ(C)) = Δ`.
* `NeuralCodes.theorem_4_3_reduction`, `NeuralCodes.theorem_5_18_reduction`: the reductions.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

variable {m : ℕ} (K : _root_.PreAbstractSimplicialComplex (Fin m)) [DecidablePred (· ∈ K)]

/-- The code `Δ' ∖ {v}` of the proofs of Theorems 4.3 and 5.18: the empty codeword, the faces of
`Δ`, and the faces of `Δ` with the cone vertex `v = Fin.last m` adjoined. -/
def coneCode : Code (m + 1) :=
  insert ∅ ((faceSet K).image (fun σ => σ.image Fin.castSucc) ∪
    (faceSet K).image (fun σ => insert (Fin.last m) (σ.image Fin.castSucc)))

variable {K}

/-- The vertices of `ρ` other than the cone vertex, as a subset of `Fin m`. -/
def lower (ρ : Finset (Fin (m + 1))) : Finset (Fin m) :=
  univ.filter fun i => Fin.castSucc i ∈ ρ

theorem image_lower (ρ : Finset (Fin (m + 1))) :
    (lower ρ).image Fin.castSucc = ρ.erase (Fin.last m) := by
  ext x
  simp only [lower, mem_image, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Fin.castSucc_ne_last i, hi⟩
  · rintro ⟨hx, hxρ⟩
    exact ⟨x.castPred hx, by simpa using hxρ, by simp⟩

theorem lower_image (σ : Finset (Fin m)) : lower (σ.image Fin.castSucc) = σ := by
  ext i
  simp [lower]

theorem lower_insert_last (σ : Finset (Fin (m + 1))) :
    lower (insert (Fin.last m) σ) = lower σ := by
  ext i
  simp [lower, Fin.castSucc_ne_last]

theorem eq_image_lower_or_eq_insert (ρ : Finset (Fin (m + 1))) :
    (Fin.last m ∉ ρ ∧ ρ = (lower ρ).image Fin.castSucc) ∨
      (Fin.last m ∈ ρ ∧ ρ = insert (Fin.last m) ((lower ρ).image Fin.castSucc)) := by
  rw [image_lower]
  by_cases h : Fin.last m ∈ ρ
  · exact Or.inr ⟨h, (insert_erase h).symm⟩
  · exact Or.inl ⟨h, (erase_eq_of_notMem h).symm⟩

theorem image_castSucc_subset_iff {σ τ : Finset (Fin m)} :
    σ.image Fin.castSucc ⊆ τ.image Fin.castSucc ↔ σ ⊆ τ :=
  image_subset_image_iff (Fin.castSucc_injective m)

theorem mem_coneCode {ρ : Finset (Fin (m + 1))} :
    ρ ∈ coneCode K ↔ ρ = ∅ ∨ (∃ σ ∈ K, ρ = σ.image Fin.castSucc) ∨
      ∃ σ ∈ K, ρ = insert (Fin.last m) (σ.image Fin.castSucc) := by
  simp only [coneCode, mem_insert, mem_union, mem_image, mem_faceSet]
  constructor
  · rintro (h | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨σ, hσ, rfl⟩)
    · exact Or.inr (Or.inr ⟨σ, hσ, rfl⟩)
  · rintro (h | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨σ, hσ, rfl⟩)
    · exact Or.inr (Or.inr ⟨σ, hσ, rfl⟩)

/-- The faces of `Δ(C)` for the cone code: `Δ(C) = Δ'`, the cone over `Δ`. -/
theorem mem_complex_coneCode (hK : K ≠ ⊥) {ρ : Finset (Fin (m + 1))} :
    ρ ∈ (coneCode K).complex ↔ ρ = {Fin.last m} ∨ lower ρ ∈ K := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ ∈ K := by
    by_contra h
    simp only [not_exists] at h
    exact hK (SetLike.ext fun ρ => ⟨fun hρ => absurd hρ (h ρ), fun hρ => hρ.elim⟩)
  rw [Code.mem_complex]
  constructor
  · rintro ⟨hne, c, hc, hρc⟩
    rcases mem_coneCode.mp hc with rfl | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact absurd (subset_empty.mp hρc) hne.ne_empty
    · right
      have hlow : lower ρ ⊆ σ := by
        rw [← image_castSucc_subset_iff, image_lower]
        exact (erase_subset _ _).trans hρc
      have hρ := eq_image_lower_or_eq_insert ρ
      have hv : Fin.last m ∉ ρ := fun hv => by
        obtain ⟨i, -, hi⟩ := mem_image.mp (hρc hv)
        exact Fin.castSucc_ne_last i hi
      rcases hρ with ⟨-, hρ⟩ | ⟨hv', -⟩
      · refine (K.isRelLowerSet_faces hσ).2 hlow ?_
        rw [hρ] at hne
        exact image_nonempty.mp hne
      · exact absurd hv' hv
    · have hlow : lower ρ ⊆ σ := by
        rw [← lower_image σ, ← lower_insert_last (σ.image Fin.castSucc)]
        intro i hi
        simp only [lower, mem_filter, mem_univ, true_and] at hi ⊢
        exact hρc hi
      by_cases hl : (lower ρ).Nonempty
      · exact Or.inr ((K.isRelLowerSet_faces hσ).2 hlow hl)
      · left
        rcases eq_image_lower_or_eq_insert ρ with ⟨-, hρ⟩ | ⟨-, hρ⟩
        · rw [not_nonempty_iff_eq_empty.mp hl, image_empty] at hρ
          exact absurd hρ hne.ne_empty
        · rw [not_nonempty_iff_eq_empty.mp hl, image_empty] at hρ
          exact hρ
  · rintro (rfl | hρ)
    · refine ⟨singleton_nonempty _, insert (Fin.last m) (σ₀.image Fin.castSucc),
        mem_coneCode.mpr (Or.inr (Or.inr ⟨σ₀, hσ₀, rfl⟩)), ?_⟩
      exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · refine ⟨?_, insert (Fin.last m) ((lower ρ).image Fin.castSucc),
        mem_coneCode.mpr (Or.inr (Or.inr ⟨lower ρ, hρ, rfl⟩)), ?_⟩
      · refine Nonempty.mono (erase_subset (Fin.last m) ρ) ?_
        rw [← image_lower]
        exact (K.isRelLowerSet_faces hρ).1.image _
      · rw [image_lower]
        exact insert_erase_subset _ _

/-- The only nonempty face of `Δ(C)` that is not a codeword is the cone vertex. -/
theorem mem_complex_coneCode_notMem_iff (hK : K ≠ ⊥) {ρ : Finset (Fin (m + 1))} :
    (ρ ∈ (coneCode K).complex ∧ ρ ∉ coneCode K) ↔ ρ = {Fin.last m} := by
  rw [mem_complex_coneCode hK]
  constructor
  · rintro ⟨rfl | hρ, hρC⟩
    · rfl
    · exfalso
      apply hρC
      rcases eq_image_lower_or_eq_insert ρ with ⟨-, h⟩ | ⟨-, h⟩
      · exact mem_coneCode.mpr (Or.inr (Or.inl ⟨lower ρ, hρ, h⟩))
      · exact mem_coneCode.mpr (Or.inr (Or.inr ⟨lower ρ, hρ, h⟩))
  · rintro rfl
    refine ⟨Or.inl rfl, fun h => ?_⟩
    rcases mem_coneCode.mp h with h | ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩
    · exact singleton_ne_empty _ h
    · have := mem_singleton_self (Fin.last m)
      rw [h] at this
      obtain ⟨i, -, hi⟩ := mem_image.mp this
      exact Fin.castSucc_ne_last i hi
    · obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hσ).1
      have : Fin.castSucc i ∈ ({Fin.last m} : Finset (Fin (m + 1))) := by
        rw [h]
        exact mem_insert_of_mem (mem_image_of_mem _ hi)
      exact Fin.castSucc_ne_last i (mem_singleton.mp this)

/-- **`Lk_v(Δ') = Δ`.** -/
theorem link_coneCode (hK : K ≠ ⊥) :
    link (coneCode K).complex {Fin.last m} = K.map Fin.castSucc := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_link, mem_complex_coneCode hK, mem_complex_coneCode hK, mem_map_iff]
  constructor
  · rintro ⟨h, hdisj, -⟩
    have hv : Fin.last m ∉ ρ := disjoint_singleton_right.mp hdisj
    rcases h with rfl | h
    · exact absurd (mem_singleton_self _) hv
    · refine ⟨lower ρ, h, ?_⟩
      rcases eq_image_lower_or_eq_insert ρ with ⟨-, h'⟩ | ⟨hv', -⟩
      · exact h'.symm
      · exact absurd hv' hv
  · rintro ⟨σ, hσ, rfl⟩
    have hv : Fin.last m ∉ σ.image Fin.castSucc := fun h => by
      obtain ⟨i, -, hi⟩ := mem_image.mp h
      exact Fin.castSucc_ne_last i hi
    refine ⟨Or.inr (by rwa [lower_image]), disjoint_singleton_right.mpr hv, Or.inr ?_⟩
    rwa [union_comm, ← insert_eq, lower_insert_last, lower_image]

theorem singleton_last_mem_complex (hK : K ≠ ⊥) : {Fin.last m} ∈ (coneCode K).complex :=
  (mem_complex_coneCode hK).mpr (Or.inl rfl)

theorem singleton_last_notMem_coneCode (hK : K ≠ ⊥) : {Fin.last m} ∉ coneCode K :=
  ((mem_complex_coneCode_notMem_iff hK).mpr rfl).2

/-- The link of the cone vertex is contractible exactly when `Δ` is. -/
theorem isContractible_link_coneCode_iff (hK : K ≠ ⊥) :
    IsContractible (link (coneCode K).complex {Fin.last m}) ↔ IsContractible K := by
  rw [link_coneCode hK]
  exact (TopComb.Nerve.relabelHomeomorph K Fin.castSuccEmb).contractibleSpace_iff.symm

/-- **The reduction of Theorem 5.18.** The cone code is locally great exactly when `Δ` is
collapsible. -/
theorem theorem_5_18_reduction (hK : K ≠ ⊥) :
    (coneCode K).LocallyGreat ↔ PaperCollapsible K := by
  have key : PaperCollapsible (link (coneCode K).complex {Fin.last m}) ↔ PaperCollapsible K := by
    rw [link_coneCode hK, proposition_B_2, proposition_B_2,
      Collapsible.map_iff_of_injective _ (Fin.castSucc_injective m)]
  constructor
  · intro h
    exact key.mp (h _ (singleton_last_mem_complex hK) (singleton_last_notMem_coneCode hK))
  · intro h σ hσ hσC
    obtain rfl := (mem_complex_coneCode_notMem_iff hK).mp ⟨hσ, hσC⟩
    exact key.mpr h

/-- The reduction of Theorem 4.3 in terms of mandatory faces: the cone code contains every mandatory
face of its complex exactly when `Δ` is contractible. -/
theorem theorem_4_3_reduction_containsMandatory (hK : K ≠ ⊥) :
    (coneCode K).ContainsMandatory ↔ IsContractible K := by
  constructor
  · intro h
    by_contra hc
    exact singleton_last_notMem_coneCode hK (h ⟨singleton_last_mem_complex hK,
      fun h' => hc ((isContractible_link_coneCode_iff hK).mp h')⟩)
  · intro h σ hσ
    by_contra hσC
    obtain rfl := (mem_complex_coneCode_notMem_iff hK).mp ⟨hσ.1, hσC⟩
    exact hσ.2 ((isContractible_link_coneCode_iff hK).mpr h)

/-- **The reduction of Theorem 4.3.** The cone code is locally good exactly when `Δ` is
contractible. -/
theorem theorem_4_3_reduction (hK : K ≠ ⊥) : (coneCode K).LocallyGood ↔ IsContractible K :=
  proposition_2_18.trans (theorem_4_3_reduction_containsMandatory hK)

/-- **Sparsity of the cone code.** If every face of `Δ` has at most `d + 1` vertices, the cone code
is `(d + 2)`-sparse. For a `4`-dimensional `Δ`, as in the proof of Theorem 4.3, this gives
`6`-sparse codes. -/
theorem coneCode_isSparse {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1) :
    (coneCode K).IsSparse (d + 2) := by
  intro ρ hρ
  rcases mem_coneCode.mp hρ with rfl | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
  · simp
  · rw [card_image_of_injective _ (Fin.castSucc_injective m)]
    exact (hd σ hσ).trans (Nat.le_succ _)
  · refine (card_insert_le _ _).trans ?_
    rw [card_image_of_injective _ (Fin.castSucc_injective m)]
    exact Nat.add_le_add_right (hd σ hσ) 1

/-- The cone over a complex with a face of `d + 1` vertices has a codeword of `d + 2` vertices, so
`d + 2` is the least sparsity bound for the cone code of a `d`-dimensional complex. -/
theorem exists_card_eq_of_mem {d : ℕ} {σ : Finset (Fin m)} (hσ : σ ∈ K) (hcard : σ.card = d + 1) :
    ∃ ρ ∈ coneCode K, ρ.card = d + 2 := by
  refine ⟨insert (Fin.last m) (σ.image Fin.castSucc),
    mem_coneCode.mpr (Or.inr (Or.inr ⟨σ, hσ, rfl⟩)), ?_⟩
  rw [card_insert_of_notMem, card_image_of_injective _ (Fin.castSucc_injective m), hcard]
  intro h
  obtain ⟨i, -, hi⟩ := mem_image.mp h
  exact Fin.castSucc_ne_last i hi

end NeuralCodes
