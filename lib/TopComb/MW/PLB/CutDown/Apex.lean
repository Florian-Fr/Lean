module

public import TopComb.MW.PLB.Statements
public import TopComb.PLTop.GenericCone

@[expose] public section

/-!
# A generic cone apex (for `CutDownStmt`)

For the cut-down, `C` is the cone from a generic apex `p` over `⋃ Cⱼ`. Genericity gives:

* `p` is off the affine span of every simplex of a triangulation of `⋃ Cⱼ`, as long as
  `⋃ Cⱼ` has dimension `< s` (`affineSpan_ne_top_of_subset`): the input of `exists_cone_fn`;
* the open segments from `p` to `⋃ Cⱼ` miss each `Mᵢ` (`dimLE_join`: the lines joining a set of
  dimension `≤ a` to one of dimension `≤ b` fill a set of dimension `≤ a + b + 1`).

Hence `cone(p, ⋃ Cⱼ) ∩ Mᵢ = (⋃ Cⱼ) ∩ Mᵢ`.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.L4.CutDown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lines joining `A` to `B`. -/
def joinSet (A B : Set E) : Set E :=
  ⋃ y ∈ A, ⋃ z ∈ B, (affineSpan ℝ {y, z} : Set E)

/-- `dim (A ⋆ B) ≤ dim A + dim B + 1`. -/
theorem dimLE_join [FiniteDimensional ℝ E] {A B : Set E} {a b : ℕ} (hA : DimLE A a)
    (hB : DimLE B b) : DimLE (joinSet A B) ((a + b + 1 : ℕ) : ℤ) := by
  obtain ⟨n, P, hAP, hP⟩ := hA
  obtain ⟨n', Q, hBQ, hQ⟩ := hB
  have hcov : joinSet A B ⊆ ⋃ k ∈ (univ : Set (Fin n × Fin n')),
      ((P k.1 ⊔ Q k.2 : AffineSubspace ℝ E) : Set E) := by
    intro x hx
    simp only [joinSet, mem_iUnion] at hx
    obtain ⟨y, hy, z, hz, hx⟩ := hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hAP hy)
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hBQ hz)
    refine mem_iUnion₂.2 ⟨(k, l), mem_univ _, ?_⟩
    exact affineSpan_pair_le_of_mem_of_mem (IsConcreteLE.le_iff.1 le_sup_left hk)
      (IsConcreteLE.le_iff.1 le_sup_right hl) hx
  refine (DimLE.biUnion finite_univ fun kl _ => dimLE_of_subset subset_rfl ?_).mono hcov le_rfl
  obtain ⟨k, l⟩ := kl
  dsimp only
  have hk := hP k
  have hl := hQ l
  rcases (P k : Set E).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [(AffineSubspace.coe_eq_bot_iff _).1 he, bot_sup_eq]
    omega
  rcases (Q l : Set E).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [(AffineSubspace.coe_eq_bot_iff _).1 he, sup_bot_eq]
    omega
  rw [AffineSubspace.direction_sup hy hz]
  have h1 := Submodule.finrank_add_le_finrank_add_finrank
    ((P k).direction ⊔ (Q l).direction) (ℝ ∙ (z -ᵥ y))
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (P k).direction (Q l).direction
  have h3 := finrank_span_le_card (R := ℝ) ({z -ᵥ y} : Set E)
  rw [Set.toFinset_singleton, Finset.card_singleton] at h3
  push_cast
  omega

/-- A set of dimension `< dim E` contains no full-dimensional convex hull: the affine span of a
finite set inside it is a proper subspace. -/
theorem direction_affineSpan_ne_top [FiniteDimensional ℝ E] {S : Set E} {k : ℤ}
    (hS : DimLE S k) (hk0 : 0 ≤ k) (hk : k < finrank ℝ E) {σ : Set E} (hσ : convexHull ℝ σ ⊆ S) :
    (affineSpan ℝ σ).direction ≠ ⊤ := by
  intro htop
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · rw [AffineSubspace.span_empty, AffineSubspace.direction_bot] at htop
    have : finrank ℝ (⊤ : Submodule ℝ E) = 0 := by rw [← htop, finrank_bot]
    rw [finrank_top] at this
    omega
  have hspan : affineSpan ℝ σ = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ σ))).1 htop
  obtain ⟨x, hx⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨y, hy, hyS⟩ := genericFilter.exists_mem isOpen_interior ⟨x, hx⟩
    (hS.eventually_genericFilter_not_mem hk)
  exact hyS (hσ (interior_subset hy))

/-- If `z` is on the open segment from `p` towards `y` (`z = lineMap p y t`, `t < 1`), then `p`
is on the line through `y` and `z`. -/
theorem mem_affineSpan_pair_of_lineMap {p y : E} {t : ℝ} (ht : t ≠ 1) :
    p ∈ affineSpan ℝ {y, AffineMap.lineMap p y t} := by
  have h1 : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have : AffineMap.lineMap y (AffineMap.lineMap p y t) (1 / (1 - t)) = p := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    have h2 : t • (y - p) + p - y = (1 - t) • (p - y) := by module
    rw [h2, smul_smul, div_mul_cancel₀ _ h1, one_smul, sub_add_cancel]
  have h := AffineMap.lineMap_mem_affineSpan_pair (1 / (1 - t)) y (AffineMap.lineMap p y t)
  rwa [this] at h

/-- **A generic apex** in a given open set: off the affine span of each simplex of `T` (whose hulls
lie in `Y`, of dimension `≤ k < s`), off each `Mᵢ`, and such that the half-open segments `[p, y)`, `y ∈ Y`, miss
each `Mᵢ` (of dimension `≤ mᵢ`, `k + mᵢ + 2 ≤ s`). -/
theorem exists_apex {s q k : ℕ} {Y : Set (Fin s → ℝ)} (hY : DimLE Y k)
    (T : Finset (Finset (Fin s → ℝ))) (hT : ∀ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ)) ⊆ Y)
    {M : Fin q → Set (Fin s → ℝ)} {m : Fin q → ℕ} (hM : ∀ i, DimLE (M i) (m i))
    (hks : k < s) (hdim : ∀ i, k + m i + 2 ≤ s) {O : Set (Fin s → ℝ)} (hO : IsOpen O)
    (hOne : O.Nonempty) :
    ∃ p ∈ O, (∀ σ ∈ T, p ∉ affineSpan ℝ (σ : Set (Fin s → ℝ))) ∧ (∀ i, p ∉ M i) ∧
      ∀ i, ∀ y ∈ Y, ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap p y t ∉ M i := by
  have hfin : finrank ℝ (Fin s → ℝ) = s := Module.finrank_fin_fun ℝ
  have h1 : ∀ᶠ p in genericFilter (Fin s → ℝ), ∀ σ ∈ T, p ∉ affineSpan ℝ (σ : Set (Fin s → ℝ)) :=
    (Finset.eventually_all T).2 fun σ hσ => eventually_genericFilter_not_mem _
      (direction_affineSpan_ne_top hY (by positivity) (by rw [hfin]; exact_mod_cast hks) (hT σ hσ))
  have h2 : ∀ᶠ p in genericFilter (Fin s → ℝ), ∀ i, p ∉ joinSet Y (M i) :=
    Filter.eventually_all.2 fun i => (dimLE_join hY (hM i)).eventually_genericFilter_not_mem (by
      rw [hfin]; have := hdim i; omega)
  have h3 : ∀ᶠ p in genericFilter (Fin s → ℝ), ∀ i, p ∉ M i :=
    Filter.eventually_all.2 fun i => (hM i).eventually_genericFilter_not_mem (by
      rw [hfin]; have := hdim i; omega)
  obtain ⟨p, hpO, hp1, hp3, hp2⟩ := genericFilter.exists_mem hO hOne (h1.and (h3.and h2))
  refine ⟨p, hpO, hp1, hp3, fun i y hy t ht hz => hp2 i ?_⟩
  simp only [joinSet, mem_iUnion]
  exact ⟨y, hy, _, hz, mem_affineSpan_pair_of_lineMap ht.2.ne⟩

end TopComb.MW.L4.CutDown
