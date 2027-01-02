module

public import TopComb.QuasitoricManifolds.Resolution.LabelledLinks
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Resolution of a labelling by truncations

A labelling of an incidence family by vectors of a space of dimension `d` becomes nonsingular after
finitely many admissible truncations: the labels in every cell are then linearly independent. All
sets `S` at which truncations are made contain circuits of the original labelling, and the
additional labels are in a prescribed spanning set.

The proof is by induction on `d` and on the number of the circuits. Let `C` be a circuit. The
labelling of the link of `C` with values in the quotient by the span of the labels of `C` and a
further vector `u` has a resolution by induction. It is lifted to truncations at sets that contain
`C`. Then the truncation at `C` with the label `u` is admissible, and it removes the circuit `C`.

## Main results

* `TopComb.QuasitoricManifolds.LabelledFamily.exists_resolution`: every labelling of an incidence
  family has a resolution.
* `TopComb.QuasitoricManifolds.LabelledFamily.steps_exists_subset_cell`: sets with independent
  labels stay in a cell.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Section 3;
  `exists_resolution` and `steps_exists_subset_cell` are Theorem 5 and Proposition 6 there, for
  incidence families.
-/

@[expose] public section

open Finset Function Relation

namespace TopComb.QuasitoricManifolds.LabelledFamily

universe u v

variable {k : Type v} [Field k]

section Steps

variable {U : Type*} [AddCommGroup U] [Module k U] {s t : LabelledFamily U} {d : ℕ}
  {𝒞 : Set (Finset ℕ)} {X : Set U}

theorem Step.isUniform (h : Step k 𝒞 X s t) (hs : s.IsUniform d) : t.IsUniform d := by
  obtain ⟨S, w, μ, -, -, -, hw, -, -, rfl⟩ := h
  exact hs.truncate hw

theorem Step.ground_subset (h : Step k 𝒞 X s t) : s.ground ⊆ t.ground := by
  obtain ⟨S, w, μ, -, -, -, -, -, -, rfl⟩ := h
  exact subset_insert _ _

theorem Step.label_eq (h : Step k 𝒞 X s t) {i : ℕ} (hi : i ∈ s.ground) :
    t.label i = s.label i := by
  obtain ⟨S, w, μ, -, -, -, hw, -, -, rfl⟩ := h
  exact label_truncate_of_ne fun h => hw (h ▸ hi)

theorem Step.circuits_subset (h : Step k 𝒞 X s t) (hs : s.IsUniform d) :
    circuits k t ⊆ circuits k s := by
  obtain ⟨S, w, μ, -, -, -, hw, -, ha, rfl⟩ := h
  exact circuits_truncate_subset hs hw ha

theorem steps_isUniform (h : ReflTransGen (Step k 𝒞 X) s t) (hs : s.IsUniform d) :
    t.IsUniform d := by
  induction h with
  | refl => exact hs
  | tail _ h ih => exact h.isUniform ih

theorem steps_ground_subset (h : ReflTransGen (Step k 𝒞 X) s t) : s.ground ⊆ t.ground := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih => exact ih.trans h.ground_subset

/-- The labels of the original facets do not change. -/
theorem steps_label_eq (h : ReflTransGen (Step k 𝒞 X) s t) {i : ℕ} (hi : i ∈ s.ground) :
    t.label i = s.label i := by
  induction h with
  | refl => rfl
  | tail h₁ h ih => rw [h.label_eq (steps_ground_subset h₁ hi), ih]

/-- Admissible truncations create no circuits. -/
theorem steps_circuits_subset (h : ReflTransGen (Step k 𝒞 X) s t) (hs : s.IsUniform d) :
    circuits k t ⊆ circuits k s := by
  induction h with
  | refl => exact subset_rfl
  | tail h₁ h ih => exact (h.circuits_subset (steps_isUniform h₁ hs)).trans ih

/-- All labels in use are in `X` if this holds at the start. -/
theorem steps_label_mem (h : ReflTransGen (Step k 𝒞 X) s t) (hs : ∀ i ∈ s.ground, s.label i ∈ X) :
    ∀ i ∈ t.ground, t.label i ∈ X := by
  induction h with
  | refl => exact hs
  | tail h₁ h ih =>
    obtain ⟨S, w, μ, -, -, -, hw, hμ, -, rfl⟩ := h
    intro i hi
    rcases mem_insert.1 hi with rfl | hi'
    · rwa [label_truncate_self]
    · rw [label_truncate_of_ne (by rintro rfl; exact hw hi')]
      exact ih i hi'

/-- **Intersections of original facets in a resolution**, for incidence families, one direction: if
the labels of a set `T` of a cell are independent, then `T` stays in a cell under admissible
truncations at sets that contain circuits. -/
theorem steps_exists_subset_cell (h𝒞 : 𝒞 ⊆ circuits k s)
    (h : ReflTransGen (Step k 𝒞 X) s t) {T : Finset ℕ}
    (hT : LinearIndepOn k s.label (T : Set ℕ)) (hc : ∃ I ∈ s.cells, T ⊆ I) :
    ∃ I ∈ t.cells, T ⊆ I := by
  induction h with
  | refl => exact hc
  | tail h₁ h ih =>
    obtain ⟨S, w, μ, -, -, ⟨C, hC, hCS⟩, -, -, -, rfl⟩ := h
    refine exists_subset_cell_truncate (fun hST => ?_) ih
    exact (h𝒞 hC).2.1 (hT.mono (by exact_mod_cast hCS.trans hST))

/-- Sets of original facets that lie in a cell after truncations lie in a cell at the start. -/
theorem steps_exists_subset_cell_start (h : ReflTransGen (Step k 𝒞 X) s t) {T : Finset ℕ}
    (hT : T ⊆ s.ground) (hc : ∃ I ∈ t.cells, T ⊆ I) : ∃ I ∈ s.cells, T ⊆ I := by
  induction h with
  | refl => exact hc
  | tail h₁ h ih =>
    obtain ⟨S, w, μ, -, -, -, hw, -, -, rfl⟩ := h
    exact ih (exists_subset_cell_of_truncate
      (fun hwT => hw (steps_ground_subset h₁ (hT hwT))) hc)

/-- Steps in the link of `C` are induced by steps at sets that contain `C`. -/
theorem exists_steps_of_steps_link {U' : Type*} [AddCommGroup U'] [Module k U'] {C : Finset ℕ}
    (hC : C ⊆ s.ground) {g : U →ₗ[k] U'} (hg : ∀ i ∈ C, g (s.label i) = 0)
    {t : LabelledFamily U'} (ht : ReflTransGen (Step k 𝒞 (g '' X)) (s.link C g) t) :
    ∃ s', ReflTransGen (Step k {C} X) s s' ∧ s'.link C g = t := by
  induction ht with
  | refl => exact ⟨s, .refl, rfl⟩
  | tail _ h ih =>
    obtain ⟨s₁, h₁, rfl⟩ := ih
    obtain ⟨s₂, h₂, h₃⟩ := exists_step_of_step_link (hC.trans (steps_ground_subset h₁))
      (fun i hi => by rw [steps_label_eq h₁ (hC hi), hg i hi]) h
    exact ⟨s₂, h₁.tail h₂, h₃⟩

end Steps

/-- **Removing a circuit.** Suppose that labellings of families with smaller cells have
resolutions. Then there are admissible truncations at sets that contain the circuit `C` such that
`C` is not a circuit of the resulting family. -/
theorem exists_steps_remove_circuit {U : Type u} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] {s : LabelledFamily U} (hs : s.IsUniform (Module.finrank k U))
    {X : Set U} (hX : Submodule.span k X = ⊤) {C : Finset ℕ} (hC : C ∈ circuits k s)
    (ih : ∀ (U' : Type u) [AddCommGroup U'] [Module k U'] [FiniteDimensional k U'],
      Module.finrank k U' < Module.finrank k U → ∀ (t : LabelledFamily U') (Y : Set U'),
        t.IsUniform (Module.finrank k U') → Submodule.span k Y = ⊤ →
          ∃ t', ReflTransGen (Step k Set.univ Y) t t' ∧ circuits k t' = ∅) :
    ∃ s', ReflTransGen (Step k {C} X) s s' ∧ C ∉ circuits k s' := by
  obtain ⟨⟨I, hI, hCI⟩, hc⟩ := id hC
  have hCg : C ⊆ s.ground := hCI.trans (hs I hI).1
  have hcard : C.card ≤ Module.finrank k U := (card_le_card hCI).trans_eq (hs I hI).2
  let A : Submodule k U := Submodule.span k (s.label '' (C : Set ℕ))
  have hA : Module.finrank k A + 1 = C.card := hc.finrank_span
  -- a vector of `X` outside the span of the labels of `C`
  obtain ⟨u, huX, huA⟩ : ∃ u ∈ X, u ∉ A := by
    by_contra! h
    have h1 : A = ⊤ := top_le_iff.1 (hX ▸ Submodule.span_le.2 h)
    rw [h1, finrank_top] at hA
    omega
  let B : Submodule k U := Submodule.span k (insert u (s.label '' (C : Set ℕ)))
  let g : U →ₗ[k] U ⧸ B := B.mkQ
  have hker : LinearMap.ker g = B := B.ker_mkQ
  have hg : ∀ i ∈ C, g (s.label i) = 0 := fun i hi => by
    rw [← LinearMap.mem_ker, hker]
    exact Submodule.subset_span (.inr ⟨i, hi, rfl⟩)
  have hB : Module.finrank k B = C.card := by
    have h1 : B = A ⊔ Submodule.span k {u} := by
      rw [sup_comm, ← Submodule.span_insert]
    rw [h1, Submodule.finrank_sup_span_singleton huA, hA]
  have hq : Module.finrank k (U ⧸ B) = Module.finrank k U - C.card := by
    have := B.finrank_quotient_add_finrank
    omega
  have hpos := hc.nonempty.card_pos
  have hY : Submodule.span k (g '' X) = ⊤ := by
    rw [← Submodule.map_span, hX, Submodule.map_top, B.range_mkQ]
  -- a resolution of the labelling of the link, and its lift
  obtain ⟨t, ht, ht0⟩ := ih (U ⧸ B) (by omega) (s.link C g) (g '' X) (hq ▸ hs.link g) hY
  obtain ⟨s₁, h₁, rfl⟩ := exists_steps_of_steps_link hCg hg ht
  have hs₁ := steps_isUniform h₁ hs
  by_cases hC₁ : ∃ I ∈ s₁.cells, C ⊆ I
  swap
  · exact ⟨s₁, h₁, fun h => hC₁ h.1⟩
  have hlab : s₁.label '' (C : Set ℕ) = s.label '' (C : Set ℕ) :=
    Set.image_congr fun i hi => steps_label_eq h₁ (hCg hi)
  have hdep : ¬ LinearIndepOn k s₁.label (C : Set ℕ) := by
    rw [linearIndepOn_congr fun i hi => steps_label_eq h₁ (hCg hi)]
    exact hc.1
  have hadm : IsAdmissible k s₁ C u := by
    refine isAdmissible_of_link hs₁ (g := g) (by rw [hker, hlab]) (fun J hJ => ?_) hdep
    have h2 := circuits_eq_empty_iff.1 ht0 J hJ
    have h3 : J.card = Module.finrank k (U ⧸ B) := by rw [hq, (hs₁.link g J hJ).2]
    have h4 := LinearIndependent.span_eq_top_of_card_eq_finrank' (ι := J)
      (b := fun i : J => (s₁.link C g).label i) h2 (by rw [Fintype.card_coe, h3])
    have h5 : Set.range (fun i : J => (s₁.link C g).label i) =
        (s₁.link C g).label '' (J : Set ℕ) := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Set.mem_image, mem_coe, exists_prop]
    rwa [h5] at h4
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset s₁.ground
  refine ⟨_, h₁.tail ⟨C, w, u, hc.nonempty, hC₁, ⟨C, rfl, subset_rfl⟩, hw, huX, hadm, rfl⟩, ?_⟩
  rintro ⟨⟨I', hI', hCI'⟩, -⟩
  exact not_subset_of_mem_cells_truncate (fun h => hw (steps_ground_subset h₁ (hCg h))) hI' hCI'

/-- **Resolution of a labelling**, for incidence families. Let all cells have `d` elements, let the
labels be in a vector space of dimension `d`, and let `X` be a spanning set. Then finitely many
admissible truncations at sets that contain circuits of the original labelling, with labels in `X`,
give a family without circuits; so the labels in every cell are a basis. -/
theorem exists_resolution {U : Type u} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    {s : LabelledFamily U} (hs : s.IsUniform (Module.finrank k U)) {X : Set U}
    (hX : Submodule.span k X = ⊤) :
    ∃ s', ReflTransGen (Step k (circuits k s) X) s s' ∧ circuits k s' = ∅ := by
  induction hd : Module.finrank k U using Nat.strong_induction_on generalizing U with | _ d ih
  subst hd
  induction hn : (circuits k s).ncard using Nat.strong_induction_on generalizing s with | _ n ih₂
  subst hn
  rcases (circuits k s).eq_empty_or_nonempty with h0 | ⟨C, hC⟩
  · exact ⟨s, .refl, h0⟩
  obtain ⟨s₁, h₁, hC₁⟩ := exists_steps_remove_circuit hs hX hC
    (fun U' _ _ _ hlt t Y ht hY => by
      obtain ⟨t', h, h'⟩ := ih _ hlt ht hY rfl
      exact ⟨t', h.lift id fun _ _ hst => hst.mono (Set.subset_univ _), h'⟩)
  have hsub := steps_circuits_subset h₁ hs
  have hlt : (circuits k s₁).ncard < (circuits k s).ncard :=
    Set.ncard_lt_ncard ⟨hsub, fun h => hC₁ (h hC)⟩ (finite_circuits s)
  obtain ⟨s₂, h₂, h₂'⟩ := ih₂ _ hlt (steps_isUniform h₁ hs) rfl
  exact ⟨s₂, (h₁.lift id fun _ _ h => h.mono (Set.singleton_subset_iff.2 hC)).trans
    (h₂.lift id fun _ _ h => h.mono hsub), h₂'⟩

end TopComb.QuasitoricManifolds.LabelledFamily
