module

public import TopComb.NSWSpheres.Suspension

/-!
# Counting independent choices

A family with independently testable faces gives a lower bound for labeled
sphere counts. A common relabeling protects the tests through the passage
to larger vertex counts and suspension.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb.NSWSpheres

variable {α β : Type} [DecidableEq α] [Countable α] {D N : ℕ}
    {K : PreAbstractSimplicialComplex α} {p : α} {f : α ⊕ Bool → ℕ} {s : Finset α}

/-- Labels sufficient for the equator and both poles. -/
def labels (s : Finset α) := s.disjSum (univ : Finset Bool)

omit [Countable α] in
theorem pad_model (hd : 1 ≤ D) (hp : {p} ∈ K) (hs : K.IsShellable D)
    (ht : K.IsCombinatorialSphere D) (hm : ∀ v, {v} ∈ K → v ∈ s)
    (hi : Function.Injective f) (hf : ∀ v ∈ labels s, f v < N) (b : Bool) :
    ∃ L ∈ ShellableCount.spheres (if b then D+1 else D) N,
      ∀ T : Finset α, p ∉ T → (∀ v ∈ T, {v} ∈ K) →
        ((T.image Sum.inl).image f ∈ L ↔ T ∈ K) := by
  obtain ⟨h₁, h₂⟩ := model_good hp hs ht b
  have hx : {f (.inl p)} ∈ (model K b).map f :=
    singleton_mem_map_iff.mpr ⟨_, (model_inl _ _).mpr hp, rfl⟩
  have hu (v) (hv : {v} ∈ (model K b).map f) : v < N := by
    obtain ⟨(x|y), hy, rfl⟩ := singleton_mem_map_iff.mp hv
    · exact hf _ (by simpa [labels] using hm _ ((model_inl _ _).mp hy))
    exact hf _ (by simp [labels])
  obtain ⟨L, hL, he⟩ := pad (by split <;> omega)
    ((isShellable_map_iff hi).mpr h₁) ((isCombinatorialSphere_map_iff hi).mpr h₂) hx hu
  refine ⟨L, hL, fun T hT hv => ?_⟩
  rw [he.2 _ ?_ ?_, image_mem_map_iff hi, model_image]
  · intro h
    obtain ⟨y, hy, heq⟩ := mem_image.mp h
    obtain rfl := hi heq
    simp [hT] at hy
  intro u hu'
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hu'
  obtain ⟨v, hv', rfl⟩ := mem_image.mp hw
  exact singleton_mem_map_iff.mpr ⟨_, (model_inl _ _).mpr (hv v hv'), rfl⟩

/-- An independent test family on at most `N-2` vertices. -/
theorem count_tests [Fintype β] (K : (β → Bool) → PreAbstractSimplicialComplex α)
    (test : β → Finset α) (s : Finset α) (p : α) (hd : 1 ≤ D) (hb : s.card + 2 ≤ N)
    (hs : ∀ t, (K t).IsShellable D ∧ (K t).IsCombinatorialSphere D)
    (hp : ∀ t, {p} ∈ K t) (hm : ∀ t v, {v} ∈ K t → v ∈ s)
    (ht : ∀ i, p ∉ test i) (hv : ∀ t i, ∀ v ∈ test i, {v} ∈ K t)
    (read : ∀ t i, test i ∈ K t ↔ t i = true) (b : Bool) :
    2 ^ Fintype.card β ≤ ShellableCount.count (if b then D+1 else D) N := by
  classical
  obtain ⟨f, hi, hf⟩ := bounded_embedding (labels s) (N := N) (by simpa [labels] using hb)
  choose L hL he using fun t => pad_model hd (hp t) (hs t).1 (hs t).2 (hm t) hi hf b
  have hread (t) (i) : ((test i).image Sum.inl).image f ∈ L t ↔ t i = true :=
    (he t _ (ht i) (hv t i)).trans (read t i)
  have hinj : Function.Injective L := by
    intro t t' h
    funext i
    have hh := hread t i
    rw [h, hread t'] at hh
    exact Bool.eq_iff_iff.mpr hh.symm
  have hsub : Set.range L ⊆ ShellableCount.spheres (if b then D+1 else D) N := by
    rintro _ ⟨t, rfl⟩
    exact hL t
  have hle := Set.ncard_le_ncard hsub (ShellableCount.spheres_finite _ _)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] at hle
  simpa [Fintype.card_fun, ShellableCount.count] using hle

end TopComb.NSWSpheres
