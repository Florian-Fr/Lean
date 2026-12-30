module

public import TopComb.NSWSpheres.Padding
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial

/-!
# Suspension and labeled counts

Suspending a shellable sphere gives a shellable sphere in one higher
dimension with the original sphere as an induced subcomplex.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb.NSWSpheres

variable {α : Type} [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    {D : ℕ} {p : α}

/-- The standard suspension by a pair of poles. -/
def suspend (K : PreAbstractSimplicialComplex α) :=
  PreAbstractSimplicialComplex.join K (simplexBoundary (univ : Finset Bool))

/-- Image of the original sphere on the equatorial vertices. -/
def equator (K : PreAbstractSimplicialComplex α) : PreAbstractSimplicialComplex (α ⊕ Bool) :=
  K.map Sum.inl

theorem poles (b : Bool) : ({b} : Finset Bool) ∈ simplexBoundary univ := by
  rw [mem_simplexBoundary]
  exact ⟨singleton_nonempty b, subset_univ _, fun h => by
    have := h (mem_univ (!b)); simp at this⟩

theorem cone_le (K : PreAbstractSimplicialComplex α) (b : Bool) :
    coneFaces (equator K) (.inr b) ≤ suspend K := by
  intro σ h
  obtain ⟨hne, τ, hτ, hs⟩ := mem_coneFaces.mp h
  obtain ⟨T, ht, rfl⟩ := mem_map_iff.mp hτ
  have he : insert (Sum.inr b) (T.image Sum.inl) = T.disjSum {b} := by
    ext (x|v) <;> simp
  rw [he] at hs
  have hv : T.disjSum {b} ∈ suspend K := disjSum_mem_join_iff.mpr
    ⟨Or.inr (singleton_nonempty b), .inr ht, .inr (poles b)⟩
  exact ((suspend K).isRelLowerSet_faces hv).2 hs hne

theorem cones (hp : {p} ∈ K) :
    suspend K = coneFaces (equator K) (.inr true) ⊔ coneFaces (equator K) (.inr false) := by
  refine le_antisymm ?_ (sup_le (cone_le _ _) (cone_le _ _))
  intro σ hσ
  obtain ⟨hne, hl, hr⟩ := mem_join_iff.mp hσ
  have hl' : ∃ T ∈ K, σ.toLeft ⊆ T := by
    rcases hl with h | h
    · exact ⟨_, hp, h ▸ empty_subset _⟩
    exact ⟨_, h, Subset.rfl⟩
  obtain ⟨T, ht, hs⟩ := hl'
  have hr' : ∃ b, b ∉ σ.toRight := by
    rcases hr with h | h
    · exact ⟨true, by rw [h]; simp⟩
    by_contra! he
    exact (mem_simplexBoundary.mp h).2.2 fun i _ => he i
  obtain ⟨b, hb⟩ := hr'
  have he : σ ∈ coneFaces (equator K) (.inr (!b)) := by
    refine mem_coneFaces.mpr ⟨hne, T.image Sum.inl, mem_map_iff.mpr ⟨T, ht, rfl⟩, ?_⟩
    rintro (x|v) hv
    · exact mem_insert_of_mem (mem_image.mpr ⟨x, hs (mem_toLeft.mpr hv), rfl⟩)
    have hne : v ≠ b := ne_of_mem_of_not_mem (mem_toRight.mpr hv) hb
    have hvb : v = (!b) := by cases v <;> cases b <;> simp at hne ⊢
    exact mem_insert.mpr (.inl (congrArg Sum.inr hvb))
  cases b
  · exact Or.inl he
  exact Or.inr he

theorem suspend_shellable (hp : {p} ∈ K) (hs : K.IsShellable D) :
    (suspend K).IsShellable (D+1) := by
  have hi : Function.Injective (Sum.inl : α → α ⊕ Bool) := Sum.inl_injective
  have hL : (equator K).IsShellable D := (isShellable_map_iff hi).mpr hs
  have hv (b : Bool) (σ) (hσ : σ ∈ equator K) : Sum.inr b ∉ σ := by
    obtain ⟨_, _, rfl⟩ := mem_map_iff.mp hσ
    simp
  have hD : (coneFaces (equator K) (.inr true)).IsShellable (D+1) := by
    simpa only [bot_sup_eq] using isShellable_sup_coneFaces (isShellable_bot _)
      hL (fun _ h => h.elim) (hv true) (Or.inl rfl)
  rw [cones hp]
  apply isShellable_sup_coneFaces hD hL _ (hv false) (Or.inr ?_)
  · intro σ h
    obtain ⟨_, τ, hτ, hh⟩ := mem_coneFaces.mp h
    exact fun he => hv false _ hτ ((mem_insert.mp (hh he)).resolve_left (by simp))
  intro σ hσ
  exact mem_coneFaces.mpr ⟨((equator K).isRelLowerSet_faces hσ).1, _, hσ, subset_insert _ _⟩

/-- Optional suspension, keeping the same ambient type. -/
def model (K : PreAbstractSimplicialComplex α) (b : Bool) :=
  if b then suspend K else equator K

theorem model_good (hp : {p} ∈ K) (hs : K.IsShellable D) (ht : K.IsCombinatorialSphere D)
    (b : Bool) :
    (model K b).IsShellable (if b then D+1 else D) ∧
    (model K b).IsCombinatorialSphere (if b then D+1 else D) := by
  cases b
  · have hi : Function.Injective (Sum.inl : α → α ⊕ Bool) := Sum.inl_injective
    exact ⟨(isShellable_map_iff hi).mpr hs, (isCombinatorialSphere_map_iff hi).mpr ht⟩
  exact ⟨suspend_shellable hp hs, ht.join
    (isCombinatorialSphere_simplexBoundary (V := (univ : Finset Bool)) (n := 0) rfl)⟩

theorem model_image (T : Finset α) (b : Bool) :
    T.image Sum.inl ∈ model K b ↔ T ∈ K := by
  have hi : Function.Injective (Sum.inl : α → α ⊕ Bool) := Sum.inl_injective
  cases b
  · exact image_mem_map_iff hi
  have he : ((T.image Sum.inl) : Finset (α ⊕ Bool)) = T.disjSum ∅ := by
    ext (x|v) <;> simp
  rw [he, model, ite_eq_left rfl, suspend, disjSum_mem_join_iff]
  constructor
  · rintro ⟨hh, h | h, _⟩
    · simp [h] at hh
    exact h
  intro h
  exact ⟨.inl (K.isRelLowerSet_faces h).1, .inr h, .inl rfl⟩

theorem model_inl (v : α) (b : Bool) : {Sum.inl v} ∈ model K b ↔ {v} ∈ K := by
  simpa only [image_singleton] using (model_image (K := K) {v} b)

end TopComb.NSWSpheres
