module

public import TopComb.Simplicial.SimpleHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Sort

/-!
# The barycentric subdivision as an iterated stellar subdivision

D. N. Kozlov, *Combinatorial Algebraic Topology*, Proposition 2.23, pp. 14–15, and
Proposition 6.18, p. 95.

Let `K` be a finite complex on the vertex type `ι`. Stellar subdivisions of `K` at its faces are
taken on the vertex type `ι ⊕ Finset ι`, where `Sum.inr σ` is the new vertex at the face `σ`.

* `TopComb.partialBarycentric K U`: the complex reached when the faces in `U` have been processed.
  A simplex consists of a chain of faces in `U` and a face of `K` outside `U` (or the empty set)
  that lies in all members of the chain.
* `TopComb.foldl_stellarSubdivision_eq_partialBarycentric`: this description.
* `TopComb.foldl_stellarSubdivision_eq_map_barycentricSubdivision`: if a list contains every face of
  `K` once and no face precedes a larger one, the successive stellar subdivisions of `K` at the
  faces of the list give the barycentric subdivision of `K`.
* `TopComb.foldl_stellarSubdivision_stellarVertex`: the same if subdividing at a vertex introduces
  no new vertex, as in the book.
* `TopComb.sameSimpleHomotopyType_barycentricSubdivision`: a finite complex and its barycentric
  subdivision have the same simple homotopy type.
-/

@[expose] public section

open PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex (barycentricSubdivision)

namespace TopComb

variable {ι : Type*}

/-- **The intermediate complexes of the iterated stellar subdivision.** For a set `U` of faces, the
simplices of `partialBarycentric K U` are the nonempty finite sets that consist of the vertices of
a face of `K` outside `U` (or of no vertices) and of a chain of faces of `K` in `U`, all of which
contain these vertices. -/
def partialBarycentric (K : PreAbstractSimplicialComplex ι) (U : Set (Finset ι)) :
    PreAbstractSimplicialComplex (ι ⊕ Finset ι) where
  faces := {s | s.Nonempty ∧ (∀ ρ ⊆ s.toLeft, ρ.Nonempty → ρ ∈ K ∧ ρ ∉ U) ∧
    (∀ τ ∈ s.toRight, τ ∈ K ∧ τ ∈ U ∧ s.toLeft ⊆ τ) ∧
      ∀ τ ∈ s.toRight, ∀ τ' ∈ s.toRight, τ ⊆ τ' ∨ τ' ⊆ τ}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h₁, h₂, h₃⟩
    refine ⟨hs, fun t hts ht => ⟨ht, fun ρ hρ => h₁ ρ (hρ.trans (Finset.toLeft_subset_toLeft hts)),
      fun τ hτ => ?_, fun τ hτ τ' hτ' => ?_⟩⟩
    · obtain ⟨h, h', h''⟩ := h₂ τ (Finset.toRight_subset_toRight hts hτ)
      exact ⟨h, h', (Finset.toLeft_subset_toLeft hts).trans h''⟩
    · exact h₃ τ (Finset.toRight_subset_toRight hts hτ) τ' (Finset.toRight_subset_toRight hts hτ')

variable {K : PreAbstractSimplicialComplex ι} {U : Set (Finset ι)}

/-- If the faces in `U` are closed under larger faces, the first condition need only be checked
for the whole set of old vertices. -/
theorem mem_partialBarycentric_iff (hU : ∀ σ ∈ U, ∀ τ ∈ K, σ ⊆ τ → τ ∈ U)
    {s : Finset (ι ⊕ Finset ι)} : s ∈ partialBarycentric K U ↔
      s.Nonempty ∧ (s.toLeft.Nonempty → s.toLeft ∈ K ∧ s.toLeft ∉ U) ∧
        (∀ τ ∈ s.toRight, τ ∈ K ∧ τ ∈ U ∧ s.toLeft ⊆ τ) ∧
          ∀ τ ∈ s.toRight, ∀ τ' ∈ s.toRight, τ ⊆ τ' ∨ τ' ⊆ τ := by
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h => h _ Finset.Subset.rfl, ?_⟩
  intro h ρ hρ hne
  obtain ⟨h₁, h₂⟩ := h (hne.mono hρ)
  exact ⟨(K.isRelLowerSet_faces h₁).2 hρ hne, fun h' => h₂ (hU ρ h' _ h₁ hρ)⟩

/-- The old vertices of `partialBarycentric K U` are the vertices of `K` that are not in `U`. -/
theorem singleton_inl_mem_partialBarycentric {x : ι} :
    ({Sum.inl x} : Finset (ι ⊕ Finset ι)) ∈ partialBarycentric K U ↔
      ({x} : Finset ι) ∈ K ∧ ({x} : Finset ι) ∉ U := by
  have hl : ({Sum.inl x} : Finset (ι ⊕ Finset ι)).toLeft = {x} := by ext; simp
  have hr : ({Sum.inl x} : Finset (ι ⊕ Finset ι)).toRight = ∅ := by ext; simp
  constructor
  · rintro ⟨-, h, -⟩
    exact h {x} hl.ge (Finset.singleton_nonempty x)
  · intro h
    refine ⟨Finset.singleton_nonempty _, fun ρ hρ hne => ?_, by simp [hr], by simp [hr]⟩
    rw [hl] at hρ
    rwa [(Finset.subset_singleton_iff.1 hρ).resolve_left hne.ne_empty]

/-- The new vertices of `partialBarycentric K U` are the faces of `K` in `U`. -/
theorem singleton_inr_mem_partialBarycentric {σ : Finset ι} :
    ({Sum.inr σ} : Finset (ι ⊕ Finset ι)) ∈ partialBarycentric K U ↔ σ ∈ K ∧ σ ∈ U := by
  have hl : ({Sum.inr σ} : Finset (ι ⊕ Finset ι)).toLeft = ∅ := by ext; simp
  have hr : ({Sum.inr σ} : Finset (ι ⊕ Finset ι)).toRight = {σ} := by ext; simp
  constructor
  · rintro ⟨-, -, h, -⟩
    obtain ⟨h₁, h₂, -⟩ := h σ (by simp)
    exact ⟨h₁, h₂⟩
  · intro h
    refine ⟨Finset.singleton_nonempty _, fun ρ hρ hne => ?_, ?_, ?_⟩
    · rw [hl, Finset.subset_empty] at hρ
      exact (hne.ne_empty hρ).elim
    · rw [hl, hr]
      simpa using h
    · rw [hr]
      simp

variable [DecidableEq ι]

/-- Before the first step the complex is `K`. -/
theorem partialBarycentric_empty (K : PreAbstractSimplicialComplex ι) :
    partialBarycentric K ∅ = K.map Sum.inl := by
  refine SetLike.ext fun s => ?_
  rw [mem_partialBarycentric_iff (by simp), mem_map_iff]
  constructor
  · rintro ⟨hs, h₁, h₂, -⟩
    have hr : s.toRight = ∅ := Finset.eq_empty_of_forall_notMem fun τ hτ => (h₂ τ hτ).2.1
    have hsl : s.toLeft.image Sum.inl = s := by
      ext (x | τ)
      · simp
      · simpa using fun h => (Finset.eq_empty_iff_forall_notMem.1 hr) τ (Finset.mem_toRight.2 h)
    refine ⟨s.toLeft, (h₁ ?_).1, hsl⟩
    rw [← hsl] at hs
    exact Finset.image_nonempty.1 hs
  · rintro ⟨σ, hσ, rfl⟩
    have hl : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).toLeft = σ := by ext; simp
    have hr : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).toRight = ∅ := by ext; simp
    rw [hl, hr]
    exact ⟨(K.isRelLowerSet_faces hσ).1.image _, fun _ => ⟨hσ, id⟩, by simp, by simp⟩

/-- After the last step the complex is the barycentric subdivision of `K`. -/
theorem partialBarycentric_of_forall_mem (hU : ∀ σ ∈ K, σ ∈ U) :
    partialBarycentric K U =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map
        (fun σ => (Sum.inr σ.1 : ι ⊕ Finset ι)) := by
  refine SetLike.ext fun s => ?_
  rw [mem_partialBarycentric_iff fun _ _ τ hτ _ => hU τ hτ, mem_map_iff]
  constructor
  · rintro ⟨hs, h₁, h₂, h₃⟩
    have hl : s.toLeft = ∅ := by
      by_contra h
      obtain ⟨h, h'⟩ := h₁ (Finset.nonempty_iff_ne_empty.2 h)
      exact h' (hU _ h)
    have himg : (s.toRight.attach.image fun τ =>
        (⟨τ.1, (h₂ τ.1 τ.2).1⟩ : TauCeti.SetLike.Face K)).image
          (fun σ => (Sum.inr σ.1 : ι ⊕ Finset ι)) = s := by
      ext (x | τ)
      · simpa using fun h => (Finset.eq_empty_iff_forall_notMem.1 hl) x (Finset.mem_toLeft.2 h)
      · simpa using fun h => (h₂ τ (Finset.mem_toRight.2 h)).1
    refine ⟨_, ?_, himg⟩
    refine TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'.2 ⟨?_, ?_⟩
    · rw [← himg] at hs
      exact Finset.image_nonempty.1 hs
    · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rintro _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩
      exact h₃ τ hτ τ' hτ'
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, hρ⟩ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'.1 hρ
    have hl : (ρ.image (fun σ => (Sum.inr σ.1 : ι ⊕ Finset ι))).toLeft = ∅ := by ext; simp
    rw [hl]
    refine ⟨hne.image _, fun h => (Finset.not_nonempty_empty h).elim, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨σ, -, h⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hτ)
      obtain rfl : σ.1 = τ := Sum.inr_injective h
      exact ⟨σ.2, hU _ σ.2, Finset.empty_subset _⟩
    · intro τ hτ τ' hτ'
      obtain ⟨σ, hσ, h⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hτ)
      obtain rfl : σ.1 = τ := Sum.inr_injective h
      obtain ⟨σ', hσ', h'⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hτ')
      obtain rfl : σ'.1 = τ' := Sum.inr_injective h'
      exact hρ σ hσ σ' hσ'

/-- **The step of the iterated subdivision.** If all larger faces have been processed, the stellar
subdivision at the face `σ` adds `σ` to the set of processed faces. -/
theorem stellarSubdivision_partialBarycentric (hU : ∀ σ ∈ U, ∀ τ ∈ K, σ ⊆ τ → τ ∈ U) {σ : Finset ι}
    (hσ : σ ∈ K) (hσU : σ ∉ U) (hmax : ∀ τ ∈ K, σ ⊂ τ → τ ∈ U) :
    stellarSubdivision (partialBarycentric K U) (σ.image Sum.inl) (Sum.inr σ) =
      partialBarycentric K (insert σ U) := by
  have hU' : ∀ ρ ∈ insert σ U, ∀ τ ∈ K, ρ ⊆ τ → τ ∈ insert σ U := by
    rintro ρ (rfl | hρ) τ hτ hρτ
    · rcases hρτ.eq_or_ssubset with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (hmax τ hτ h)
    · exact Or.inr (hU ρ hρ τ hτ hρτ)
  have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  have hsub : ∀ t : Finset (ι ⊕ Finset ι), σ.image Sum.inl ⊆ t ↔ σ ⊆ t.toLeft := fun t => by
    rw [Finset.image_subset_iff]
    simp only [Finset.subset_iff, Finset.mem_toLeft]
  refine SetLike.ext fun s => ?_
  rw [mem_stellarSubdivision_iff, mem_partialBarycentric_iff hU, mem_partialBarycentric_iff hU,
    mem_partialBarycentric_iff hU', hsub, hsub]
  have hl : (s.erase (Sum.inr σ)).toLeft = s.toLeft := by ext; simp
  have hr : (s.erase (Sum.inr σ)).toRight = s.toRight.erase σ := by ext; simp
  have hl' : (s.erase (Sum.inr σ) ∪ σ.image Sum.inl).toLeft = s.toLeft ∪ σ := by ext; simp
  have hr' : (s.erase (Sum.inr σ) ∪ σ.image Sum.inl).toRight = s.toRight.erase σ := by ext; simp
  rw [hl, hl', hr', ← Finset.mem_toRight]
  by_cases hσs : σ ∈ s.toRight
  · have hs : s.Nonempty := ⟨_, Finset.mem_toRight.1 hσs⟩
    simp only [hσs, not_true_eq_false, false_and, true_and, false_or, hs]
    constructor
    · rintro ⟨h₀, -, h₁, h₂, h₃⟩
      obtain ⟨hK, hnU⟩ := h₁ (hσne.mono Finset.subset_union_right)
      have hls : s.toLeft ⊆ σ := by
        by_contra h
        refine hnU (hmax _ hK ⟨Finset.subset_union_right, fun h' => h ?_⟩)
        exact Finset.subset_union_left.trans h'
      refine ⟨fun hne => ⟨(K.isRelLowerSet_faces hσ).2 hls hne, ?_⟩, fun τ hτ => ?_,
        fun τ hτ τ' hτ' => ?_⟩
      · rintro (h | h)
        · exact h₀ h.ge
        · exact hσU (hU _ h σ hσ hls)
      · by_cases hτσ : τ = σ
        · subst hτσ
          exact ⟨hσ, Or.inl rfl, hls⟩
        · obtain ⟨h, h', h''⟩ := h₂ τ (Finset.mem_erase.2 ⟨hτσ, hτ⟩)
          exact ⟨h, Or.inr h', Finset.subset_union_left.trans h''⟩
      · have hcomp : ∀ ρ ∈ s.toRight, σ ⊆ ρ := fun ρ hρ => by
          by_cases hρσ : ρ = σ
          · exact hρσ.ge
          · exact Finset.subset_union_right.trans (h₂ ρ (Finset.mem_erase.2 ⟨hρσ, hρ⟩)).2.2
        by_cases hτσ : τ = σ
        · exact Or.inl (hτσ ▸ hcomp τ' hτ')
        · by_cases hτσ' : τ' = σ
          · exact Or.inr (hτσ' ▸ hcomp τ hτ)
          · exact h₃ τ (Finset.mem_erase.2 ⟨hτσ, hτ⟩) τ' (Finset.mem_erase.2 ⟨hτσ', hτ'⟩)
    · rintro ⟨h₁, h₂, h₃⟩
      have hls : s.toLeft ⊆ σ := (h₂ σ hσs).2.2
      rw [Finset.union_eq_right.2 hls]
      refine ⟨fun h => ?_, ⟨Sum.inl hσne.choose, ?_⟩, fun _ => ⟨hσ, hσU⟩, fun τ hτ => ?_,
        fun τ hτ τ' hτ' => ?_⟩
      · exact (h₁ (hσne.mono h)).2 (Or.inl (Finset.Subset.antisymm hls h))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσne.choose_spec)
      · obtain ⟨hτσ, hτ⟩ := Finset.mem_erase.1 hτ
        obtain ⟨h, h', -⟩ := h₂ τ hτ
        have hτU := h'.resolve_left hτσ
        exact ⟨h, hτU, (h₃ σ hσs τ hτ).resolve_right fun h => hσU (hU τ hτU σ hσ h)⟩
      · exact h₃ τ (Finset.mem_of_mem_erase hτ) τ' (Finset.mem_of_mem_erase hτ')
  · simp only [hσs, not_false_eq_true, true_and, false_and, or_false]
    constructor
    · rintro ⟨⟨hs, h₁, h₂, h₃⟩, h₀⟩
      refine ⟨hs, fun hne => ⟨(h₁ hne).1, ?_⟩, fun τ hτ => ?_, h₃⟩
      · rintro (h | h)
        · exact h₀ h.ge
        · exact (h₁ hne).2 h
      · exact ⟨(h₂ τ hτ).1, Or.inr (h₂ τ hτ).2.1, (h₂ τ hτ).2.2⟩
    · rintro ⟨hs, h₁, h₂, h₃⟩
      refine ⟨⟨hs, fun hne => ⟨(h₁ hne).1, fun h => (h₁ hne).2 (Or.inr h)⟩, fun τ hτ => ?_, h₃⟩,
        fun h => ?_⟩
      · obtain ⟨h, h', h''⟩ := h₂ τ hτ
        exact ⟨h, h'.resolve_left fun e => hσs (e ▸ hτ), h''⟩
      · obtain ⟨hK, hnU⟩ := h₁ (hσne.mono h)
        rcases h.eq_or_ssubset with h | h
        · exact hnU (Or.inl h.symm)
        · exact hnU (Or.inr (hmax _ hK h))

/-- Processing the faces of a list, no face before a larger one, turns `partialBarycentric K U` into
`partialBarycentric K` of the enlarged set of faces, if `U` and the list contain all faces above
those of the list. Each
step is a formal deformation if `K` is finite. -/
private theorem foldl_stellarSubdivision_aux (l : List (Finset ι)) :
    ∀ U : Set (Finset ι), (∀ σ ∈ U, ∀ τ ∈ K, σ ⊆ τ → τ ∈ U) → (∀ σ ∈ l, σ ∈ K ∧ σ ∉ U) →
      l.Pairwise (fun σ τ => ¬ σ ⊆ τ) → (∀ σ ∈ l, ∀ τ ∈ K, σ ⊂ τ → τ ∈ U ∨ τ ∈ l) →
      l.foldl (fun M σ => stellarSubdivision M (σ.image Sum.inl) (Sum.inr σ))
          (partialBarycentric K U) = partialBarycentric K (U ∪ {σ | σ ∈ l}) ∧
        ((partialBarycentric K U).faces.Finite → FormalDeformation (partialBarycentric K U)
          (partialBarycentric K (U ∪ {σ | σ ∈ l}))) := by
  induction l with
  | nil =>
    intro U _ _ _ _
    simpa using fun _ => FormalDeformation.refl (partialBarycentric K U)
  | cons σ l ih =>
    intro U hU hl hpair hall
    obtain ⟨hσ, hσU⟩ := hl σ List.mem_cons_self
    obtain ⟨hσl, hpair⟩ := List.pairwise_cons.1 hpair
    have hmax : ∀ τ ∈ K, σ ⊂ τ → τ ∈ U := fun τ hτ hστ => by
      refine (hall σ List.mem_cons_self τ hτ hστ).resolve_right fun h => ?_
      rcases List.mem_cons.1 h with rfl | h
      · exact hστ.false
      · exact hσl τ h hστ.subset
    have hset : insert σ U ∪ {τ | τ ∈ l} = U ∪ {τ | τ ∈ σ :: l} := by
      ext τ
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      tauto
    have hstep := stellarSubdivision_partialBarycentric hU hσ hσU hmax
    obtain ⟨h₁, h₂⟩ := ih (insert σ U) (by
        rintro ρ (rfl | hρ) τ hτ hρτ
        · rcases hρτ.eq_or_ssubset with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (hmax τ hτ h)
        · exact Or.inr (hU ρ hρ τ hτ hρτ))
      (fun τ hτ => ⟨(hl τ (List.mem_cons_of_mem _ hτ)).1, by
        rintro (rfl | h)
        · exact hσl τ hτ Finset.Subset.rfl
        · exact (hl τ (List.mem_cons_of_mem _ hτ)).2 h⟩) hpair
      (fun ρ hρ τ hτ hρτ => by
        rcases hall ρ (List.mem_cons_of_mem _ hρ) τ hτ hρτ with h | h
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h)
    rw [hset] at h₁ h₂
    refine ⟨by rw [List.foldl_cons, hstep, h₁], fun hfin => ?_⟩
    have hfd : FormalDeformation (partialBarycentric K U) (partialBarycentric K (insert σ U)) := by
      rw [← hstep]
      refine formalDeformation_stellarSubdivision hfin ?_ fun h =>
        hσU (singleton_inr_mem_partialBarycentric.1 h).2
      have hl : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).toLeft = σ := by ext; simp
      have hr : (σ.image (Sum.inl : ι → ι ⊕ Finset ι)).toRight = ∅ := by ext; simp
      rw [mem_partialBarycentric_iff hU, hl, hr]
      exact ⟨(K.isRelLowerSet_faces hσ).1.image _, fun _ => ⟨hσ, hσU⟩, by simp, by simp⟩
    exact hfd.trans (h₂ (hfd.finite_faces hfin))

/-- **The intermediate complexes.** Let `l` be a list of faces of `K` without repetitions in which
no face precedes a larger one and which contains, with a face, all larger faces. After the
stellar subdivisions at the faces in `l` the complex is `partialBarycentric K` of the set of these
faces. -/
theorem foldl_stellarSubdivision_eq_partialBarycentric (l : List (Finset ι))
    (hl : ∀ σ ∈ l, σ ∈ K) (hup : ∀ σ ∈ l, ∀ τ ∈ K, σ ⊂ τ → τ ∈ l)
    (hpair : l.Pairwise fun σ τ => ¬ σ ⊆ τ) :
    l.foldl (fun M σ => stellarSubdivision M (σ.image Sum.inl) (Sum.inr σ)) (K.map Sum.inl) =
      partialBarycentric K {σ | σ ∈ l} := by
  have h := (foldl_stellarSubdivision_aux (K := K) l ∅ (by simp) (fun σ hσ => ⟨hl σ hσ, id⟩) hpair
    fun σ hσ τ hτ hστ => Or.inr (hup σ hσ τ hτ hστ)).1
  rwa [partialBarycentric_empty, Set.empty_union] at h

/-- **The barycentric subdivision is an iterated stellar subdivision.** Let the list `l` contain
exactly the faces of `K`, each one once, and no face before a larger one. The successive stellar
subdivisions of `K` at the faces in `l`, with the new vertex `Sum.inr σ` at `σ`, give the
barycentric subdivision of `K`. -/
theorem foldl_stellarSubdivision_eq_map_barycentricSubdivision (l : List (Finset ι))
    (hl : ∀ σ, σ ∈ l ↔ σ ∈ K) (hpair : l.Pairwise fun σ τ => ¬ σ ⊆ τ) :
    l.foldl (fun M σ => stellarSubdivision M (σ.image Sum.inl) (Sum.inr σ)) (K.map Sum.inl) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map
        (fun σ => (Sum.inr σ.1 : ι ⊕ Finset ι)) := by
  rw [foldl_stellarSubdivision_eq_partialBarycentric l (fun σ => (hl σ).1)
    (fun _ _ τ hτ _ => (hl τ).2 hτ) hpair]
  exact partialBarycentric_of_forall_mem fun σ hσ => (hl σ).2 hσ

/-! ### Subdividing at vertices without new vertices -/

open Classical in
/-- The vertex introduced by the stellar subdivision at `σ` in the convention of the book: a new
vertex `Sum.inr σ`, but for a single vertex `σ = {x}` the vertex `x` itself. -/
noncomputable def stellarVertex (σ : Finset ι) : ι ⊕ Finset ι :=
  if h : ∃ x, σ = {x} then Sum.inl h.choose else Sum.inr σ

omit [DecidableEq ι] in
theorem stellarVertex_singleton (x : ι) : stellarVertex ({x} : Finset ι) = Sum.inl x := by
  have h : ∃ y, ({x} : Finset ι) = {y} := ⟨x, rfl⟩
  rw [stellarVertex, dite_eq_left h, ← Finset.singleton_injective h.choose_spec]

omit [DecidableEq ι] in
theorem stellarVertex_of_forall_ne {σ : Finset ι} (h : ∀ x, σ ≠ {x}) :
    stellarVertex σ = Sum.inr σ :=
  dite_eq_right fun ⟨x, hx⟩ => h x hx

omit [DecidableEq ι] in
theorem stellarVertex_injective : Function.Injective (stellarVertex (ι := ι)) := by
  intro σ τ h
  by_cases hσ : ∃ x, σ = {x} <;> by_cases hτ : ∃ y, τ = {y}
  · obtain ⟨x, rfl⟩ := hσ
    obtain ⟨y, rfl⟩ := hτ
    rw [stellarVertex_singleton, stellarVertex_singleton] at h
    rw [Sum.inl_injective h]
  · obtain ⟨x, rfl⟩ := hσ
    rw [stellarVertex_singleton, stellarVertex_of_forall_ne fun y hy => hτ ⟨y, hy⟩] at h
    exact (Sum.inl_ne_inr h).elim
  · obtain ⟨y, rfl⟩ := hτ
    rw [stellarVertex_singleton, stellarVertex_of_forall_ne fun y hy => hσ ⟨y, hy⟩] at h
    exact (Sum.inr_ne_inl h).elim
  · rw [stellarVertex_of_forall_ne fun y hy => hσ ⟨y, hy⟩,
      stellarVertex_of_forall_ne fun y hy => hτ ⟨y, hy⟩] at h
    exact Sum.inr_injective h

/-- Subdividing at a vertex `v` without a new vertex changes nothing. -/
theorem stellarSubdivision_singleton_self {κ : Type*} [DecidableEq κ]
    (M : PreAbstractSimplicialComplex κ) (v : κ) : stellarSubdivision M {v} v = M := by
  refine SetLike.ext fun τ => ?_
  rw [mem_stellarSubdivision_iff, Finset.singleton_subset_iff, Finset.singleton_subset_iff]
  by_cases hv : v ∈ τ
  · simp [hv, Finset.union_comm _ {v}]
  · simp [hv]

private theorem foldl_stellarVertex_aux (l : List (Finset ι)) :
    ∀ U : Set (Finset ι), (∀ σ ∈ U, ∀ τ ∈ K, σ ⊆ τ → τ ∈ U) → (∀ σ ∈ l, σ ∈ K ∧ σ ∉ U) →
      l.Pairwise (fun σ τ => ¬ σ ⊆ τ) → (∀ σ ∈ K, σ ∈ U ∨ σ ∈ l) →
      l.foldl (fun M σ => stellarSubdivision M (σ.image Sum.inl) (stellarVertex σ))
          ((partialBarycentric K U).map (Sum.elim Sum.inl stellarVertex)) =
        (partialBarycentric K (U ∪ {σ | σ ∈ l})).map (Sum.elim Sum.inl stellarVertex) := by
  induction l with
  | nil =>
    intro U _ _ _ _
    simp
  | cons σ l ih =>
    intro U hU hl hpair hall
    obtain ⟨hσ, hσU⟩ := hl σ List.mem_cons_self
    obtain ⟨hσl, hpair⟩ := List.pairwise_cons.1 hpair
    have hmax : ∀ τ ∈ K, σ ⊂ τ → τ ∈ U := fun τ hτ hστ => by
      refine (hall τ hτ).resolve_right fun h => ?_
      rcases List.mem_cons.1 h with rfl | h
      · exact hστ.false
      · exact hσl τ h hστ.subset
    have hset : insert σ U ∪ {τ | τ ∈ l} = U ∪ {τ | τ ∈ σ :: l} := by
      ext τ
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      tauto
    have hstep := stellarSubdivision_partialBarycentric hU hσ hσU hmax
    have h₁ := ih (insert σ U) (by
        rintro ρ (rfl | hρ) τ hτ hρτ
        · rcases hρτ.eq_or_ssubset with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (hmax τ hτ h)
        · exact Or.inr (hU ρ hρ τ hτ hρτ))
      (fun τ hτ => ⟨(hl τ (List.mem_cons_of_mem _ hτ)).1, by
        rintro (rfl | h)
        · exact hσl τ hτ Finset.Subset.rfl
        · exact (hl τ (List.mem_cons_of_mem _ hτ)).2 h⟩) hpair
      (fun τ hτ => by
        rcases hall τ hτ with h | h
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h)
    rw [hset] at h₁
    rw [List.foldl_cons, ← h₁]
    congr 1
    rw [← hstep]
    by_cases hx : ∃ x, σ = {x}
    · obtain ⟨x, rfl⟩ := hx
      have hxmem := singleton_inl_mem_partialBarycentric.2 ⟨hσ, hσU⟩
      have hnew : ({Sum.inr {x}} : Finset (ι ⊕ Finset ι)) ∉ partialBarycentric K U :=
        fun h => hσU (singleton_inr_mem_partialBarycentric.1 h).2
      rw [stellarVertex_singleton, Finset.image_singleton, stellarSubdivision_singleton_self,
        stellarSubdivision_singleton_eq_map hxmem hnew, map_map]
      refine map_congr fun y _ => ?_
      by_cases hy : y = Sum.inl x
      · subst hy
        simp [stellarVertex_singleton]
      · simp [Function.update_of_ne hy]
    · have hx' : ∀ x, σ ≠ {x} := fun x h => hx ⟨x, h⟩
      let S : Set (ι ⊕ Finset ι) :=
        {y | ({y} : Finset (ι ⊕ Finset ι)) ∈ partialBarycentric K U ∨ y = Sum.inr σ}
      have hSl : ∀ x, Sum.inl x ∈ S → ({x} : Finset ι) ∉ insert σ U := by
        rintro x (h | h) (h' | h')
        · exact hx' x h'.symm
        · exact (singleton_inl_mem_partialBarycentric.1 h).2 h'
        · exact Sum.inl_ne_inr h
        · exact Sum.inl_ne_inr h
      have hSr : ∀ τ, Sum.inr τ ∈ S → τ ∈ insert σ U := by
        rintro τ (h | h)
        · exact Or.inr (singleton_inr_mem_partialBarycentric.1 h).2
        · exact Or.inl (Sum.inr_injective h)
      have hinj : S.InjOn (Sum.elim Sum.inl stellarVertex) := by
        have hlr : ∀ x τ, Sum.inl x ∈ S → Sum.inr τ ∈ S → Sum.inl x ≠ stellarVertex τ := by
          intro x τ hxS hτ h
          rw [← stellarVertex_singleton] at h
          exact hSl x hxS (stellarVertex_injective h ▸ hSr τ hτ)
        rintro (x | τ) hy (x' | τ') hy' h
        · exact h
        · exact (hlr x τ' hy hy' h).elim
        · exact (hlr x' τ hy' hy h.symm).elim
        · exact congrArg Sum.inr (stellarVertex_injective h)
      have hmap := map_stellarSubdivision_of_injOn (K := partialBarycentric K U)
        (σ := σ.image Sum.inl) (v := Sum.inr σ) hinj (fun y hy => Or.inl hy) (fun y hy => by
          obtain ⟨x, hxσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
          refine Or.inl (singleton_inl_mem_partialBarycentric.2 ⟨singleton_mem_of_mem hσ hxσ,
            fun h => hσU (hU _ h σ hσ (Finset.singleton_subset_iff.2 hxσ))⟩)) (Or.inr rfl)
      rw [hmap, Finset.image_image]
      rfl

/-- **The barycentric subdivision is an iterated stellar subdivision, without new vertices at
vertices.** As in `foldl_stellarSubdivision_eq_map_barycentricSubdivision`, but the stellar
subdivision at a vertex `{x}` introduces no new vertex. The vertex of the barycentric subdivision
at the face `σ` is `stellarVertex σ`. -/
theorem foldl_stellarSubdivision_stellarVertex (l : List (Finset ι))
    (hl : ∀ σ, σ ∈ l ↔ σ ∈ K) (hpair : l.Pairwise fun σ τ => ¬ σ ⊆ τ) :
    l.foldl (fun M σ => stellarSubdivision M (σ.image Sum.inl) (stellarVertex σ))
        (K.map Sum.inl) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map
        (fun σ => stellarVertex σ.1) := by
  have h := foldl_stellarVertex_aux (K := K) l ∅ (by simp) (fun σ hσ => ⟨(hl σ).1 hσ, id⟩) hpair
    fun σ hσ => Or.inr ((hl σ).2 hσ)
  rw [partialBarycentric_empty, partialBarycentric_of_forall_mem
    fun σ hσ => Or.inr ((hl σ).2 hσ), map_map, map_map] at h
  exact h

/-! ### The simple homotopy type of the barycentric subdivision -/

omit [DecidableEq ι] in
/-- The faces of a finite complex can be listed so that no face comes before a larger one. -/
theorem exists_list_faces (hK : K.faces.Finite) :
    ∃ l : List (Finset ι), (∀ σ, σ ∈ l ↔ σ ∈ K) ∧ l.Pairwise fun σ τ => ¬ σ ⊆ τ := by
  let r : Finset ι → Finset ι → Prop := fun σ τ => τ.card ≤ σ.card
  have : Std.Total r := ⟨fun σ τ => le_total _ _⟩
  have : IsTrans (Finset ι) r := ⟨fun _ _ _ h h' => le_trans h' h⟩
  refine ⟨hK.toFinset.toList.insertionSort r, fun σ => ?_, ?_⟩
  · rw [List.mem_insertionSort, Finset.mem_toList, Set.Finite.mem_toFinset]
    exact mem_faces
  · have h₁ := List.pairwise_insertionSort r hK.toFinset.toList
    have h₂ : (hK.toFinset.toList.insertionSort r).Nodup :=
      (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
    exact (h₁.and h₂).imp fun h h' => h.2 (Finset.eq_of_subset_of_card_le h' h.1)

/-- **A finite complex and its barycentric subdivision have the same simple homotopy type.** -/
theorem sameSimpleHomotopyType_barycentricSubdivision (hK : K.faces.Finite) :
    SameSimpleHomotopyType K
      (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
  obtain ⟨l, hl, hpair⟩ := exists_list_faces hK
  have h := (foldl_stellarSubdivision_aux (K := K) l ∅ (by simp) (fun σ hσ => ⟨(hl σ).1 hσ, id⟩)
    hpair fun _ _ τ hτ _ => Or.inr ((hl τ).2 hτ)).2
  rw [partialBarycentric_empty,
    partialBarycentric_of_forall_mem fun σ hσ => Or.inr ((hl σ).2 hσ)] at h
  have h₁ := SameSimpleHomotopyType.map hK (Sum.inl_injective (α := ι) (β := Finset ι))
  refine (h₁.trans (.of_formalDeformation h₁.finite_right (h h₁.finite_right))).trans ?_
  exact (SameSimpleHomotopyType.map (finite_faces_barycentricSubdivision hK)
    fun σ τ h => Subtype.ext (Sum.inr_injective h)).symm

end TopComb
