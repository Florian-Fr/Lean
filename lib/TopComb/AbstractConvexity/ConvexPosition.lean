module

public import TopComb.AbstractConvexity.Halfspace

/-!
# Points in convex position and comatchings

A set of points of a convexity space is in *convex position* if no point lies in the hull of the
other points. A *comatching* of size `m` in a family `𝓕` of sets consists of points `p 1, …, p m`
and members `A 1, …, A m` of `𝓕` such that `p i ∈ A j` holds if and only if `i ≠ j`.

* `TopComb.AbstractConvexity.convexPosition_iff_forall_exists`: a finite set is in convex position
  if and only if it is shattered by the convex sets.
* `TopComb.AbstractConvexity.vcDimLE_iff_forall_convexPosition`: the convex sets have VC dimension
  at most `d` if and only if finite sets in convex position have at most `d` points.
* `TopComb.AbstractConvexity.hasComatching_sets_iff`: there is a comatching of `m` convex sets if
  and only if there are `m` points in convex position.
* `TopComb.AbstractConvexity.IsGenerating.hasComatching_iff`: a generating family has the same
  comatchings, up to the choice of the sets, as the family of all convex sets.
* `TopComb.AbstractConvexity.exists_subfamily_comatching`: a minimal subfamily with the same
  intersection as a given finite family of sets belongs to a comatching.

## References

* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
* R. E. Jamison, *Partition numbers for trees and ordered sets*, Pacific J. Math. 96 (1981),
  115–140.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable {X : Type*} {C : Convex.ClosureSpace X} {𝓕 𝓖 : Set (Set X)} {d m n : ℕ}

/-! ### Convex position -/

variable (C) in
/-- A set of points is in *convex position* if no point lies in the hull of the other points. -/
def ConvexPosition (S : Set X) : Prop := ∀ y ∈ S, y ∉ C.hull (S \ {y})

/-- Subsets of a set in convex position are in convex position. -/
theorem ConvexPosition.mono {S T : Set X} (hT : ConvexPosition C T) (hST : S ⊆ T) :
    ConvexPosition C S := fun y hy h =>
  hT y (hST hy) (C.hull_mono (Set.sdiff_subset_sdiff_left hST) h)

/-- **A finite set is in convex position if and only if it is shattered by the convex sets**, that
is, if every subset is the trace of a convex set. -/
theorem convexPosition_iff_forall_exists {T : Finset X} :
    ConvexPosition C (T : Set X) ↔ ∀ S ⊆ T, ∃ γ ∈ C.sets, ∀ x ∈ T, x ∈ γ ↔ x ∈ S := by
  classical
  constructor
  · refine fun hT S hS => ⟨C.hull S, C.hull_mem _, fun x hx => ⟨fun h => ?_, fun h =>
      C.subset_hull _ h⟩⟩
    by_contra hxS
    have h1 : (S : Set X) ⊆ (T : Set X) \ {x} := fun y hy => ⟨hS hy, by
      rintro rfl
      exact hxS hy⟩
    exact hT x hx (C.hull_mono h1 h)
  · intro h y hy hyT
    obtain ⟨γ, hγ, hx⟩ := h (T.erase y) (erase_subset _ _)
    refine notMem_erase y T ((hx y hy).1 (C.hull_min (fun x hxT => ?_) hγ hyT))
    exact (hx x hxT.1).2 (mem_erase.2 ⟨hxT.2, hxT.1⟩)

/-- **The VC dimension of the convex sets is the maximal number of points in convex position**: it
is at most `d` if and only if finite sets in convex position have at most `d` points. This is the
equivalence of (1) and (2) in Theorem 3.4 of arXiv:2607.29403. -/
theorem vcDimLE_iff_forall_convexPosition :
    VCDimLE C.sets d ↔ ∀ T : Finset X, ConvexPosition C (T : Set X) → #T ≤ d := by
  constructor
  · intro h T hT
    by_contra! hlt
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨S, hS, h'⟩ := h T' hc
    obtain ⟨γ, hγ, hx⟩ := convexPosition_iff_forall_exists.1 (hT.mono (coe_subset.2 hT')) S hS
    exact h' γ hγ hx
  · intro h T hT
    by_contra! hcon
    have := h T (convexPosition_iff_forall_exists.2 fun S hS => by
      obtain ⟨γ, hγ, hx⟩ := hcon S hS
      exact ⟨γ, hγ, hx⟩)
    omega

/-- If the convex sets have VC dimension at most `d`, then among more than `d` points of a finite
set one lies in the hull of the others. -/
theorem VCDimLE.exists_mem_hull_diff (h : VCDimLE C.sets d) {T : Finset X} (hT : d < #T) :
    ∃ y ∈ T, y ∈ C.hull ((T : Set X) \ {y}) := by
  by_contra! hcon
  exact absurd (vcDimLE_iff_forall_convexPosition.1 h T fun y hy => hcon y hy) (not_le.2 hT)

/-- In a nonempty convexity space the VC dimension of the convex sets is at least one. -/
theorem VCDimLE.pos [Nonempty X] (h : VCDimLE C.sets d) : 0 < d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := vcDimLE_iff_forall_convexPosition.1 h {x} fun y hy => by
    simp [mem_singleton.1 hy]
  exact Nat.succ_le_iff.1 (by simpa using this)

/-! ### Comatchings -/

/-- The family `𝓕` contains a *comatching* of size `m`: there are points `p i` and members `A i` of
`𝓕` such that `p i ∈ A j` holds if and only if `i ≠ j`. The points and the sets are then pairwise
different. -/
def HasComatching (𝓕 : Set (Set X)) (m : ℕ) : Prop :=
  ∃ (p : Fin m → X) (A : Fin m → Set X), (∀ i, A i ∈ 𝓕) ∧ ∀ i j, p i ∈ A j ↔ i ≠ j

/-- The family `𝓕` contains a *comatching with intersection* of size `m`: a comatching whose sets
have a common point. -/
def HasComatchingWithInter (𝓕 : Set (Set X)) (m : ℕ) : Prop :=
  ∃ (p : Fin m → X) (A : Fin m → Set X), (∀ i, A i ∈ 𝓕) ∧ (∀ i j, p i ∈ A j ↔ i ≠ j) ∧
    (⋂ i, A i).Nonempty

/-- A comatching with intersection is a comatching. -/
theorem HasComatchingWithInter.hasComatching (h : HasComatchingWithInter 𝓕 m) :
    HasComatching 𝓕 m := by
  obtain ⟨p, A, hA, hp, -⟩ := h
  exact ⟨p, A, hA, hp⟩

/-- A comatching contains comatchings of all smaller sizes. -/
theorem HasComatching.anti (h : HasComatching 𝓕 n) (hmn : m ≤ n) : HasComatching 𝓕 m := by
  obtain ⟨p, A, hA, hp⟩ := h
  exact ⟨p ∘ Fin.castLE hmn, A ∘ Fin.castLE hmn, fun i => hA _, fun i j =>
    (hp _ _).trans (Fin.castLE_injective hmn).ne_iff⟩

/-- A comatching with intersection contains comatchings with intersection of all smaller sizes. -/
theorem HasComatchingWithInter.anti (h : HasComatchingWithInter 𝓕 n) (hmn : m ≤ n) :
    HasComatchingWithInter 𝓕 m := by
  obtain ⟨p, A, hA, hp, z, hz⟩ := h
  exact ⟨p ∘ Fin.castLE hmn, A ∘ Fin.castLE hmn, fun i => hA _, fun i j =>
    (hp _ _).trans (Fin.castLE_injective hmn).ne_iff, z,
    Set.mem_iInter.2 fun i => Set.mem_iInter.1 hz _⟩

/-- Without one of its sets, a comatching has an intersection: the point that belongs to the set. -/
theorem HasComatching.hasComatchingWithInter (h : HasComatching 𝓕 (m + 1)) :
    HasComatchingWithInter 𝓕 m := by
  obtain ⟨p, A, hA, hp⟩ := h
  exact ⟨p ∘ Fin.castSucc, A ∘ Fin.castSucc, fun i => hA _, fun i j =>
    (hp _ _).trans (Fin.castSucc_injective m).ne_iff, p (Fin.last m),
    Set.mem_iInter.2 fun i => (hp _ _).2 (Fin.castSucc_lt_last i).ne'⟩

/-- **Comatchings and convex position**: there is a comatching of `m` convex sets if and only if
there are `m` points in convex position. This is the equivalence of (2) and (3) in Theorem 3.4 of
arXiv:2607.29403. -/
theorem hasComatching_sets_iff :
    HasComatching C.sets m ↔ ∃ T : Finset X, #T = m ∧ ConvexPosition C (T : Set X) := by
  classical
  constructor
  · rintro ⟨p, A, hA, hp⟩
    have hinj : Function.Injective p := fun i j hij => by
      by_contra hne
      exact (hp j j).1 (hij ▸ (hp i j).2 hne) rfl
    refine ⟨univ.map ⟨p, hinj⟩, by simp, fun y hy h => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_map.1 hy
    refine (hp j j).1 (C.hull_min ?_ (hA j) h) rfl
    rintro _ ⟨hx, hxj⟩
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact (hp i j).2 fun hij => hxj (by simp [hij])
  · rintro ⟨T, rfl, hT⟩
    refine ⟨fun i => T.equivFin.symm i, fun i => C.hull ((T : Set X) \ {↑(T.equivFin.symm i)}),
      fun i => C.hull_mem _, fun i j => ⟨?_, fun hij => C.subset_hull _ ⟨Subtype.prop _, ?_⟩⟩⟩
    · rintro h rfl
      exact hT _ (Subtype.prop _) h
    · simpa [Subtype.coe_inj] using hij

/-! ### Generating families -/

variable (C) in
/-- A family `𝓖` of convex sets is *generating* if every convex set is an intersection of members of
`𝓖`. -/
structure IsGenerating (𝓖 : Set (Set X)) : Prop where
  /-- The members are convex. -/
  subset_sets : 𝓖 ⊆ C.sets
  /-- Every convex set is an intersection of members. -/
  exists_sInter_eq : ∀ S ∈ C.sets, ∃ D ⊆ 𝓖, ⋂₀ D = S

variable (C) in
/-- The family of all convex sets is generating. -/
theorem isGenerating_sets : IsGenerating C C.sets where
  subset_sets := subset_rfl
  exists_sInter_eq S hS := ⟨{S}, Set.singleton_subset_iff.2 hS, Set.sInter_singleton S⟩

/-- **A generating family has the same comatching number as the family of all convex sets**
(Observation 3.3 of arXiv:2607.29403). -/
theorem IsGenerating.hasComatching_iff (h : IsGenerating C 𝓖) :
    HasComatching 𝓖 m ↔ HasComatching C.sets m := by
  refine ⟨fun ⟨p, A, hA, hp⟩ => ⟨p, A, fun i => h.subset_sets (hA i), hp⟩, ?_⟩
  rintro ⟨p, A, hA, hp⟩
  have key (i : Fin m) : ∃ G ∈ 𝓖, A i ⊆ G ∧ p i ∉ G := by
    obtain ⟨D, hD, hDA⟩ := h.exists_sInter_eq _ (hA i)
    have hi : p i ∉ ⋂₀ D := by simp [hDA, hp]
    simp only [Set.mem_sInter, not_forall] at hi
    obtain ⟨G, hG, hiG⟩ := hi
    exact ⟨G, hD hG, hDA ▸ Set.sInter_subset_of_mem hG, hiG⟩
  choose G hG hAG hpG using key
  refine ⟨p, G, hG, fun i j => ⟨?_, fun hij => hAG j ((hp i j).2 hij)⟩⟩
  rintro hi rfl
  exact hpG i hi

/-! ### Minimal subfamilies -/

/-- **A minimal subfamily with a given intersection belongs to a comatching.** Every finite family
`F` of sets has a subfamily `G` with the same intersection whose members belong to a comatching of
size `#G`. -/
theorem exists_subfamily_comatching (F : Finset (Set X)) :
    ∃ G ⊆ F, ⋂₀ (G : Set (Set X)) = ⋂₀ (F : Set (Set X)) ∧
      ∃ (p : Fin #G → X) (A : Fin #G → Set X), (∀ i, A i ∈ G) ∧ (∀ i j, p i ∈ A j ↔ i ≠ j) ∧
        ⋂ i, A i = ⋂₀ (F : Set (Set X)) := by
  classical
  obtain ⟨G, hG, hmin⟩ := exists_min_image
    (F.powerset.filter fun G : Finset (Set X) =>
      ⋂₀ (G : Set (Set X)) = ⋂₀ (F : Set (Set X))) card
    ⟨F, mem_filter.2 ⟨mem_powerset_self F, rfl⟩⟩
  obtain ⟨hGF, hGe⟩ := mem_filter.1 hG
  rw [mem_powerset] at hGF
  -- a point that belongs to all members but `A`
  have key (A : G) : ∃ x, x ∉ (A : Set X) ∧ ∀ B ∈ G, B ≠ A → x ∈ B := by
    by_contra! hcon
    refine absurd (hmin (G.erase A) (mem_filter.2 ⟨mem_powerset.2
      ((erase_subset _ _).trans hGF), hGe ▸ ?_⟩)) (not_le.2 (card_erase_lt_of_mem A.2))
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.sInter_mono (coe_subset.2 (erase_subset _ _)))
    have h1 (B) (hB : B ∈ G) (hBA : B ≠ A) : x ∈ B := hx B (mem_coe.2 (mem_erase.2 ⟨hBA, hB⟩))
    intro B hB
    by_cases hBA : B = A
    · subst hBA
      by_contra hxB
      obtain ⟨B', hB', hne, hx'⟩ := hcon x hxB
      exact hx' (h1 B' hB' hne)
    · exact h1 B hB hBA
  choose x hx hx' using key
  refine ⟨G, hGF, hGe, fun i => x (G.equivFin.symm i), fun i => G.equivFin.symm i,
    fun i => Subtype.prop _, fun i j => ⟨?_, fun hij => hx' _ _ (Subtype.prop _) ?_⟩, ?_⟩
  · rintro h rfl
    exact hx _ h
  · simpa [Subtype.coe_inj] using hij.symm
  · rw [← hGe]
    ext y
    simp only [Set.mem_iInter, Set.mem_sInter, mem_coe]
    refine ⟨fun h B hB => ?_, fun h i => h _ (Subtype.prop _)⟩
    simpa using h (G.equivFin ⟨B, hB⟩)

end TopComb.AbstractConvexity
