module

public import TopComb.CohenMacaulay.Sphere
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.Shelling.PrefixReplacement
public import TopComb.Shelling.Reversal
public import TopComb.SqueezedComplexes.RelativeBalls
public import TopComb.SqueezedComplexes.SphereShelling

/-!
# Shellings of relative squeezed spheres

Let `D` be an initial set of tuples, and let `E ⊆ lowered D` be an initial set. The relative
squeezed sphere is the boundary of the complex with the facets `facet a`, `a ∈ D ∖ E`.

* `TopComb.Squeezed.blockOrder`: a total order of `D` in which `E` comes first.
* `TopComb.Squeezed.mem_ridges_sdiff_iff`: **the facets of the relative squeezed sphere** are the
  ridges `facet a ∖ {a i}` of the boundary of the complex of `E`, and the ridges of the boundary of
  the complex of `D` except the ridges `facet a ∖ {a i + 1}` with `a ∈ E`.
* `TopComb.Squeezed.isShellingOrder_relativeSphere`: **a shelling order of the relative squeezed
  sphere.** It arises from a shelling order of the boundary of the complex of `D` by replacement of
  an initial segment.
* `TopComb.Squeezed.isShellable_relativeSphere`: relative squeezed spheres are shellable.

## References

* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Section 3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Squeezed

variable {t : ℕ} {D E : Finset (Fin t → ℕ)} {r tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop}

/-! ### Total orders with an initial block -/

/-- The order in which the members of `E` come first, and the two blocks are ordered by `r`. -/
def blockOrder (E : Finset (Fin t → ℕ)) (r : (Fin t → ℕ) → (Fin t → ℕ) → Prop)
    (b a : Fin t → ℕ) : Prop :=
  (b ∈ E ∧ a ∉ E) ∨ (b ∈ E ∧ a ∈ E ∧ r b a) ∨ (b ∉ E ∧ a ∉ E ∧ r b a)

theorem blockOrder_of_iff {a b : Fin t → ℕ} (h : b ∈ E ↔ a ∈ E) : blockOrder E r b a ↔ r b a := by
  by_cases ha : a ∈ E <;> simp [blockOrder, h, ha]

/-- If `r` extends the order of the entries, then so does the order with the initial block `E`. -/
theorem IsLinearExtension.blockOrder (hr : IsLinearExtension D r)
    (hE : ∀ b ∈ E, ∀ a ∈ D, a ≤ b → a ∈ E) : IsLinearExtension D (blockOrder E r) where
  irrefl := fun a ha h => hr.irrefl a ha ((blockOrder_of_iff Iff.rfl).1 h)
  trans := fun a ha b hb c hc h h' => by
    by_cases h1 : a ∈ E <;> by_cases h2 : c ∈ E
    · have h3 : b ∈ E := by
        by_contra h3
        simp [Squeezed.blockOrder, h3, h2] at h'
      exact (blockOrder_of_iff (iff_of_true h1 h2)).2 (hr.trans a ha b hb c hc
        ((blockOrder_of_iff (iff_of_true h1 h3)).1 h)
          ((blockOrder_of_iff (iff_of_true h3 h2)).1 h'))
    · exact .inl ⟨h1, h2⟩
    · by_cases h3 : b ∈ E
      · simp [Squeezed.blockOrder, h1, h3] at h
      · simp [Squeezed.blockOrder, h3, h2] at h'
    · have h3 : b ∉ E := fun h3 => by simp [Squeezed.blockOrder, h1, h3] at h
      exact (blockOrder_of_iff (iff_of_false h1 h2)).2 (hr.trans a ha b hb c hc
        ((blockOrder_of_iff (iff_of_false h1 h3)).1 h)
        ((blockOrder_of_iff (iff_of_false h3 h2)).1 h'))
  total := fun a ha b hb hab => by
    by_cases h1 : a ∈ E <;> by_cases h2 : b ∈ E
    · exact (hr.total a ha b hb hab).imp (blockOrder_of_iff (iff_of_true h1 h2)).2
        (blockOrder_of_iff (iff_of_true h2 h1)).2
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact .inr (.inl ⟨h2, h1⟩)
    · exact (hr.total a ha b hb hab).imp (blockOrder_of_iff (iff_of_false h1 h2)).2
        (blockOrder_of_iff (iff_of_false h2 h1)).2
  of_lt := fun a ha b hb hab => by
    by_cases h2 : b ∈ E
    · exact (blockOrder_of_iff (iff_of_true (hE b h2 a ha hab.le) h2)).2 (hr.of_lt a ha b hb hab)
    · by_cases h1 : a ∈ E
      · exact .inl ⟨h1, h2⟩
      · exact (blockOrder_of_iff (iff_of_false h1 h2)).2 (hr.of_lt a ha b hb hab)

/-! ### The facets of the relative squeezed sphere -/

/-- The boundary ridges `facet a ∖ {a i}` of `E` and the boundary ridges `facet b ∖ {b j + 1}` of
`D ∖ E` whose neighbor belongs to `E` are the same sets. -/
theorem exists_ridge_iff (hD : IsInitialSet D) (hE : IsInitialSet E) (hED : E ⊆ lowered D)
    (ρ : Finset ℕ) :
    (∃ x ∈ boundaryRidges E, x.2.2 = false ∧ ridge x = ρ) ↔
      ∃ x ∈ boundaryRidges (D \ E), x.2.2 = true ∧ neighbor x ∈ E ∧ ridge x = ρ := by
  constructor
  · rintro ⟨⟨a, i, s⟩, hx, rfl, rfl⟩
    obtain ⟨ha, hR⟩ := mem_boundaryRidges_false.1 hx
    have hadm := hE.isAdmissible a ha
    obtain ⟨j, -, h1, h2⟩ := exists_pushLeft_pushRight hadm.isSpaced i
    have hRD : pushRight a i ∈ D := by
      have h3 := (hD.mem_lowered_iff hadm).1 (hED ha)
      rw [raiseFrom_zero] at h3
      exact hD.mem_of_le _ h3 _ (hadm.pushRight i) (pushRight_le a i)
    refine ⟨(pushRight a i, j, true), mem_boundaryRidges.2 ⟨mem_sdiff.2 ⟨hRD, hR⟩, fun h => ?_⟩,
      rfl, ?_, h2⟩
    · exact (mem_sdiff.1 h).2 (by rw [show neighbor (pushRight a i, j, true) = a from h1]; exact ha)
    · rw [show neighbor (pushRight a i, j, true) = a from h1]
      exact ha
  · rintro ⟨⟨a, i, s⟩, hx, rfl, hn, rfl⟩
    obtain ⟨ha, -⟩ := mem_boundaryRidges.1 hx
    obtain ⟨haD, haE⟩ := mem_sdiff.1 ha
    have hadm := hD.isAdmissible a haD
    obtain ⟨j, -, h1, h2⟩ := exists_pushRight_pushLeft hadm.isSpaced hadm.one_le i
    exact ⟨(pushLeft a i, j, false), mem_boundaryRidges_false.2 ⟨hn, by rwa [h1]⟩, rfl, h2⟩

/-- **The facets of the relative squeezed sphere.** -/
theorem mem_ridges_sdiff_iff (hD : IsInitialSet D) (hE : IsInitialSet E) (hED : E ⊆ lowered D)
    (ρ : Finset ℕ) :
    (∃ x ∈ boundaryRidges (D \ E), ridge x = ρ) ↔
      (∃ x ∈ boundaryRidges E, x.2.2 = false ∧ ridge x = ρ) ∨
        ∃ x ∈ boundaryRidges D, ¬ (x.1 ∈ E ∧ x.2.2 = true) ∧ ridge x = ρ := by
  rw [exists_ridge_iff hD hE hED]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ha, hn⟩ := mem_boundaryRidges.1 hx
    obtain ⟨haD, haE⟩ := mem_sdiff.1 ha
    by_cases h1 : neighbor x ∈ D
    · have h2 : neighbor x ∈ E := by
        by_contra h2
        exact hn (mem_sdiff.2 ⟨h1, h2⟩)
      refine .inl ⟨x, hx, ?_, h2, rfl⟩
      by_contra hs
      have h3 : neighbor x = pushRight x.1 x.2.1 := ite_eq_right hs
      exact haE (hE.mem_of_le _ h2 _ (hD.isAdmissible _ haD) (h3 ▸ le_pushRight _ _))
    · exact .inr ⟨x, mem_boundaryRidges.2 ⟨haD, h1⟩, fun h => haE h.1, rfl⟩
  · rintro (⟨x, hx, -, -, rfl⟩ | ⟨x, hx, hxE, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨haD, hn⟩ := mem_boundaryRidges.1 hx
      refine ⟨x, mem_boundaryRidges.2 ⟨mem_sdiff.2 ⟨haD, fun haE => hxE ⟨haE, ?_⟩⟩, fun h =>
        hn (mem_sdiff.1 h).1⟩, rfl⟩
      by_contra hs
      obtain ⟨a, i, s⟩ := x
      have hs' : s = false := Bool.eq_false_of_not_eq_true hs
      subst hs'
      have hadm := hD.isAdmissible a haD
      have h3 := (hD.mem_lowered_iff hadm).1 (hED haE)
      rw [raiseFrom_zero] at h3
      exact hn (hD.mem_of_le _ h3 _ (hadm.pushRight i) (pushRight_le a i))

/-- The boundary ridges `facet a ∖ {a i + 1}` of `D` with `a ∈ E` are the boundary ridges of `E` of
this kind. -/
theorem mem_boundaryRidges_true_iff (hD : IsInitialSet D) (hE : IsInitialSet E) (hED : E ⊆ D)
    {x : (Fin t → ℕ) × Fin t × Bool} :
    (x ∈ boundaryRidges D ∧ x.1 ∈ E ∧ x.2.2 = true) ↔ x ∈ boundaryRidges E ∧ x.2.2 = true := by
  obtain ⟨a, i, s⟩ := x
  simp only
  constructor
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨hE.mem_boundaryRidges_true.2 ⟨h2, (hD.mem_boundaryRidges_true.1 h1).2⟩, rfl⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨h2, h3⟩ := hE.mem_boundaryRidges_true.1 h1
    exact ⟨hD.mem_boundaryRidges_true.2 ⟨hED h2, h3⟩, h2, rfl⟩

/-! ### The shelling -/

theorem isInitialSet_empty : IsInitialSet (∅ : Finset (Fin t → ℕ)) :=
  ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

/-- Squeezed spheres are combinatorial spheres. -/
theorem IsInitialSet.isCombinatorialSphere (hD : IsInitialSet D) (ht : 1 ≤ t) (hne : D.Nonempty) :
    ((ofFacetFinset (D.image facet)).pseudomanifoldBoundary
      (2 * t - 1)).IsCombinatorialSphere (2 * t - 2) := by
  have h := isCombinatorialSphere_boundary hD isInitialSet_empty (empty_subset _) ht hne
  rwa [sdiff_empty] at h

/-- Combinatorial spheres have connected links. -/
theorem hasConnectedLinks_of_isCombinatorialSphere {K : PreAbstractSimplicialComplex ℕ} {d : ℕ}
    (h : K.IsCombinatorialSphere d) : ComplexClasses.HasConnectedLinks K :=
  ((isHomotopyCohenMacaulay_of_isCombinatorialSphere h).isCohenMacaulay (R := ℤ)).hasConnectedLinks

/-- The facets that are removed from the squeezed sphere of `D` are not facets of the relative
squeezed sphere. -/
private theorem ridge_ne (hD : IsInitialSet D) (hE : IsInitialSet E) (hED : E ⊆ lowered D)
    {x y : (Fin t → ℕ) × Fin t × Bool} (hy : y ∈ boundaryRidges E) (hys : y.2.2 = false)
    (hx : x ∈ boundaryRidges D) : ridge y ≠ ridge x := by
  intro h
  obtain ⟨hyE, -⟩ := mem_boundaryRidges.1 hy
  obtain ⟨hxD, hxn⟩ := mem_boundaryRidges.1 hx
  have hadm := hE.isAdmissible _ hyE
  have hxs := (hD.isAdmissible _ hxD).isSpaced
  have h1 : neighbor y = pushRight y.1 y.2.1 := ite_eq_right (by rw [hys]; exact Bool.false_ne_true)
  have h2 : neighbor y ∈ D := by
    have h3 := (hD.mem_lowered_iff hadm).1 (hED hyE)
    rw [raiseFrom_zero] at h3
    rw [h1]
    exact hD.mem_of_le _ h3 _ (hadm.pushRight _) (pushRight_le _ _)
  have h3 : y.1 = x.1 := (eq_or_eq_neighbor hxs hadm.isSpaced
    (h.symm.subset.trans (ridge_subset y))).resolve_right fun e =>
      hxn (e ▸ lowered_subset D (hED hyE))
  have h4 : neighbor y = x.1 := (eq_or_eq_neighbor hxs (hD.isAdmissible _ h2).isSpaced
    (h.symm.subset.trans (ridge_subset_neighbor hadm))).resolve_right fun e => hxn (e ▸ h2)
  exact neighbor_ne hadm (h4.trans h3.symm)

private theorem range_append {α : Type*} {m n : ℕ} (e : Fin m → α) (f : Fin n → α) :
    Set.range (Fin.append e f) = Set.range e ∪ Set.range f := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact .inl ⟨i, rfl⟩
    · rw [Fin.append_right]
      exact .inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd n i, Fin.append_left e f i⟩
    · exact ⟨Fin.natAdd m i, Fin.append_right e f i⟩

private theorem append_increasing {α : Type*} {m n : ℕ} {e : Fin m → α} {f : Fin n → α}
    {s : α → α → Prop} (he : ∀ i j, i < j → s (e i) (e j)) (hf : ∀ i j, i < j → s (f i) (f j))
    (hef : ∀ i j, s (e i) (f j)) : ∀ i j, i < j → s (Fin.append e f i) (Fin.append e f j) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, Fin.append_left]
    exact fun h => he i j h
  · rw [Fin.append_left, Fin.append_right]
    exact fun _ => hef i j
  · intro h
    have := Fin.lt_def.1 h
    rw [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · rw [Fin.append_right, Fin.append_right]
    refine fun h => hf i j (Fin.lt_def.2 ?_)
    have := Fin.lt_def.1 h
    rw [Fin.val_natAdd, Fin.val_natAdd] at this
    omega

private theorem ofFacets_congr {m n : ℕ} {F : Fin m → Finset ℕ} {G : Fin n → Finset ℕ}
    (h : Set.range F = Set.range G) : ofFacets F = ofFacets G := by
  refine SetLike.ext fun τ => ?_
  rw [mem_ofFacets_iff, mem_ofFacets_iff]
  refine and_congr_right fun _ => ?_
  rw [← Set.exists_range_iff (p := fun φ => τ ⊆ φ), h, Set.exists_range_iff]

/-- **A shelling order of the relative squeezed sphere.** The facets are listed as follows: first
the ridges `facet a ∖ {a i}` of the boundary for `E`, in the reverse of the order `ridgeLT r`, and
then the ridges of the boundary for `D`, except the ridges `facet a ∖ {a i + 1}` with `a ∈ E`, in
the order `ridgeLT (blockOrder E r')`. -/
theorem isShellingOrder_relativeSphere {r r' : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
    (hD : IsInitialSet D) (hE : IsInitialSet E) (hED : E ⊆ lowered D) (ht : 1 ≤ t)
    (hne : E.Nonempty) (hr : IsLinearExtension E r) (hr' : IsLinearExtension D r') {k n : ℕ}
    {g : Fin k → (Fin t → ℕ) × Fin t × Bool} {e : Fin n → (Fin t → ℕ) × Fin t × Bool}
    (hg : Set.range g = {x | x ∈ boundaryRidges E ∧ x.2.2 = false})
    (hg' : ∀ i j, i < j → ridgeLT r (g i) (g j))
    (he : Set.range e = {x | x ∈ boundaryRidges D ∧ ¬ (x.1 ∈ E ∧ x.2.2 = true)})
    (he' : ∀ i j, i < j → ridgeLT (blockOrder E r') (e i) (e j)) :
    IsShellingOrder (2 * t - 2) (Fin.append (fun i => ridge (g i.rev)) fun j => ridge (e j)) ∧
      ofFacets (Fin.append (fun i => ridge (g i.rev)) fun j => ridge (e j)) =
        (ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary (2 * t - 1) := by
  have hED' : E ⊆ D := hED.trans (lowered_subset D)
  have hneD : D.Nonempty := hne.mono hED'
  have hblock := hr'.blockOrder (E := E) fun b hb a ha hle =>
    hE.mem_of_le b hb a (hD.isAdmissible a ha) hle
  -- the initial segment of the order of the facets of the squeezed sphere of `D`
  obtain ⟨e₁, he₁, he₁'⟩ := Shelling.exists_enumeration
    ((boundaryRidges D).filter fun x => x.1 ∈ E ∧ x.2.2 = true) (ridgeLT (blockOrder E r'))
    (isStrictTotalOrder_ridgeLT_subset hblock (filter_subset _ _))
  obtain ⟨g₁, hg₁, hg₁'⟩ := Shelling.exists_enumeration
    ((boundaryRidges E).filter fun x => x.2.2 = true) (ridgeLT r)
    (isStrictTotalOrder_ridgeLT_subset hr (filter_subset _ _))
  have he₁m : ∀ i, e₁ i ∈ boundaryRidges D ∧ (e₁ i).1 ∈ E ∧ (e₁ i).2.2 = true := fun i =>
    mem_filter.1 (mem_coe.1 (he₁ ▸ Set.mem_range_self i))
  have hg₁m : ∀ i, g₁ i ∈ boundaryRidges E ∧ (g₁ i).2.2 = true := fun i =>
    mem_filter.1 (mem_coe.1 (hg₁ ▸ Set.mem_range_self i))
  have hem : ∀ i, e i ∈ boundaryRidges D ∧ ¬ ((e i).1 ∈ E ∧ (e i).2.2 = true) := fun i =>
    he.subset (Set.mem_range_self i)
  have hgm : ∀ i, g i ∈ boundaryRidges E ∧ (g i).2.2 = false := fun i =>
    hg.subset (Set.mem_range_self i)
  -- the two squeezed spheres
  have hFr : Set.range (Fin.append e₁ e) = (boundaryRidges D : Set _) := by
    rw [range_append, he₁, he]
    ext x
    simp only [coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_coe]
    tauto
  have hGr : Set.range (Fin.append g₁ g) = (boundaryRidges E : Set _) := by
    rw [range_append, hg₁, hg]
    ext x
    simp only [coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_coe]
    cases x.2.2 <;> simp
  have hF := (hD.isShellingOrder_ridge hblock hFr (append_increasing he₁' he' fun i j => by
    obtain ⟨h1, h2, h3⟩ := he₁m i
    obtain ⟨h4, h5⟩ := hem j
    cases hs : (e j).2.2 with
    | false => exact ridgeLT_true_false hs h3
    | true => exact (ridgeLT_true_true hs h3).2 (.inl (.inl ⟨h2, fun h => h5 ⟨h, hs⟩⟩)))).1
  have hG := (hE.isShellingOrder_ridge hr hGr (append_increasing hg₁' hg' fun i j =>
    ridgeLT_true_false (hgm j).2 (hg₁m i).2)).1
  have hSD := hD.isCombinatorialSphere ht hneD
  have hSE := hE.isCombinatorialSphere ht hne
  rw [hD.boundary_eq_ofFacets ht hFr] at hSD
  rw [hE.boundary_eq_ofFacets ht hGr] at hSE
  have hS := isCombinatorialSphere_boundary hD hE hED ht hneD
  -- the boundary of the two parts
  have hG2 := Shelling.IsShellingOrder.comp_natAdd_rev hG
    (FaceNumbers.isEulerianSphere_of_isCombinatorialSphere hSE)
  have hbd := Shelling.pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold
    (isShellingOrder_iff.1 hG).1 hG.injective hSE.isClosedWeakPseudomanifold
  have hFn : (fun j => ridge (Fin.append e₁ e j)) ∘ Fin.natAdd _ = fun j => ridge (e j) :=
    funext fun j => congrArg ridge (Fin.append_right e₁ e j)
  have hFm : (fun j => ridge (Fin.append e₁ e j)) ∘ Fin.castAdd n = fun j => ridge (e₁ j) :=
    funext fun j => congrArg ridge (Fin.append_left e₁ e j)
  have hGn : (fun j => ridge (Fin.append g₁ g j)) ∘ Fin.natAdd _ = fun j => ridge (g j) :=
    funext fun j => congrArg ridge (Fin.append_right g₁ g j)
  have hGm : (fun j => ridge (Fin.append g₁ g j)) ∘ Fin.castAdd k = fun j => ridge (g₁ j) :=
    funext fun j => congrArg ridge (Fin.append_left g₁ g j)
  have hGr' : (fun j => ridge (Fin.append g₁ g j)) ∘ Fin.natAdd _ ∘ Fin.rev =
      fun j => ridge (g j.rev) :=
    funext fun j => congrArg ridge (Fin.append_right g₁ g j.rev)
  rw [hGr'] at hG2
  rw [hGn, hGm] at hbd
  have hbd' : (ofFacets fun i => ridge (g i.rev)).pseudomanifoldBoundary (2 * t - 2) =
      (ofFacets ((fun j => ridge (Fin.append e₁ e j)) ∘ Fin.castAdd n)).pseudomanifoldBoundary
        (2 * t - 2) := by
    rw [hFm, ofFacets_congr (F := fun i => ridge (g i.rev)) (G := fun i => ridge (g i)) (by
      ext ρ
      exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩⟩), hbd]
    congr 1
    refine ofFacets_congr (Set.ext fun ρ => ?_)
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : g₁ i ∈ Set.range e₁ := he₁ ▸ mem_coe.2 (mem_filter.2
        ((mem_boundaryRidges_true_iff hD hE hED').2 (hg₁m i)))
      exact ⟨j, congrArg ridge hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : e₁ i ∈ Set.range g₁ := hg₁ ▸ mem_coe.2 (mem_filter.2
        ((mem_boundaryRidges_true_iff hD hE hED').1 (he₁m i)))
      exact ⟨j, congrArg ridge hj⟩
  -- the facets of the relative squeezed sphere
  have hK : ofFacets (Fin.append (fun i => ridge (g i.rev)) fun j => ridge (e j)) =
      (ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary (2 * t - 1) := by
    rw [pseudomanifoldBoundary_complex hD.mem_of_mem_sdiff ht]
    refine (Shelling.ofFacetFinset_eq_ofFacets ?_).symm
    ext ρ
    rw [range_append, coe_image, Set.mem_image]
    refine Iff.trans ?_ (mem_ridges_sdiff_iff hD hE hED ρ).symm
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (hgm _).1, (hgm _).2, rfl⟩
    · rintro ⟨x, h1, h2, rfl⟩
      obtain ⟨i, rfl⟩ := hg.superset ⟨h1, h2⟩
      exact ⟨i.rev, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (hem _).1, (hem _).2, rfl⟩
    · rintro ⟨x, h1, h2, rfl⟩
      obtain ⟨i, rfl⟩ := he.superset ⟨h1, h2⟩
      exact ⟨i, rfl⟩
  refine ⟨?_, hK⟩
  rw [← hK] at hS
  rw [← hFn] at hS ⊢
  refine Shelling.IsShellingOrder.replace_prefix hF hG2 ?_
    (isClosedWeakPseudomanifold_iff.1 hSD.isClosedWeakPseudomanifold).1
    (hasConnectedLinks_of_isCombinatorialSphere hSD)
    (isClosedWeakPseudomanifold_iff.1 hS.isClosedWeakPseudomanifold).1
    (hasConnectedLinks_of_isCombinatorialSphere hS) (fun i j => ?_) hbd'
  · -- the least tuple belongs to `E`
    obtain ⟨b, hb⟩ := hne
    have hadm : IsAdmissible fun i : Fin t => 2 * (i : ℕ) + 1 :=
      ⟨fun i j hij => by have := Fin.lt_def.1 hij; omega, fun i => by omega⟩
    have h1 : (fun i : Fin t => 2 * (i : ℕ) + 1) ∈ E :=
      hE.mem_of_le b hb _ hadm fun i => (hE.isAdmissible b hb).two_mul_lt i
    exact card_pos.2 ⟨(_, ⟨0, ht⟩, true), mem_filter.2
      ⟨hD.mem_boundaryRidges_true.2 ⟨hED' h1, rfl⟩, h1, rfl⟩⟩
  · rw [show ridge (Fin.append e₁ e (Fin.natAdd _ j)) = ridge (e j) from
      congrArg ridge (Fin.append_right e₁ e j)]
    exact ridge_ne hD hE hED (hgm _).1 (hgm _).2 (hem j).1

/-- **Relative squeezed spheres are shellable.** -/
theorem isShellable_relativeSphere (hD : IsInitialSet D) (hE : IsInitialSet E)
    (hED : E ⊆ lowered D) (ht : 1 ≤ t) :
    ((ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary (2 * t - 1)).IsShellable
      (2 * t - 2) := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · rw [sdiff_empty]
    exact hD.isShellable_boundary ht
  have hED' : E ⊆ D := hED.trans (lowered_subset D)
  have hr := isLinearExtension_revLex (t := t)
  obtain ⟨g, hg, hg'⟩ := Shelling.exists_enumeration
    ((boundaryRidges E).filter fun x => x.2.2 = false) (ridgeLT RevLex)
    (isStrictTotalOrder_ridgeLT_subset (hr E) (filter_subset _ _))
  obtain ⟨e, he, he'⟩ := Shelling.exists_enumeration
    ((boundaryRidges D).filter fun x => ¬ (x.1 ∈ E ∧ x.2.2 = true)) (ridgeLT (blockOrder E RevLex))
    (isStrictTotalOrder_ridgeLT_subset ((hr D).blockOrder fun b hb a ha hle =>
      hE.mem_of_le b hb a (hD.isAdmissible a ha) hle) (filter_subset _ _))
  obtain ⟨h1, h2⟩ := isShellingOrder_relativeSphere hD hE hED ht hne (hr E) (hr D)
    (by rw [hg, coe_filter]) hg' (by rw [he, coe_filter]) he'
  exact isShellable_iff.2 ⟨_, _, h1, h2.symm⟩

end TopComb.Squeezed
