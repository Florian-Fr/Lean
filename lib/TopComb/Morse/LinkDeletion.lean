module

public import TopComb.Morse.Patchwork
public import TopComb.Morse.Simplicial
public import TopComb.Morse.Wedge
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone

/-!
# Acyclic matchings from the link and the deletion of a vertex

Let `K` be a simplicial complex and `x` a vertex. The faces of `K` that contain `x` are the sets
`σ ∪ {x}`, where `σ` is empty or a face of the link of `x`, and the other faces form the deletion of
`x`. So acyclic matchings on the link and on the deletion give one on `K`; if the link has a
critical vertex `w`, the pair of `{x}` and `{x, w}` can be added.

* `PosetMatching.exists_isAcyclic_union`: the union of two acyclic matchings, one inside a lower set
  and one outside.
* `HasSphereMatching K d β`: there is an acyclic matching on the faces of `K` with one critical
  vertex and `β` other critical faces, all of dimension `d`. Then the realization of `K` is a wedge
  of `β` spheres of dimension `d` (`HasSphereMatching.nonempty_homotopyEquiv_sphereBouquet`); for
  `β = 0` it is contractible, and for `β = 1` it is a sphere
  (`HasSphereMatching.nonempty_homotopyEquiv_sphere`).
* `HasSphereMatching.of_link_deletion`: if the link of `x` has a matching with `β` critical faces of
  dimension `d` and the deletion one with `γ` critical faces of dimension `d + 1`, then `K` has a
  matching with `β + γ` critical faces of dimension `d + 1`.
* `HasSphereMatching.of_link_eq_bot`: the case in which `x` is an isolated point.
* `HasSphereMatching.of_collapsesTo`: a collapse does not change the critical faces.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 11.2.3, pp. 193–195,
  where the matchings on independence complexes of cycles are of this form.
-/

@[expose] public section

open TauCeti.SetLike PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

universe u v

namespace PosetMatching

variable {P : Type u} [PartialOrder P]

/-- If the image of the order embedding `f` contains, with one element of a pair, also the other
one, the critical elements of the restricted matching are the elements that `f` maps to critical
elements. -/
theorem mem_critical_comap_of_isInvariant {P' : Type v} [PartialOrder P'] {M : PosetMatching P}
    {f : P' ↪o P} (hf : M.IsInvariant (Set.range f)) {x : P'} :
    x ∈ (M.comap f).critical ↔ f x ∈ M.critical := by
  have hl : ∀ y, y ∈ (M.comap f).lower ↔ f y ∈ M.lower := fun y =>
    ⟨fun h => h.1, fun h => ⟨h, (hf _ h).mpr ⟨y, rfl⟩⟩⟩
  refine and_congr (not_congr (hl x)) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ha.1, (apply_up_comap ha).symm⟩
  · rintro ⟨a, ha, e⟩
    obtain ⟨y, rfl⟩ : a ∈ Set.range f := (hf a ha).mp ⟨x, e.symm⟩
    exact ⟨y, (hl y).mpr ha, f.injective ((apply_up_comap ((hl y).mpr ha)).trans e)⟩

/-- A set that contains all elements that are not critical is invariant. -/
theorem isInvariant_of_forall_notMem_critical {M : PosetMatching P} {S : Set P}
    (h : ∀ x, x ∉ M.critical → x ∈ S) : M.IsInvariant S := fun _ ha =>
  iff_of_true (h _ fun hc => hc.2 (up_mem_upper ha)) (h _ fun hc => hc.1 ha)

/-- A set of critical elements contains no element of a pair, so it is invariant. -/
theorem isInvariant_of_subset_critical {M : PosetMatching P} {S : Set P}
    (h : S ⊆ M.critical) : M.IsInvariant S := fun _ ha =>
  iff_of_false (fun hc => (h hc).2 (up_mem_upper ha)) (fun hc => (h hc).1 ha)

/-- **The union of two acyclic matchings.** Let `N` and `N'` be acyclic matchings such that all
elements of pairs of `N` belong to the lower set `D`, and no element of a pair of `N'` does. Then
there is an acyclic matching whose critical elements are those that are critical for both. -/
theorem exists_isAcyclic_union {N N' : PosetMatching P} (hN : N.IsAcyclic) (hN' : N'.IsAcyclic)
    {D : Set P} (hD : IsLowerSet D) (h : ∀ x, x ∉ N.critical → x ∈ D)
    (h' : ∀ x, x ∉ N'.critical → x ∉ D) :
    ∃ U : PosetMatching P, U.IsAcyclic ∧ U.critical = N.critical ∩ N'.critical := by
  classical
  let φ : P →o Prop := ⟨fun x => x ∉ D, fun x y hxy hx hy => hx (hD hxy hy)⟩
  let M : ∀ q, PosetMatching (φ ⁻¹' {q} : Set P) := fun q =>
    if q = True then N'.restrict _ else N.restrict _
  have hMT : M True = N'.restrict _ := ite_eq_left rfl
  have hMF : M False = N.restrict _ := ite_eq_right false_ne_true
  refine ⟨patch φ M, isAcyclic_patch fun q => ?_, ?_⟩
  · by_cases hq : q
    · obtain rfl := eq_true hq
      exact hMT ▸ hN'.comap _
    · obtain rfl := eq_false hq
      exact hMF ▸ hN.comap _
  · ext x
    by_cases hx : x ∈ D
    · have e : φ x = False := eq_false (not_not_intro hx)
      have hxN' : x ∈ N'.critical := by
        by_contra hc
        exact h' x hc hx
      rw [mem_critical_patch e, hMF, Set.mem_inter_iff, and_iff_left hxN']
      refine IsInvariant.mem_critical_restrict
        (isInvariant_of_forall_notMem_critical fun y hy => ?_)
      exact eq_false (not_not_intro (h y hy))
    · have e : φ x = True := eq_true hx
      have hxN : x ∈ N.critical := by
        by_contra hc
        exact hx (h x hc)
      rw [mem_critical_patch e, hMT, Set.mem_inter_iff, and_iff_right hxN]
      refine IsInvariant.mem_critical_restrict
        (isInvariant_of_forall_notMem_critical fun y hy => ?_)
      exact eq_true (h' y hy)

/-- Adding a pair `(a, b)` to an acyclic matching gives an acyclic matching if no lower element of
another pair lies below `b`. -/
theorem IsAcyclic.insertPair_of_forall_not_lt [DecidableEq P] {M : PosetMatching P}
    (hM : M.IsAcyclic) {a b : P} {h : a ⋖ b} {ha : a ∈ M.critical} {hb : b ∈ M.critical}
    (hab : ∀ c ∈ M.lower, ¬ c < b) : (M.insertPair a b h ha hb).IsAcyclic := by
  have step : ∀ x y, (M.insertPair a b h ha hb).Step x y → y ≠ a := by
    rintro x _ hs rfl
    have hlt := hs.2.2.2
    rw [show (M.insertPair _ b h ha hb).up _ = b from Function.update_self ..] at hlt
    exact hab x (hs.1.resolve_left hs.2.2.1) hlt
  have step' : ∀ x y, (M.insertPair a b h ha hb).Step x y → x ≠ a → M.Step x y := by
    intro x y hs hx
    have hlt := hs.2.2.2
    rw [show (M.insertPair a b h ha hb).up y = M.up y from
      Function.update_of_ne (step x y hs) ..] at hlt
    exact ⟨hs.1.resolve_left hx, hs.2.1.resolve_left (step x y hs), hs.2.2.1, hlt⟩
  intro x hx
  have hxa : x ≠ a := by
    cases hx with
    | single h => exact step _ _ h
    | tail _ h => exact step _ _ h
  have key : ∀ y, Relation.TransGen (M.insertPair a b h ha hb).Step x y →
      y ≠ a ∧ Relation.TransGen M.Step x y := by
    intro y hxy
    induction hxy with
    | single hs => exact ⟨step _ _ hs, .single (step' _ _ hs hxa)⟩
    | tail _ hs ih => exact ⟨step _ _ hs, ih.2.tail (step' _ _ hs ih.1)⟩
  exact hM x (key x hx).2

end PosetMatching

open PosetMatching

variable {ι : Type u}

/-- `HasSphereMatching K d β` means that there is an acyclic matching on the faces of `K` with
exactly `β + 1` critical faces: a vertex and `β` faces of dimension `d`. The matching is given on
the set of all finite sets, where the sets that are not faces of `K` are critical;
`HasSphereMatching.exists_face` gives the matching on the face poset. -/
def HasSphereMatching (K : PreAbstractSimplicialComplex ι) (d β : ℕ) : Prop :=
  ∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧ ∃ (v : ι) (C : Finset (Finset ι)),
    ({v} : Finset ι) ∈ K ∧ {v} ∉ C ∧ (∀ σ ∈ C, σ ∈ K ∧ σ.card = d + 1) ∧ C.card = β ∧
      ∀ σ, σ ∈ N.critical ↔ (σ ∈ K → σ = {v} ∨ σ ∈ C)

namespace HasSphereMatching

variable {K L : PreAbstractSimplicialComplex ι} {d β γ : ℕ}

/-- The matching on the face poset. -/
theorem exists_face (h : HasSphereMatching K d β) :
    ∃ M : PosetMatching (Face K), M.IsAcyclic ∧ ∃ v ∈ M.critical, v.1.card = 1 ∧
      (∀ σ ∈ M.critical, σ ≠ v → σ.1.card = d + 1) ∧
        Nat.card {σ // σ ∈ M.critical ∧ σ ≠ v} = β ∧ Finite {σ // σ ∈ M.critical ∧ σ ≠ v} := by
  obtain ⟨N, hN, v, C, hv, hvC, hC, hcard, hcrit⟩ := h
  have hinv : N.IsInvariant {σ | σ ∈ K} := isInvariant_of_forall_notMem_critical fun σ hσ => by
    by_contra hK
    exact hσ ((hcrit σ).mpr fun h => (hK h).elim)
  have hM : ∀ σ : Face K, σ ∈ (N.restrict {σ | σ ∈ K}).critical ↔ σ.1 = {v} ∨ σ.1 ∈ C := fun σ =>
    hinv.mem_critical_restrict.trans ((hcrit σ.1).trans ⟨fun h => h σ.2, fun h _ => h⟩)
  let e : {σ : Face K // σ ∈ (N.restrict {σ | σ ∈ K}).critical ∧ σ ≠ ⟨{v}, hv⟩} ≃ C :=
    { toFun := fun σ => ⟨σ.1.1, ((hM _).mp σ.2.1).resolve_left fun h => σ.2.2 (Subtype.ext h)⟩
      invFun := fun σ => ⟨⟨σ.1, (hC σ.1 σ.2).1⟩, (hM _).mpr (Or.inr σ.2), fun h => by
        have h : σ.1 = {v} := congrArg Subtype.val h
        exact hvC (h ▸ σ.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨N.restrict {σ | σ ∈ K}, hN.comap _, ⟨{v}, hv⟩, (hM _).mpr (Or.inl rfl),
    Finset.card_singleton v, fun σ hσ hne => ?_, ?_, .of_equiv _ e.symm⟩
  · exact (hC _ (((hM σ).mp hσ).resolve_left fun h => hne (Subtype.ext h))).2
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

/-- A collapsible complex has a matching whose only critical face is a vertex. -/
theorem of_collapsible (h : Collapsible K) (d : ℕ) : HasSphereMatching K d 0 := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  obtain ⟨N, hN, hcrit⟩ := exists_isAcyclic_finset_of_collapsesTo hv
  exact ⟨N, hN, v, ∅, point_le_iff.mp hv.le, by simp, by simp, rfl, fun σ => by
    rw [hcrit, mem_point]; simp⟩

/-- **Collapses.** If `K` collapses to `L`, a matching on `L` extends to a matching on `K` with the
same critical faces. -/
theorem of_collapsesTo (hKL : CollapsesTo K L) (h : HasSphereMatching L d β) :
    HasSphereMatching K d β := by
  obtain ⟨N', hN', hcrit'⟩ := exists_isAcyclic_finset_of_collapsesTo hKL
  obtain ⟨N, hN, v, C, hv, hvC, hC, hcard, hcrit⟩ := h
  have hD : IsLowerSet {σ : Finset ι | σ = ∅ ∨ σ ∈ L} := by
    rintro σ τ hτ (rfl | hσ)
    · exact Or.inl (Finset.subset_empty.mp hτ)
    · exact τ.eq_empty_or_nonempty.imp id fun hne => (L.isRelLowerSet_faces hσ).2 hτ hne
  obtain ⟨U, hU, hUcrit⟩ := exists_isAcyclic_union hN hN' hD
    (fun σ hσ => Or.inr (by
      by_contra hL
      exact hσ ((hcrit σ).mpr fun h => (hL h).elim)))
    (fun σ hσ => by
      rw [hcrit'] at hσ
      push Not at hσ
      rintro (rfl | h)
      · exact (K.isRelLowerSet_faces hσ.1).1.ne_empty rfl
      · exact hσ.2 h)
  refine ⟨U, hU, v, C, hKL.le hv, hvC, fun σ hσ => ⟨hKL.le (hC σ hσ).1, (hC σ hσ).2⟩, hcard,
    fun σ => ?_⟩
  rw [hUcrit, Set.mem_inter_iff, hcrit, hcrit']
  constructor
  · exact fun h hσ => h.1 (h.2 hσ)
  · refine fun h => ⟨fun hσ => h (hKL.le hσ), fun hσ => ?_⟩
    rcases h hσ with rfl | h
    exacts [hv, (hC σ h).1]

variable [DecidableEq ι]

/-- **An isolated point.** If the link of the vertex `x` is empty and the deletion of `x` has a
matching with `γ` critical faces of dimension `0` besides the distinguished vertex, then `K` has
such a matching with `γ + 1` critical faces of dimension `0`. -/
theorem of_link_eq_bot {x : ι} (hx : ({x} : Finset ι) ∈ K) (hlink : link K {x} = ⊥)
    (h : HasSphereMatching (deletion K {x}) 0 γ) : HasSphereMatching K 0 (γ + 1) := by
  obtain ⟨N, hN, v, C, hv, hvC, hC, hcard, hcrit⟩ := h
  have hnot : ∀ σ ∈ K, x ∈ σ → σ = {x} := by
    intro σ hσ hxσ
    by_contra hne
    have hne' : (σ.erase x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.erase_eq_empty_iff]
      rintro (rfl | h)
      exacts [Finset.notMem_empty _ hxσ, hne h]
    have : σ.erase x ∈ link K {x} := by
      refine mem_link_nonempty.mpr ⟨hne', by simp, ?_⟩
      rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hxσ]
    exact (hlink ▸ this : σ.erase x ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim
  have hdel : ∀ σ, σ ∈ deletion K {x} ↔ σ ∈ K ∧ x ∉ σ := fun σ => by
    rw [mem_deletion, Finset.singleton_subset_iff]
  have hxC : {x} ∉ C := fun h => ((hdel _).mp (hC _ h).1).2 (Finset.mem_singleton_self x)
  refine ⟨N, hN, v, insert {x} C, ((hdel _).mp hv).1, ?_, ?_, ?_, fun σ => ?_⟩
  · rw [Finset.mem_insert, not_or]
    refine ⟨fun h => ((hdel _).mp hv).2 (h ▸ Finset.mem_singleton_self x), hvC⟩
  · intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact ⟨hx, Finset.card_singleton x⟩
    · exact ⟨((hdel _).mp (hC σ hσ).1).1, (hC σ hσ).2⟩
  · rw [Finset.card_insert_of_notMem hxC, hcard]
  · rw [hcrit, hdel, Finset.mem_insert]
    constructor
    · intro h hσ
      by_cases hxσ : x ∈ σ
      · exact Or.inr (Or.inl (hnot σ hσ hxσ))
      · exact (h ⟨hσ, hxσ⟩).imp id Or.inr
    · rintro h ⟨hσ, hxσ⟩
      rcases h hσ with h | rfl | h
      · exact Or.inl h
      · exact (hxσ (Finset.mem_singleton_self x)).elim
      · exact Or.inr h

/-- **Link and deletion.** If the link of `x` in `K` has a matching with one critical vertex and `β`
critical faces of dimension `d`, and the deletion of `x` has a matching with one critical vertex and
`γ` critical faces of dimension `d + 1`, then `K` has a matching with one critical vertex and
`β + γ` critical faces of dimension `d + 1`. The critical vertex is that of the deletion, and the
critical faces that contain `x` are the sets `σ ∪ {x}` for the critical faces `σ` of the link that
are different from the critical vertex `w`; the face `{x}` is matched with `{x, w}`. -/
theorem of_link_deletion {x : ι} (h₁ : HasSphereMatching (link K {x}) d β)
    (h₂ : HasSphereMatching (deletion K {x}) (d + 1) γ) : HasSphereMatching K (d + 1) (β + γ) := by
  obtain ⟨N₁, hN₁, w, C₁, hw, hwC, hC₁, hcard₁, hcrit₁⟩ := h₁
  obtain ⟨N₂, hN₂, v, C₂, hv, hvC, hC₂, hcard₂, hcrit₂⟩ := h₂
  have hdel : ∀ σ, σ ∈ deletion K {x} ↔ σ ∈ K ∧ x ∉ σ := fun σ => by
    rw [mem_deletion, Finset.singleton_subset_iff]
  have hlink : ∀ σ, σ ∈ link K {x} ↔ σ.Nonempty ∧ x ∉ σ ∧ insert x σ ∈ K := fun σ => by
    rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_comm, ← Finset.insert_eq]
  have hxw := (hlink _).mp hw
  -- On the link the empty set is matched with the critical vertex.
  have he : (∅ : Finset ι) ∈ N₁.critical := (hcrit₁ _).mpr fun h =>
    (Finset.not_nonempty_empty ((hlink _).mp h).1).elim
  have hw' : ({w} : Finset ι) ∈ N₁.critical := (hcrit₁ _).mpr fun _ => Or.inl rfl
  let N₁' := N₁.insertPair ∅ {w} (Finset.empty_covBy_singleton w) he hw'
  have hN₁' : N₁'.IsAcyclic := hN₁.insertPair_of_forall_not_lt fun c hc hlt => by
    have : c = ∅ := Finset.ssubset_singleton_iff.mp hlt
    exact he.1 (this ▸ hc)
  have hcrit₁' : ∀ σ, σ ∈ N₁'.critical ↔
      (σ ∈ link K {x} → σ ∈ C₁) ∧ σ ≠ ∅ := fun σ => by
    rw [mem_critical_insertPair, hcrit₁]
    constructor
    · exact fun h => ⟨fun hσ => (h.1 hσ).resolve_left h.2.2, h.2.1⟩
    · refine fun h => ⟨fun hσ => Or.inr (h.1 hσ), h.2, ?_⟩
      rintro rfl
      exact hwC (h.1 hw)
  -- The faces that contain `x` correspond to the faces of the link and the empty set.
  let φ : Finset ι →o Prop := ⟨fun σ => x ∈ σ, fun σ τ h hσ => h hσ⟩
  let f : (φ ⁻¹' {True} : Set (Finset ι)) ↪o Finset ι := OrderEmbedding.ofMapLEIff
    (fun σ => σ.1.erase x) fun σ τ => by
      have hσ : x ∈ σ.1 := of_eq_true σ.2
      have hτ : x ∈ τ.1 := of_eq_true τ.2
      constructor
      · intro h
        have := Finset.insert_subset_insert x h
        rwa [Finset.insert_erase hσ, Finset.insert_erase hτ] at this
      · exact fun h => Finset.erase_subset_erase x h
  have hf : N₁'.IsInvariant (Set.range f) := isInvariant_of_forall_notMem_critical fun σ hσ => by
    have hxσ : x ∉ σ := by
      rw [hcrit₁', not_and_or] at hσ
      rcases hσ with hσ | hσ
      · push Not at hσ
        exact ((hlink _).mp hσ.1).2.1
      · rw [not_not.mp hσ]
        exact Finset.notMem_empty x
    exact ⟨⟨insert x σ, eq_true (Finset.mem_insert_self x σ)⟩, Finset.erase_insert hxσ⟩
  classical
  let M : ∀ q, PosetMatching (φ ⁻¹' {q} : Set (Finset ι)) := fun q =>
    if h : q = True then h ▸ N₁'.comap f else N₂.restrict _
  have hMT : M True = N₁'.comap f := dite_eq_left rfl
  have hMF : M False = N₂.restrict _ := dite_eq_right false_ne_true
  have hinv₂ : N₂.IsInvariant (φ ⁻¹' {False}) := isInvariant_of_forall_notMem_critical
    fun σ hσ => by
      rw [hcrit₂] at hσ
      push Not at hσ
      exact eq_false ((hdel _).mp hσ.1).2
  have hC : Disjoint (C₁.image (insert x)) C₂ := by
    rw [Finset.disjoint_left]
    intro σ hσ hσ₂
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hσ
    exact ((hdel _).mp (hC₂ _ hσ₂).1).2 (Finset.mem_insert_self x τ)
  refine ⟨patch φ M, isAcyclic_patch fun q => ?_, v, C₁.image (insert x) ∪ C₂,
    ((hdel _).mp hv).1, ?_, ?_, ?_, fun σ => ?_⟩
  · by_cases hq : q
    · obtain rfl := eq_true hq
      exact hMT ▸ hN₁'.comap f
    · obtain rfl := eq_false hq
      exact hMF ▸ hN₂.comap _
  · rw [Finset.mem_union, not_or]
    refine ⟨fun h => ?_, hvC⟩
    obtain ⟨τ, -, hτ⟩ := Finset.mem_image.mp h
    exact ((hdel _).mp hv).2 (hτ ▸ Finset.mem_insert_self x τ)
  · intro σ hσ
    rcases Finset.mem_union.mp hσ with hσ | hσ
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hσ
      have h := (hlink _).mp (hC₁ τ hτ).1
      exact ⟨h.2.2, by rw [Finset.card_insert_of_notMem h.2.1, (hC₁ τ hτ).2]⟩
    · exact ⟨((hdel _).mp (hC₂ σ hσ).1).1, (hC₂ σ hσ).2⟩
  · rw [Finset.card_union_of_disjoint hC, Finset.card_image_of_injOn, hcard₁, hcard₂]
    intro σ hσ τ hτ h
    have hσ := ((hlink _).mp (hC₁ σ hσ).1).2.1
    have hτ := ((hlink _).mp (hC₁ τ hτ).1).2.1
    have h : insert x σ = insert x τ := h
    rw [← Finset.erase_insert hσ, h, Finset.erase_insert hτ]
  · by_cases hxσ : x ∈ σ
    · have e : φ σ = True := eq_true hxσ
      rw [mem_critical_patch e, hMT, mem_critical_comap_of_isInvariant hf]
      change σ.erase x ∈ N₁'.critical ↔ _
      have hins := Finset.insert_erase hxσ
      have hxe := Finset.notMem_erase x σ
      rw [hcrit₁', hlink, hins, Finset.mem_union, Finset.mem_image]
      have hvσ : σ ≠ {v} := fun h => ((hdel _).mp hv).2 (h ▸ hxσ)
      have hσC₂ : σ ∉ C₂ := fun h => ((hdel _).mp (hC₂ σ h).1).2 hxσ
      constructor
      · rintro ⟨h, hne⟩ hσ
        exact Or.inr (Or.inl ⟨_, h ⟨Finset.nonempty_iff_ne_empty.mpr hne, hxe, hσ⟩, hins⟩)
      · intro h
        have key : σ ∈ K → σ.erase x ∈ C₁ := fun hσ => by
          obtain ⟨τ, hτ, rfl⟩ := ((h hσ).resolve_left hvσ).resolve_right hσC₂
          rwa [Finset.erase_insert ((hlink _).mp (hC₁ τ hτ).1).2.1]
        refine ⟨fun hσ => key hσ.2.2, fun hempty => ?_⟩
        have hσx : σ = {x} := by rw [← hins, hempty, insert_empty_eq]
        have hxK : σ ∈ K := (K.isRelLowerSet_faces hxw.2.2).2
          (hσx ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x _)) ⟨x, hxσ⟩
        have := hC₁ _ (key hxK)
        rw [hempty] at this
        exact absurd this.2 (by simp)
    · have e : φ σ = False := eq_false hxσ
      rw [mem_critical_patch e, hMF, hinv₂.mem_critical_restrict]
      change σ ∈ N₂.critical ↔ _
      rw [hcrit₂, hdel, Finset.mem_union, and_iff_left hxσ]
      refine forall_congr' fun _ => or_congr Iff.rfl ⟨Or.inr, fun h => h.resolve_left fun h => ?_⟩
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp h
      exact hxσ (Finset.mem_insert_self x τ)

end HasSphereMatching

/-! ### Homotopy types -/

namespace HasSphereMatching

variable {ι : Type} {K : PreAbstractSimplicialComplex ι} {d β : ℕ}

/-- **Wedges of spheres.** A finite complex with an acyclic matching with one critical vertex and
`β` critical faces of dimension `d` is homotopy equivalent to a wedge of `β` spheres of dimension
`d`. -/
theorem nonempty_homotopyEquiv_sphereBouquet (h : HasSphereMatching K d β) (hK : K.faces.Finite) :
    Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereBouquet β d) := by
  obtain ⟨M, hM, v, hv, hv₁, hd, rfl, hfin⟩ := h.exists_face
  obtain ⟨e⟩ := hM.nonempty_homotopyEquiv_sphereWedge_poly hK hv hv₁ d hd
  obtain ⟨f⟩ := nonempty_homeomorph_sphereBouquet {σ // σ ∈ M.critical ∧ σ ≠ v} d
  exact ⟨e.trans f.toHomotopyEquiv⟩

/-- A finite complex with an acyclic matching with one critical vertex and one critical face of
dimension `d` is homotopy equivalent to the sphere of dimension `d`. -/
theorem nonempty_homotopyEquiv_sphere (h : HasSphereMatching K d 1) (hK : K.faces.Finite) :
    Nonempty (Nerve.Poly K ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv_sphereBouquet hK
  rw [TopCat.sphereBouquet_def] at e
  obtain ⟨f⟩ := nonempty_homeomorph_sphereWedge_of_unique (Fin 1) d
  exact ⟨(e.trans f.symm.toHomotopyEquiv).trans Homeomorph.ulift.toHomotopyEquiv⟩

end HasSphereMatching

end TopComb
