module

public import TopComb.Morse.LinkDeletion
public import TopComb.Morse.Involution
public import TopComb.Nerve.ClosureCollapse
public import TopComb.Nerve.OrderComplex
public import TopComb.SubgroupComplexes.ConnectedComplexes

/-!
# Wedges of spheres from the complements of a modular element

For a subset `S` of a finite poset, `TopComb.HasSpherePosetMatching S n β` says that the order
complex of `S` has an acyclic matching with one critical vertex and `β` other critical faces, all of
them with `n` elements. So the order complex is a wedge of `β` spheres of dimension `n - 1`. For
`n = 0` the condition is that `S` is empty and `β = 1`: the empty complex is the sphere of dimension
`-1`. With this convention the recursions below have no exceptional cases.

* `TopComb.hasSphereMatching_map_iff`: the property `HasSphereMatching` does not depend on names of
  vertices.
* `TopComb.HasSpherePosetMatching.union`: if `S` has a matching with `γ` critical faces of dimension
  `n`, and pairwise incomparable elements are added whose links in `S` have matchings with `β`
  critical faces of dimension `n - 1`, then the union has a matching with `γ + k β` critical faces
  of dimension `n`, where `k` is the number of the elements.
* `TopComb.HasSpherePosetMatching.of_complements`: the step for an interval `(b, ⊤)` of a lattice
  and an element `a > b` that behaves like an abelian chief factor of a finite group: the interval
  `(a, ⊤)` and the number of the complements of `a` in `[b, ⊤]` determine the homotopy type.
* `TopComb.HasSpherePosetMatching.of_chain`: the product formula for a chain of such elements from
  `⊥` to `⊤`.
* `TopComb.HasSpherePosetMatching.nonempty_homotopyEquiv_sphereBouquet` and
  `TopComb.HasSpherePosetMatching.reducedEulerChar_eq`: the homotopy type and the reduced Euler
  characteristic.

## References

* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
* C. Kratzer, J. Thévenaz, *Type d'homotopie des treillis et treillis des sous-groupes d'un groupe
  fini*, Comment. Math. Helv. 60 (1985), 85–106.
-/

@[expose] public section

open TauCeti TauCeti.SetLike PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb.Nerve
open scoped ContinuousMap

namespace TopComb

universe u v

section Map

variable {ι : Type u} {κ : Type v} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι} {d β : ℕ}

theorem HasSphereMatching.of_map (f : ι ↪ κ) (h : HasSphereMatching (K.map f) d β) :
    HasSphereMatching K d β := by
  classical
  obtain ⟨N, hN, v, C, hv, hvC, hC, hcard, hcrit⟩ := h
  let g : Finset ι ↪o Finset κ := Finset.mapEmbedding f
  have hg (σ : Finset ι) : g σ = σ.image f := Finset.map_eq_image f σ
  have hmem (σ : Finset ι) : g σ ∈ K.map f ↔ σ ∈ K := by
    rw [mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, h⟩
      rwa [← g.injective ((hg τ).trans h)]
    · exact fun h => ⟨σ, h, (hg σ).symm⟩
  have hrange {τ : Finset κ} (hτ : τ ∈ K.map f) : ∃ σ, g σ = τ := by
    obtain ⟨σ, -, h⟩ := mem_map_iff.1 hτ
    exact ⟨σ, (hg σ).trans h⟩
  have hinv : N.IsInvariant (Set.range g) :=
    PosetMatching.isInvariant_of_forall_notMem_critical fun τ hτ => hrange (by
      by_contra h
      exact hτ ((hcrit τ).2 fun h' => (h h').elim))
  obtain ⟨σ₀, hσ₀⟩ := hrange hv
  obtain ⟨w, rfl⟩ : ∃ w, σ₀ = {w} := Finset.card_eq_one.1 (by
    rw [← Finset.card_map f]
    exact (congrArg Finset.card hσ₀).trans (Finset.card_singleton v))
  refine ⟨N.comap g, hN.comap g, w, C.preimage g g.injective.injOn, ?_, ?_, fun σ hσ => ?_, ?_,
    fun σ => ?_⟩
  · rwa [← hσ₀, hmem] at hv
  · rwa [Finset.mem_preimage, hσ₀]
  · have := hC _ (Finset.mem_preimage.1 hσ)
    exact ⟨(hmem σ).1 this.1, (Finset.card_map f).symm.trans this.2⟩
  · rw [← hcard, ← Finset.card_image_of_injective _ g.injective, Finset.image_preimage]
    congr 1
    exact Finset.filter_true_of_mem fun τ hτ => hrange (hC τ hτ).1
  · rw [PosetMatching.mem_critical_comap_of_isInvariant hinv, hcrit, hmem, ← hσ₀,
      g.injective.eq_iff, Finset.mem_preimage]

theorem HasSphereMatching.map (f : ι ↪ κ) (h : HasSphereMatching K d β) :
    HasSphereMatching (K.map f) d β := by
  classical
  obtain ⟨N, hN, v, C, hv, hvC, hC, hcard, hcrit⟩ := h
  let g : Finset ι ↪o Finset κ := Finset.mapEmbedding f
  have hg (σ : Finset ι) : g σ = σ.image f := Finset.map_eq_image f σ
  have hmem (σ : Finset ι) : g σ ∈ K.map f ↔ σ ∈ K := by
    rw [mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, h⟩
      rwa [← g.injective ((hg τ).trans h)]
    · exact fun h => ⟨σ, h, (hg σ).symm⟩
  have hrange {τ : Finset κ} (hτ : τ ∈ K.map f) : ∃ σ, g σ = τ := by
    obtain ⟨σ, -, h⟩ := mem_map_iff.1 hτ
    exact ⟨σ, (hg σ).trans h⟩
  -- The image of `g` is a lower set, on which the matching is that of `N`.
  let φ : Finset κ →o Prop := ⟨fun τ => τ ∉ Set.range g, fun τ τ' hle hτ hτ' => hτ (by
    obtain ⟨σ, rfl⟩ := hτ'
    obtain ⟨σ', -, h⟩ := Finset.subset_map_iff.1 hle
    exact ⟨σ', h.symm⟩)⟩
  have hφ (τ : (φ ⁻¹' {False} : Set (Finset κ))) : ∃ σ, g σ = τ.1 :=
    not_not.1 fun h => (iff_of_eq τ.2).1 h
  choose e he using hφ
  let e' : (φ ⁻¹' {False} : Set (Finset κ)) ↪o Finset ι :=
    OrderEmbedding.ofMapLEIff e fun τ τ' => by
      rw [← g.le_iff_le, he, he]
      rfl
  let M : ∀ q, PosetMatching (φ ⁻¹' {q} : Set (Finset κ)) := fun q =>
    if h : q = False then h ▸ N.comap e' else PosetMatching.ofInvolution id fun _ => rfl
  have hMF : M False = N.comap e' := dite_eq_left rfl
  have hMT (q : Prop) (hq : q ≠ False) : M q = PosetMatching.ofInvolution id fun _ => rfl :=
    dite_eq_right hq
  have hsurj (σ : Finset ι) : ∃ τ, e' τ = σ := by
    have h : φ (g σ) = False := eq_false (not_not_intro ⟨σ, rfl⟩)
    exact ⟨⟨g σ, h⟩, g.injective (he ⟨g σ, h⟩)⟩
  have hcF (σ : Finset ι) : g σ ∈ (PosetMatching.patch φ M).critical ↔ σ ∈ N.critical := by
    have h : φ (g σ) = False := eq_false (not_not_intro ⟨σ, rfl⟩)
    rw [PosetMatching.mem_critical_patch h, hMF, PosetMatching.mem_critical_comap_of_isInvariant
      (PosetMatching.isInvariant_of_forall_notMem_critical fun σ _ => hsurj σ)]
    rw [show e' ⟨g σ, h⟩ = σ from g.injective (he ⟨g σ, h⟩)]
  have hcT (τ : Finset κ) (hτ : τ ∉ Set.range g) : τ ∈ (PosetMatching.patch φ M).critical := by
    rw [PosetMatching.mem_critical_patch rfl, hMT (φ τ) fun h => (iff_of_eq h).1 hτ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (PosetMatching.mem_lower_ofInvolution.1 h).lt.false
    · exact (PosetMatching.mem_upper_ofInvolution.1 h).lt.false
  have hgv : g {v} = {f v} := Finset.map_singleton f v
  refine ⟨PosetMatching.patch φ M, PosetMatching.isAcyclic_patch fun q => ?_, f v, C.image g, ?_, ?_,
    fun τ hτ => ?_, ?_, fun τ => ?_⟩
  · by_cases hq : q = False
    · subst hq
      rw [hMF]
      exact hN.comap e'
    · rw [hMT q hq]
      intro x hx
      obtain ⟨y, h⟩ : ∃ y, (PosetMatching.ofInvolution id fun _ => rfl :
          PosetMatching (φ ⁻¹' {q} : Set (Finset κ))).Step x y := by
        cases hx with
        | single h => exact ⟨_, h⟩
        | tail h _ => exact (Relation.TransGen.head'_iff.1 h).imp fun _ h => h.1
      exact (PosetMatching.mem_lower_ofInvolution.1 h.1).lt.false
  · rwa [← hgv, hmem]
  · rw [← hgv, Finset.mem_image]
    rintro ⟨σ, hσ, h⟩
    exact hvC (g.injective h ▸ hσ)
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
    exact ⟨(hmem σ).2 (hC σ hσ).1, (Finset.card_map f).trans (hC σ hσ).2⟩
  · rw [Finset.card_image_of_injective _ g.injective, hcard]
  · by_cases hτ : τ ∈ Set.range g
    · obtain ⟨σ, rfl⟩ := hτ
      rw [hcF, hcrit, hmem, ← hgv, g.injective.eq_iff, Finset.mem_image]
      refine imp_congr_right fun _ => or_congr_right ⟨fun h => ⟨σ, h, rfl⟩, ?_⟩
      rintro ⟨σ', h, h'⟩
      rwa [← g.injective h']
    · exact iff_of_true (hcT τ hτ) fun h => (hτ (hrange h)).elim

/-- An injective relabeling of the vertices does not change whether there is a matching with one
critical vertex and `β` critical faces of dimension `d`. -/
theorem hasSphereMatching_map_iff (f : ι ↪ κ) :
    HasSphereMatching (K.map f) d β ↔ HasSphereMatching K d β :=
  ⟨.of_map f, .map f⟩

end Map

/-! ### Subsets of posets -/

section Poset

variable {P : Type u} [PartialOrder P] {S T : Set P} {n β γ : ℕ}

/-- `HasSpherePosetMatching S n β` means for `n > 0` that the order complex of the subset `S` of a
poset has an acyclic matching with one critical vertex and `β` other critical faces, all of them of
dimension `n - 1`. For `n = 0` it means that `S` is empty and `β = 1`, that is, the empty complex is
regarded as one sphere of dimension `-1`. -/
def HasSpherePosetMatching (S : Set P) : ℕ → ℕ → Prop
  | 0, β => S = ∅ ∧ β = 1
  | d + 1, β => HasSphereMatching (fullSub (orderComplex P).toPreAbstractSimplicialComplex S) d β

theorem hasSpherePosetMatching_zero : HasSpherePosetMatching S 0 β ↔ S = ∅ ∧ β = 1 := Iff.rfl

theorem hasSpherePosetMatching_succ : HasSpherePosetMatching S (n + 1) β ↔
    HasSphereMatching (fullSub (orderComplex P).toPreAbstractSimplicialComplex S) n β := Iff.rfl

namespace HasSpherePosetMatching

theorem empty : HasSpherePosetMatching (∅ : Set P) 0 1 := ⟨rfl, rfl⟩

/-- The order complex of the subset `S` as a poset of its own. -/
theorem succ_iff_orderComplex : HasSpherePosetMatching S (n + 1) β ↔
    HasSphereMatching (orderComplex S).toPreAbstractSimplicialComplex n β := by
  classical
  rw [hasSpherePosetMatching_succ, ← hasSphereMatching_map_iff (Function.Embedding.subtype (· ∈ S))]
  refine iff_of_eq (congrArg (HasSphereMatching · n β) ?_)
  exact (congrArg _ Subtype.range_coe.symm).trans
    (map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))).symm

/-- The property depends only on the isomorphism type of the poset `S`. -/
theorem of_orderIso {Q : Type v} [PartialOrder Q] {T : Set Q} (e : S ≃o T)
    (h : HasSpherePosetMatching S n β) : HasSpherePosetMatching T n β := by
  classical
  cases n with
  | zero =>
    refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, h.2⟩
    exact Set.eq_empty_iff_forall_notMem.1 h.1 _ (e.symm ⟨x, hx⟩).2
  | succ n =>
    rw [succ_iff_orderComplex] at h ⊢
    have h' := h.map e.toEquiv.toEmbedding
    have hmap := map_orderComplex_eq_fullSub e.toOrderEmbedding
    rw [show Set.range e.toOrderEmbedding = Set.univ from e.surjective.range_eq, fullSub_univ]
      at hmap
    exact hmap ▸ h'

/-- An ascending closure operator `φ` from the finite set `S` to `T`. -/
theorem of_ascending (hS : S.Finite) (hTS : T ⊆ S) (φ : P → P) (hmono : MonotoneOn φ S)
    (hmaps : Set.MapsTo φ S T) (hid : ∀ x ∈ T, φ x = x) (hle : ∀ x ∈ S, x ≤ φ x)
    (h : HasSpherePosetMatching T n β) : HasSpherePosetMatching S n β := by
  classical
  cases n with
  | zero =>
    refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, h.2⟩
    have := hmaps hx
    rw [h.1] at this
    exact this
  | succ n =>
    exact HasSphereMatching.of_collapsesTo
      (collapsesTo_fullSub_of_ascending hS hTS φ hmono hmaps hid hle) h

/-- A descending closure operator `φ` from the finite set `S` to `T`. -/
theorem of_descending (hS : S.Finite) (hTS : T ⊆ S) (φ : P → P) (hmono : MonotoneOn φ S)
    (hmaps : Set.MapsTo φ S T) (hid : ∀ x ∈ T, φ x = x) (hle : ∀ x ∈ S, φ x ≤ x)
    (h : HasSpherePosetMatching T n β) : HasSpherePosetMatching S n β := by
  classical
  cases n with
  | zero =>
    refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, h.2⟩
    have := hmaps hx
    rw [h.1] at this
    exact this
  | succ n =>
    exact HasSphereMatching.of_collapsesTo
      (collapsesTo_fullSub_of_descending hS hTS φ hmono hmaps hid hle) h

theorem singleton (a : P) (n : ℕ) : HasSpherePosetMatching ({a} : Set P) (n + 1) 0 := by
  classical
  refine HasSphereMatching.of_collapsible (collapsible_iff.2 ⟨a, ?_⟩) n
  rw [show fullSub (orderComplex P).toPreAbstractSimplicialComplex {a} = point a from
    SetLike.ext fun σ => ?_]
  rw [mem_fullSub_orderComplex, mem_point]
  constructor
  · rintro ⟨hne, -, h⟩
    exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, h⟩
  · rintro rfl
    simp

/-- A finite set with a greatest element. -/
theorem of_isGreatest (hS : S.Finite) {a : P} (ha : IsGreatest S a) (n : ℕ) :
    HasSpherePosetMatching S (n + 1) 0 :=
  of_ascending hS (Set.singleton_subset_iff.2 ha.1) (fun _ => a) (fun _ _ _ _ _ => le_rfl)
    (fun _ _ => rfl) (fun _ hx => hx.symm) (fun _ hx => ha.2 hx) (singleton a n)

/-- A finite set with a least element. -/
theorem of_isLeast (hS : S.Finite) {a : P} (ha : IsLeast S a) (n : ℕ) :
    HasSpherePosetMatching S (n + 1) 0 :=
  of_descending hS (Set.singleton_subset_iff.2 ha.1) (fun _ => a) (fun _ _ _ _ _ => le_rfl)
    (fun _ _ => rfl) (fun _ hx => hx.symm) (fun _ hx => ha.2 hx) (singleton a n)

/-- **Adding pairwise incomparable elements.** If the order complex of `S` is a wedge of `γ` spheres
of dimension `n` and the elements of `S` that are comparable to `c ∈ F` give a wedge of `β` spheres
of dimension `n - 1`, for every element `c` of an antichain `F` outside `S`, then the order complex
of `S ∪ F` is a wedge of `γ + |F| β` spheres of dimension `n`. -/
theorem union {F : Finset P} (hS : HasSpherePosetMatching S (n + 1) γ) (hF : ∀ c ∈ F, c ∉ S)
    (hanti : ∀ c ∈ F, ∀ c' ∈ F, ¬ c < c')
    (hlink : ∀ c ∈ F, HasSpherePosetMatching {y | y ∈ S ∧ (y < c ∨ c < y)} n β) :
    HasSpherePosetMatching (S ∪ F) (n + 1) (γ + F.card * β) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hS
  | insert c F hc ih =>
    have ih := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy => hanti x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      fun x hx => hlink x (Finset.mem_insert_of_mem hx)
    have hcF := Finset.mem_insert_self c F
    have hcS := hF c hcF
    have hdel : (S ∪ ↑(insert c F)) \ {c} = S ∪ ↑F := by
      ext y
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
        Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h | h, h'⟩
        exacts [.inl h, (h' h).elim, .inr h]
      · rintro (h | h)
        exacts [⟨.inl h, fun e => hcS (e ▸ h)⟩, ⟨.inr (.inr h), fun e => hc (e ▸ h)⟩]
    have hlk : {y | y ∈ S ∪ ↑(insert c F) ∧ (y < c ∨ c < y)} =
        {y | y ∈ S ∧ (y < c ∨ c < y)} := by
      ext y
      refine ⟨fun ⟨h, h'⟩ => ⟨h.resolve_right fun hy => ?_, h'⟩, fun h => ⟨.inl h.1, h.2⟩⟩
      exact h'.elim (hanti y hy c hcF) (hanti c hcF y hy)
    have hmem : c ∈ S ∪ (↑(insert c F) : Set P) := .inr hcF
    rw [Finset.card_insert_of_notMem hc]
    have h₁ := link_fullSub_orderComplex hmem
    have h₂ := deletion_fullSub (orderComplex P).toPreAbstractSimplicialComplex
      (S ∪ ↑(insert c F)) c
    rw [hlk] at h₁
    rw [hdel] at h₂
    have hl := hlink c hcF
    rw [hasSpherePosetMatching_succ] at ih ⊢
    cases n with
    | zero =>
      rw [hl.1] at h₁
      rw [hl.2, mul_one] at ih ⊢
      refine HasSphereMatching.of_link_eq_bot (x := c) ?_ (h₁.trans ?_) (h₂ ▸ ih)
      · rw [mem_fullSub_orderComplex]
        simp
      · refine SetLike.ext fun σ => iff_of_false (fun h => ?_) fun h =>
          (h : σ ∈ (⊥ : PreAbstractSimplicialComplex P)).elim
        obtain ⟨⟨x, hx⟩, -, h⟩ := mem_fullSub_orderComplex.1 h
        exact h x hx
    | succ n =>
      rw [show γ + (F.card + 1) * β = β + (γ + F.card * β) by ring]
      exact HasSphereMatching.of_link_deletion (x := c) (h₁ ▸ hl) (h₂ ▸ ih)

/-- **The homotopy type.** -/
theorem nonempty_homotopyEquiv_sphereBouquet {P : Type} [PartialOrder P] {S : Set P}
    (hS : S.Finite) (h : HasSpherePosetMatching S (n + 1) β) :
    Nonempty ((orderComplex S).Realization ≃ₕ TopCat.sphereBouquet β n) := by
  have : Finite S := hS
  obtain ⟨e⟩ := (succ_iff_orderComplex.1 h).nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans e⟩

/-- If there are no spheres, the order complex is contractible. -/
theorem contractibleSpace {P : Type} [PartialOrder P] {S : Set P} (hS : S.Finite)
    (h : HasSpherePosetMatching S (n + 1) 0) :
    ContractibleSpace (orderComplex S).Realization := by
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv_sphereBouquet hS
  obtain ⟨e'⟩ := (singleton () n).nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)
  have := Nerve.contractibleSpace_realization_orderComplex_of_forall_le
    (⟨(), rfl⟩ : ({()} : Set Unit)) fun x => (Subsingleton.elim _ x).le
  exact (e.trans e'.symm).contractibleSpace

/-- **The reduced Euler characteristic** is `(-1) ^ (n - 1) β`. -/
theorem reducedEulerChar_eq {P : Type} [PartialOrder P] {S : Set P} (hS : S.Finite)
    (h : HasSpherePosetMatching S n β) :
    (orderComplex S).reducedEulerChar = (-1) ^ (n + 1) * β := by
  have : Finite S := hS
  have : Finite (Face (orderComplex S)) := Finite.of_injective (fun σ => σ.1) Subtype.val_injective
  rw [AbstractSimplicialComplex.reducedEulerChar_eq_sub_one, AbstractSimplicialComplex.eulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_def]
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    have : IsEmpty (Face (orderComplex (∅ : Set P)).toPreAbstractSimplicialComplex) :=
      ⟨fun σ => by
        obtain ⟨x, -⟩ := (mem_orderComplex_iff.1 σ.2).1
        exact x.2⟩
    rw [finsum_of_isEmpty]
    simp
  | succ n =>
    obtain ⟨e⟩ := h.nonempty_homotopyEquiv_sphereBouquet hS
    have h₁ := eulerChar_eq_of_homotopyEquiv_sphereBouquet e
    rw [_root_.AbstractSimplicialComplex.eulerChar_realization] at h₁
    refine (congrArg (· - 1) h₁).trans ?_
    ring

end HasSpherePosetMatching

end Poset

/-! ### Complements in lattices -/

namespace HasSpherePosetMatching

variable {P : Type u} [Lattice P] [OrderTop P] [Finite P] {n β : ℕ}

/-- **The complements of a modular element.** Let `b < a < ⊤` be elements of a finite lattice such
that `x ⊓ a = b` for every `x ≥ b` with `x ⊔ a = ⊤` and `x ≠ ⊤`, and such that the modular laws `h₂`
and `h₃` for `a` hold. If the order complex of the open interval `(a, ⊤)` is a wedge of `β` spheres
of dimension `n - 1`, then that of `(b, ⊤)` is a wedge of `m β` spheres of dimension `n`, where `m`
is the number of the elements `x ≥ b` with `x ⊔ a = ⊤` and `x ⊓ a = b`. -/
theorem of_complements {a b : P} (hba : b < a) (ha : a < ⊤)
    (h₁ : ∀ x, b ≤ x → x ⊔ a = ⊤ → x ≠ ⊤ → x ⊓ a = b)
    (h₂ : ∀ x y, b ≤ x → x ≤ y → (x ⊔ a) ⊓ y ≤ x ⊔ a ⊓ y)
    (h₃ : ∀ x y, b ≤ x → a ≤ y → (x ⊔ a) ⊓ y ≤ x ⊓ y ⊔ a)
    (h : HasSpherePosetMatching (Set.Ioo a ⊤) n β) :
    HasSpherePosetMatching (Set.Ioo b ⊤) (n + 1)
      (Nat.card {x // b ≤ x ∧ x ⊔ a = ⊤ ∧ x ⊓ a = b} * β) := by
  classical
  let C : Set P := {x | b ≤ x ∧ x ⊔ a = ⊤ ∧ x ⊓ a = b}
  have hCtop {x : P} (hx : x ∈ C) : x < ⊤ := lt_top_iff_ne_top.2 fun h => by
    have := hx.2.2
    rw [h, top_inf_eq] at this
    exact hba.ne' this
  have hCb {x : P} (hx : x ∈ C) : b < x := lt_of_le_of_ne hx.1 fun h => by
    have := hx.2.1
    rw [← h, sup_eq_right.2 hba.le] at this
    exact ha.ne this
  -- complements are maximal below `⊤`
  have hmax {x y : P} (hx : x ∈ C) (hxy : x < y) : y = ⊤ := by
    by_contra hy
    have hya : y ⊔ a = ⊤ := top_unique (hx.2.1 ▸ sup_le_sup_right hxy.le a)
    have h := h₂ x y hx.1 hxy.le
    rw [hx.2.1, top_inf_eq, inf_comm, h₁ y (hx.1.trans hxy.le) hya hy, sup_eq_left.2 hx.1] at h
    exact hxy.not_ge h
  have hS₀ : HasSpherePosetMatching (Set.Ioo b ⊤ \ C) (n + 1) 0 := by
    have hsub : Set.Ico a ⊤ ⊆ Set.Ioo b ⊤ \ C := fun x hx =>
      ⟨⟨hba.trans_le hx.1, hx.2⟩, fun h => hx.2.ne (by rw [← h.2.1, sup_eq_left.2 hx.1])⟩
    have hmaps : Set.MapsTo (· ⊔ a) (Set.Ioo b ⊤ \ C) (Set.Ico a ⊤) := fun x hx =>
      ⟨le_sup_right, lt_top_iff_ne_top.2 fun h => hx.2 ⟨hx.1.1.le, h,
        h₁ x hx.1.1.le h hx.1.2.ne⟩⟩
    have hleast : IsLeast (Set.Ico a ⊤) a := ⟨⟨le_rfl, ha⟩, fun x hx => hx.1⟩
    exact of_ascending (Set.toFinite _) hsub (· ⊔ a) (fun x _ y _ hxy => sup_le_sup_right hxy a)
      hmaps (fun x hx => sup_eq_left.2 hx.1) (fun x _ => le_sup_left)
      (of_isLeast (Set.toFinite _) hleast n)
  have hfin := Set.toFinite C
  have hCS : C ⊆ Set.Ioo b ⊤ := fun x hx => ⟨hCb hx, hCtop hx⟩
  have key := hS₀.union (F := hfin.toFinset) (β := β) (fun c hc h => h.2 (hfin.mem_toFinset.1 hc))
    (fun c hc c' hc' hlt => (hCtop (hfin.mem_toFinset.1 hc')).ne
      (hmax (hfin.mem_toFinset.1 hc) hlt)) fun c hc => ?_
  · rw [zero_add, ← Set.ncard_eq_toFinset_card C hfin, ← Nat.card_coe_set_eq,
      hfin.coe_toFinset, Set.sdiff_union_of_subset hCS] at key
    exact key
  · replace hc : c ∈ C := hfin.mem_toFinset.1 hc
    have hset : {y | y ∈ Set.Ioo b ⊤ \ C ∧ (y < c ∨ c < y)} = Set.Ioo b c := by
      ext y
      constructor
      · rintro ⟨hy, h | h⟩
        exacts [⟨hy.1.1, h⟩, (hy.1.2.ne (hmax hc h)).elim]
      · exact fun hy => ⟨⟨⟨hy.1, hy.2.trans (hCtop hc)⟩, fun h => (hCtop hc).ne (hmax h hy.2)⟩,
          .inl hy.2⟩
    rw [hset]
    have hl {x : P} (hx : b ≤ x) (hxc : x ≤ c) : (x ⊔ a) ⊓ c = x := by
      refine le_antisymm ((h₂ x c hx hxc).trans_eq ?_) (le_inf le_sup_left hxc)
      rw [inf_comm, hc.2.2, sup_eq_left.2 hx]
    have hr {y : P} (hy : a ≤ y) : c ⊓ y ⊔ a = y := by
      refine le_antisymm (sup_le inf_le_right hy) ?_
      have := h₃ c y hc.1 hy
      rwa [hc.2.1, top_inf_eq] at this
    refine of_orderIso (S := Set.Ioo a ⊤) ?_ h
    exact
      { toFun := fun y => ⟨c ⊓ y.1, lt_of_le_of_ne (le_inf hc.1 (hba.trans y.2.1).le) fun h => by
            have := hr y.2.1.le
            rw [← h, sup_eq_right.2 hba.le] at this
            exact y.2.1.ne this, lt_of_le_of_ne inf_le_left fun h => y.2.2.ne (top_unique
              (hc.2.1.symm.trans_le (sup_le (inf_eq_left.1 h) y.2.1.le)))⟩
        invFun := fun x => ⟨x.1 ⊔ a, lt_of_le_of_ne le_sup_right fun h => by
            have := hl x.2.1.le x.2.2.le
            rw [← h, inf_comm, hc.2.2] at this
            exact x.2.1.ne this, lt_top_iff_ne_top.2 fun h => by
              have := hl x.2.1.le x.2.2.le
              rw [h, top_inf_eq] at this
              exact x.2.2.ne' this⟩
        left_inv := fun y => Subtype.ext (hr y.2.1.le)
        right_inv := fun x => Subtype.ext ((inf_comm _ _).trans (hl x.2.1.le x.2.2.le))
        map_rel_iff' := fun {y y'} => ⟨fun h => (hr y.2.1.le).symm.trans_le
          ((sup_le_sup_right h a).trans_eq (hr y'.2.1.le)), fun h => inf_le_inf_left c h⟩ }

/-- **The product formula.** Let `a 0 < a 1 < ⋯ < a (n + 1) = ⊤` be a chain in a finite lattice in
which every step satisfies the hypotheses of `HasSpherePosetMatching.of_complements`. Then the order
complex of the open interval `(a 0, ⊤)` is a wedge of `m₀ m₁ ⋯ mₙ` spheres of dimension `n - 1`,
where `mᵢ` is the number of the elements `x ≥ a i` with `x ⊔ a (i + 1) = ⊤` and
`x ⊓ a (i + 1) = a i`. -/
theorem of_chain (n : ℕ) (a : ℕ → P) (htop : a (n + 1) = ⊤)
    (hlt : ∀ i ≤ n, a i < a (i + 1))
    (h₁ : ∀ i ≤ n, ∀ x, a i ≤ x → x ⊔ a (i + 1) = ⊤ → x ≠ ⊤ → x ⊓ a (i + 1) = a i)
    (h₂ : ∀ i ≤ n, ∀ x y, a i ≤ x → x ≤ y → (x ⊔ a (i + 1)) ⊓ y ≤ x ⊔ a (i + 1) ⊓ y)
    (h₃ : ∀ i ≤ n, ∀ x y, a i ≤ x → a (i + 1) ≤ y →
      (x ⊔ a (i + 1)) ⊓ y ≤ x ⊓ y ⊔ a (i + 1)) :
    HasSpherePosetMatching (Set.Ioo (a 0) ⊤) n (∏ i ∈ Finset.range (n + 1),
      Nat.card {x // a i ≤ x ∧ x ⊔ a (i + 1) = ⊤ ∧ x ⊓ a (i + 1) = a i}) := by
  induction n generalizing a with
  | zero =>
    rw [zero_add] at htop
    refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, ?_⟩
    · have := h₁ 0 le_rfl x hx.1.le (by rw [zero_add, htop, sup_top_eq]) hx.2.ne
      rw [zero_add, htop, inf_top_eq] at this
      exact hx.1.ne' this
    · rw [zero_add, Finset.prod_range_one, zero_add, htop, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext ((inf_top_eq x.1).symm.trans (x.2.2.2.trans
        (y.2.2.2.symm.trans (inf_top_eq y.1))))⟩, ⟨a 0, le_rfl, sup_top_eq _, inf_top_eq _⟩⟩
  | succ n ih =>
    have h := ih (fun i => a (i + 1)) htop (fun i hi => hlt (i + 1) (by omega))
      (fun i hi => h₁ (i + 1) (by omega)) (fun i hi => h₂ (i + 1) (by omega))
      fun i hi => h₃ (i + 1) (by omega)
    have h01 : a 1 < ⊤ := (hlt 1 (by omega)).trans_le le_top
    have := of_complements (hlt 0 (by omega)) h01 (h₁ 0 (by omega)) (h₂ 0 (by omega))
      (h₃ 0 (by omega)) h
    rwa [Finset.prod_range_succ', mul_comm]

end HasSpherePosetMatching

end TopComb
