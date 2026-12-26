module

public import TopComb.SimpleHomotopyTypes.Cylinders
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Attaching a cone along a simplicial map

Let `f : S → K` be a simplicial map of finite complexes. The complex `attachCone f S K` consists of
the mapping cylinder of `f` and a cone over its upper end `S`.

* `TopComb.SimpleHomotopy.SimpleUnder`: two complexes are joined by a simple class that is
  compatible with given classes `X → |A|` and `X → |B|`;
* `TopComb.SimpleHomotopy.simpleUnder_attachCone_of_collapsesTo`: if `W` collapses to an isomorphic
  copy of `S` and `f` extends to a simplicial map `F` of `W`, then the complexes of `f` and of `F`
  are joined by a simple class under `|K|`;
* `TopComb.SimpleHomotopy.simpleUnder_attachCone_base`,
  `TopComb.SimpleHomotopy.simpleUnder_attachCone_map`: the behaviour under collapses and
  isomorphisms of `K`;
* `TopComb.SimpleHomotopy.simpleUnder_attachCone_coneOn`: if `f` is an inclusion, the result is `K`
  with a cone over the subcomplex.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve

namespace TopComb.SimpleHomotopy

/-! ### Simple classes under a space -/

section Under

variable {X : Type*} [TopologicalSpace X] {α β γ : Type} {A : PreAbstractSimplicialComplex α}
  {B : PreAbstractSimplicialComplex β} {C : PreAbstractSimplicialComplex γ}

/-- The classes `i : X → |A|` and `i' : X → |B|` differ by a simple class `|A| → |B|`. -/
def SimpleUnder (i : Cls X (Poly A)) (i' : Cls X (Poly B)) : Prop :=
  ∃ φ, IsSimple A B φ ∧ φ ⊚ i = i'

theorem SimpleUnder.refl (hA : A.faces.Finite) (i : Cls X (Poly A)) : SimpleUnder i i :=
  ⟨_, .refl hA, one_comp i⟩

theorem SimpleUnder.symm {i : Cls X (Poly A)} {i' : Cls X (Poly B)} (h : SimpleUnder i i') :
    SimpleUnder i' i := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨ψ, hψ, h, -⟩ := hφ.exists_inv
  exact ⟨ψ, hψ, by rw [comp_comp_eq h, one_comp]⟩

theorem SimpleUnder.trans {i : Cls X (Poly A)} {i' : Cls X (Poly B)} {i'' : Cls X (Poly C)}
    (h : SimpleUnder i i') (h' : SimpleUnder i' i'') : SimpleUnder i i'' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨ψ, hψ, rfl⟩ := h'
  exact ⟨ψ ⊚ φ, hψ.comp hφ, comp_assoc _ _ _⟩

theorem SimpleUnder.comp_right {i : Cls X (Poly A)} {i' : Cls X (Poly B)} (h : SimpleUnder i i')
    {Z : Type*} [TopologicalSpace Z] (g : Cls Z X) : SimpleUnder (i ⊚ g) (i' ⊚ g) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨φ, hφ, (comp_assoc _ _ _).symm⟩

theorem IsSimple.simpleUnder {φ : Cls (Poly A) (Poly B)} (h : IsSimple A B φ)
    (i : Cls X (Poly A)) : SimpleUnder i (φ ⊚ i) := ⟨φ, h, rfl⟩

theorem simpleUnder_incl {A A' : PreAbstractSimplicialComplex α} (hA : A.faces.Finite)
    (h : CollapsesTo A A') (i : Cls X (Poly A')) : SimpleUnder i (cls (polyIncl h.le) ⊚ i) :=
  (IsSimple.incl hA h).simpleUnder i

/-- The class of a simplicial map is simple relative to a complex if and only if the class itself
is simple. -/
theorem SimpleUnder.isSimple_iff {i : Cls (Poly C) (Poly A)} {i' : Cls (Poly C) (Poly B)}
    (h : SimpleUnder i i') : IsSimple C A i ↔ IsSimple C B i' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨fun h => hφ.comp h, fun h => h.of_comp_left hφ⟩

end Under

/-! ### Cones over subcomplexes -/

section Cones

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {M M' T : PreAbstractSimplicialComplex ι}

theorem finite_sup_coneOn (hM : M.faces.Finite) (hT : T ≤ M) (v : ι) :
    (M ⊔ coneOn T v).faces.Finite :=
  hM.union (finite_faces_coneOn (hM.subset hT) v)

theorem map_coneOn (g : ι → κ) (T : PreAbstractSimplicialComplex ι) (v : ι) :
    (coneOn T v).map g = coneOn (T.map g) (g v) := SetLike.ext fun σ => by
  rw [mem_map_iff, mem_coneOn_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rcases mem_coneOn_iff.1 hτ with hτ | rfl | ⟨ρ, hρ, rfl⟩
    · exact .inl (mem_map_iff.2 ⟨τ, hτ, rfl⟩)
    · exact .inr (.inl (by simp))
    · exact .inr (.inr ⟨_, mem_map_iff.2 ⟨ρ, hρ, rfl⟩, by rw [Finset.image_insert]⟩)
  · rintro (h | rfl | ⟨ρ, hρ, rfl⟩)
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 h
      exact ⟨τ, mem_coneOn_iff.2 (.inl hτ), rfl⟩
    · exact ⟨{v}, mem_coneOn_iff.2 (.inr (.inl rfl)), by simp⟩
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 hρ
      exact ⟨insert v τ, mem_coneOn_iff.2 (.inr (.inr ⟨τ, hτ, rfl⟩)), by rw [Finset.image_insert]⟩

omit [DecidableEq ι] in
theorem map_mono' (g : ι → κ) (h : M ≤ M') : M.map g ≤ M'.map g := fun σ hσ => by
  obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 hσ
  exact mem_map_iff.2 ⟨τ, h hτ, rfl⟩

omit [DecidableEq ι] in
theorem map_sup' (g : ι → κ) (M N : PreAbstractSimplicialComplex ι) :
    (M ⊔ N).map g = M.map g ⊔ N.map g := SetLike.ext fun σ => by
  rw [mem_map_iff]
  constructor
  · rintro ⟨τ, hτ | hτ, rfl⟩
    · exact .inl (mem_map_iff.2 ⟨τ, hτ, rfl⟩)
    · exact .inr (mem_map_iff.2 ⟨τ, hτ, rfl⟩)
  · rintro (h | h)
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 h
      exact ⟨τ, .inl hτ, rfl⟩
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 h
      exact ⟨τ, .inr hτ, rfl⟩

omit [DecidableEq ι] in
theorem notMem_of_singleton_notMem' {v : ι} (hv : ({v} : Finset ι) ∉ M) {σ : Finset ι}
    (hσ : σ ∈ M) : v ∉ σ := fun h =>
  hv (mem_of_subset hσ (Finset.singleton_subset_iff.2 h) (Finset.singleton_nonempty v))

/-- A collapse of the complex to which a cone is attached. -/
theorem collapsesTo_sup_coneOn_left (h : CollapsesTo M M') (hT : T ≤ M') {v : ι}
    (hv : ({v} : Finset ι) ∉ M) : CollapsesTo (M ⊔ coneOn T v) (M' ⊔ coneOn T v) :=
  collapsesTo_sup h _ fun σ hσ hσ' => by
    rcases mem_coneOn_iff.1 hσ' with h' | rfl | ⟨τ, -, rfl⟩
    · exact hT h'
    · exact (hv hσ).elim
    · exact (notMem_of_singleton_notMem' hv hσ (Finset.mem_insert_self _ _)).elim

end Cones

/-! ### The model -/

section Model

variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- The complex `K` with a cone over `S` attached along the simplicial map `f : S → K`: the mapping
cylinder of `f` with a cone over its upper end. -/
def attachCone (f : α → β) (S : PreAbstractSimplicialComplex α)
    (K : PreAbstractSimplicialComplex β) : PreAbstractSimplicialComplex ((α ⊕ β) ⊕ Unit) :=
  (cyl f S K).map Sum.inl ⊔ coneOn ((S.map Sum.inl).map Sum.inl) (Sum.inr ())

variable {f : α → β} {S : PreAbstractSimplicialComplex α} {K K' : PreAbstractSimplicialComplex β}

theorem map_map_inl_le (hf : MapsFaces f S K) :
    (S.map (Sum.inl : α → α ⊕ β)).map (Sum.inl : _ → (α ⊕ β) ⊕ Unit) ≤
      (cyl f S K).map Sum.inl := map_mono' _ (map_inl_le_cyl hf)

theorem singleton_inr_notMem {ι : Type*} [DecidableEq ι] (M : PreAbstractSimplicialComplex ι) :
    ({Sum.inr ()} : Finset (ι ⊕ Unit)) ∉ M.map Sum.inl := fun h => by
  have h₁ := (mem_map_inl.1 h).2
  exact Finset.notMem_empty () (h₁ ▸ by simp)

theorem finite_attachCone (hS : S.faces.Finite) (hK : K.faces.Finite) (hf : MapsFaces f S K) :
    (attachCone f S K).faces.Finite :=
  finite_sup_coneOn (finite_faces_map (finite_cyl hS hK) _) (map_map_inl_le hf) _

theorem mapsFaces_attachIncl : MapsFaces (fun b : β => (Sum.inl (Sum.inr b) : (α ⊕ β) ⊕ Unit)) K
    (attachCone f S K) := fun σ hσ => by
  have h : σ.image (fun b : β => (Sum.inl (Sum.inr b) : (α ⊕ β) ⊕ Unit)) =
      (σ.image Sum.inr).image Sum.inl := (Finset.image_image).symm
  rw [h]
  exact .inl (mem_map_iff.2 ⟨_, map_inr_le_cyl (mem_map_iff.2 ⟨σ, hσ, rfl⟩), rfl⟩)

/-- The inclusion of `|K|` into the polyhedron of `attachCone f S K`. -/
def attachIncl (f : α → β) (S : PreAbstractSimplicialComplex α)
    (K : PreAbstractSimplicialComplex β) : Cls (Poly K) (Poly (attachCone f S K)) :=
  cls (polyMap _ (mapsFaces_attachIncl (f := f) (S := S) (K := K)))

/-- Enlarging `S` to a complex which collapses to `S`. -/
theorem simpleUnder_attachCone_restrict {W W' : PreAbstractSimplicialComplex α}
    (hW : W.faces.Finite) (hK : K.faces.Finite) (hf : MapsFaces f W K) (h : CollapsesTo W W') :
    SimpleUnder (attachIncl f W' K) (attachIncl f W K) := by
  have h₁ : CollapsesTo (attachCone f W K)
      ((cyl f W K).map Sum.inl ⊔ coneOn ((W'.map Sum.inl).map Sum.inl) (Sum.inr ())) :=
    CollapsesTo.sup_coneOn (map_map_inl_le hf) (singleton_inr_notMem _)
      ((h.map _ Sum.inl_injective).map _ Sum.inl_injective)
  have h₂ : CollapsesTo _ (attachCone f W' K) :=
    collapsesTo_sup_coneOn_left ((collapsesTo_cyl hW hK h.le).map _ Sum.inl_injective)
      (map_map_inl_le fun σ hσ => hf σ (h.le hσ)) (singleton_inr_notMem _)
  exact ⟨_, .incl (finite_attachCone hW hK hf) (h₁.trans h₂), rfl⟩

omit [DecidableEq γ] in
theorem map_cyl (e : γ → α) (T : PreAbstractSimplicialComplex γ) :
    (cyl (f ∘ e) T K).map (Sum.map e id) = cyl f (T.map e) K := SetLike.ext fun s => by
  rw [mem_map_iff, mem_cyl]
  have hl : ∀ t : Finset (γ ⊕ β), (t.image (Sum.map e id)).toLeft = t.toLeft.image e := fun t => by
    ext; simp
  have hr : ∀ t : Finset (γ ⊕ β), (t.image (Sum.map e id)).toRight = t.toRight := fun t => by
    ext; simp
  constructor
  · rintro ⟨t, ⟨h₁, h₂, h₃⟩, rfl⟩
    rw [hl, hr, Finset.image_image]
    exact ⟨h₁.image _, fun h => mem_map_iff.2 ⟨_, h₂ (Finset.image_nonempty.1 h), rfl⟩, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨t, ht, ht'⟩ : ∃ t, Aug T t ∧ t.image e = s.toLeft := by
      rcases s.toLeft.eq_empty_or_nonempty with h | h
      · exact ⟨∅, aug_empty, by rw [h, Finset.image_empty]⟩
      · obtain ⟨t, ht, h⟩ := mem_map_iff.1 (h₂ h)
        exact ⟨t, aug_of_mem ht, h⟩
    have hs : (t.disjSum s.toRight).image (Sum.map e id) = s := by
      rw [← Finset.toLeft_disjSum_toRight (u := s), ← ht']
      ext (x | x) <;> simp
    refine ⟨t.disjSum s.toRight, ⟨?_, ?_, ?_⟩, hs⟩
    · exact Finset.image_nonempty.1 (hs.symm ▸ h₁)
    · rwa [Finset.toLeft_disjSum]
    · rwa [Finset.toLeft_disjSum, Finset.toRight_disjSum, ← Finset.image_image, ht']

theorem map_attachCone (e : γ → α) (T : PreAbstractSimplicialComplex γ) :
    (attachCone (f ∘ e) T K).map (Sum.map (Sum.map e id) id) = attachCone f (T.map e) K := by
  have h₁ : ∀ M : PreAbstractSimplicialComplex (γ ⊕ β),
      (M.map (Sum.inl : _ → _ ⊕ Unit)).map (Sum.map (Sum.map e id) id) =
        (M.map (Sum.map e id)).map Sum.inl := fun M => by
    rw [map_map, map_map]
    rfl
  have h₂ : (T.map (Sum.inl : γ → γ ⊕ β)).map (Sum.map e id) = (T.map e).map Sum.inl := by
    rw [map_map, map_map]
    rfl
  rw [attachCone, map_sup', map_coneOn, h₁, h₁, map_cyl, h₂]
  rfl

/-- Replacing `S` by an isomorphic complex. -/
theorem simpleUnder_attachCone_relabel {T : PreAbstractSimplicialComplex γ} (hT : T.faces.Finite)
    (hK : K.faces.Finite) (e : γ → α) (he : Function.Injective e)
    (hf : MapsFaces (f ∘ e) T K) :
    SimpleUnder (attachIncl (f ∘ e) T K) (attachIncl f (T.map e) K) := by
  refine ⟨_, .of_iso (finite_attachCone hT hK hf) (Sum.map (Sum.map e id) id)
    ((he.sumMap Function.injective_id).sumMap Function.injective_id).injOn (map_attachCone e T)
    fun σ hσ => ?_, ?_⟩
  · rw [← map_attachCone]
    exact mem_map_iff.2 ⟨σ, hσ, rfl⟩
  · exact cls_polyMap_comp _ _

/-- **Extension of the attaching map.** If `W` collapses to an isomorphic copy of `T` and `F` is a
simplicial map of `W`, then `F` and its restriction to `T` give the same result up to simple
classes. -/
theorem simpleUnder_attachCone_of_collapsesTo {T : PreAbstractSimplicialComplex γ}
    {W : PreAbstractSimplicialComplex α} (hW : W.faces.Finite) (hK : K.faces.Finite)
    (hf : MapsFaces f W K) (e : γ → α) (he : Function.Injective e) (h : CollapsesTo W (T.map e)) :
    SimpleUnder (attachIncl (f ∘ e) T K) (attachIncl f W K) := by
  have hT : T.faces.Finite :=
    ((hW.subset h.le).preimage (Finset.image_injective he).injOn).subset fun σ hσ =>
      mem_map_iff.2 ⟨σ, hσ, rfl⟩
  exact (simpleUnder_attachCone_relabel hT hK e he
    (hf.comp fun σ hσ => h.le (mem_map_iff.2 ⟨σ, hσ, rfl⟩))).trans
      (simpleUnder_attachCone_restrict hW hK hf h)

/-- A collapse of `K`. -/
theorem simpleUnder_attachCone_base (hS : S.faces.Finite) (hK : K.faces.Finite)
    (hf : MapsFaces f S K') (h : CollapsesTo K K') :
    SimpleUnder (attachIncl f S K') (attachIncl f S K ⊚ cls (polyIncl h.le)) := by
  have h₁ : CollapsesTo (attachCone f S K) (attachCone f S K') :=
    collapsesTo_sup_coneOn_left ((collapsesTo_cyl_of_collapsesTo hS hK h).map _ Sum.inl_injective)
      (map_map_inl_le hf) (singleton_inr_notMem _)
  exact ⟨_, .incl (finite_attachCone hS hK fun σ hσ => h.le (hf σ hσ)) h₁, rfl⟩

theorem map_cyl_right (g : β → δ) (hg : Set.InjOn g {x | ({x} : Finset β) ∈ K})
    (hf : MapsFaces f S K) :
    (cyl f S K).map (Sum.map id g) = cyl (g ∘ f) S (K.map g) := SetLike.ext fun s => by
  rw [mem_map_iff, mem_cyl]
  have hl : ∀ t : Finset (α ⊕ β), (t.image (Sum.map id g)).toLeft = t.toLeft := fun t => by
    ext; simp
  have hr : ∀ t : Finset (α ⊕ β), (t.image (Sum.map id g)).toRight = t.toRight.image g :=
    fun t => by ext; simp
  constructor
  · rintro ⟨t, ⟨h₁, h₂, h₃⟩, rfl⟩
    rw [hl, hr, ← Finset.image_image, ← Finset.image_union]
    exact ⟨h₁.image _, h₂, fun h => mem_map_iff.2 ⟨_, h₃ (Finset.image_nonempty.1 h), rfl⟩⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨ρ, hρ, hρ'⟩ : s.toLeft.image (g ∘ f) ∪ s.toRight ∈ K.map g := by
      refine h₃ ?_
      obtain ⟨a | b, hx⟩ := h₁
      · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_toLeft.2 hx))⟩
      · exact ⟨b, Finset.mem_union_right _ (Finset.mem_toRight.2 hx)⟩
    have : Nonempty β := ⟨(nonempty_of_mem hρ).choose⟩
    let h := Function.invFunOn g {x | ({x} : Finset β) ∈ K}
    have hh : ∀ τ ∈ K, τ.image (h ∘ g) = τ := fun τ hτ => by
      conv_rhs => rw [← Finset.image_id (s := τ)]
      exact Finset.image_congr fun x hx => hg.leftInvOn_invFunOn
        (mem_of_subset hτ (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
    have hρh : (s.toLeft.image (g ∘ f) ∪ s.toRight).image h = ρ := by
      rw [← hρ', Finset.image_image, hh ρ hρ]
    have hsf : (s.toLeft.image (g ∘ f)).image h = s.toLeft.image f := by
      rcases s.toLeft.eq_empty_or_nonempty with h' | h'
      · rw [h', Finset.image_empty, Finset.image_empty, Finset.image_empty]
      · rw [← Finset.image_image, Finset.image_image, hh _ (hf _ (h₂ h'))]
    rw [Finset.image_union, hsf] at hρh
    have hs : (s.toLeft.disjSum (s.toRight.image h)).image (Sum.map id g) = s := by
      conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s)]
      have h₄ : (s.toRight.image h).image g = s.toRight := by
        rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := s.toRight)]
        refine Finset.image_congr fun y hy => ?_
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hρ' ▸ Finset.mem_union_right _ hy)
        exact congrArg g (hg.leftInvOn_invFunOn (mem_of_subset hρ (Finset.singleton_subset_iff.2 hb)
          (Finset.singleton_nonempty b)))
      conv_rhs => rw [← h₄]
      ext (x | x) <;> simp
    refine ⟨_, ⟨?_, ?_, ?_⟩, hs⟩
    · exact Finset.image_nonempty.1 (hs.symm ▸ h₁)
    · rwa [Finset.toLeft_disjSum]
    · rw [Finset.toLeft_disjSum, Finset.toRight_disjSum, hρh]
      exact aug_of_mem hρ

theorem map_attachCone_right (g : β → δ) (hg : Set.InjOn g {x | ({x} : Finset β) ∈ K})
    (hf : MapsFaces f S K) :
    (attachCone f S K).map (Sum.map (Sum.map id g) id) = attachCone (g ∘ f) S (K.map g) := by
  have h₁ : ∀ M : PreAbstractSimplicialComplex (α ⊕ β),
      (M.map (Sum.inl : _ → _ ⊕ Unit)).map (Sum.map (Sum.map id g) id) =
        (M.map (Sum.map id g)).map Sum.inl := fun M => by
    rw [map_map, map_map]
    rfl
  have h₂ : (S.map (Sum.inl : α → α ⊕ β)).map (Sum.map id g) = S.map Sum.inl := by
    rw [map_map]
    rfl
  rw [attachCone, map_sup', map_coneOn, h₁, h₁, map_cyl_right g hg hf, h₂]
  rfl

/-- Replacing `K` by an isomorphic complex. -/
theorem simpleUnder_attachCone_map (hS : S.faces.Finite) (hK : K.faces.Finite)
    (hf : MapsFaces f S K) (g : β → δ) (hg : Set.InjOn g {x | ({x} : Finset β) ∈ K}) :
    SimpleUnder (attachIncl f S K)
      (attachIncl (g ∘ f) S (K.map g) ⊚ cls (polyMap g (mapsFaces_map g K))) := by
  refine ⟨_, .of_iso (finite_attachCone hS hK hf) (Sum.map (Sum.map id g) id) ?_
    (map_attachCone_right g hg hf) fun σ hσ => ?_, ?_⟩
  · have hK' : ∀ b, ({Sum.inl (Sum.inr b)} : Finset ((α ⊕ β) ⊕ Unit)) ∈ attachCone f S K →
        ({b} : Finset β) ∈ K := fun b hb => by
      rcases hb with hb | hb
      · have h₁ : (({Sum.inl (Sum.inr b)} : Finset ((α ⊕ β) ⊕ Unit)).toLeft) = {Sum.inr b} := by
          ext; simp
        have h₂ : (({Sum.inr b} : Finset (α ⊕ β))).toLeft = ∅ := by ext; simp
        have h₃ : (({Sum.inr b} : Finset (α ⊕ β))).toRight = {b} := by ext; simp
        have h := (h₁ ▸ (mem_map_inl.1 hb).1 : ({Sum.inr b} : Finset (α ⊕ β)) ∈ cyl f S K).2.2
        rw [h₂, h₃, Finset.image_empty, Finset.empty_union] at h
        exact h (Finset.singleton_nonempty b)
      · exfalso
        rcases mem_coneOn_iff.1 hb with h | h | ⟨τ, -, h⟩
        · obtain ⟨σ, hσ, h⟩ := mem_map_iff.1 h
          obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 hσ
          have h' : Sum.inl (Sum.inr b) ∈
              (σ.image (Sum.inl : α → α ⊕ β)).image (Sum.inl : _ → _ ⊕ Unit) :=
            h ▸ Finset.mem_singleton_self _
          simp at h'
        · exact absurd (Finset.singleton_injective h) (by simp)
        · have h' : (Sum.inr () : (α ⊕ β) ⊕ Unit) ∈ ({Sum.inl (Sum.inr b)} : Finset _) :=
            h ▸ Finset.mem_insert_self _ _
          simp at h'
    rintro ((a | b) | ⟨⟩) hx ((a' | b') | ⟨⟩) hy hxy
    · simpa using hxy
    · simp at hxy
    · simp at hxy
    · simp at hxy
    · simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq] at hxy
      rw [hg (hK' _ hx) (hK' _ hy) hxy]
    · simp at hxy
    · simp at hxy
    · simp at hxy
    · rfl
  · rw [← map_attachCone_right g hg hf]
    exact mem_map_iff.2 ⟨σ, hσ, rfl⟩
  · rw [attachIncl, attachIncl, cls_polyMap_comp, cls_polyMap_comp]
    rfl

/-- **Attaching a cone along an inclusion.** The result is `K` with a cone over the subcomplex. -/
theorem simpleUnder_attachCone_coneOn {T : PreAbstractSimplicialComplex β} (hK : K.faces.Finite)
    (hT : T ≤ K) {v : β} (hv : ({v} : Finset β) ∉ K) :
    SimpleUnder (attachIncl id T K) (cls (polyIncl (le_sup_left : K ≤ K ⊔ coneOn T v))) := by
  have hTf : T.faces.Finite := hK.subset hT
  have hid : MapsFaces id T K := fun σ hσ => by rw [Finset.image_id]; exact hT hσ
  have hZ : cyl id T T ≤ cyl id T K := cyl_mono le_rfl hT
  have hW : ((cyl id T K).map Sum.inl ⊔ coneOn ((cyl id T T).map Sum.inl) (Sum.inr ())).faces.Finite
      := finite_sup_coneOn (finite_faces_map (finite_cyl hTf hK) _) (map_mono' _ hZ) _
  have h₁ : CollapsesTo
      ((cyl id T K).map Sum.inl ⊔ coneOn ((cyl id T T).map Sum.inl) (Sum.inr ()))
      (attachCone id T K) :=
    CollapsesTo.sup_coneOn (map_mono' _ hZ) (singleton_inr_notMem _)
      ((collapsesTo_cyl_id hTf).map _ Sum.inl_injective)
  have h₂ : CollapsesTo
      ((cyl id T K).map Sum.inl ⊔ coneOn ((cyl id T T).map Sum.inl) (Sum.inr ()))
      ((K.map Sum.inr).map Sum.inl ⊔ coneOn ((T.map Sum.inr).map Sum.inl) (Sum.inr ())) :=
    (CollapsesTo.sup_coneOn (map_mono' _ hZ) (singleton_inr_notMem _)
      ((collapsesTo_cyl_base hTf hTf).map _ Sum.inl_injective)).trans
      (collapsesTo_sup_coneOn_left ((collapsesTo_cyl_base hTf hK).map _ Sum.inl_injective)
        (map_mono' _ (map_mono' _ hT)) (singleton_inr_notMem _))
  let g : β → (β ⊕ β) ⊕ Unit := fun x => if x = v then .inr () else .inl (.inr x)
  have hgv : g v = .inr () := ite_eq_left rfl
  have hgne : ∀ x, x ≠ v → g x = .inl (.inr x) := fun x hx => ite_eq_right hx
  have hginj : Function.Injective g := fun x y hxy => by
    by_cases hx : x = v
    · by_cases hy : y = v
      · rw [hx, hy]
      · rw [hx, hgv, hgne y hy] at hxy
        simp at hxy
    · by_cases hy : y = v
      · rw [hy, hgv, hgne x hx] at hxy
        simp at hxy
      · rw [hgne x hx, hgne y hy] at hxy
        simpa using hxy
  have hgK : ∀ {M}, M ≤ K → M.map g = (M.map Sum.inr).map Sum.inl := fun {M} hM =>
    SetLike.ext fun σ => by
      have h : ∀ τ ∈ M, τ.image g = (τ.image (Sum.inr : β → β ⊕ β)).image Sum.inl := fun τ hτ => by
        rw [Finset.image_image]
        exact Finset.image_congr fun x hx => hgne x fun h =>
          notMem_of_singleton_notMem' hv (hM hτ) (h ▸ hx)
      rw [map_map, mem_map_iff, mem_map_iff]
      exact ⟨fun ⟨τ, hτ, h'⟩ => ⟨τ, hτ, by rw [← h', h τ hτ, Finset.image_image]⟩,
        fun ⟨τ, hτ, h'⟩ => ⟨τ, hτ, by rw [← h', h τ hτ, Finset.image_image]⟩⟩
  have hg : (K ⊔ coneOn T v).map g =
      (K.map Sum.inr).map Sum.inl ⊔ coneOn ((T.map Sum.inr).map Sum.inl) (Sum.inr ()) := by
    rw [map_sup', map_coneOn, hgK le_rfl, hgK hT, hgv]
  have hgm : MapsFaces g (K ⊔ coneOn T v)
      ((K.map Sum.inr).map Sum.inl ⊔ coneOn ((T.map Sum.inr).map Sum.inl) (Sum.inr ())) :=
    fun σ hσ => hg ▸ mem_map_iff.2 ⟨σ, hσ, rfl⟩
  have e₁ := simpleUnder_incl hW h₁ (attachIncl id T K)
  have e₂ := (IsSimple.of_iso (finite_sup_coneOn hK hT v) g hginj.injOn hg hgm).simpleUnder
    (cls (polyIncl (le_sup_left : K ≤ K ⊔ coneOn T v)))
  have e₃ := simpleUnder_incl hW h₂
    (cls (polyMap g hgm) ⊚ cls (polyIncl (le_sup_left : K ≤ K ⊔ coneOn T v)))
  have e : cls (polyIncl h₁.le) ⊚ attachIncl id T K = cls (polyIncl h₂.le) ⊚ cls (polyMap g hgm) ⊚
      cls (polyIncl (le_sup_left : K ≤ K ⊔ coneOn T v)) := by
    refine congrArg cls (polyMap_congr
      (fun σ hσ => h₁.le (mapsFaces_attachIncl σ hσ)) (fun σ hσ => h₂.le (hgm σ (.inl hσ)))
      fun x hx => ?_)
    exact (hgne x fun h => hv (h ▸ hx)).symm
  rw [e] at e₁
  exact e₁.trans (e₂.trans e₃).symm

end Model

end TopComb.SimpleHomotopy
