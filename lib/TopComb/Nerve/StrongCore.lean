module

public import TopComb.Nerve.FacetNerve

/-!
# Iterating the facet nerve

Barmak and Minian, *Strong homotopy types, nerves and collapses*, Lemma 3.6,
Proposition 3.7 and Theorem 3.8. The double nerve strictly decreases the
number of vertices until the complex is minimal. The resulting minimal
complex is a core, and the complex is strongly collapsible precisely when
some positive iterate of the nerve is a point.
-/

@[expose] public section

noncomputable section

open scoped Classical
open PreAbstractSimplicialComplex

namespace TopComb.FacetNerve

universe u

section Deletions

variable {α β : Type*} {K L : PreAbstractSimplicialComplex α}

/-- Deleting a dominated vertex preserves strong homotopy type. -/
theorem Deletes.sameStrongHomotopyType (h : Deletes K L) : SameStrongHomotopyType K L := by
  obtain ⟨v, w, -, hne, hd, rfl⟩ := h
  let f (x : α) := if x = v then w else x
  have he : ∀ s ∈ K, s.image f ∪ s ∈ K := by
    intro s hs
    by_cases hv : v ∈ s
    · refine (K.isRelLowerSet_faces (hd s hs hv)).2
        (Finset.union_subset ?_ (Finset.subset_insert _ _)) ((K.isRelLowerSet_faces hs).1.inr)
      refine Finset.image_subset_iff.mpr fun x hx => ?_
      by_cases hxv : x = v <;> simp [f, hxv, hx]
    · have hi : s.image f = s :=
        (Finset.image_congr (g := id) fun x hx => ite_eq_right
          (fun h' : x = v => hv (h' ▸ hx))).trans Finset.image_id
      rwa [hi, Finset.union_idempotent]
  let r : SimplicialMap K (K.deletion {v}) := ⟨f, by
    intro s hs
    refine mem_deletion.mpr ⟨(K.isRelLowerSet_faces (he s hs)).2
      Finset.subset_union_left ((K.isRelLowerSet_faces hs).1.image _), ?_⟩
    rw [Finset.singleton_subset_iff]
    rintro hv
    obtain ⟨x, -, heq⟩ := Finset.mem_image.mp hv
    by_cases hxv : x = v <;> simp [f, hxv, hne] at heq⟩
  let i : SimplicialMap (K.deletion {v}) K := SimplicialMap.inclusion deletion_le
  refine ⟨r, i, .of_areContiguous ?_, .of_eqOn ?_⟩
  · intro s hs
    simpa only [r, i, SimplicialMap.coe_mk, SimplicialMap.coe_comp,
      SimplicialMap.coe_inclusion, Function.id_comp,
      SimplicialMap.coe_id, Finset.image_id] using he s hs
  · intro x hx
    have hxv : x ≠ v := by
      intro hxv
      subst x
      exact (mem_deletion.mp (mem_vertices.mp hx)).2 (Finset.Subset.refl _)
    simp [r, i, f, hxv]

theorem strong_type_of_strongCollapse (h : StrongCollapse K L) : SameStrongHomotopyType K L := by
  induction h with
  | refl => exact sameStrongHomotopyType_refl _
  | tail _ step ih => exact ih.trans step.sameStrongHomotopyType

theorem Deletes.map (h : Deletes K L) {f : α → β} (hf : Function.Injective f) :
    Deletes (K.map f) (L.map f) := by
  obtain ⟨v, w, hv, hw, hd, rfl⟩ := h
  refine ⟨f v, f w, singleton_mem_map_iff.mpr ⟨v, hv, rfl⟩,
    fun h' => hw (hf h'), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.mp hs
    intro hv'
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp hv'
    exact mem_map_iff.mpr ⟨insert w t, hd t ht (hf e ▸ hu), Finset.image_insert _ _ _⟩
  · apply SetLike.ext
    intro s
    rw [mem_deletion, Finset.singleton_subset_iff, mem_map_iff, mem_map_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht, hn⟩ := mem_deletion.mp ht
      refine ⟨⟨t, ht, rfl⟩, fun h' => ?_⟩
      obtain ⟨u, hu, e⟩ := Finset.mem_image.mp h'
      exact hn (Finset.singleton_subset_iff.mpr (hf e ▸ hu))
    · rintro ⟨⟨t, ht, rfl⟩, hn⟩
      exact ⟨t, mem_deletion.mpr ⟨ht, fun h' =>
        hn (Finset.mem_image_of_mem f (Finset.singleton_subset_iff.mp h'))⟩, rfl⟩

theorem strongCollapse_map (h : StrongCollapse K L) {f : α → β} (hf : Function.Injective f) :
    StrongCollapse (K.map f) (L.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.map hf)

end Deletions

section Minimal

variable {α β : Type*} (K : AbstractSimplicialComplex α)

/-- No vertex has all its incident facets containing some other vertex. -/
def IsMinimal : Prop :=
  ∀ v w : α, (∀ A : Facet K, v ∈ A.val → w ∈ A.val) → w = v

theorem fixed_of_contiguous (hm : IsMinimal K)
    {f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    (hc : AreContiguous (SimplicialMap.id _) f) : f = SimplicialMap.id _ := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [SimplicialMap.id_apply]
  apply hm
  intro A ha
  have h := hc (σ := A.val) A.property.1
  rw [SimplicialMap.coe_id, Finset.image_id] at h
  exact A.property.2 h Finset.subset_union_left
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

theorem fixed_of_sameContiguityClass (hm : IsMinimal K)
    {f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    (hc : SameContiguityClass (SimplicialMap.id _) f) : f = SimplicialMap.id _ := by
  rw [sameContiguityClass_def] at hc
  induction hc with
  | refl => rfl
  | tail _ step ih => exact fixed_of_contiguous K hm (ih ▸ step)

/-- Every strong equivalence between minimal complexes has a simplicial inverse. -/
theorem isomorphism_of_minimal (L : AbstractSimplicialComplex β)
    (hm : IsMinimal K) (hl : IsMinimal L)
    {f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : IsStrongHomotopyEquiv f) :
    ∃ g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex,
      g.comp f = SimplicialMap.id _ ∧ f.comp g = SimplicialMap.id _ := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact ⟨g, fixed_of_sameContiguityClass K hm h₁.symm,
    fixed_of_sameContiguityClass L hl h₂.symm⟩

theorem card_one_of_minimal (hm : IsMinimal K)
    (hc : K.toPreAbstractSimplicialComplex.IsStronglyCollapsible) : Nat.card α = 1 := by
  obtain ⟨v, hv, h⟩ := hc
  have he := fixed_of_sameContiguityClass K hm h
  refine Nat.card_eq_one_iff_exists.mpr ⟨v, fun w => ?_⟩
  simpa using (DFunLike.congr_fun he w).symm

theorem stronglyCollapsible_of_card_one (h : Nat.card α = 1) :
    K.toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  obtain ⟨v, hv⟩ := Nat.card_eq_one_iff_exists.mp h
  exact ⟨v, K.singleton_mem v, .of_eqOn fun x _ => by simp [hv x]⟩

variable [Finite α]

theorem minimal_iff_rep_surjective : IsMinimal K ↔ Function.Surjective (rep K) := by
  constructor
  · intro hm v
    exact ⟨extend K v, hm v _ fun A ha => (mem_family_iff K _ A).mp (mem_extend K ha)⟩
  · intro h v w hdom
    obtain ⟨F, rfl⟩ := h v
    obtain ⟨G, rfl⟩ := h w
    have hFG : F.val ⊆ G.val := fun A ha =>
      (mem_family_iff K _ A).mpr (hdom A ((mem_family_iff K _ A).mp ha))
    exact congrArg (rep K)
      (Subtype.ext (Finset.Subset.antisymm (F.property.2 G.property.1 hFG) hFG))

theorem minimal_iff_card_double :
    IsMinimal K ↔ Nat.card (Facet (nerve K)) = Nat.card α := by
  rw [minimal_iff_rep_surjective]
  exact ⟨fun h => Nat.card_eq_of_bijective _ ⟨rep_injective K, h⟩,
    fun h => ((Nat.bijective_iff_injective_and_card _).mpr ⟨rep_injective K, h⟩).2⟩

/-- Barmak–Minian, Lemma 3.6. -/
theorem minimal_iff_double_iso :
    IsMinimal K ↔ ∃ e : Facet (nerve K) ≃ α,
      ∀ s : Finset (Facet (nerve K)), s ∈ nerve (nerve K) ↔ s.image e ∈ K := by
  constructor
  · intro hm
    exact ⟨Equiv.ofBijective (rep K) ⟨rep_injective K, (minimal_iff_rep_surjective K).mp hm⟩,
      mem_double_iff K⟩
  · rintro ⟨e, -⟩
    exact (minimal_iff_card_double K).mpr (Nat.card_congr e)

end Minimal

theorem facet_card_one {α : Type*} [Finite α] (K : AbstractSimplicialComplex α)
    (h : Nat.card α = 1) : Nat.card (Facet K) = 1 := by
  obtain ⟨v, hv⟩ := Nat.card_eq_one_iff_exists.mp h
  obtain ⟨F, hF⟩ := extend_to_facet K (s := {v}) (K.singleton_mem v)
  refine Nat.card_eq_one_iff_exists.mpr ⟨F, fun G => ?_⟩
  have hGF : G.val ⊆ F.val := fun x _ => by
    rw [hv x]
    exact Finset.singleton_subset_iff.mp hF
  exact Subtype.ext (Finset.Subset.antisymm hGF (G.property.2 F.property.1 hGF))

/-- A finite complex packaged with its actual vertex type, so that the nerve
can be iterated without increasing the universe. -/
structure Complex where
  V : Type u
  space : AbstractSimplicialComplex V
  finiteV : Finite V

namespace Complex

instance (C : Complex) : Finite C.V := C.finiteV

/-- One application of the nerve operation. -/
def step (C : Complex) : Complex := ⟨Facet C.space, nerve C.space, inferInstance⟩

def iterate : ℕ → Complex.{u} → Complex.{u}
  | 0, C => C
  | n + 1, C => iterate n C.step

/-- A core is minimal, with an actual strong collapse onto an isomorphic copy. -/
def IsCore (C D : Complex.{u}) : Prop :=
  IsMinimal D.space ∧
    ∃ f : D.V → C.V, Function.Injective f ∧
      StrongCollapse C.space.toPreAbstractSimplicialComplex
        (D.space.toPreAbstractSimplicialComplex.map f)

theorem sameStrongHomotopyType_step_step (C : Complex) :
    SameStrongHomotopyType C.space.toPreAbstractSimplicialComplex
      C.step.step.space.toPreAbstractSimplicialComplex := by
  have h := sameStrongHomotopyType_double C.space
  convert h using 1 <;> rfl

theorem strongCollapse_step_step (C : Complex) :
    StrongCollapse C.space.toPreAbstractSimplicialComplex
      (C.step.step.space.toPreAbstractSimplicialComplex.map (rep C.space)) :=
  strongCollapse_double C.space

theorem lift_core (C D : Complex.{u}) (h : IsCore C.step.step D) : IsCore C D := by
  obtain ⟨hm, f, hf, h⟩ := h
  have hinj : Function.Injective (show C.step.step.V → C.V from rep C.space) := rep_injective _
  have hl := strongCollapse_map h hinj
  rw [map_map] at hl
  exact ⟨hm, rep C.space ∘ f, (rep_injective C.space).comp hf,
    (strongCollapse_step_step C).trans hl⟩

theorem card_step_step_lt (C : Complex) (h : ¬IsMinimal C.space) :
    Nat.card C.step.step.V < Nat.card C.V :=
  lt_of_le_of_ne (Nat.card_le_card_of_injective _ (rep_injective C.space))
    (mt (minimal_iff_card_double C.space).mpr h)

/-- Barmak–Minian, Proposition 3.7. Some even iterate of the nerve is a core. -/
theorem exists_even_iterate_core (C : Complex) :
    ∃ n : ℕ, IsCore C (iterate (2 * n) C) := by
  induction hk : Nat.card C.V using Nat.strong_induction_on generalizing C with
  | _ k ih =>
    by_cases hm : IsMinimal C.space
    · refine ⟨0, hm, id, Function.injective_id, ?_⟩
      change StrongCollapse C.space.toPreAbstractSimplicialComplex
        (C.space.toPreAbstractSimplicialComplex.map id)
      rw [map_id]
    · obtain ⟨n, hn⟩ := ih _ (hk ▸ card_step_step_lt C hm) C.step.step rfl
      refine ⟨n + 1, ?_⟩
      rw [Nat.mul_succ]
      exact lift_core C _ hn

theorem exists_positive_iterate_core (C : Complex) :
    ∃ n : ℕ, 0 < n ∧ IsCore C (iterate n C) := by
  obtain ⟨n, h⟩ := exists_even_iterate_core C.step.step
  exact ⟨2 * n + 2, Nat.succ_pos _, lift_core C _ h⟩

theorem sameStrongHomotopyType_even (C : Complex) (n : ℕ) :
    SameStrongHomotopyType C.space.toPreAbstractSimplicialComplex
      (iterate (2 * n) C).space.toPreAbstractSimplicialComplex := by
  induction n generalizing C with
  | zero => exact sameStrongHomotopyType_refl _
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (sameStrongHomotopyType_step_step C).trans (ih C.step.step)

theorem stronglyCollapsible_of_iterate_point (n : ℕ) (C : Complex)
    (h : Nat.card (iterate n C).V = 1) :
    C.space.toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  induction n using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    match n with
    | 0 => exact stronglyCollapsible_of_card_one C.space h
    | 1 =>
      have hc := stronglyCollapsible_of_card_one C.step.step.space (facet_card_one C.step.space h)
      exact hc.of_sameStrongHomotopyType (sameStrongHomotopyType_step_step C).symm
    | m + 2 =>
      have hc := ih m (by omega) C.step.step h
      exact hc.of_sameStrongHomotopyType (sameStrongHomotopyType_step_step C).symm

/-- Barmak–Minian, Theorem 3.8. This also holds for the empty complex. -/
theorem stronglyCollapsible_iff_iterate_point (C : Complex) :
    C.space.toPreAbstractSimplicialComplex.IsStronglyCollapsible ↔
      ∃ n : ℕ, 0 < n ∧ Nat.card (iterate n C).V = 1 := by
  constructor
  · intro hc
    obtain ⟨n, hm, -⟩ := exists_even_iterate_core C.step.step
    have he := (sameStrongHomotopyType_step_step C).trans
      (sameStrongHomotopyType_even C.step.step n)
    exact ⟨2 * n + 2, Nat.succ_pos _,
      card_one_of_minimal _ hm (hc.of_sameStrongHomotopyType he)⟩
  · rintro ⟨n, -, hn⟩
    exact stronglyCollapsible_of_iterate_point n C hn

end Complex

end TopComb.FacetNerve
