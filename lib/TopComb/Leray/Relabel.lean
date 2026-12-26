module

public import TopComb.Leray.Basic

/-!
# Leray complexes and injective maps of the vertices

The chains of `TopComb.SetChain` use a linear order of the vertices for the signs. This file shows
that the vanishing of homology and the Leray property do not depend on the order, and more generally
that they are compatible with injective maps of the vertices.

* `TopComb.Leray.acyc_image_iff`: a complex and its image under an injective map of the vertices
  have vanishing homology in the same degrees;
* `TopComb.Leray.isLeray_preimage_iff`: for an injective map `f` and a complex `T` whose vertices
  are in the range of `f`, the complex `{s | f(s) ∈ T}` is `d`-Leray if and only if `T` is;
* `TopComb.Leray.isLeray_image_iff`: a complex is `d`-Leray if and only if its image is;
* `TopComb.Leray.isLeray_congr_order`: the Leray property for two linear orders of the vertices.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {R : Type*} [CommRing R]

theorem toFinset_sort_map (f : α → β) (s : Finset α) :
    ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by
  ext x
  simp

variable (R) in
/-- The image of a face under an injective map of vertices is, up to sign, a face. -/
theorem chainMap_single_eq {f : α → β} (hf : Function.Injective f) (s : Finset α) :
    ∃ ε : R, ε * ε = 1 ∧ ∀ r, chainMap R f (single s r) = single (s.image f) (r * ε) := by
  let l := (s.sort (· ≤ ·)).map f
  have hl : l.Nodup := (s.sort_nodup (· ≤ ·)).map hf
  refine ⟨oriented R l l.toFinset, ?_, fun r => ?_⟩
  · rcases oriented_apply_toFinset_eq_or R hl with h | h <;> rw [h] <;> ring
  · have h : oriented R l = oriented R l l.toFinset • single l.toFinset 1 := oriented_eq_smul R l
    rw [chainMap_single, ← toFinset_sort_map f s]
    change r • oriented R l = _
    rw [h, smul_smul, smul_single, smul_eq_mul, mul_one]
    simp [l]

/-- **Injective maps of the vertices.** A complex and its image have vanishing reduced homology in
the same degrees. -/
theorem acyc_image_iff {f : α → β} (hf : Function.Injective f) {S : Set (Finset α)} {n : ℕ} :
    Acyc R (Finset.image f '' S) n ↔ Acyc R S n := by
  classical
  have hinj : Function.Injective (Finset.image f) := Finset.image_injective hf
  choose ε hε hεf using chainMap_single_eq R hf
  have happ : ∀ (c : Finset α →₀ R) (s : Finset α), chainMap R f c (s.image f) = c s * ε s := by
    intro c s
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, add_mul]
    | single t r =>
      rw [hεf, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : t = s
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hinj h'), zero_mul]
  have hker : ∀ c, chainMap R f c = 0 → c = 0 := by
    intro c hc
    ext s
    have h1 := happ c s
    rw [hc, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [Finsupp.coe_zero, Pi.zero_apply, ← mul_one (c s), ← hε s, ← mul_assoc, ← h1, zero_mul]
  have hsurj : ∀ m (y : Finset β →₀ R), supp R (Finset.image f '' S) m y →
      ∃ c, supp R S m c ∧ chainMap R f c = y := by
    intro m y hy
    have h1 : Finsupp.supported R R (faces (Finset.image f '' S) m) ≤
        (Finsupp.supported R R (faces S m)).map (chainMap R f) := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨s, hs, rfl⟩, hm⟩, rfl⟩
      rw [card_image_of_injective _ hf] at hm
      refine ⟨single s (ε s), Finsupp.single_mem_supported R _ ⟨hs, hm⟩, ?_⟩
      rw [hεf, hε]
    obtain ⟨c, hc, hcy⟩ := h1 hy
    exact ⟨c, hc, hcy⟩
  have hsupp : ∀ m (c : Finset α →₀ R), supp R S m c →
      supp R (Finset.image f '' S) m (chainMap R f c) := fun m c hc =>
    supp_chainMap R hf (fun s hs => Set.mem_image_of_mem _ hs) hc
  constructor
  · intro h z hz hbz
    obtain ⟨y, hy, hyz⟩ := h _ (hsupp n z hz) (by rw [bd_chainMap R hf, hbz, map_zero])
    obtain ⟨c, hc, rfl⟩ := hsurj _ y hy
    refine ⟨c, hc, sub_eq_zero.1 (hker _ ?_)⟩
    rw [map_sub, ← bd_chainMap R hf, hyz, sub_self]
  · intro h z hz hbz
    obtain ⟨c, hc, rfl⟩ := hsurj _ z hz
    obtain ⟨y, hy, hyc⟩ := h c hc (hker _ (by rw [← bd_chainMap R hf, hbz]))
    exact ⟨chainMap R f y, hsupp _ y hy, by rw [bd_chainMap R hf, hyc]⟩

/-- The preimage of a complex under a map of vertices. -/
def preimage (f : α → β) (T : Set (Finset β)) : Set (Finset α) := {s | s.image f ∈ T}

omit [LinearOrder α] in
theorem mem_preimage {f : α → β} {T : Set (Finset β)} {s : Finset α} :
    s ∈ preimage f T ↔ s.image f ∈ T := Iff.rfl

omit [LinearOrder α] in
theorem isLowerSet_preimage {T : Set (Finset β)} (hT : IsLowerSet T) (f : α → β) :
    IsLowerSet (preimage f T) := fun _ _ hba ha => hT (image_subset_image hba) ha

omit [LinearOrder α] in
theorem image_induced_preimage (f : α → β) (T : Set (Finset β)) (W : Finset α) :
    Finset.image f '' induced (preimage f T) W = induced T (W.image f) := by
  classical
  ext t
  constructor
  · rintro ⟨s, ⟨hs, hsW⟩, rfl⟩
    exact ⟨hs, image_subset_image hsW⟩
  · rintro ⟨ht, htW⟩
    obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 htW
    exact ⟨s, ⟨ht, by simpa using hs⟩, rfl⟩

/-- The preimage of a `d`-Leray complex under an injective map of vertices is `d`-Leray. -/
theorem IsLeray.preimage {d : ℕ} {T : Set (Finset β)} (h : IsLeray R d T) {f : α → β}
    (hf : Function.Injective f) : IsLeray R d (preimage f T) := by
  rw [isLeray_iff_acyc] at h ⊢
  intro W n hn
  rw [← acyc_image_iff hf, image_induced_preimage]
  exact h _ n hn

/-- For an injective map `f`, a complex `T` whose vertices lie in the range of `f` is `d`-Leray if
and only if the complex `{s | f(s) ∈ T}` is `d`-Leray. -/
theorem isLeray_preimage_iff {d : ℕ} {T : Set (Finset β)} {f : α → β} (hf : Function.Injective f)
    (hT : ∀ t ∈ T, (t : Set β) ⊆ Set.range f) : IsLeray R d (preimage f T) ↔ IsLeray R d T := by
  classical
  refine ⟨fun h => ?_, fun h => h.preimage hf⟩
  rw [isLeray_iff_acyc] at h ⊢
  intro W n hn
  have h1 : induced T W = induced T ((W.preimage f hf.injOn).image f) := by
    ext t
    refine and_congr_right fun ht => ⟨fun htW x hx => ?_, fun htW => htW.trans ?_⟩
    · obtain ⟨y, rfl⟩ := hT t ht hx
      exact mem_image_of_mem f (Finset.mem_preimage.2 (htW hx))
    · exact image_subset_iff.2 fun x hx => Finset.mem_preimage.1 hx
  rw [h1, ← image_induced_preimage, acyc_image_iff hf]
  exact h _ n hn

/-- The image of a complex under an injective map of vertices is `d`-Leray if and only if the
complex is. -/
theorem isLeray_image_iff {d : ℕ} {S : Set (Finset α)} {f : α → β} (hf : Function.Injective f) :
    IsLeray R d (Finset.image f '' S) ↔ IsLeray R d S := by
  classical
  rw [← isLeray_preimage_iff hf]
  · have h : Leray.preimage f (Finset.image f '' S) = S := by
      ext s
      exact (Finset.image_injective hf).mem_set_image
    rw [h]
  · rintro _ ⟨s, -, rfl⟩ x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨y, rfl⟩

omit [LinearOrder α] in
theorem isLowerSet_image {S : Set (Finset α)} (hS : IsLowerSet S) (f : α → β) :
    IsLowerSet (Finset.image f '' S) := by
  classical
  rintro _ t ht ⟨s, hs, rfl⟩
  obtain ⟨s', hs', rfl⟩ := subset_image_iff.1 ht
  exact ⟨s', hS (by simpa using hs') hs, rfl⟩

/-- **The Leray property does not depend on the order of the vertices.** -/
theorem isLeray_congr_order {γ : Type*} (o o' : LinearOrder γ) {d : ℕ} {S : Set (Finset γ)} :
    @IsLeray γ o R _ d S ↔ @IsLeray γ o' R _ d S := by
  have h := @isLeray_preimage_iff γ γ o o' R _ d S id Function.injective_id
    fun t _ x _ => ⟨x, rfl⟩
  have h1 : @preimage γ γ o' id S = S := by
    ext s
    exact (iff_of_eq (congrArg (· ∈ S) (@Finset.image_id γ s _)))
  rwa [h1] at h

end TopComb.Leray
