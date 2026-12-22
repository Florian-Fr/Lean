module

public import Mathlib.Order.Zorn
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Constructions

/-!
# Sections over dense open sets and free actions

When a projection admits local sections, a maximal section on an open subset has
dense domain. For a closed map the closure of its image meets every fiber, and over
the original domain there are no new limit points. Applied to the projection of a
free action, this gives quasi-fundamental domains without any dimension hypothesis.
-/

@[expose] public section

open Set

namespace TopComb

section Sections

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

/-- The image of a section on an open set, expressed without choosing an inverse. -/
def IsOpenSectionImage (p : X → B) (D : Set X) : Prop :=
  InjOn p D ∧ ∀ V : Set X, IsOpen V → IsOpen (p '' (D ∩ V))

theorem IsOpenSectionImage.isOpen {D : Set X} (hD : IsOpenSectionImage p D) :
    IsOpen (p '' D) := by
  simpa using hD.2 univ isOpen_univ

/-- Projecting a section image identifies it homeomorphically with an open subset
of the base. -/
theorem IsOpenSectionImage.isOpenEmbedding (hp : Continuous p) {D : Set X}
    (hD : IsOpenSectionImage p D) : Topology.IsOpenEmbedding (D.domRestrict p) := by
  refine .of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (hD.1 x.property y.property h)) ?_
  intro W hw
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hw
  change IsOpen ((fun x : D => p x) '' (Subtype.val ⁻¹' V))
  rw [← image_image, Subtype.image_preimage_coe]
  exact hD.2 V hv

/-- Any map admitting continuous local sections has a continuous section over a
dense open set. We construct a maximal section by ordering its images by inclusion. -/
theorem exists_dense_open_section_of_local_sections
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ s : U → X, Continuous s ∧ ∀ u : U, p (s u) = u) :
    ∃ D : Set X, IsOpenSectionImage p D ∧ Dense (p '' D) := by
  obtain ⟨D, hD, hmax⟩ := zorn_subset {D | IsOpenSectionImage p D} (by
    intro C hc hchain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ hs => subset_sUnion_of_mem hs⟩
    · intro x hx y hy hxy
      obtain ⟨S, hs, hxs⟩ := mem_sUnion.mp hx
      obtain ⟨T, ht, hyt⟩ := mem_sUnion.mp hy
      obtain ⟨W, hw, hsw, htw⟩ := hchain.directedOn S hs T ht
      exact (hc hw).1 (hsw hxs) (htw hyt) hxy
    · intro V hv
      rw [sUnion_eq_biUnion, iUnion_inter, image_iUnion]
      refine isOpen_iUnion fun S => ?_
      rw [iUnion_inter, image_iUnion]
      exact isOpen_iUnion fun hs => (hc hs).2 V hv)
  refine ⟨D, hD, ?_⟩
  intro b
  by_contra hb
  obtain ⟨U, hu, hbu, s, hs, he⟩ := h b
  let W : Set U := Subtype.val ⁻¹' (closure (p '' D))ᶜ
  have hw : IsOpen W := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  have hsep : ∀ x ∈ D, ∀ y ∈ s '' W, p x ≠ p y := by
    rintro x hx _ ⟨u, hwu, rfl⟩ heq
    exact hwu (subset_closure ⟨x, hx, heq.trans (he u)⟩)
  have hd : Disjoint D (s '' W) := disjoint_left.mpr fun x hx hy => hsep x hx x hy rfl
  have hnew : IsOpenSectionImage p (D ∪ s '' W) := by
    refine ⟨(injOn_union hd).mpr ⟨hD.1, ?_, hsep⟩, ?_⟩
    · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ huv
      exact congrArg s (Subtype.ext ((he u).symm.trans (huv.trans (he v))))
    · intro V hv
      rw [union_inter_distrib_right, image_union]
      apply (hD.2 V hv).union
      rw [← image_inter_preimage, image_image, show (fun u => p (s u)) = Subtype.val from funext he]
      exact hu.isOpenMap_subtype_val _ (hw.inter (hv.preimage hs))
  have hsub : s '' W ⊆ D := subset_union_right.trans (hmax hnew subset_union_left)
  exact hb (subset_closure ⟨s ⟨b, hbu⟩, hsub ⟨⟨b, hbu⟩, hb, rfl⟩, he _⟩)

/-- Over its open domain the section image is already relatively closed. -/
theorem IsOpenSectionImage.closure_inter_preimage [T2Space X] (hp : Continuous p)
    {D : Set X} (hD : IsOpenSectionImage p D) :
    closure D ∩ p ⁻¹' (p '' D) = D := by
  refine Subset.antisymm ?_ fun _ hx => ⟨subset_closure hx, mem_image_of_mem p hx⟩
  rintro x ⟨hxc, y, hy, hyx⟩
  suffices x = y by rwa [this]
  by_contra hne
  obtain ⟨U, V, hu, hv, hxu, hyv, hd⟩ := t2_separation hne
  obtain ⟨z, ⟨hzu, w, ⟨hw, hwv⟩, hwz⟩, hz⟩ := mem_closure_iff.mp hxc
    (U ∩ p ⁻¹' (p '' (D ∩ V))) (hu.inter ((hD.2 V hv).preimage hp))
    ⟨hxu, y, ⟨hy, hyv⟩, hyx⟩
  obtain rfl := hD.1 hw hz hwz
  exact disjoint_left.mp hd hzu hwv

end Sections

end TopComb
