module

public import TopComb.TransformationGroups.OrbitSpace

/-!
# Extending a map over the saturation of a closed set

In the extension argument of Kushkuley and Balanov, Chapter 1, §1.3, an equivariant
map is already given on a closed invariant set E. To adjoin a closed set D and its
translates, it suffices to agree on the overlap and check equivariance in D outside E.
-/

@[expose] public section

open Set Pointwise

namespace TopComb

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem glue_closed_union {E S : Set X} (hE : IsClosed E) (hS : IsClosed S)
    (f : C(E, Y)) (t : C(S, Y))
    (ht : ∀ x : X, ∀ hx : x ∈ S, ∀ h : x ∈ E, t ⟨x, hx⟩ = f ⟨x, h⟩) :
    ∃ F : C(↥(E ∪ S), Y), (∀ x : X, ∀ h : x ∈ E, ∀ hx, F ⟨x, hx⟩ = f ⟨x, h⟩) ∧
      (∀ x : X, ∀ h : x ∈ S, ∀ hx, F ⟨x, hx⟩ = t ⟨x, h⟩) := by
  classical
  let F (x : ↥(E ∪ S)) := if h : (x : X) ∈ E then f ⟨x, h⟩ else t ⟨x, x.2.resolve_left h⟩
  have hF (x : X) (h : x ∈ E) (hx) : F ⟨x, hx⟩ = f ⟨x, h⟩ := dite_eq_left h
  have hT (x : X) (h : x ∈ S) (hx) : F ⟨x, hx⟩ = t ⟨x, h⟩ := by
    by_cases he : x ∈ E
    · exact (hF x he hx).trans (ht x h he).symm
    · exact dite_eq_right he
  refine ⟨⟨F, ?_⟩, hF, hT⟩
  have h1 : ContinuousOn F (Subtype.val ⁻¹' E) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x => x.2))).congr fun x => (hF _ x.2 _).symm
  have h2 : ContinuousOn F (Subtype.val ⁻¹' S) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (t.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x => x.2))).congr fun x => (hT _ x.2 _).symm
  have hc := h1.union_of_isClosed h2 (hE.preimage continuous_subtype_val)
    (hS.preimage continuous_subtype_val)
  rwa [← preimage_union, Subtype.coe_preimage_self, continuousOn_univ] at hc

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]

/-- Glue a partial extension to the prescribed equivariant map and its translates.
Equivariance on the overlap follows from agreement with the prescribed map. -/
theorem exists_extension_union_saturation (E D : Set X) (hE : IsClosed E)
    (hi : ∀ g : G, ∀ a ∈ E, g • a ∈ E) (hD : IsClosed D)
    (f : C(E, Y)) (hf : ∀ g : G, ∀ a : E, f ⟨g • (a : X), hi g a a.2⟩ = g • f a)
    (t : C(D, Y))
    (ht : ∀ x : X, ∀ hx : x ∈ D, ∀ h : x ∈ E, t ⟨x, hx⟩ = f ⟨x, h⟩)
    (hg : ∀ (g : G) (x : D) (_ : (x : X) ∉ E) (h : g • (x : X) ∈ D),
      t ⟨g • (x : X), h⟩ = g • t x) :
    ∃ (hu : ∀ g : G, ∀ a ∈ E ∪ (univ : Set G) • D, g • a ∈ E ∪ (univ : Set G) • D)
      (F : C(↥(E ∪ (univ : Set G) • D), Y)),
      (∀ g : G, ∀ a : ↥(E ∪ (univ : Set G) • D), F ⟨g • (a : X), hu g a a.2⟩ = g • F a) ∧
        ∀ a : E, F ⟨a, Or.inl a.2⟩ = f a := by
  let S := (univ : Set G) • D
  obtain ⟨T, ⟨hTG, hTD⟩, -⟩ := existsUnique_equivariant_extension_of_isClosed hD t
    fun g x hx => by
      by_cases he : (x : X) ∈ E
      · rw [ht _ hx (hi g x he), ht _ x.2 he, hf g ⟨x, he⟩]
      exact hg g x he hx
  have hover (x : X) (hx : x ∈ S) (h : x ∈ E) : T ⟨x, hx⟩ = f ⟨x, h⟩ := by
    obtain ⟨g, -, y, hy, hgy⟩ := Set.mem_smul.mp hx
    subst x
    have hyS : y ∈ S := by simpa using smul_mem_smul (mem_univ (1 : G)) hy
    have hyE : y ∈ E := by simpa using hi g⁻¹ _ h
    rw [hTG g ⟨y, hyS⟩ _ rfl, hTD ⟨y, hy⟩ _ rfl, ht _ hy hyE, hf g ⟨y, hyE⟩]
  obtain ⟨F, hF, hT⟩ := glue_closed_union hE (isClosed_univ_smul_of_compactSpace hD) f T hover
  have hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S := by
    rintro g _ ⟨a, -, x, hx, rfl⟩
    exact ⟨g * a, mem_univ _, x, hx, mul_smul _ _ _⟩
  have hu : ∀ g : G, ∀ a ∈ E ∪ S, g • a ∈ E ∪ S :=
    fun g a ha => Or.imp (hi g a) (hS g a) ha
  refine ⟨hu, F, fun g a => ?_, fun a => hF a a.2 _⟩
  rcases a with ⟨x, hx⟩
  rcases hx with hx | hx
  · exact (hF _ (hi g x hx) _).trans ((hf g ⟨x, hx⟩).trans (congrArg (g • ·) (hF x hx _).symm))
  · exact (hT _ (hS g x hx) _).trans ((hTG g ⟨x, hx⟩ _ rfl).trans
      (congrArg (g • ·) (hT x hx _).symm))

end TopComb
