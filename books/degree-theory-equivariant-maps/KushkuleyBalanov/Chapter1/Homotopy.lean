module

public import KushkuleyBalanov.Chapter1.Neighborhood
public import TopComb.TransformationGroups.HomotopyExpansion

/-!
# Chapter 1, §1.3. Partial homotopies and Borsuk expansion

For an equivariant Euclidean neighbourhood retract as target, a prescribed initial
map and an equivariant homotopy on a closed invariant subset extend to an equivariant
homotopy on the whole space. The expansion can be chosen stationary off any open
neighbourhood of the subset.
-/

@[expose] public section

open TopComb Set TopologicalSpace unitInterval

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] {A : Set X}
  (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (f : C(X, Y)) (H : C(A × I, Y))

/-- Partial equivariant homotopy starting at the restriction of the map (§1.3, p. 26). -/
def IsPartialHomotopy : Prop :=
  (∀ g : G, ∀ x, f (g • x) = g • f x) ∧
  (∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t)) ∧
  ∀ a : A, H (a, 0) = f a

/-- An expansion agrees with the partial homotopy and preserves the initial map on
the whole space (§1.3, p. 26). -/
def IsExpansion (G : Type*) [Group G] [MulAction G X] [MulAction G Y] (K : C(X × I, Y)) : Prop :=
  (∀ g : G, ∀ x t, K (g • x, t) = g • K (x, t)) ∧
  (∀ x, K (x, 0) = f x) ∧ ∀ (a : A) t, K (a.val, t) = H (a, t)

attribute [local instance] homotopyAction

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G X] [MetrizableSpace X]

/-- **Expansion by a neighbourhood extension** (Corollary 1.2). It suffices that
equivariant maps on the base and sides of the cylinder have equivariant extensions
to invariant open neighbourhoods. -/
theorem exists_expansion_of_neighborhood_extension (ha : IsClosed A)
    (h : IsPartialHomotopy hi f H)
    (hExt : ∀ F : C(homotopyDomain A {0}, Y), (∀ (g : G) (p : homotopyDomain A {0}),
      F ⟨g • p.val, smul_mem_homotopyDomain hi {0} g p p.2⟩ = g • F p) →
      ∃ (U : Set (X × I)) (_ : IsOpen U) (hu : homotopyDomain A {0} ⊆ U)
        (hiu : ∀ g : G, ∀ p ∈ U, g • p ∈ U) (L : C(U, Y)),
        (∀ (g : G) (p : U), L ⟨g • p.val, hiu g p p.2⟩ = g • L p) ∧
        ∀ p : homotopyDomain A {0}, L (inclusion hu p) = F p)
    {V : Set X} (ho : IsOpen V) (hs : A ⊆ V) :
    ∃ K : C(X × I, Y), IsExpansion f H G K ∧ ∀ x ∉ V, ∀ t, K (x, t) = f x := by
  obtain ⟨F, he, hA, h0⟩ := exists_equivariant_homotopy_data ha hi
    (isClosed_singleton (x := (0 : I))) H h.2.1 (fun p => f p.1)
    (f.continuous.comp continuous_fst).continuousOn
    (fun g x _ _ => h.1 g x) (fun a t ht => by
      rw [show t = 0 from ht]; exact h.2.2 a)
  obtain ⟨U, hU, hu, hiu, L, hL, hF⟩ := hExt F he
  obtain ⟨K, hK, hk, hKA, hKV⟩ :=
    exists_equivariant_homotopy_expansion ha hi ho hs hU hu hiu L hL
  have h0' (x : X) : K (x, 0) = f x :=
    (hk x).trans ((hF ⟨(x, 0), Or.inr ⟨mem_univ _, rfl⟩⟩).trans (h0 x 0 rfl))
  exact ⟨K, ⟨hK, h0', fun a t =>
    (hKA a t).trans ((hF ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t))⟩,
    fun x hx t => (hKV x hx t).trans (h0' x)⟩

/-- **Corollary 1.2** (Borsuk, pp. 26–27). A partial equivariant homotopy into a
G-ENR expands to an equivariant homotopy stationary outside the chosen neighbourhood. -/
theorem corollary_1_2_of_isGENR (ha : IsClosed A) (hY : IsGENR G Y) (h : IsPartialHomotopy hi f H)
    {V : Set X} (ho : IsOpen V) (hs : A ⊆ V) :
    ∃ K : C(X × I, Y), IsExpansion f H G K ∧ ∀ x ∉ V, ∀ t, K (x, t) = f x := by
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  exact exists_expansion_of_neighborhood_extension hi f H ha h
    (hY.exists_extension (isClosed_homotopyDomain ha isClosed_singleton)
      (smul_mem_homotopyDomain hi {0})) ho hs

end KushkuleyBalanov
