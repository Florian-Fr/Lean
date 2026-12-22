module

public import TopComb.TransformationGroups.OrbitTypeSets
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.UnitInterval

/-!
# Equivariant homotopy expansion

For a compact group acting on a metrizable space, an equivariant homotopy on a closed
invariant subset, together with a prescribed initial map, expands to the whole space
as soon as the combined data admit an equivariant neighbourhood extension. Time is
multiplied by an invariant Urysohn function pulled back from the orbit space.

This is the reparametrization in Corollary 1.2 of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, pp. 26–27.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval TopologicalSpace

namespace TopComb

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] {A : Set X}

/-- The cylinder action fixes the time coordinate. -/
@[instance_reducible]
def homotopyAction (G X : Type*) [Group G] [MulAction G X] : MulAction G (X × I) where
  smul g z := (g • z.1, z.2)
  one_smul z := Prod.ext (one_smul G z.1) rfl
  mul_smul g h z := Prod.ext (mul_smul g h z.1) rfl

attribute [local instance] homotopyAction

theorem continuousSMul_homotopyAction [TopologicalSpace G] [ContinuousSMul G X] :
    ContinuousSMul G (X × I) :=
  ⟨(continuous_fst.smul continuous_snd.fst).prodMk continuous_snd.snd⟩

/-- The cylinder on a subset together with the slices at the prescribed times. -/
def homotopyDomain (A : Set X) (B : Set I) : Set (X × I) :=
  A ×ˢ univ ∪ univ ×ˢ B

theorem isClosed_homotopyDomain (ha : IsClosed A) {B : Set I} (hb : IsClosed B) :
    IsClosed (homotopyDomain A B) :=
  (ha.prod isClosed_univ).union (isClosed_univ.prod hb)

omit [TopologicalSpace X] in
theorem smul_mem_homotopyDomain (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (B : Set I) (g : G) (p : X × I) (hp : p ∈ homotopyDomain A B) :
    g • p ∈ homotopyDomain A B := by
  rcases hp with h | h
  · exact Or.inl ⟨hi g _ h.1, mem_univ _⟩
  · exact Or.inr ⟨mem_univ _, h.2⟩

/-- **Gluing equivariant homotopy data** (Kushkuley and Balanov, Corollaries 1.1–1.2).
The homotopy on a closed invariant subspace and the prescribed maps at a closed set
of times fit together to give an equivariant map on their union. -/
theorem exists_equivariant_homotopy_data (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {B : Set I} (hb : IsClosed B)
    (H : C(A × I, Y)) (hH : ∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t))
    (f : X × I → Y) (hc : ContinuousOn f (univ ×ˢ B))
    (he : ∀ (g : G) x t, t ∈ B → f (g • x, t) = g • f (x, t))
    (hf : ∀ (a : A) t, t ∈ B → H (a, t) = f (a.val, t)) :
    ∃ F : C(homotopyDomain A B, Y),
      (∀ (g : G) (p : homotopyDomain A B),
        F ⟨g • p.val, smul_mem_homotopyDomain hi B g p p.2⟩ = g • F p) ∧
      (∀ (a : A) t, F ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩ = H (a, t)) ∧
      ∀ x t (ht : t ∈ B), F ⟨(x, t), Or.inr ⟨mem_univ _, ht⟩⟩ = f (x, t) := by
  classical
  let u (p : X × I) := if h : p.1 ∈ A then H (⟨p.1, h⟩, p.2) else f p
  have hu (x : X) (hx : x ∈ A) (t : I) : u (x, t) = H (⟨x, hx⟩, t) := dite_eq_left hx
  have hv (x : X) (t : I) (ht : t ∈ B) : u (x, t) = f (x, t) := by
    by_cases h : x ∈ A
    · exact (hu x h t).trans (hf ⟨x, h⟩ t ht)
    · exact dite_eq_right h
  have h₁ : ContinuousOn u (A ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let j : (A ×ˢ (univ : Set I)) → A × I := fun p => (⟨p.val.1, p.2.1⟩, p.val.2)
    have hj : Continuous j := by unfold j; fun_prop
    exact (H.continuous.comp hj).congr fun p => (hu p.val.1 p.2.1 p.val.2).symm
  have h₂ : ContinuousOn u (univ ×ˢ B) := hc.congr fun p hp => hv p.1 p.2 hp.2
  have hc' := h₁.union_of_isClosed h₂ (ha.prod isClosed_univ) (isClosed_univ.prod hb)
  refine ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp hc'⟩, ?_, fun a t => hu a a.2 t, hv⟩
  rintro g ⟨⟨x,t⟩, hp⟩
  change u (g • x, t) = g • u (x, t)
  rcases hp with h | h
  · rw [hu _ (hi g x h.1), hu _ h.1]
    exact hH g ⟨x, h.1⟩ t
  · rw [hv _ _ h.2, hv _ _ h.2, he g x t h.2]

/-- An invariant open set containing the cylinder on A contains the cylinder on an
invariant open neighbourhood of A. Project the closed complement along the compact
time interval. -/
theorem exists_invariant_tube_of_homotopyDomain {B : Set I} {U : Set (X × I)}
    (hU : IsOpen U) (hsub : homotopyDomain A B ⊆ U)
    (hiu : ∀ g : G, ∀ p ∈ U, g • p ∈ U) :
    ∃ W : Set X, IsOpen W ∧ A ⊆ W ∧ (∀ g : G, ∀ x ∈ W, g • x ∈ W) ∧
      ∀ x ∈ W, ∀ t, (x, t) ∈ U := by
  let W := (Prod.fst '' Uᶜ)ᶜ
  have hw : IsOpen W := (isClosedMap_fst_of_compactSpace _ hU.isClosed_compl).isOpen_compl
  have hm (x : X) (hx : x ∈ W) (t : I) : (x, t) ∈ U :=
    Classical.byContradiction fun h => hx ⟨_, h, rfl⟩
  refine ⟨W, hw, ?_, ?_, hm⟩
  · rintro x hx ⟨⟨y, t⟩, hy, rfl⟩
    exact hy (hsub (Or.inl ⟨hx, mem_univ _⟩))
  · rintro g x hx ⟨⟨y, t⟩, hy, he⟩
    change y = g • x at he
    subst y
    exact hy (hiu g _ (hm x hx t))

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G X] [MetrizableSpace X]

/-- **Invariant Urysohn cutoff.** The open set need not be invariant. Its complement
has closed image in the orbit space, disjoint from the image of the prescribed set. -/
theorem exists_invariant_cutoff (ha : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    {V : Set X} (ho : IsOpen V) (hs : A ⊆ V) :
    ∃ u : C(X, I), (∀ g : G, ∀ x, u (g • x) = u x) ∧
      (∀ x ∈ A, u x = 1) ∧ ∀ x ∉ V, u x = 0 := by
  let q := Quotient.mk (orbitRel G X)
  have : MetrizableSpace (orbitRel.Quotient G X) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have hd : Disjoint (q '' Vᶜ) (q '' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨a, ha', hax⟩
    obtain ⟨g, rfl⟩ : x ∈ orbit G a := Quotient.exact hax.symm
    exact hx (hs (hi g a ha'))
  obtain ⟨v, h0, h1, hv⟩ := exists_continuous_zero_one_of_isClosed
    (isClosedMap_orbitRel_mk _ ho.isClosed_compl) (isClosedMap_orbitRel_mk _ ha) hd
  have hq : Continuous q := continuous_quotient_mk'
  exact ⟨⟨fun x => ⟨v (q x), hv _⟩, (v.continuous.comp hq).subtype_mk _⟩,
    fun g x => Subtype.ext (congrArg v (show q (g • x) = q x from Quotient.sound ⟨g, rfl⟩)),
    fun _ hx => Subtype.ext (h1 (mem_image_of_mem _ hx)),
    fun _ hx => Subtype.ext (h0 (mem_image_of_mem _ hx))⟩

/-- **Borsuk expansion by invariant reparametrization** (Kushkuley and Balanov,
Corollary 1.2). Preserve the entire homotopy on the prescribed subset, the initial
map on the whole space and stationarity outside a given open neighbourhood. -/
theorem exists_equivariant_homotopy_expansion (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {V : Set X} (ho : IsOpen V) (hs : A ⊆ V)
    {U : Set (X × I)} (hU : IsOpen U) (hsub : homotopyDomain A {0} ⊆ U)
    (hiu : ∀ g : G, ∀ p ∈ U, g • p ∈ U) (F : C(U, Y))
    (he : ∀ (g : G) (p : U), F ⟨g • p.val, hiu g p p.2⟩ = g • F p) :
    ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
      (∀ x, K (x, 0) = F ⟨(x, 0), hsub (Or.inr ⟨mem_univ _, rfl⟩)⟩) ∧
      (∀ (a : A) t, K (a.val, t) = F ⟨(a.val, t), hsub (Or.inl ⟨a.2, mem_univ _⟩)⟩) ∧
      ∀ x ∉ V, ∀ t, K (x, t) = K (x, 0) := by
  obtain ⟨W, hw, haw, -, hmW⟩ := exists_invariant_tube_of_homotopyDomain hU hsub hiu
  obtain ⟨u, hu, h1, h0⟩ := exists_invariant_cutoff ha hi (ho.inter hw)
    (subset_inter hs haw)
  have hm (x : X) (t : I) : (x, u x * t) ∈ U := by
    by_cases hx : x ∈ V ∩ W
    · exact hmW x hx.2 _
    · rw [h0 _ hx, zero_mul]
      exact hsub (Or.inr ⟨mem_univ _, rfl⟩)
  let r : C(X × I, U) := ⟨fun p => ⟨(p.1, u p.1 * p.2), hm p.1 p.2⟩, by fun_prop⟩
  refine ⟨F.comp r, fun g x t => ?_, fun x => ?_, fun a t => ?_, fun x hx t => ?_⟩
  · refine Eq.trans ?_ (he g (r (x, t)))
    exact congrArg F (Subtype.ext (Prod.ext rfl (congrArg (· * t) (hu g x))))
  · exact congrArg F (Subtype.ext (Prod.ext rfl (mul_zero _)))
  · exact congrArg F (Subtype.ext (Prod.ext rfl (by change u a * t = t; rw [h1 a a.2, one_mul])))
  · apply congrArg F
    apply Subtype.ext
    change (x, u x * t) = (x, u x * 0)
    rw [h0 _ (fun h => hx h.1), zero_mul, zero_mul]

end TopComb
