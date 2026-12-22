module

public import TopComb.TransformationGroups.HomotopyExpansion
public import TopComb.TransformationGroups.SaturationGlue
public import TopComb.TransformationGroups.StratumSections

/-!
# Chapter 1, §1.3. Extension along a filtration by fundamental domains

The induction in Proposition 1.1 only needs the closed domains and their orbit separation
off the preceding stage. We index the stages upwards, starting with the prescribed set.
Homotopies are treated on the cylinder, with prescribed values at any closed set of times.
-/

@[expose] public section

open Set Pointwise TopComb unitInterval MulAction TopologicalSpace

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] {n : ℕ}

/-- A finite filtration by closed invariant sets, adjoining at each step the translates
of a closed domain. Off the preceding stage its distinct translates are disjoint. -/
structure IsDomainFiltration (G : Type*) [Group G] [MulAction G X]
    (E : Fin (n + 1) → Set X) (D : Fin n → Set X) : Prop where
  closed : ∀ i, IsClosed (E i)
  invariant : ∀ i (g : G), ∀ x ∈ E i, g • x ∈ E i
  domain : ∀ i, IsClosed (D i)
  separated : ∀ i, ∀ x ∈ D i, x ∉ E i.castSucc → ∀ g : G, g • x ∈ D i → g = 1
  step : ∀ i : Fin n, E i.succ = E i.castSucc ∪ (univ : Set G) • D i
  last : E (Fin.last n) = univ

variable {E : Fin (n + 1) → Set X} {D : Fin n → Set X}

/-- The ordinary extension condition at every stage. The input is equivariant on the
preceding stage. The extension over the domain can be chosen without equivariance. -/
def ExtendsOverDomains (h : IsDomainFiltration G E D) (Y : Type*) [TopologicalSpace Y]
    [MulAction G Y] : Prop :=
  ∀ (i : Fin n) (f : C(E i.castSucc, Y)),
    (∀ (g : G) (z : E i.castSucc),
      f ⟨g • z.val, h.invariant _ g _ z.2⟩ = g • f z) →
    ∃ t : C(↥(E i.castSucc ∪ D i), Y), ∀ z : E i.castSucc, t ⟨z, Or.inl z.2⟩ = f z

section Cylinder

attribute [local instance] homotopyAction

/-- The same closed domains, crossed with the time interval, give a filtration
relative to the cylinder on the initial set together with the prescribed time slices. -/
theorem IsDomainFiltration.cylinder (h : IsDomainFiltration G E D) {B : Set I} (hb : IsClosed B) :
    IsDomainFiltration G (fun i => homotopyDomain (E i) B) (fun i => D i ×ˢ univ) where
  closed i := isClosed_homotopyDomain (h.closed i) hb
  invariant i := smul_mem_homotopyDomain (h.invariant i) B
  domain i := (h.domain i).prod isClosed_univ
  separated i x hx hx' g hg :=
    h.separated i x.1 hx.1 (fun he => hx' (Or.inl ⟨he, mem_univ _⟩)) g hg.1
  step i := by
    rw [h.step]
    ext ⟨x, t⟩
    constructor
    · rintro (⟨hx | ⟨g, -, y, hy, rfl⟩, -⟩ | ht)
      · exact Or.inl (Or.inl ⟨hx, mem_univ _⟩)
      · exact Or.inr ⟨g, mem_univ _, (y, t), ⟨hy, mem_univ _⟩, rfl⟩
      · exact Or.inl (Or.inr ht)
    · rintro ((hx | ht) | ⟨g, -, y, hy, hgy⟩)
      · exact Or.inl ⟨Or.inl hx.1, mem_univ _⟩
      · exact Or.inr ht
      · exact Or.inl ⟨Or.inr ⟨g, mem_univ _, y.1, hy.1, congrArg Prod.fst hgy⟩, mem_univ _⟩
  last := by simp [homotopyDomain, h.last]

end Cylinder

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G X] [ContinuousSMul G Y]

/-- A free complement of finite-dimensional orbit space admits a filtration as in
Proposition 1.1. For orbit space dimension at most n, one can take n + 1 domains.
The part adjoined at each stage also has dimension at most n. -/
theorem exists_domainFiltration [MetrizableSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hf : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1)
    (hd : HasCoveringDimLE (Quotient.mk (orbitRel G X) '' Aᶜ) n) :
    ∃ (E : Fin (n + 1 + 1) → Set X) (D : Fin (n + 1) → Set X),
      IsDomainFiltration G E D ∧ E 0 = A ∧
        ∀ i : Fin (n + 1), HasCoveringDimLE (D i \ E i.castSucc : Set X) n := by
  have hi' : ∀ g : G, ∀ x ∈ Aᶜ, g • x ∈ Aᶜ :=
    fun g x hx hg => hx (by simpa using hi g⁻¹ _ hg)
  have ht (x : X) (hx : x ∈ Aᶜ) : IsOrbitOfType (orbit G x) (⊥ : Subgroup G) := by
    apply orbitTypeOf_eq_mk_iff_isOrbitOfType.mp
    have he : stabilizer G x = ⊥ := bot_unique fun g hg => hf x hx g hg
    rw [orbitTypeOf, he]
  obtain ⟨D, hD, -, -, hu, hdim, hc⟩ := exists_closed_stratum_sections hG hi' ht hd
  let S (i : Fin (n + 1)) := (univ : Set G) • D i
  let E (k : Fin (n + 1 + 1)) := A ∪ ⋃ i : Fin (n + 1), ⋃ (_ : i.val < k.val), S i
  have hA (k) : A ⊆ E k := subset_union_left
  refine ⟨E, D, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, hD, ?_, ?_, ?_⟩
    · exact fun k => ha.union (isClosed_iUnion_of_finite fun i =>
        isClosed_iUnion_of_finite fun _ => isClosed_univ_smul_of_compactSpace (hD i))
    · intro k g x hx
      rcases hx with hx | hx
      · exact Or.inl (hi g _ hx)
      obtain ⟨i, hl, a, -, y, hy, rfl⟩ := mem_iUnion₂.mp hx
      exact Or.inr (mem_iUnion₂.mpr
        ⟨i, hl, g * a, mem_univ _, y, hy, mul_smul _ _ _⟩)
    · intro i x hx he g hg
      have hx' : x ∉ A := fun h => he (hA _ h)
      exact hf x hx' g (hu i x ⟨hx, hx'⟩ g hg)
    · intro i
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
        · exact Or.inr ((Fin.ext h : j = i) ▸ hx)
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, h, hx⟩))
      · rintro ((hx | hx) | hx)
        · exact Or.inl hx
        · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
          exact Or.inr (mem_iUnion₂.mpr ⟨j, Nat.lt_succ_of_lt hj, hx⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨i, Nat.lt_succ_self i.val, hx⟩)
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ A
      · exact hA _ hx
      obtain ⟨i, g, hg⟩ := hc x hx
      exact Or.inr (mem_iUnion₂.mpr ⟨i, i.isLt, g⁻¹, mem_univ _, g • x, hg, inv_smul_smul _ _⟩)
  · simp [E]
  · intro i
    have hs : D i \ E i.castSucc ⊆ D i ∩ Aᶜ :=
      fun _ hx => ⟨hx.1, fun h => hx.2 (hA _ h)⟩
    exact (Topology.IsEmbedding.inclusion hs).hasCoveringDimLE (hdim i)

/-- **Proposition 1.1** (p. 24), maps. An extension over each successive closed
domain gives an equivariant extension over the whole space. -/
theorem proposition_1_1 (h : IsDomainFiltration G E D) (hext : ExtendsOverDomains h Y)
    (f : C(E 0, Y)) (hf : ∀ (g : G) (z : E 0),
      f ⟨g • z.val, h.invariant _ g _ z.2⟩ = g • f z) :
    ∃ F : C(X, Y), (∀ (g : G) (x : X), F (g • x) = g • F x) ∧ ∀ z : E 0, F z = f z := by
  let P (U : Set X) := ∃ (hu : E 0 ⊆ U) (hi : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (F : C(U, Y)),
    (∀ (g : G) (z : U), F ⟨g • z.val, hi g z z.2⟩ = g • F z) ∧
    ∀ z : E 0, F (inclusion hu z) = f z
  have hP (i : Fin (n + 1)) : P (E i) := by
    induction i using Fin.induction with
    | zero => exact ⟨Subset.rfl, h.invariant 0, f, hf, fun _ => rfl⟩
    | succ i ih =>
      obtain ⟨hu, hi, F, hF, hf'⟩ := ih
      obtain ⟨t, ht⟩ := hext i F hF
      let r : C(D i, Y) := t.comp (ContinuousMap.inclusion subset_union_right)
      have hr (x : X) (hx : x ∈ D i) (he : x ∈ E i.castSucc) : r ⟨x, hx⟩ = F ⟨x, he⟩ :=
        ht ⟨x, he⟩
      obtain ⟨hi', L, hL, hL'⟩ := exists_extension_union_saturation _ _ (h.closed _) hi
        (h.domain i) F hF r hr fun g x hx hg => by
          obtain rfl := h.separated i _ x.2 hx g hg
          rw [one_smul G (r x)]
          exact congrArg r (Subtype.ext (one_smul G _))
      rw [h.step]
      exact ⟨hu.trans subset_union_left, hi', L, hL,
        fun z => (hL' (inclusion hu z)).trans (hf' z)⟩
  obtain ⟨hu, hi, F, hF, he⟩ := (show P univ by rw [← h.last]; exact hP _)
  exact ⟨F.comp ⟨fun x => ⟨x, mem_univ x⟩, continuous_id.subtype_mk _⟩,
    fun g x => hF g ⟨x, mem_univ _⟩, he⟩

attribute [local instance] homotopyAction

/-- **Proposition 1.1** (p. 24), homotopies. Prescribe values on the initial set for
all times, and on the whole space at a closed set of times, e.g. both endpoints. -/
theorem proposition_1_1_homotopy (h : IsDomainFiltration G E D) {B : Set I} (hb : IsClosed B)
    (hext : ExtendsOverDomains (h.cylinder hb) Y)
    (H : C(E 0 × I, Y)) (hH : ∀ (g : G) (a : E 0) t,
      H (⟨g • a.val, h.invariant _ g _ a.2⟩, t) = g • H (a, t))
    (f : X × I → Y) (hc : ContinuousOn f (univ ×ˢ B))
    (he : ∀ (g : G) x t, t ∈ B → f (g • x, t) = g • f (x, t))
    (hf : ∀ (a : E 0) t, t ∈ B → H (a, t) = f (a.val, t)) :
    ∃ F : C(X × I, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) ∧
      (∀ (a : E 0) t, F (a.val, t) = H (a, t)) ∧ ∀ x t, t ∈ B → F (x, t) = f (x, t) := by
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  obtain ⟨u, hu, hA, hB⟩ := exists_equivariant_homotopy_data (h.closed 0) (h.invariant 0)
    hb H hH f hc he hf
  obtain ⟨F, hF, hFu⟩ := proposition_1_1 (h.cylinder hb) hext u hu
  exact ⟨F, fun g x t => hF g (x, t),
    fun a t => (hFu ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t),
    fun x t ht => (hFu ⟨(x, t), Or.inr ⟨mem_univ _, ht⟩⟩).trans (hB x t ht)⟩

end KushkuleyBalanov
