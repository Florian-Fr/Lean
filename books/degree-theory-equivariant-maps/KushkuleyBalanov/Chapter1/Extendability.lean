module

public import KushkuleyBalanov.Chapter1.HomotopyExtension
public import TopComb.TransformationGroups.StratumSections

/-!
# Fixed-space conditions for equivariant extension

Kushkuley and Balanov, Chapter 1, §1.3, Corollary 1.6 (p. 29). For a finite
group the Weyl group has dimension zero. We formulate the map and homotopy
extension conclusions with an arbitrary prescribed invariant subset in place
of the initial stage of a filtration. In particular an equivariant map from
that stage to an invariant subspace of the target has a global extension
unique up to equivariant homotopy relative to the initial stage.
-/

@[expose] public section

open Set TopComb TopologicalSpace MulAction unitInterval

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] {A : Set X}

/-- Extension of all maps and all homotopies with prescribed endpoints, on
every closed invariant domain containing a given initial set. -/
structure ExtendsMapsAndHomotopies (G : Type*) [Group G] [MulAction G X]
    (A : Set X) (Y : Type*) [TopologicalSpace Y] [MulAction G Y] : Prop where
  map : ∀ {B : Set X}, A ⊆ B → IsClosed B → ∀ (hi : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (f : C(B, Y)), (∀ (g : G) (b : B), f ⟨g • b.val, hi g b b.2⟩ = g • f b) →
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ b : B, F b = f b
  homotopy : ∀ {B : Set X}, A ⊆ B → IsClosed B → ∀ (hi : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (φ ψ : C(X, Y)), (∀ (g : G) x, φ (g • x) = g • φ x) → (∀ (g : G) x, ψ (g • x) = g • ψ x) →
    ∀ H : C(B × I, Y), (∀ (g : G) (b : B) t, H (⟨g • b.val, hi g b b.2⟩, t) = g • H (b, t)) →
    (∀ b : B, H (b, 0) = φ b) → (∀ b : B, H (b, 1) = ψ b) →
    ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
      (∀ x, K (x, 0) = φ x) ∧ (∀ x, K (x, 1) = ψ x) ∧ ∀ (b : B) t, K (b.val, t) = H (b, t)

/-- An equivariant map into a specified invariant subset of the target extends.
Every other extension is equivariantly homotopic to this one relative to the domain. -/
theorem ExtendsMapsAndHomotopies.exists_extension (he : ExtendsMapsAndHomotopies G A Y)
    (ha : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (S : SubMulAction G Y) (f : C(A, S))
    (hf : ∀ (g : G) (a : A), f ⟨g • a.val, hi g a a.2⟩ = g • f a) :
    ∃ φ : C(X, Y), (∀ (g : G) x, φ (g • x) = g • φ x) ∧ (∀ a : A, φ a = f a) ∧
      ∀ ψ : C(X, Y), (∀ (g : G) x, ψ (g • x) = g • ψ x) → (∀ a : A, ψ a = f a) →
      ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
        (∀ x, K (x, 0) = φ x) ∧ (∀ x, K (x, 1) = ψ x) ∧ ∀ (a : A) t, K (a.val, t) = f a := by
  let u : C(A, Y) := ⟨fun a => f a, continuous_subtype_val.comp f.continuous⟩
  have hu (g : G) (a : A) : u ⟨g • a.val, hi g a a.2⟩ = g • u a :=
    congrArg Subtype.val (hf g a)
  obtain ⟨φ, hφ, hφa⟩ := he.map Subset.rfl ha hi u hu
  exact ⟨φ, hφ, hφa, fun ψ hψ hψa => he.homotopy Subset.rfl ha hi φ ψ hφ hψ
    (u.comp ⟨Prod.fst, continuous_fst⟩) (fun g a _ => hu g a)
    (fun a => (hφa a).symm) (fun a => (hψa a).symm)⟩

variable [MetrizableSpace X]
  (hd : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (fixedSubMulAction (stabilizer G x) X) n ∧
    CompactSpace (fixedSubMulAction (stabilizer G x) Y) ∧
    IsENR (fixedSubMulAction (stabilizer G x) Y) ∧
    IsKConnected n (fixedSubMulAction (stabilizer G x) Y))

include hd in
/-- Compact Lie group form of the sufficient condition in Corollary 1.6, using
the dimension of the whole fixed set without subtracting the Weyl group dimension. -/
theorem corollary_1_6_of_fixed_dimension [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ContinuousSMul G X] [ContinuousSMul G Y]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hfin : (orbitTypeOf G '' Aᶜ).Finite) :
    ExtendsMapsAndHomotopies G A Y := by
  have hdim {B : Set X} (hs : A ⊆ B) (hi : ∀ g : G, ∀ x ∈ B, g • x ∈ B) (L : Subgroup G)
      (hl : ∃ x ∉ B, stabilizer G x = L) : ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G L \ B) :
        Set (orbitRel.Quotient G X)) n ∧ CompactSpace (fixedSubMulAction L Y) ∧
        IsENR (fixedSubMulAction L Y) ∧ IsKConnected n (fixedSubMulAction L Y) := by
    obtain ⟨x, hx, rfl⟩ := hl
    obtain ⟨n, h, ht⟩ := hd x fun ha => hx (hs ha)
    refine ⟨n, hasCoveringDimLE_orbit_image_of_fixedSubMulAction
      (S := pointsOfType G (stabilizer G x) \ B) ?_ hG
      (fun _ hy => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp hy.1) h, ht⟩
    intro g y hy
    exact ⟨smul_mem_pointsOfType g hy.1, fun hk => hy.2 (by simpa using hi g⁻¹ _ hk)⟩
  have htypes {B : Set X} (hs : A ⊆ B) : (orbitTypeOf G '' Bᶜ).Finite :=
    hfin.subset (image_mono (compl_subset_compl.mpr hs))
  constructor
  · intro B hs hb hi f hf
    apply theorem_1_3 hG hb hi (htypes hs) _ f hf
    intro L hl
    obtain ⟨n, hn, hco, he, hc⟩ := hdim hs hi L hl
    exact ⟨n, hn, hco, he, IsConnBelow.mono hc (Nat.le_succ _)⟩
  · intro B hs hb hi
    exact corollary_1_1 hG hb hi (htypes hs) (hdim hs hi)

include hd in
/-- **Corollary 1.6** (p. 29), finite groups and compact ENR fixed sets.
Connectivity through the dimension of each source fixed set suffices for
extension of maps and homotopies beyond the prescribed set. -/
theorem corollary_1_6_finite [Finite G] [ContinuousConstSMul G X] [ContinuousConstSMul G Y] :
    ExtendsMapsAndHomotopies G A Y := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact corollary_1_6_of_fixed_dimension hd
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) (toFinite _)

end KushkuleyBalanov
