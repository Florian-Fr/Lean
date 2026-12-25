module

public import TopComb.GroupTheory.ConjugatePairs
public import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
public import Mathlib.RingTheory.IntegralDomain

/-!
# Irreducible components of orthogonal and unitary representations

Let `V` be a finite-dimensional real or complex inner product space on which a group `G` acts by
linear isometries. This file describes the decompositions of `V` into irreducible components and
compares two such representations `V` and `W` of a finite group.

* `TopComb.IsometryRep.exists_orthogonal_decomposition`: `V` is an orthogonal direct sum of
  irreducible components;
* `TopComb.IsometryRep.ConjugateInPairs`: the irreducible components of `V` and `W` are conjugate
  in pairs;
* `TopComb.IsometryRep.conjugateInPairs_iff`: this holds if and only if `dim V^H = dim W^H` for all
  subgroups `H`;
* `TopComb.IsometryRep.exists_decomposition_fixed_eq_bot`: if `dim V^H = dim W^H` for all `H`,
  there are orthogonal decompositions of `V` and `W` whose summands have the same property and have
  no nonzero fixed vectors for the normal subgroups which act nontrivially on them;
* `TopComb.IsometryRep.isGaloisConjugate_of_faithful`: faithful irreducible representations of a
  finite commutative group are conjugate;
* `TopComb.IsometryRep.isCyclic_of_free`: a finite commutative group with a free linear action on
  the nonzero vectors of `V ≠ 0` is cyclic.

These are the algebraic parts of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Section 5.5.
-/

@[expose] public section

noncomputable section

open Module
open scoped MonoidAlgebra

namespace TopComb.IsometryRep

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] (ρ : G →* (V ≃ₗᵢ[𝕜] V))

/-- The linear representation given by an action by linear isometries. -/
def toRep : Representation 𝕜 G V where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

@[simp]
theorem toRep_apply (g : G) (v : V) : toRep ρ g v = ρ g v := rfl

/-- The subspace of the vectors which are fixed by all elements of a subgroup. -/
def fixed (H : Subgroup G) : Submodule 𝕜 V where
  carrier := {v | ∀ g ∈ H, ρ g v = v}
  add_mem' h h' g hg := by rw [map_add, h g hg, h' g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c v h g hg := by rw [map_smul, h g hg]

variable {ρ} in
theorem mem_fixed {H : Subgroup G} {v : V} : v ∈ fixed ρ H ↔ ∀ g ∈ H, ρ g v = v := Iff.rfl

/-- The fixed subspace as a space of invariants. -/
theorem fixed_eq_invariants (H : Subgroup G) :
    fixed ρ H = Representation.invariants ((toRep ρ).comp H.subtype) :=
  Submodule.ext fun _ => ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩

/-- The dimension of the fixed subspace as the dimension of a space of invariants. -/
theorem finrank_fixed (H : Subgroup G) : finrank 𝕜 (fixed ρ H) =
    finrank 𝕜 (Representation.invariants ((toRep ρ).comp H.subtype)) := by
  rw [fixed_eq_invariants]

/-- The trivial group fixes all vectors. -/
theorem fixed_bot : fixed ρ ⊥ = ⊤ := eq_top_iff.mpr fun _ _ g hg => by
  rw [Subgroup.mem_bot.mp hg, map_one]
  rfl

/-- The fixed subspace of a normal subgroup is a subrepresentation. -/
def fixedSubrep (N : Subgroup G) [N.Normal] : Subrepresentation (toRep ρ) where
  toSubmodule := fixed ρ N
  apply_mem_toSubmodule g v hv n hn := by
    have h1 : n * g = g * (g⁻¹ * n * g) := by group
    have h2 : g⁻¹ * n * g ∈ N := by
      simpa only [inv_inv] using ‹N.Normal›.conj_mem n hn g⁻¹
    change (ρ n * ρ g) v = ρ g v
    rw [← map_mul, h1, map_mul]
    exact congrArg (ρ g) (hv _ h2)

variable {ρ}

/-- The action by linear isometries on a subrepresentation. -/
def restrict (S : Subrepresentation (toRep ρ)) :
    G →* (S.toSubmodule ≃ₗᵢ[𝕜] S.toSubmodule) where
  toFun g :=
    { toFun := fun v => ⟨ρ g v, S.apply_mem_toSubmodule g v.2⟩
      invFun := fun v => ⟨ρ g⁻¹ v, S.apply_mem_toSubmodule g⁻¹ v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add (ρ g) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (ρ g) _ _)
      left_inv := fun v => Subtype.ext (by
        change (ρ g⁻¹ * ρ g) (v : V) = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv := fun v => Subtype.ext (by
        change (ρ g * ρ g⁻¹) (v : V) = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl)
      norm_map' := fun v => (ρ g).norm_map v }
  map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (by
    change ρ 1 (v : V) = v
    rw [map_one]
    rfl)
  map_mul' g h := LinearIsometryEquiv.ext fun v => Subtype.ext (by
    change ρ (g * h) (v : V) = ρ g (ρ h v)
    rw [map_mul]
    rfl)

@[simp]
theorem coe_restrict_apply (S : Subrepresentation (toRep ρ)) (g : G) (v : S.toSubmodule) :
    (restrict S g v : V) = ρ g v := rfl

/-- The linear representation on a subrepresentation. -/
theorem toRep_restrict (S : Subrepresentation (toRep ρ)) :
    toRep (restrict S) = S.toRepresentation := rfl

/-- A vector of a subrepresentation is fixed if and only if it is fixed in `V`. -/
theorem mem_fixed_restrict (S : Subrepresentation (toRep ρ)) {H : Subgroup G}
    {v : S.toSubmodule} : v ∈ fixed (restrict S) H ↔ (v : V) ∈ fixed ρ H :=
  forall₂_congr fun _ _ => Subtype.ext_iff

/-- In an irreducible subrepresentation, a normal subgroup acts trivially or without nonzero fixed
vectors. -/
theorem fixed_eq_bot_or_top (h : (toRep ρ).IsIrreducible) (N : Subgroup G) [N.Normal] :
    fixed ρ N = ⊥ ∨ fixed ρ N = ⊤ :=
  (h.eq_bot_or_eq_top (fixedSubrep ρ N)).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

/-- **Orthogonal decomposition into irreducible components.** -/
theorem exists_orthogonal_decomposition (ρ : G →* (V ≃ₗᵢ[𝕜] V)) [FiniteDimensional 𝕜 V] :
    ∃ (n : ℕ) (A : IrreducibleDecomposition (toRep ρ) (Fin n)),
      OrthogonalFamily 𝕜 (fun i => (A.component i).toSubmodule)
        fun i => (A.component i).toSubmodule.subtypeₗᵢ := by
  let π : ContRepresentation 𝕜 G V := .ofMonoidHom
    { toFun := fun g => (ρ g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  have hπ : ContRepresentation.IsUnitary π :=
    (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g v => (ρ g).norm_map v
  obtain ⟨n, U, h1, h2, h3, -⟩ := hπ.exists_orthogonal_irreducible_decomposition
  exact ⟨n, ⟨U, h1, h3⟩, h2⟩

end Basic

section Cyclic

/-- **A finite commutative group with a faithful irreducible representation is cyclic.** -/
theorem isCyclic_of_isIrreducible {k G V : Type*} [Field k] [CommGroup G] [Finite G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (hf : ∀ g, (∀ v, ρ g v = v) → g = 1) : IsCyclic G := by
  have : IsSimpleModule k[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp h
  let m := Module.annihilator k[G] ρ.asModule
  have : m.IsMaximal := IsSimpleModule.annihilator_isMaximal
  let f : G →* k[G] ⧸ m :=
    (Ideal.Quotient.mk m : k[G] →* k[G] ⧸ m).comp (MonoidAlgebra.of k G)
  refine isCyclic_of_injective_ringHom f ((injective_iff_map_eq_one f).mpr fun g hg => ?_)
  have h1 : MonoidAlgebra.of k G g - 1 ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact hg
  refine hf g fun v => ?_
  have h2 := Module.mem_annihilator.mp h1 (ρ.asModuleEquiv.symm v)
  rw [sub_smul, one_smul, sub_eq_zero] at h2
  have h3 := congrArg ρ.asModuleEquiv h2
  rwa [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
    LinearEquiv.apply_symm_apply] at h3

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- **Free linear actions of commutative groups.** If a finite commutative group acts on `V ≠ 0` by
linear isometries such that only the identity has nonzero fixed vectors, the group is cyclic. -/
theorem isCyclic_of_free {G : Type*} [CommGroup G] [Finite G] [Nontrivial V]
    (ρ : G →* (V ≃ₗᵢ[𝕜] V)) (h : ∀ (g : G) (v : V), v ≠ 0 → ρ g v = v → g = 1) :
    IsCyclic G := by
  obtain ⟨n, A, -⟩ := exists_orthogonal_decomposition ρ
  have hn : Nonempty (Fin n) := by
    by_contra hE
    have := not_nonempty_iff.mp hE
    have h1 := A.isInternal.submodule_iSup_eq_top
    rw [iSup_of_empty] at h1
    exact bot_ne_top h1
  obtain ⟨i⟩ := hn
  have := (A.irreducible i).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : (A.component i).toSubmodule)
  exact isCyclic_of_isIrreducible (A.irreducible i) fun g hg =>
    h g v (fun h0 => hv (Subtype.ext h0)) (congrArg Subtype.val (hg v))

end Cyclic

section Pairs

variable {𝕜 : Type} [RCLike 𝕜] [Algebra 𝕜 ℂ] {G : Type*} [Group G]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- The **irreducible components of `V` and `W` are conjugate in pairs**: there are decompositions
`V = A₁ ⊕ ⋯ ⊕ Aₙ` and `W = B₁ ⊕ ⋯ ⊕ Bₙ` into irreducible subrepresentations such that the
characters of `Aᵢ` and `Bᵢ` are conjugate for every `i`, by elements of the Galois group which can
depend on `i`. -/
def ConjugateInPairs (ρ : G →* (V ≃ₗᵢ[𝕜] V)) (σ : G →* (W ≃ₗᵢ[𝕜] W)) : Prop :=
  ∃ (n : ℕ) (A : IrreducibleDecomposition (toRep ρ) (Fin n))
    (B : IrreducibleDecomposition (toRep σ) (Fin n)), ∀ i,
      IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component i).toRepresentation.character

variable [Finite G] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  {ρ : G →* (V ≃ₗᵢ[𝕜] V)} {σ : G →* (W ≃ₗᵢ[𝕜] W)}

/-- For irreducible representations: conjugate characters and dimensions of fixed spaces. -/
theorem isGaloisConjugate_iff_finrank_fixed (hρ : (toRep ρ).IsIrreducible)
    (hσ : (toRep σ).IsIrreducible) :
    IsGaloisConjugate (toRep ρ).character (toRep σ).character ↔
      ∀ H, finrank 𝕜 (fixed ρ H) = finrank 𝕜 (fixed σ H) := by
  have := Fintype.ofFinite G
  simp only [finrank_fixed]
  exact isGaloisConjugate_iff_finrank_invariants hρ hσ

/-- For arbitrary decompositions into irreducible components: `dim V^H = dim W^H` for all `H` if
and only if the components correspond by a bijection to conjugate components. -/
theorem finrank_fixed_eq_iff {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] (A : IrreducibleDecomposition (toRep ρ) ι)
    (B : IrreducibleDecomposition (toRep σ) κ) :
    (∀ H, finrank 𝕜 (fixed ρ H) = finrank 𝕜 (fixed σ H)) ↔
      ∃ e : ι ≃ κ, ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component (e i)).toRepresentation.character := by
  have := Fintype.ofFinite G
  simp only [finrank_fixed]
  exact A.finrank_invariants_eq_iff B

/-- If `dim V^H = dim W^H` for all `H`, there are orthogonal decompositions into irreducible
components which are conjugate in pairs. -/
theorem exists_orthogonal_pairs (h : ∀ H, finrank 𝕜 (fixed ρ H) = finrank 𝕜 (fixed σ H)) :
    ∃ (n : ℕ) (A : IrreducibleDecomposition (toRep ρ) (Fin n))
      (B : IrreducibleDecomposition (toRep σ) (Fin n)),
      OrthogonalFamily 𝕜 (fun i => (A.component i).toSubmodule)
        (fun i => (A.component i).toSubmodule.subtypeₗᵢ) ∧
      OrthogonalFamily 𝕜 (fun i => (B.component i).toSubmodule)
        (fun i => (B.component i).toSubmodule.subtypeₗᵢ) ∧
      ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component i).toRepresentation.character := by
  obtain ⟨n, A, hA⟩ := exists_orthogonal_decomposition ρ
  obtain ⟨m, B, hB⟩ := exists_orthogonal_decomposition σ
  obtain ⟨e, he⟩ := (finrank_fixed_eq_iff A B).mp h
  have hB' : OrthogonalFamily 𝕜 (fun i => (B.component (e i)).toSubmodule)
      fun i => (B.component (e i)).toSubmodule.subtypeₗᵢ := hB.comp e.injective
  refine ⟨n, A, ⟨fun i => B.component (e i), fun i => B.irreducible (e i), ?_⟩, hA, hB', he⟩
  refine hB'.isInternal_iff.mpr ?_
  rw [e.iSup_comp (g := fun j => (B.component j).toSubmodule),
    B.isInternal.submodule_iSup_eq_top, Submodule.top_orthogonal_eq_bot]

/-- **Representations with components which are conjugate in pairs.** The irreducible components of
`V` and `W` are conjugate in pairs if and only if `dim V^H = dim W^H` for all subgroups `H`. -/
theorem conjugateInPairs_iff :
    ConjugateInPairs ρ σ ↔ ∀ H, finrank 𝕜 (fixed ρ H) = finrank 𝕜 (fixed σ H) := by
  constructor
  · rintro ⟨n, A, B, h⟩
    exact (finrank_fixed_eq_iff A B).mpr ⟨Equiv.refl _, h⟩
  · intro h
    obtain ⟨n, A, B, -, -, hAB⟩ := exists_orthogonal_pairs h
    exact ⟨n, A, B, hAB⟩

/-- **Decomposition with respect to normal subgroups.** Suppose that `dim V^H = dim W^H` for all
subgroups `H`. There are orthogonal decompositions `V = V₁ ⊕ ⋯ ⊕ Vₙ` and `W = W₁ ⊕ ⋯ ⊕ Wₙ` into
subrepresentations and normal subgroups `N₁, …, Nₙ` such that `dim Vᵢ^H = dim Wᵢ^H` for all `H`, the
group `Nᵢ` acts trivially on `Vᵢ` and `Wᵢ`, and `Vᵢ^M = 0` and `Wᵢ^M = 0` for every normal
subgroup `M` which is not contained in `Nᵢ`. Hence `Vᵢ` and `Wᵢ` are representations of `G/Nᵢ` in
which the nontrivial normal subgroups of `G/Nᵢ` have no nonzero fixed vectors. -/
theorem exists_decomposition_fixed_eq_bot
    (h : ∀ H, finrank 𝕜 (fixed ρ H) = finrank 𝕜 (fixed σ H)) :
    ∃ (n : ℕ) (A : Fin n → Subrepresentation (toRep ρ)) (B : Fin n → Subrepresentation (toRep σ))
      (N : Fin n → Subgroup G),
      (OrthogonalFamily 𝕜 (fun i => (A i).toSubmodule)
          (fun i => (A i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (A i).toSubmodule) ∧
      (OrthogonalFamily 𝕜 (fun i => (B i).toSubmodule)
          (fun i => (B i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (B i).toSubmodule) ∧
      ∀ i, (∀ H, finrank 𝕜 (fixed (restrict (A i)) H) = finrank 𝕜 (fixed (restrict (B i)) H)) ∧
        (N i).Normal ∧ fixed (restrict (A i)) (N i) = ⊤ ∧ fixed (restrict (B i)) (N i) = ⊤ ∧
        ∀ M : Subgroup G, M.Normal → ¬ M ≤ N i →
          fixed (restrict (A i)) M = ⊥ ∧ fixed (restrict (B i)) M = ⊥ := by
  obtain ⟨n, A, B, hA, hB, hAB⟩ := exists_orthogonal_pairs h
  refine ⟨n, A.component, B.component, fun i => (restrict (A.component i)).ker,
    ⟨hA, A.isInternal⟩, ⟨hB, B.isInternal⟩, fun i => ?_⟩
  have hd := (isGaloisConjugate_iff_finrank_fixed (ρ := restrict (A.component i))
    (σ := restrict (B.component i)) (A.irreducible i) (B.irreducible i)).mp (hAB i)
  have ht : fixed (restrict (A.component i)) (restrict (A.component i)).ker = ⊤ :=
    eq_top_iff.mpr fun v _ g hg => by
      rw [MonoidHom.mem_ker.mp hg]
      rfl
  have h1 : finrank 𝕜 (A.component i).toSubmodule = finrank 𝕜 (B.component i).toSubmodule := by
    have h2 := hd ⊥
    rwa [fixed_bot, fixed_bot, finrank_top, finrank_top] at h2
  refine ⟨hd, inferInstance, ht, ?_, fun M hM hle => ?_⟩
  · refine Submodule.eq_top_of_finrank_eq ?_
    rw [← hd, ht, finrank_top, h1]
  · have hbot : fixed (restrict (A.component i)) M = ⊥ :=
      (fixed_eq_bot_or_top (ρ := restrict (A.component i)) (A.irreducible i) M).resolve_right
        fun h2 => hle fun g hg =>
        MonoidHom.mem_ker.mpr (LinearIsometryEquiv.ext fun v =>
          (h2 ▸ Submodule.mem_top : v ∈ fixed (restrict (A.component i)) M) g hg)
    refine ⟨hbot, Submodule.finrank_eq_zero.mp ?_⟩
    rw [← hd, hbot, finrank_bot]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- **Free actions and irreducible components.** If no nontrivial subgroup of a finite group has
nonzero fixed vectors in `V` and `W`, all irreducible subrepresentations of `V` and `W` are
conjugate to each other. -/
theorem isGaloisConjugate_of_fixed_eq_bot (h : ∀ H : Subgroup G, H ≠ ⊥ → fixed ρ H = ⊥)
    (h' : ∀ H : Subgroup G, H ≠ ⊥ → fixed σ H = ⊥) (S : Subrepresentation (toRep ρ))
    (T : Subrepresentation (toRep σ)) [FiniteDimensional 𝕜 S.toSubmodule]
    [FiniteDimensional 𝕜 T.toSubmodule] (hS : S.toRepresentation.IsIrreducible)
    (hT : T.toRepresentation.IsIrreducible) :
    IsGaloisConjugate S.toRepresentation.character T.toRepresentation.character := by
  have := Fintype.ofFinite G
  have key {U : Type} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] {τ : G →* (U ≃ₗᵢ[𝕜] U)}
      (R : Subrepresentation (toRep τ)) {H : Subgroup G} (h0 : fixed τ H = ⊥) :
      Representation.invariants (R.toRepresentation.comp H.subtype) = ⊥ := by
    refine (fixed_eq_invariants (restrict R) H).symm.trans (eq_bot_iff.mpr fun v hv => ?_)
    have h1 := (mem_fixed_restrict R).mp hv
    rw [h0, Submodule.mem_bot] at h1
    exact (Submodule.mem_bot 𝕜).mpr (Subtype.ext h1)
  exact isGaloisConjugate_of_invariants_eq_bot hS hT (fun H hH => key S (h H hH))
    fun H hH => key T (h' H hH)

omit [Finite G] in
/-- **Faithful irreducible representations of a commutative group are conjugate** if the group is
finite. Such a group is cyclic; see `TopComb.IsometryRep.isCyclic_of_isIrreducible`. -/
theorem isGaloisConjugate_of_faithful {G : Type*} [CommGroup G] [Finite G]
    {ρ : G →* (V ≃ₗᵢ[𝕜] V)} {σ : G →* (W ≃ₗᵢ[𝕜] W)} (hρ : (toRep ρ).IsIrreducible)
    (hσ : (toRep σ).IsIrreducible) (h : Function.Injective ρ) (h' : Function.Injective σ) :
    IsGaloisConjugate (toRep ρ).character (toRep σ).character := by
  have := Fintype.ofFinite G
  have key {U : Type} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] {τ : G →* (U ≃ₗᵢ[𝕜] U)}
      (hτ : (toRep τ).IsIrreducible) (hi : Function.Injective τ) (H : Subgroup G) (hH : H ≠ ⊥) :
      Representation.invariants ((toRep τ).comp H.subtype) = ⊥ := by
    rw [← fixed_eq_invariants]
    refine (fixed_eq_bot_or_top hτ H).resolve_right fun h2 => hH ((Subgroup.eq_bot_iff_forall H).mpr
      fun g hg => hi (LinearIsometryEquiv.ext fun v => ?_))
    rw [map_one]
    exact (h2 ▸ Submodule.mem_top : v ∈ fixed τ H) g hg
  exact isGaloisConjugate_of_invariants_eq_bot hρ hσ (key hρ h) (key hσ h')

end Pairs

end TopComb.IsometryRep
