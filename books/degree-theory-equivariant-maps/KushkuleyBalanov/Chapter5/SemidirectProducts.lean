module

public import TopComb.GroupTheory.InducedPrimeSemidirect
public import TopComb.Index.EquivHopf.FixedSphereDegree
public import TopComb.TransformationGroups.JoinSphereAction
public import TopComb.TransformationGroups.SelfNormalizingExtension
public import Mathlib.GroupTheory.CosetCover
public import PaperLib.Topology.Dimension.NobelingPontryagin

/-!
# Chapter 5. Actions of semidirect products of two groups of prime order

Example 5.5 and Propositions 5.4 and 5.5 (pp. 114–116). The group `G` is a semidirect product of a
normal subgroup `P` of prime order `p` and a subgroup `Q` of prime order `q ≠ p` which is equal to
its normalizer (`TopComb.IsPrimeSemidirect`). The representations are unitary representations
`ρ : G →* (V ≃ₗᵢ[ℂ] V)` in which `P` acts freely on the unit sphere, that is, no nontrivial element
of `P` fixes a nonzero vector. By Example 5.5 these are the representations for which
`S(V)` has no orbit types other than `(Q)` and `(e)`.

* `example_5_5_induced`, `example_5_5_directSum`: the representation induced by a faithful
  one-dimensional representation of `P`, and direct sums.
* `example_5_5_orbitTypes`, `actsFreely_iff_stabilizer`, `example_5_5_dim`: the orbit types and the
  dimensions.
* `proposition_5_4_a`, `proposition_5_4_b`, `proposition_5_4_c`: equivariant maps between two such
  spheres.
* `proposition_5_5_a`, `proposition_5_5_b₁`, `proposition_5_5_b₂`: equivariant maps from `S(V)` to
  the sphere `S(A) * S^{2bq - 1}`.

In Proposition 5.5 the group `G` acts on `S^{2bq - 1}` freely by homeomorphisms. The existence of
smooth free actions is Theorem P of the book, a theorem of T. Petrie. Here a free action is part of
the data, and only its continuity is used. In part (b) of Proposition 5.4 the degree is that of the
map `g : S(V) → S(W)`. The fixed set of `Q` in `S^t = S(A) * S^{2bq - 1}` is the sphere `S(A)^Q` of
dimension `2a - 1`, where `dim A = qa`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] InnerProductSpace.complexToReal

section Representations

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The representation on the vector space underlying a unitary representation. -/
def unitaryRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : Representation ℂ G V where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The fixed space `V^H` of a subgroup `H`. -/
def fixedSpace (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ g ∈ H, ρ g v = v}
  add_mem' {u v} hu hv g hg := by rw [map_add, hu g hg, hv g hg]
  zero_mem' _ _ := map_zero _
  smul_mem' c v hv g hg := by rw [map_smul, hv g hg]

theorem mem_fixedSpace {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {H : Subgroup G} {v : V} :
    v ∈ fixedSpace ρ H ↔ ∀ g ∈ H, ρ g v = v :=
  Iff.rfl

theorem fixedSpace_eq_invariants (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) :
    fixedSpace ρ H = Representation.invariants (MonoidHom.comp (unitaryRep ρ) H.subtype) := by
  ext v
  exact ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩

/-- The subgroup `P` acts freely on the unit sphere `S(V)`. -/
def ActsFreely (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (P : Subgroup G) : Prop :=
  ∀ g ∈ P, g ≠ 1 → ∀ v, ρ g v = v → v = 0

/-- The orthogonal representation underlying a unitary representation. -/
def realRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : G →* (V ≃ₗᵢ[ℝ] V) where
  toFun g := ⟨(ρ g).toLinearEquiv.restrictScalars ℝ, (ρ g).norm_map⟩
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem realRep_apply (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (v : V) : realRep ρ g v = ρ g v :=
  rfl

end Representations

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type} [Group G] {P Q : Subgroup G}
  (h : IsPrimeSemidirect p q P Q)

include h

section Example

/-- **Example 5.5, the induced representation** (pp. 114–115). A faithful one-dimensional
representation `τ` of `P` induces a representation `U` of `G` which is irreducible, has dimension
`q`, and satisfies `dim U^Q = 1`. It can be taken unitary, and `P` acts freely on `S(U)`. -/
theorem example_5_5_induced {A : Type} [AddCommGroup A] [Module ℂ A] (τ : Representation ℂ P A)
    (hA : finrank ℂ A = 1) (hτ : Function.Injective τ) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
      (_ : FiniteDimensional ℂ U) (ρ : G →* (U ≃ₗᵢ[ℂ] U)),
      Nonempty ((unitaryRep ρ).Equiv (Representation.ind P.subtype τ)) ∧
      (unitaryRep ρ).IsIrreducible ∧ finrank ℂ U = q ∧ finrank ℂ (fixedSpace ρ Q) = 1 ∧
      ActsFreely ρ P := by
  have := h.finite (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  obtain ⟨hf, -⟩ := h.induced_properties τ hA hτ (Representation.ind P.subtype τ) (.refl _)
  obtain ⟨U, i₁, i₂, i₃, ρ, e, he⟩ :=
    exists_unitary_model_of_finite (Representation.ind P.subtype τ)
  let e' : (unitaryRep ρ).Equiv (Representation.ind P.subtype τ) :=
    (Representation.Equiv.mk (ρ := Representation.ind P.subtype τ) (σ := unitaryRep ρ) e
      fun g => LinearMap.ext fun v => he g v).symm
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := h.induced_properties τ hA hτ (unitaryRep ρ) e'
  exact ⟨U, i₁, i₂, i₃, ρ, ⟨e'⟩, h₁, h₂, (fixedSpace_eq_invariants ρ Q) ▸ h₄, h₃⟩

omit [Fact p.Prime] [Fact q.Prime] h in
/-- **Example 5.5, direct sums.** If `P` acts freely on the unit spheres of the unitary
representations `U i`, it acts freely on the unit sphere of the direct sum. If each `U i` has
dimension `q`, the direct sum of `s` of them has dimension `sq`. -/
theorem example_5_5_directSum {s : ℕ} (U : Fin s → Type) [∀ i, NormedAddCommGroup (U i)]
    [∀ i, InnerProductSpace ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (ρ : ∀ i, G →* (U i ≃ₗᵢ[ℂ] U i)) (hρ : ∀ i, ActsFreely (ρ i) P)
    (hU : ∀ i, finrank ℂ (U i) = q) :
    ∃ σ : G →* (PiLp 2 U ≃ₗᵢ[ℂ] PiLp 2 U), (∀ g u i, σ g u i = ρ i g (u i)) ∧
      ActsFreely σ P ∧ finrank ℂ (PiLp 2 U) = s * q := by
  let σ : G →* (PiLp 2 U ≃ₗᵢ[ℂ] PiLp 2 U) :=
    { toFun := fun g => LinearIsometryEquiv.piLpCongrRight 2 fun i => ρ i g
      map_one' := by ext; simp
      map_mul' := fun g g' => by ext; simp }
  refine ⟨σ, fun g u i => rfl, fun g hg h1 v hv => ?_, ?_⟩
  · ext i
    exact hρ i g hg h1 (v i) (congrArg (fun u : PiLp 2 U => u i) hv)
  · rw [(WithLp.linearEquiv 2 ℂ (∀ i, U i)).finrank_eq, finrank_pi_fintype]
    simp [hU]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (ρ : G →* (V ≃ₗᵢ[ℂ] V))

/-- **Example 5.5, the dimension of the fixed space**: `dim V = q · dim V^Q` over `ℂ`. -/
theorem example_5_5_finrank (hV : ActsFreely ρ P) :
    finrank ℂ V = q * finrank ℂ (fixedSpace ρ Q) := by
  rw [fixedSpace_eq_invariants]
  exact h.finrank_eq_mul_finrank_invariants (unitaryRep ρ) hV

variable [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

include hρ

omit [FiniteDimensional ℂ V] in
/-- **Example 5.5, the isotropy groups** of the points of `S(V)` are trivial or conjugate to
`Q`. -/
theorem example_5_5_stabilizer (hpq : p ≠ q) (hV : ActsFreely ρ P) (x : sphere (0 : V) 1) :
    stabilizer G x = ⊥ ∨ ∃ g : G, Q.map (MulAut.conj g).toMonoidHom = stabilizer G x := by
  refine h.eq_bot_or_exists_conj hpq (Subgroup.disjoint_def.mpr fun {g} hg hgP => ?_)
  by_contra h1
  have h0 := hV g hgP h1 x (by rw [← hρ, mem_stabilizer_iff.mp hg])
  simpa [h0] using mem_sphere_zero_iff_norm.mp x.2

omit h [Fact p.Prime] [Fact q.Prime] [FiniteDimensional ℂ V] in
/-- Every nonzero vector has the same isotropy group as a point of the unit sphere. -/
theorem exists_sphere_point {v : V} (hv : v ≠ 0) :
    ∃ x : sphere (0 : V) 1, ∀ g : G, g • x = x ↔ ρ g v = v := by
  have hn := norm_ne_zero_iff.mpr hv
  refine ⟨⟨(‖v‖⁻¹ : ℝ) • v, by simp [norm_smul, hn]⟩, fun g => ?_⟩
  rw [Subtype.ext_iff, hρ]
  change realRep ρ g ((‖v‖⁻¹ : ℝ) • v) = (‖v‖⁻¹ : ℝ) • v ↔ _
  rw [map_smul, (smul_right_injective V (inv_ne_zero hn)).eq_iff]
  rfl

omit [FiniteDimensional ℂ V] in
/-- The group `P` acts freely on `S(V)` if and only if all isotropy groups of the points of `S(V)`
are trivial or conjugate to `Q`. -/
theorem actsFreely_iff_stabilizer (hpq : p ≠ q) :
    ActsFreely ρ P ↔ ∀ x : sphere (0 : V) 1,
      stabilizer G x = ⊥ ∨ ∃ g : G, Q.map (MulAut.conj g).toMonoidHom = stabilizer G x := by
  refine ⟨example_5_5_stabilizer h ρ hρ hpq, fun hs g hg h1 v hv => ?_⟩
  by_contra h0
  obtain ⟨x, hx⟩ := exists_sphere_point ρ hρ h0
  have hgx : g ∈ stabilizer G x := (hx g).mpr hv
  rcases hs x with h' | ⟨k, h'⟩
  · exact h1 (Subgroup.mem_bot.mp (h' ▸ hgx))
  · obtain ⟨a, ha, rfl⟩ := h'.symm ▸ hgx
    have haP : a ∈ P := by simpa [mul_assoc] using h.normal.conj_mem _ hg k⁻¹
    refine h1 ?_
    rw [Subgroup.disjoint_def.mp h.isComplement.disjoint haP ha, map_one]

/-- **Example 5.5, the orbit types.** For a nonzero representation in which `P` acts freely on the
unit sphere, the orbit types of `S(V)` are exactly `(e)` and `(Q)`. -/
theorem example_5_5_orbitTypes (hpq : p ≠ q) (hV : ActsFreely ρ P) (h0 : 0 < finrank ℂ V) :
    range (orbitTypeOf G : sphere (0 : V) 1 → OrbitType G) = {OrbitType.mk ⊥, OrbitType.mk Q} := by
  have hq := (Fact.out : q.Prime)
  have := h.finite (Fact.out : p.Prime).pos hq.pos
  have hd := example_5_5_finrank h ρ hV
  have hs := example_5_5_stabilizer h ρ hρ hpq hV
  have unit {v : V} (hv : v ≠ 0) := exists_sphere_point ρ hρ hv
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rcases hs x with h' | ⟨g, h'⟩
    · exact Or.inl (congrArg OrbitType.mk h')
    · exact Or.inr (orbitType_mk_eq_mk_iff.mpr ⟨g, h'⟩).symm
  · rintro t (rfl | rfl)
    · -- the translates of `V^Q` do not cover `V`
      by_contra hn
      have hall (x : sphere (0 : V) 1) : stabilizer G x ≠ ⊥ := fun h' =>
        hn ⟨x, congrArg OrbitType.mk h'⟩
      let F (g : G) : Submodule ℂ V := fixedSpace ρ (Q.map (MulAut.conj g).toMonoidHom)
      have hF : ⋃ g, (F g : Set V) = univ := by
        refine eq_univ_of_forall fun v => mem_iUnion.mpr ?_
        by_cases hv : v = 0
        · exact ⟨1, hv ▸ (F 1).zero_mem⟩
        obtain ⟨x, hx⟩ := unit hv
        obtain ⟨g, hg⟩ := (hs x).resolve_left (hall x)
        exact ⟨g, fun k hk => (hx k).mp (by rwa [hg] at hk)⟩
      obtain ⟨g, hg⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hF
      have : fixedSpace ρ Q = ⊤ := by
        refine eq_top_iff.mpr fun v _ k hk => ?_
        have hm : ρ g v ∈ F g := hg ▸ Submodule.mem_top
        have := hm _ ⟨k, hk, rfl⟩
        refine (ρ g).injective (Eq.trans ?_ this)
        change (ρ g * ρ k) v = (ρ (g * k * g⁻¹) * ρ g) v
        rw [← map_mul, ← map_mul, inv_mul_cancel_right]
      rw [this, finrank_top] at hd
      have := hq.two_le
      nlinarith
    · have hpos : 0 < finrank ℂ (fixedSpace ρ Q) := by
        rcases Nat.eq_zero_or_pos (finrank ℂ (fixedSpace ρ Q)) with h' | h'
        · simp [hd, h'] at h0
        · exact h'
      have := nontrivial_of_finrank_pos (R := ℂ) hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : fixedSpace ρ Q)
      obtain ⟨x, hx⟩ := unit (v := v) (fun h' => hv (Subtype.ext h'))
      exact ⟨x, congrArg OrbitType.mk
        (stabilizer_eq_of_fixed h.right_ne_bot hs fun g hg => (hx g).mpr (v.2 g hg))⟩

omit h [Fact p.Prime] [Fact q.Prime] [FiniteDimensional ℂ V] in
/-- The action on the unit sphere of a unitary representation is continuous. -/
theorem continuousConstSMul_sphere : ContinuousConstSMul G (sphere (0 : V) 1) :=
  ⟨fun g => (Continuous.subtype_mk (f := fun x : sphere (0 : V) 1 => ρ g x) (by fun_prop)
    (fun x => by simp)).congr fun x => Subtype.ext (hρ g x).symm⟩

omit h [Fact p.Prime] [Fact q.Prime] [FiniteDimensional ℂ V] in
/-- The points of `S(V)^H` are the vectors of norm one in `V^H`. -/
theorem mem_fixedSubMulAction_sphere {H : Subgroup G} {x : sphere (0 : V) 1} :
    x ∈ fixedSubMulAction H (sphere (0 : V) 1) ↔ (x : V) ∈ fixedSpace ρ H := by
  rw [mem_fixedSubMulAction, mem_fixedSpace]
  exact forall₂_congr fun g _ => by rw [Subtype.ext_iff, hρ]

omit h [Fact p.Prime] [Fact q.Prime] [FiniteDimensional ℂ V] in
/-- The fixed set `S(V)^H` is the unit sphere of `V^H`. -/
def fixedSphereEquiv (H : Subgroup G) :
    fixedSubMulAction H (sphere (0 : V) 1) ≃ₜ sphere (0 : fixedSpace ρ H) 1 where
  toFun x := ⟨⟨x, (mem_fixedSubMulAction_sphere ρ hρ).mp x.2⟩,
    mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp x.1.2)⟩
  invFun x := ⟨⟨x.1, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp x.2)⟩,
    (mem_fixedSubMulAction_sphere ρ hρ).mpr x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _) _

omit h [Fact p.Prime] [Fact q.Prime] hρ [Group G] [MulAction G (sphere (0 : V) 1)] in
/-- The unit sphere of a complex inner product space of dimension `n` is a sphere of dimension
`2n - 1`. -/
theorem nonempty_sphere_homeomorph {n : ℕ} (hn : finrank ℂ V = n) :
    Nonempty (sphere (0 : V) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) := by
  have hr : finrank ℝ V = 2 * n := by rw [finrank_real_of_complex, hn]
  exact ⟨(((stdOrthonormalBasis ℝ V).reindex (finCongr hr)).repr.toHomeomorph.subtype fun v => by
    simp)⟩

/-- **Example 5.5, the dimensions of the spheres.** If `dim V = sq` over `ℂ` and `s ≥ 1`, then
`S(V)` is a sphere of dimension `2sq - 1` and `S(V)^Q` is a sphere of dimension `2s - 1`. This holds
for every representation of this dimension in which `P` acts freely on the unit sphere. -/
theorem example_5_5_dim (hV : ActsFreely ρ P) {s : ℕ} (hs : finrank ℂ V = s * q) :
    finrank ℂ (fixedSpace ρ Q) = s ∧
      Nonempty (sphere (0 : V) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * (s * q)))) 1) ∧
      Nonempty (fixedSubMulAction Q (sphere (0 : V) 1) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (2 * s))) 1) := by
  have hd := example_5_5_finrank h ρ hV
  have hf : finrank ℂ (fixedSpace ρ Q) = s :=
    Nat.eq_of_mul_eq_mul_left (Fact.out : q.Prime).pos (by rw [← hd, hs, mul_comm])
  obtain ⟨e⟩ := nonempty_sphere_homeomorph hf
  exact ⟨hf, nonempty_sphere_homeomorph hs, ⟨(fixedSphereEquiv ρ hρ Q).trans e⟩⟩

end Example

section Maps

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) [MulAction G (sphere (0 : V) 1)]
  [MulAction G (sphere (0 : W) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hσ : ∀ (g : G) (x : sphere (0 : W) 1), ((g • x : sphere (0 : W) 1) : W) = σ g x)
  (hpq : p ≠ q) (hV : ActsFreely ρ P) (hW : ActsFreely σ P)

include hρ hV hpq

/-- Extension of maps from `S(V)^Q` to a sphere of the same dimension as `S(V)`. -/
theorem exists_extension_of_fixed {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [MulAction G (sphere (0 : T) 1)]
    [ContinuousConstSMul G (sphere (0 : T) 1)] (hd : finrank ℝ V = finrank ℝ T)
    (hT : 0 < finrank ℝ T)
    (f : C(fixedSubMulAction Q (sphere (0 : V) 1), fixedSubMulAction Q (sphere (0 : T) 1))) :
    ∃ F : C(sphere (0 : V) 1, sphere (0 : T) 1), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ x : fixedSubMulAction Q (sphere (0 : V) 1), F x = f x := by
  have := h.finite (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  have := continuousConstSMul_sphere ρ hρ
  exact exists_equivariant_extension_of_selfNormalizing h.right_ne_bot h.normalizer_eq
    (example_5_5_stabilizer h ρ hρ hpq hV) f (n := finrank ℝ T - 1)
    (hasCoveringDimLE_sphere (by omega)) (Or.inr (isEuclideanNeighborhoodRetract_sphere T hT))
    (isConnBelow_sphere_of_finrank (by omega))

omit hpq h [Fact p.Prime] [Fact q.Prime] [FiniteDimensional ℂ V] in
/-- The group `P` acts freely on `S(V)`. -/
theorem stabilizer_left_eq_bot (x : sphere (0 : V) 1) : stabilizer P x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  by_contra h1
  have h0 := hV g g.2 (fun h' => h1 (Subtype.ext h')) x (by
    rw [← hρ]
    exact congrArg Subtype.val (mem_stabilizer_iff.mp hg))
  simpa [h0] using mem_sphere_zero_iff_norm.mp x.2

omit hpq hV hρ [Fact p.Prime] [FiniteDimensional ℂ V] [MulAction G (sphere (0 : V) 1)] in
/-- The group `Q` of prime order acts freely outside its fixed space. -/
theorem eq_one_or_mem_fixedSpace (g : Q) (v : V) (hg : ρ g v = v) :
    g = 1 ∨ v ∈ fixedSpace ρ Q := by
  refine or_iff_not_imp_left.mpr fun h1 k hk => ?_
  have hz : (⟨k, hk⟩ : Q) ∈ Subgroup.zpowers g := by
    rw [zpowers_eq_top_of_prime_card h.card_right h1]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := hz
  let S : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {e | e v = v}
      mul_mem' := fun {a b} ha hb => (congrArg a hb).trans ha
      one_mem' := rfl
      inv_mem' := fun {a} ha => (a.symm_apply_eq).mpr (Eq.symm ha) }
  have : ρ k ∈ S := by
    rw [← show ((g ^ n : Q) : G) = k from congrArg Subtype.val hn, Subgroup.coe_zpow, map_zpow]
    exact S.zpow_mem hg n
  exact this

omit hpq hV [Fact p.Prime] [FiniteDimensional ℂ V] in
/-- The group `Q` acts freely on `S(V)` outside its fixed points. -/
theorem stabilizer_right_eq_bot (x : sphere (0 : V) 1)
    (hx : x ∉ fixedPoints Q (sphere (0 : V) 1)) : stabilizer Q x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  refine (eq_one_or_mem_fixedSpace h ρ g x ?_).resolve_right fun h' => hx fun k => ?_
  · rw [← hρ]
    exact congrArg Subtype.val (mem_stabilizer_iff.mp hg)
  · exact Subtype.ext ((hρ k x).trans (h' k k.2))

include hσ

/-- **Proposition 5.4 (a)** (p. 115). Let `P` act freely on `S(V)`, and let `dim W = dim V`. Every
continuous map `f : S(V)^Q → S(W)^Q` extends to an equivariant map `S(V) → S(W)`. -/
theorem proposition_5_4_a (hd : finrank ℂ V = finrank ℂ W) (h0 : 0 < finrank ℂ W)
    (f : C(fixedSubMulAction Q (sphere (0 : V) 1), fixedSubMulAction Q (sphere (0 : W) 1))) :
    ∃ F : C(sphere (0 : V) 1, sphere (0 : W) 1), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ x : fixedSubMulAction Q (sphere (0 : V) 1), F x = f x := by
  have := continuousConstSMul_sphere σ hσ
  have h₁ := finrank_real_of_complex V
  have h₂ := finrank_real_of_complex W
  exact exists_extension_of_fixed h ρ hρ hpq hV (by omega) (by omega) f

variable {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] [Fact (finrank ℝ W = m + 1 + 1)]
  (oV : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (oW : HomologicalOrientation (sphere (0 : W) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

include hW

omit hpq in
/-- **Proposition 5.4 (b)** (p. 115). The degree of an equivariant map `g : S(V) → S(W)` is not
divisible by `p`. -/
theorem proposition_5_4_b (g : C(sphere (0 : V) 1, sphere (0 : W) 1))
    (hg : ∀ (a : G) x, g (a • x) = a • g x) :
    ¬ (p : ℤ) ∣ oV.degree oW finrank_euclideanSpace_fin g := by
  have := h.finite (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  have := continuousConstSMul_sphere ρ hρ
  have := continuousConstSMul_sphere σ hσ
  have hc := isCoprime_degree_of_free (G := P) oV oW g (stabilizer_left_eq_bot ρ hρ hV)
    (stabilizer_left_eq_bot σ hσ hW) (fun a x => hg a x)
  rw [h.card_left] at hc
  exact fun hd => (Fact.out : p.Prime).one_lt.ne'
    (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp (hc.isUnit_of_dvd' hd dvd_rfl)))

/-- **Proposition 5.4 (c)** (p. 115). There is an equivariant map `h : S(V) → S(W)` whose degree is
divisible by `q`. It is constant on `S(V)^Q`. -/
theorem proposition_5_4_c : ∃ f : C(sphere (0 : V) 1, sphere (0 : W) 1),
    (∀ (a : G) x, f (a • x) = a • f x) ∧
      (q : ℤ) ∣ oV.degree oW finrank_euclideanSpace_fin f := by
  have := h.finite (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  have := continuousConstSMul_sphere ρ hρ
  have := continuousConstSMul_sphere σ hσ
  have h₁ : finrank ℝ V = m + 1 + 1 := Fact.out
  have h₂ : finrank ℝ W = m + 1 + 1 := Fact.out
  have h₃ := finrank_real_of_complex V
  have h₄ := finrank_real_of_complex W
  obtain ⟨y, hy⟩ : ∃ y : sphere (0 : W) 1, OrbitType.mk Q = orbitTypeOf G y := by
    have := (example_5_5_orbitTypes h σ hσ hpq hW (by omega)).ge (Or.inr rfl)
    exact this.imp fun _ h => h.symm
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hy
  have hfix (k : G) (hk : k ∈ Q) : k • g⁻¹ • y = g⁻¹ • y := by
    have : g * k * g⁻¹ ∈ stabilizer G y := hg ▸ ⟨k, hk, rfl⟩
    conv_rhs => rw [← mem_stabilizer_iff.mp this]
    simp only [mul_smul, inv_smul_smul]
  obtain ⟨F, hF, hFc⟩ := proposition_5_4_a h ρ σ hρ hσ hpq hV (by omega) (by omega)
    (ContinuousMap.const _ ⟨g⁻¹ • y, hfix⟩)
  refine ⟨F, hF, ?_⟩
  rw [← h.card_right]
  exact card_dvd_degree_of_eq_on_fixedPoints (G := Q) oV oW F (stabilizer_right_eq_bot h ρ hρ)
    (fun a x => hF a x) (g⁻¹ • y) (fun k => hfix k k.2)
    (fun x hx => hFc ⟨x, fun k hk => hx ⟨k, hk⟩⟩)

end Maps

section Join

variable {V A : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A] {a b : ℕ}
  (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (α : G →* (A ≃ₗᵢ[ℂ] A)) [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hV : ActsFreely ρ P) (hA : ActsFreely α P)

/-- The sphere `S^t = S(A) * S^{2bq - 1}` of Proposition 5.5, as the unit sphere of the orthogonal
sum of `A` and `ℝ^{2bq}`. -/
abbrev JoinSphere (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] (b q : ℕ) : Type :=
  sphere (0 : WithLp 2 (A × EuclideanSpace ℝ (Fin (2 * b * q)))) 1

variable [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (2 * b * q))) 1)]
  [ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin (2 * b * q))) 1)]
  (hB : ∀ (g : G) (v : sphere (0 : EuclideanSpace ℝ (Fin (2 * b * q))) 1), g • v = v → g = 1)
  [MulAction G (JoinSphere A b q)]
  (hS : ∀ (g : G) (x : JoinSphere A b q),
    (g • x).1 = WithLp.toLp 2 (α g x.1.fst, radialSMul g x.1.snd))

omit [Fact p.Prime] [Fact q.Prime] h [FiniteDimensional ℂ A] [MulAction G (JoinSphere A b q)] in
/-- **The action on `S^t = S(A) * S^{2bq - 1}`** (p. 115). The linear action on `S(A)` and an action
by homeomorphisms on `S^{2bq - 1}` define an action on the join, which preserves the join
coordinates; on the second summand it is the radial extension of the action on `S^{2bq - 1}`. -/
theorem exists_joinSphere_action : ∃ _ : MulAction G (JoinSphere A b q),
    ∀ (g : G) (x : JoinSphere A b q),
      (g • x).1 = WithLp.toLp 2 (α g x.1.fst, radialSMul g x.1.snd) :=
  ⟨joinSphereAction (realRep α), fun _ _ => rfl⟩

include hS

omit [Fact p.Prime] [Fact q.Prime] h [FiniteDimensional ℂ A] in
/-- The join action on `S(A) * S^{2bq - 1}` is continuous. -/
theorem continuousConstSMul_joinSphere : ContinuousConstSMul G (JoinSphere A b q) := by
  have hc := continuousConstSMul_joinSphereAction (B := EuclideanSpace ℝ (Fin (2 * b * q)))
    (realRep α)
  exact ⟨fun g => (@ContinuousConstSMul.continuous_const_smul _ _ _
    (joinSphereAction (realRep α)).toSMul hc g).congr fun x => Subtype.ext (hS g x).symm⟩

include hB

omit [Fact p.Prime] [Fact q.Prime] h [FiniteDimensional ℂ A] in
/-- A nontrivial element of `G` fixes only points of `S(A)`. -/
theorem joinSphere_fixed (g : G) (x : JoinSphere A b q) (hx : g • x = x) :
    α g x.1.fst = x.1.fst ∧ (g = 1 ∨ x.1.snd = 0) :=
  eq_one_or_snd_eq_zero (realRep α) hB g x (Subtype.ext ((hS g x).symm.trans
    (congrArg Subtype.val hx)))

omit [Fact p.Prime] [Fact q.Prime] h [FiniteDimensional ℂ A] [Group G]
  [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (2 * b * q))) 1)]
  [ContinuousConstSMul G (sphere (0 : EuclideanSpace ℝ (Fin (2 * b * q))) 1)]
  [MulAction G (JoinSphere A b q)] hB hS in
/-- A point `x` of `S(A)` has norm one as a vector of `A`. -/
theorem fst_mem_sphere (x : JoinSphere A b q) (hx : x.1.snd = 0) :
    x.1.fst ∈ sphere (0 : A) 1 := by
  have h := mem_sphere_zero_iff_norm.mp x.2
  rw [WithLp.prod_norm_eq_of_L2, hx] at h
  simpa using h

omit [Fact p.Prime] [FiniteDimensional ℂ A] in
/-- The points of `S(A) * S^{2bq - 1}` fixed by `Q` are the points of `S(A)^Q`. -/
theorem mem_fixed_joinSphere {x : JoinSphere A b q} :
    x ∈ fixedSubMulAction Q (JoinSphere A b q) ↔
      x.1.fst ∈ fixedSpace α Q ∧ x.1.snd = 0 := by
  have hQ := (Subgroup.nontrivial_iff_exists_ne_one Q).mp
    ((Subgroup.nontrivial_iff_ne_bot Q).mpr h.right_ne_bot)
  constructor
  · intro hx
    refine ⟨fun g hg => (joinSphere_fixed α hB hS g x (hx g hg)).1, ?_⟩
    obtain ⟨g, hg, h1⟩ := hQ
    exact (joinSphere_fixed α hB hS g x (hx g hg)).2.resolve_left h1
  · rintro ⟨h₁, h₂⟩ g hg
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    rw [hS]
    refine Prod.ext (h₁ g hg) ?_
    change radialSMul g x.1.snd = x.1.snd
    rw [h₂, radialSMul_zero]

/-- The fixed set of `Q` in `S(A) * S^{2bq - 1}` is the unit sphere of `A^Q`. -/
def fixedJoinSphereEquiv :
    fixedSubMulAction Q (JoinSphere A b q) ≃ₜ sphere (0 : fixedSpace α Q) 1 where
  toFun x := ⟨⟨x.1.1.fst, ((mem_fixed_joinSphere h α hB hS).mp x.2).1⟩,
    mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp
      (fst_mem_sphere x.1 ((mem_fixed_joinSphere h α hB hS).mp x.2).2))⟩
  invFun y := ⟨⟨WithLp.toLp 2 (y.1.1, 0), by
      have hn : ‖(y.1.1 : A)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
      rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
      simp [hn]⟩,
    (mem_fixed_joinSphere h α hB hS).mpr ⟨y.1.2, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl ((mem_fixed_joinSphere h α hB hS).mp x.2).2.symm
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

include hA

/-- **The sphere `S^t`** (p. 115). Let `A` be a unitary representation of dimension `qa` such that
`P` acts freely on `S(A)`, and let `G` act freely by homeomorphisms on `S^{2bq - 1}`. The join
`S(A) * S^{2bq - 1}` is a sphere of dimension `t = 2q(a + b) - 1`, the group `P` acts freely on it,
and the fixed set of `Q` is a sphere of dimension `2a - 1`. -/
theorem proposition_5_5_sphere (hd : finrank ℂ A = q * a) :
    Nonempty (JoinSphere A b q ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * q * (a + b)))) 1) ∧
      (∀ x : JoinSphere A b q, stabilizer P x = ⊥) ∧
      Nonempty (fixedSubMulAction Q (JoinSphere A b q) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (2 * a))) 1) := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · have hr : finrank ℝ (WithLp 2 (A × EuclideanSpace ℝ (Fin (2 * b * q)))) = 2 * q * (a + b) := by
      rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_real_of_complex, hd,
        finrank_euclideanSpace_fin]
      ring
    exact ⟨(((stdOrthonormalBasis ℝ (WithLp 2 (A × EuclideanSpace ℝ (Fin (2 * b * q))))).reindex
      (finCongr hr)).repr.toHomeomorph.subtype fun v => by simp)⟩
  · refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
    have hx : (g : G) • x = x := mem_stabilizer_iff.mp hg
    obtain ⟨h₁, h₂⟩ := joinSphere_fixed α hB hS g x hx
    by_contra h1
    have h1' : (g : G) ≠ 1 := fun h' => h1 (Subtype.ext h')
    have h0 := hA g g.2 h1' _ h₁
    simpa [h0] using mem_sphere_zero_iff_norm.mp (fst_mem_sphere x (h₂.resolve_left h1'))
  · have hf : finrank ℂ (fixedSpace α Q) = a :=
      Nat.eq_of_mul_eq_mul_left (Fact.out : q.Prime).pos
        ((example_5_5_finrank h α hA).symm.trans hd)
    obtain ⟨e⟩ := nonempty_sphere_homeomorph hf
    exact ⟨(fixedJoinSphereEquiv h α hB hS).trans e⟩

include hρ hV

omit hA hB in
/-- **Proposition 5.5 (a)** (p. 115). Let `dim V = q(a + b)` and `dim A = qa` over `ℂ`, let `P` act
freely on `S(V)`, and let `G` act by homeomorphisms on `S^{2bq - 1}`. Every continuous map
`f : S(V)^Q → (S^t)^Q` extends to an equivariant map `S(V) → S^t`, where
`S^t = S(A) * S^{2bq - 1}`. The freeness of the actions of `P` on `S(A)` and of `G` on `S^{2bq - 1}`
is not used here. -/
theorem proposition_5_5_a (hpq : p ≠ q) (hb : 0 < b) (hd : finrank ℂ A = q * a)
    (hd' : finrank ℂ V = q * (a + b))
    (f : C(fixedSubMulAction Q (sphere (0 : V) 1), fixedSubMulAction Q (JoinSphere A b q))) :
    ∃ F : C(sphere (0 : V) 1, JoinSphere A b q), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ x : fixedSubMulAction Q (sphere (0 : V) 1), F x = f x := by
  have := continuousConstSMul_joinSphere α hS
  have hr : finrank ℝ (WithLp 2 (A × EuclideanSpace ℝ (Fin (2 * b * q)))) = 2 * q * (a + b) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_real_of_complex, hd,
      finrank_euclideanSpace_fin]
    ring
  have hr' : finrank ℝ V = 2 * q * (a + b) := by rw [finrank_real_of_complex, hd']; ring
  have hq := (Fact.out : q.Prime).pos
  exact exists_extension_of_fixed h ρ hρ hpq hV (hr'.trans hr.symm)
    (by rw [hr]; positivity) f

variable {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  [Fact (finrank ℝ (WithLp 2 (A × EuclideanSpace ℝ (Fin (2 * b * q)))) = m + 1 + 1)]
  (oV : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (oS : HomologicalOrientation (JoinSphere A b q) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (f : C(sphere (0 : V) 1, JoinSphere A b q)) (hf : ∀ (g : G) x, f (g • x) = g • f x)

include hf

/-- **Proposition 5.5 (b₁)** (p. 115). The degree of an equivariant map `f : S(V) → S^t` is not
divisible by `p`. -/
theorem proposition_5_5_b₁ (hd : finrank ℂ A = q * a) :
    ¬ (p : ℤ) ∣ oV.degree oS finrank_euclideanSpace_fin f := by
  have := h.finite (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  have := continuousConstSMul_sphere ρ hρ
  have := continuousConstSMul_joinSphere α hS
  have hc := isCoprime_degree_of_free (G := P) oV oS f (stabilizer_left_eq_bot ρ hρ hV)
    (proposition_5_5_sphere h α hA hB hS hd).2.1 (fun a x => hf a x)
  rw [h.card_left] at hc
  exact fun hd => (Fact.out : p.Prime).one_lt.ne'
    (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp (hc.isUnit_of_dvd' hd dvd_rfl)))

/-- **Proposition 5.5 (b₂)** (p. 115). The degree of an equivariant map `f : S(V) → S^t` is
divisible by `q`, since `dim (S^t)^Q = 2a - 1 < 2(a + b) - 1 = dim S(V)^Q`. -/
theorem proposition_5_5_b₂ (hb : 0 < b) (hd : finrank ℂ A = q * a)
    (hd' : finrank ℂ V = q * (a + b)) :
    (q : ℤ) ∣ oV.degree oS finrank_euclideanSpace_fin f := by
  have hq := (Fact.out : q.Prime).pos
  have := h.finite (Fact.out : p.Prime).pos hq
  have := continuousConstSMul_joinSphere α hS
  have h₁ : finrank ℂ (fixedSpace α Q) = a :=
    Nat.eq_of_mul_eq_mul_left hq ((example_5_5_finrank h α hA).symm.trans hd)
  have h₂ : finrank ℂ (fixedSpace ρ Q) = a + b :=
    Nat.eq_of_mul_eq_mul_left hq ((example_5_5_finrank h ρ hV).symm.trans hd')
  have h₃ : finrank ℝ (fixedSpace α Q) < finrank ℝ ((fixedSpace ρ Q).restrictScalars ℝ) := by
    change _ < finrank ℝ (fixedSpace ρ Q)
    rw [finrank_real_of_complex, finrank_real_of_complex, h₁, h₂]
    omega
  let e := fixedJoinSphereEquiv h α hB hS
  have hy (y : {y : JoinSphere A b q // ∀ g : Q, g • y = y}) :
      y.1 ∈ fixedSubMulAction Q (JoinSphere A b q) := fun g hg => y.2 ⟨g, hg⟩
  have hQ : (q : ℤ) = Nat.card Q := by rw [h.card_right]
  refine hQ.dvd.trans ?_
  exact card_dvd_degree_of_finrank_lt (G := Q) oV oS ((realRep ρ).comp Q.subtype)
    (fun g x => hρ g x) ((fixedSpace ρ Q).restrictScalars ℝ)
    (fun v => ⟨fun hv g => hv g g.2, fun hv g hg => hv ⟨g, hg⟩⟩)
    (fun g v hv => eq_one_or_mem_fixedSpace h ρ g v hv) h₃
    ⟨fun y => e ⟨y.1, hy y⟩, by fun_prop⟩ ⟨fun z => (e.symm z).1, by fun_prop⟩
    (fun g z => (e.symm z).2 g g.2)
    (fun y => congrArg Subtype.val (e.symm_apply_apply ⟨y.1, hy y⟩)) f (fun g x => hf g x)

end Join

end KushkuleyBalanov
