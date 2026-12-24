module

public import TopComb.BurnsideRingLie.Idempotents
public import TopComb.BurnsideRingLie.IntegralSpectrum

/-!
# Prime ideals and components of the spectrum of the Burnside ring

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Sections IV.4 and IV.7, for a compact Lie
group `G`. For a closed subgroup `H` and a prime ideal `(p)` of `ℤ` let `q(H, p)` be the prime ideal
of the elements `x ∈ A(G)` with `φ_H(x) ∈ (p)`.

* `LieBurnsideRing.primeMap`: the map `((H), (p)) ↦ q(H, p)` from `ψ(G) × Spec ℤ` to `Spec A(G)`; it
  is continuous, closed and surjective ((4.15), Exercise 2);
* `LieBurnsideRing.primeAt_eq_of_torus`, `primeAt_eq_of_prime` (from (4.5)): `q(H, p) = q(K, p)` if
  `K/H` is a torus or a group of order `p`;
* `perfectClasses G`: the space `Π` of the conjugacy classes of perfect subgroups;
* `LieBurnsideRing.toPerfectClasses` ((7.4)): the continuous surjective map
  `t : Spec A(G) → Π`, `q(H, p) ↦ (H_s)`;
* `LieBurnsideRing.componentsHomeomorph` ((7.5)): the induced homeomorphism from the space of the
  components of `Spec A(G)` to `Π`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

namespace TopComb

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The space `Π`** of the conjugacy classes of perfect closed subgroups of `G`, the image in
`ψ(G)` of the space of perfect subgroups (tom Dieck, *Transformation Groups*, p. 268). -/
def perfectClasses : Set (SubgroupClassSpace G) := SubgroupClassSpace.mk '' perfectSubgroups G

variable {G}
variable [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [T2Space G] in
/-- A class `c` belongs to `Π` if and only if `c_s = c`. -/
theorem mem_perfectClasses_iff {c : SubgroupClassSpace G} :
    c ∈ perfectClasses G ↔ c.solvableResidual = c := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    rw [SubgroupClassSpace.solvableResidual_mk, mem_perfectSubgroups_iff_solvableResidual_eq.1 hH]
  · intro h
    refine ⟨c.rep.solvableResidual, solvableResidual_mem_perfectSubgroups hG.out c.rep, ?_⟩
    rw [← SubgroupClassSpace.solvableResidual_mk, c.mk_rep, h]

omit [T2Space G] in
/-- The class `(H_s)` belongs to `Π`. -/
theorem solvableResidual_mem_perfectClasses (c : SubgroupClassSpace G) :
    c.solvableResidual ∈ perfectClasses G :=
  mem_perfectClasses_iff.2 (c.solvableResidual_solvableResidual hG.out)

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-- **The prime ideal `q(H, p)`** of `A(G)`: the elements `x` with `φ_H(x) ∈ (p)` (tom Dieck,
*Transformation Groups*, p. 251). -/
def primeAt (c : SubgroupClassSpace G) (p : PrimeSpectrum ℤ) : PrimeSpectrum (LieBurnsideRing G) :=
  PrimeSpectrum.comap (burnsideSubring G).subtype (LocallyConstantSpectrum.pointPrimeAt c p)

/-- `x ∈ q(H, p)` if and only if the value of `x` at `(H)` belongs to `(p)`. -/
theorem mem_primeAt {c : SubgroupClassSpace G} {p : PrimeSpectrum ℤ} {x : LieBurnsideRing G} :
    x ∈ (primeAt c p).asIdeal ↔ x.1 c ∈ p.asIdeal := Iff.rfl

/-- `x ∈ q(H, p)` if and only if `φ_H(x) ∈ (p)`. -/
theorem mem_primeAt_mk {H : SubgroupSpace G} {p : PrimeSpectrum ℤ} {x : LieBurnsideRing G} :
    x ∈ (primeAt (.mk H) p).asIdeal ↔ mark H x ∈ p.asIdeal := Iff.rfl

variable (G) in
/-- The map `((H), (p)) ↦ q(H, p)`. -/
def primeMap (y : SubgroupClassSpace G × PrimeSpectrum ℤ) : PrimeSpectrum (LieBurnsideRing G) :=
  primeAt y.1 y.2

variable (G) in
/-- The map `ψ(G) × Spec ℤ → Spec A(G)`, `((H), (p)) ↦ q(H, p)`, is continuous. -/
theorem continuous_primeMap : Continuous (primeMap G) :=
  (PrimeSpectrum.continuous_comap _).comp LocallyConstantSpectrum.continuous_pointPrimeAt

variable (G) in
/-- **Every prime ideal of `A(G)` has the form `q(H, p)`** (tom Dieck, *Transformation Groups*,
Theorem IV.(4.2) (p. 251)). -/
theorem surjective_primeMap : Function.Surjective (primeMap G) := by
  intro b
  obtain ⟨b', rfl⟩ :=
    (LocallyConstantSpectrum.isIntegral_subtype (burnsideSubring G)).comap_surjective
      Subtype.val_injective b
  obtain ⟨c, p, rfl⟩ := LocallyConstantSpectrum.exists_eq_pointPrimeAt b'
  exact ⟨(c, p), rfl⟩

variable (G) in
/-- The map `ψ(G) × Spec ℤ → Spec A(G)`, `((H), (p)) ↦ q(H, p)`, is closed (tom Dieck,
*Transformation Groups*, Exercise IV.(4.15) 2 (iii) (p. 255)). -/
theorem isClosedMap_primeMap : IsClosedMap (primeMap G) := by
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  exact (PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (LocallyConstantSpectrum.isIntegral_subtype (burnsideSubring G))).comp
    (LocallyConstantSpectrum.pointPrimeAtHomeomorph (SubgroupClassSpace G) ℤ).isClosedMap

variable (G) in
/-- **The closed quotient map `ψ(G) × Spec ℤ → Spec A(G)`** (tom Dieck, *Transformation Groups*,
p. 267). -/
theorem isQuotientMap_primeMap : IsQuotientMap (primeMap G) :=
  (isClosedMap_primeMap G).isQuotientMap (continuous_primeMap G) (surjective_primeMap G)

variable (G) in
/-- `C(G)` is integral over `A(G)` (tom Dieck, *Transformation Groups*, Exercise IV.(4.15) 2 (ii)
(p. 255)). -/
theorem isIntegral_ghost : (ghost G).IsIntegral := by
  have : CompactSpace (finiteWeylClasses G) :=
    isCompact_iff_compactSpace.1 (isClosed_finiteWeylClasses hG.out).isCompact
  exact (RingHom.isIntegral_of_surjective _ (ghost G).rangeRestrict_surjective).trans _ _
    (LocallyConstantSpectrum.isIntegral_subtype (ghost G).range)

/-- **Every prime ideal of `A(G)` has the form `q(K, p)` with `(K) ∈ φ(G)`** (tom Dieck,
*Transformation Groups*, Theorem IV.(4.2) (p. 251)). -/
theorem exists_mem_finiteWeylClasses_primeAt_eq (b : PrimeSpectrum (LieBurnsideRing G)) :
    ∃ c ∈ finiteWeylClasses G, ∃ p, primeAt c p = b := by
  have : CompactSpace (finiteWeylClasses G) :=
    isCompact_iff_compactSpace.1 (isClosed_finiteWeylClasses hG.out).isCompact
  obtain ⟨b', rfl⟩ := (isIntegral_ghost G).comap_surjective (ghost_injective G) b
  obtain ⟨c, p, rfl⟩ := LocallyConstantSpectrum.exists_eq_pointPrimeAt b'
  exact ⟨c, c.2, p, rfl⟩

variable (G) in
/-- **The map `φ(G) × Spec ℤ → Spec A(G)`**, `((H), (p)) ↦ q(H, p)`, is continuous, closed and
surjective (tom Dieck, *Transformation Groups*, Exercise IV.(4.15) 2 (iii) (p. 255)). -/
theorem primeMap_finiteWeylClasses :
    let q := fun y : finiteWeylClasses G × PrimeSpectrum ℤ => primeAt y.1.1 y.2
    Continuous q ∧ IsClosedMap q ∧ Function.Surjective q := by
  refine ⟨(continuous_primeMap G).comp (continuous_subtype_val.prodMap continuous_id),
    (isClosedMap_primeMap G).comp ((isClosed_finiteWeylClasses hG.out).isClosedEmbedding_subtypeVal
      |>.prodMap .id).isClosedMap, fun b => ?_⟩
  obtain ⟨c, hc, p, h⟩ := exists_mem_finiteWeylClasses_primeAt_eq b
  exact ⟨(⟨c, hc⟩, p), h⟩

/-- `q(H, p) = q(K, p)` if `H ⊴ K` and `K/H` is a torus (tom Dieck, *Transformation Groups*,
Proposition IV.(4.5) (i) (p. 252)). -/
theorem primeAt_eq_of_torus {H K : SubgroupSpace G}
    (h : IsTorusExtension H.toSubgroup K.toSubgroup) (p : PrimeSpectrum ℤ) :
    primeAt (.mk H) p = primeAt (.mk K) p := by
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  rw [mem_primeAt_mk, mem_primeAt_mk, apply_eq_of_torus x h]

/-- `q(H, p) = q(K, p)` if `H ⊴ K` and `K/H` has prime order `p` (tom Dieck, *Transformation
Groups*, Proposition IV.(4.5) (i) (p. 252)). -/
theorem primeAt_eq_of_prime {H K : SubgroupSpace G} {n : ℕ}
    (h : IsPrimeExtension n H.toSubgroup K.toSubgroup) {p : PrimeSpectrum ℤ}
    (hp : (n : ℤ) ∈ p.asIdeal) : primeAt (.mk H) p = primeAt (.mk K) p := by
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  rw [mem_primeAt_mk, mem_primeAt_mk]
  obtain ⟨m, hm⟩ := (modEq_of_prime x h).dvd
  have h₁ : mark K x - mark H x ∈ p.asIdeal := hm ▸ Ideal.mul_mem_right _ _ hp
  exact ⟨fun h₂ => by simpa using add_mem h₁ h₂, fun h₂ => by simpa using sub_mem h₂ h₁⟩

/-- **`q(H, p) = q(K, p')` implies `(H_s) = (K_s)`** (tom Dieck, *Transformation Groups*,
Proposition IV.(7.4) (p. 268)): if the classes are different, some idempotent of `A(G)` belongs to
`q(K, p')` and not to `q(H, p)`. -/
theorem solvableResidual_eq_of_primeAt_eq {c d : SubgroupClassSpace G} {p p' : PrimeSpectrum ℤ}
    (h : primeAt c p = primeAt d p') : c.solvableResidual = d.solvableResidual := by
  rw [← c.mk_rep, ← d.mk_rep] at h ⊢
  by_contra hne
  obtain ⟨e, -, h₁, h₂⟩ := exists_isIdempotentElem hne
  have h₃ : e ∈ (primeAt (.mk d.rep) p').asIdeal := by
    rw [mem_primeAt_mk, h₂]
    exact zero_mem _
  rw [← h, mem_primeAt_mk, h₁] at h₃
  exact p.2.ne_top ((Ideal.eq_top_iff_one _).2 h₃)

variable (G) in
/-- **The map `t : Spec A(G) → Π`, `q(H, p) ↦ (H_s)`** (tom Dieck, *Transformation Groups*,
Proposition IV.(7.4) (p. 268)). -/
def toPerfectClasses (x : PrimeSpectrum (LieBurnsideRing G)) : perfectClasses G :=
  ⟨(Function.surjInv (surjective_primeMap G) x).1.solvableResidual,
    solvableResidual_mem_perfectClasses _⟩

/-- `t(q(H, p)) = (H_s)`. -/
@[simp]
theorem toPerfectClasses_primeAt (c : SubgroupClassSpace G) (p : PrimeSpectrum ℤ) :
    (toPerfectClasses G (primeAt c p) : SubgroupClassSpace G) = c.solvableResidual :=
  solvableResidual_eq_of_primeAt_eq (Function.surjInv_eq (surjective_primeMap G) (primeAt c p))

variable (G) in
/-- The map `t` is continuous (tom Dieck, *Transformation Groups*, Proposition IV.(7.4)
(p. 268)). -/
theorem continuous_toPerfectClasses : Continuous (toPerfectClasses G) := by
  refine (isQuotientMap_primeMap G).continuous_iff.2 (continuous_induced_rng.2 ?_)
  exact ((SubgroupClassSpace.continuous_solvableResidual hG.out).comp continuous_fst).congr
    fun y => (toPerfectClasses_primeAt y.1 y.2).symm

variable (G) in
/-- The map `t` is surjective (tom Dieck, *Transformation Groups*, Proposition IV.(7.4)
(p. 268)). -/
theorem surjective_toPerfectClasses : Function.Surjective (toPerfectClasses G) := fun c =>
  ⟨primeAt c.1 ⊥, Subtype.ext ((toPerfectClasses_primeAt _ _).trans
    (mem_perfectClasses_iff.1 c.2))⟩

/-! ### The components -/

/-- `q(H, p)` and `q(H, 0)` lie in the same component. -/
theorem connectedComponents_primeAt (c : SubgroupClassSpace G) (p : PrimeSpectrum ℤ) :
    ConnectedComponents.mk (primeAt c p) = ConnectedComponents.mk (primeAt c ⊥) := by
  have h : IsPreconnected (range (primeAt c)) :=
    isPreconnected_range ((continuous_primeMap G).comp (Continuous.prodMk_right c))
  exact ConnectedComponents.coe_eq_coe'.2
    (h.subset_connectedComponent (mem_range_self ⊥) (mem_range_self p))

/-- `q(H_s, 0)` and `q(H, 0)` lie in the same component (tom Dieck, *Transformation Groups*, proof
of Theorem IV.(7.5) (p. 268)). -/
theorem connectedComponents_solvableResidual (c : SubgroupClassSpace G) :
    ConnectedComponents.mk (primeAt c.solvableResidual ⊥) =
      ConnectedComponents.mk (primeAt c ⊥) := by
  have hR : IsSolvableChainRelation fun H K : SubgroupSpace G =>
      ConnectedComponents.mk (primeAt (.mk H) ⊥) = ConnectedComponents.mk (primeAt (.mk K) ⊥) :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
      torus := fun H K h => congrArg _ (primeAt_eq_of_torus h ⊥)
      prime := fun n H K h => by
        let p : PrimeSpectrum ℤ := ⟨Ideal.span {(n : ℤ)},
          (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 h.1.ne_zero)).2
            (Nat.prime_iff_prime_int.1 h.1)⟩
        rw [← connectedComponents_primeAt _ p, ← connectedComponents_primeAt (.mk K) p,
          primeAt_eq_of_prime h (Ideal.mem_span_singleton_self _)] }
  rw [← c.mk_rep]
  exact hR.solvableResidual hG.out c.rep

variable (G) in
/-- **The map `u` from the components of `Spec A(G)` to `Π`** with `u ∘ π₀ = t` (tom Dieck,
*Transformation Groups*, p. 268). -/
def componentsMap : ConnectedComponents (PrimeSpectrum (LieBurnsideRing G)) → perfectClasses G :=
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  (continuous_toPerfectClasses G).connectedComponentsLift

/-- `u` maps the component of `x` to `t(x)`. -/
@[simp]
theorem componentsMap_mk (x : PrimeSpectrum (LieBurnsideRing G)) :
    componentsMap G (ConnectedComponents.mk x) = toPerfectClasses G x := rfl

/-- `u` is the only map with `u ∘ π₀ = t`. -/
theorem componentsMap_unique
    (v : ConnectedComponents (PrimeSpectrum (LieBurnsideRing G)) → perfectClasses G)
    (hv : ∀ x, v (ConnectedComponents.mk x) = toPerfectClasses G x) : v = componentsMap G :=
  funext fun y => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe y
    exact hv x

variable (G) in
/-- The map `u` is bijective (tom Dieck, *Transformation Groups*, Theorem IV.(7.5) (p. 268)). -/
theorem bijective_componentsMap : Function.Bijective (componentsMap G) := by
  refine ⟨fun y z h => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe y
    obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨⟨c, p⟩, rfl⟩ := surjective_primeMap G x
    obtain ⟨⟨d, p'⟩, rfl⟩ := surjective_primeMap G x'
    have h' : c.solvableResidual = d.solvableResidual :=
      (toPerfectClasses_primeAt c p).symm.trans
        ((congrArg Subtype.val h).trans (toPerfectClasses_primeAt d p'))
    exact (connectedComponents_primeAt c p).trans
      ((connectedComponents_solvableResidual c).symm.trans
      ((congrArg (fun a => ConnectedComponents.mk (primeAt a ⊥)) h').trans
        ((connectedComponents_solvableResidual d).trans (connectedComponents_primeAt d p').symm)))
  · obtain ⟨x, hx⟩ := surjective_toPerfectClasses G c
    exact ⟨ConnectedComponents.mk x, hx⟩

variable (G) in
/-- **The components of `Spec A(G)`** (tom Dieck, *Transformation Groups*, Theorem IV.(7.5) (p.
268)): the map `u` from the space of the components of `Spec A(G)` to the space `Π` of the conjugacy
classes of perfect subgroups, induced by `q(H, p) ↦ (H_s)`, is a homeomorphism. -/
def componentsHomeomorph :
    ConnectedComponents (PrimeSpectrum (LieBurnsideRing G)) ≃ₜ perfectClasses G :=
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_componentsMap G))
    (continuous_toPerfectClasses G).connectedComponentsLift_continuous

/-- The homeomorphism `u` maps the component of `x` to `t(x)`. -/
@[simp]
theorem componentsHomeomorph_mk (x : PrimeSpectrum (LieBurnsideRing G)) :
    componentsHomeomorph G (ConnectedComponents.mk x) = toPerfectClasses G x := rfl

end LieBurnsideRing

end TopComb
