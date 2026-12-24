module

public import TopComb.EquivariantHomotopy.StableStemInduction.EulerMarks
public import TopComb.EquivariantHomotopy.StableStemInduction.SubgroupRestriction

/-!
# Chapter IV, Section 2: the Burnside ring and stable self-maps of `S⁰`

T. tom Dieck, *Transformation Groups*, IV §2, pp. 240–244, and II.(8.4), pp. 156–157, for a finite
group `G`.

* `ω₀ᴳ` is the ring `TopComb.StableStem G`, and `d_H : ω₀ᴳ → ℤ`, `[f] ↦ deg f^H`, is
  `TopComb.stemDegree H`.
* `TomDieck.eulerRelation G` is the equivalence relation of pp. 157 and 240 on compact `G`-ENRs:
  `X ∼ Y` if and only if `χ(X^H) = χ(Y^H)` for all subgroups `H`. By Exercise (2.22).1 the ring
  `A(G)` consists of its classes.
* `TopComb.EulerClassGroup G` is the ring `U'(G)` of Section 1, p. 230, defined by the equality of
  all `χ(X^K/NK)`.
* Euler characteristics are those of integral Čech cohomology.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Cech MulAction

namespace TomDieck

variable (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The equivalence relation** of pp. 157 and 240 on compact `G`-ENRs: `X ∼ Y` if and only if
`χ(X^H) = χ(Y^H)` for all subgroups `H` of the finite group `G`. -/
@[implicit_reducible]
def eulerRelation : Setoid (CompactGENR G) where
  r X Y := ∀ H : Subgroup G,
    eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅
  iseqv := ⟨fun _ _ ↦ rfl, fun h H ↦ (h H).symm, fun h h' H ↦ (h H).trans (h' H)⟩

variable {G} [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The relations of p. 230 and of p. 240 agree** for a finite group `G`: for compact `G`-ENRs `X`
and `Y`, all numbers `χ(X^K/NK)` and `χ(Y^K/NK)` are equal if and only if all numbers `χ(X^H)` and
`χ(Y^H)` are equal. -/
theorem eulerRelation_iff (X Y : CompactGENR G) :
    (∀ K : Subgroup G, fixedOrbitEulerChar K X = fixedOrbitEulerChar K Y) ↔
      ∀ H : Subgroup G,
        eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅ := by
  rw [← EulerClassGroup.of_eq_of_iff_fixedPoints, EulerClassGroup.of_eq_of_iff]
  exact ⟨fun h K _ ↦ h K, fun h K ↦ h K (isClosed_discrete _)⟩

/-- **II.(8.4)** (p. 157) for a finite group `G`, with the ring `A(G)` of compact `G`-ENRs of
Chapter IV, Section 2: there is exactly one map `I` from the set `A(G)` of equivalence classes to
`ω₀ᴳ` such that `I[X]` has the degree function `(H) ↦ χ(X^H)` for every compact `G`-ENR `X`. It is
bijective, it carries disjoint unions to sums, cartesian products to products and the point to `1`,
and `I[G/K]` is the index `I(G/K)`. Every element of `ω₀ᴳ` is `I[Y]` for a finite `G`-complex
`Y`. -/
theorem display_II_8_4_burnside :
    ∃ I : Quotient (eulerRelation G) ≃ StableStem G,
      (∀ (X : CompactGENR G) (H : Subgroup G), stemGhostHom G (I (Quotient.mk _ X))
        (OrbitType.mk H) = eulerChar (fixedSubMulAction H X) ∅) ∧
      (∀ X Y : CompactGENR G, I (Quotient.mk _ (X.sum hG.out Y)) =
        I (Quotient.mk _ X) + I (Quotient.mk _ Y)) ∧
      (∀ X Y : CompactGENR G, I (Quotient.mk _ (X.prod hG.out Y)) =
        I (Quotient.mk _ X) * I (Quotient.mk _ Y)) ∧
      I (Quotient.mk _ EulerClassGroup.point) = 1 ∧
      (∀ K : Subgroup G, I (Quotient.mk _ (.orbit hG.out K (isClosed_discrete _))) =
        stemIndex G (G ⧸ K)) ∧
      (∀ z : StableStem G, ∃ Y : FiniteGComplex G,
        I (Quotient.mk _ (.ofFiniteGComplex hG.out Y)) = z) ∧
      ∀ J : Quotient (eulerRelation G) → StableStem G,
        (∀ (X : CompactGENR G) (H : Subgroup G), stemGhostHom G (J (Quotient.mk _ X))
          (OrbitType.mk H) = eulerChar (fixedSubMulAction H X) ∅) → J = I := by
  let q : Quotient (eulerRelation G) ≃ EulerClassGroup G :=
    Quotient.congr (Equiv.refl _) fun X Y ↦ (EulerClassGroup.of_eq_of_iff_fixedPoints.symm.trans
      EulerClassGroup.of_eq_of_iff)
  let I : Quotient (eulerRelation G) ≃ StableStem G := q.trans (retractStemEquiv G).toEquiv
  have hI (X : CompactGENR G) :
      I (Quotient.mk _ X) = retractStemEquiv G (EulerClassGroup.of X) := rfl
  have hd (X : CompactGENR G) (H : Subgroup G) : stemGhostHom G (I (Quotient.mk _ X))
      (OrbitType.mk H) = eulerChar (fixedSubMulAction H X) ∅ := by
    rw [stemGhostHom_mk, hI, stemDegree_retractStemEquiv_of]
  refine ⟨I, hd, fun X Y ↦ ?_, fun X Y ↦ ?_, ?_, fun K ↦ ?_, fun z ↦ ?_, fun J hJ ↦ ?_⟩
  · rw [hI, hI, hI, ← map_add, EulerClassGroup.of_add_of]
  · rw [hI, hI, hI, ← map_mul, EulerClassGroup.of_mul_of]
  · rw [hI, ← EulerClassGroup.one_eq_of_point]
    exact (retractStemEquiv G).map_one
  · exact (hI _).trans (retractStemEquiv_orbit K)
  · obtain ⟨Y, hY⟩ := EulerClassGroup.exists_finiteGComplex ((retractStemEquiv G).symm z)
    refine ⟨Y, (hI _).trans ?_⟩
    exact (congrArg (retractStemEquiv G) hY).trans ((retractStemEquiv G).apply_symm_apply z)
  · refine funext fun x ↦ ?_
    induction x using Quotient.inductionOn with
    | h X =>
      exact stableStem_ext fun H ↦ by
        rw [← stemGhostHom_mk, ← stemGhostHom_mk, hJ, hd]

/-- **IV.(2.2)** (p. 240) for a finite group `G`, arbitrary compact `G`-ENRs `X` and the images in
`ω₀ᴳ`: the element with the degree function `(H) ↦ χ(X^H)` is `∑_(H) χ_c(X_(H)/G) I(G/H)`. -/
theorem proposition_IV_2_2_stems [Fintype (OrbitType G)] (X : CompactGENR G) (z : StableStem G)
    (hz : ∀ H : Subgroup G, stemDegree H z = eulerChar (fixedSubMulAction H X) ∅) :
    z = ∑ o : OrbitType G, orbitTypeEulerChar X o • stemIndex G (G ⧸ o.out) := by
  have h : z = burnsideStemEquiv G (EulerClassGroup.burnsideEquiv G (EulerClassGroup.of X)) :=
    stableStem_ext fun H ↦ by
      rw [hz, stemDegree_burnsideStemEquiv, EulerClassGroup.mark_burnsideEquiv_of]
  rw [h, EulerClassGroup.burnsideEquiv_of, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_zsmul, ← burnsideStemEquiv_classOf, BurnsideRing.classOf_quotient, OrbitType.mk_out]

omit [TopologicalSpace G] [DiscreteTopology G] hG in
/-- **`d_H I_G = φ_H`** (p. 244) for a finite group `G`: the degree `d_H(I_G(x))` is `φ_H(x)`, for
`x` in the Burnside ring `A(G)` of finite `G`-sets. -/
theorem degree_index_IV_2 (H : Subgroup G) (x : BurnsideRing G) :
    stemDegree H (burnsideStemEquiv G x) = BurnsideRing.mark H x :=
  stemDegree_burnsideStemEquiv H x

omit [TopologicalSpace G] [DiscreteTopology G] hG in
/-- **`I_G` and the restriction (2.12)** (p. 244), for the inclusion of a subgroup `H` of a finite
group `G`: there is exactly one map `res : ω₀ᴳ → ω₀ᴴ` which sends the class of a pointed `G`-map
`f : S^V → S^V` to the class of `f` as an `H`-map. It is a homomorphism of rings, it satisfies
`res(I_G(x)) = I_H(res(x))`, and `d_K(res z) = d_K(z)` for `K ≤ H`. -/
theorem restriction_index_IV_2 (H : Subgroup G) :
    ∃ r : StableStem G →+* StableStem H,
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [DistribMulAction G V] [SMulCommClass G ℂ V] (f : SphereSelfMap G V),
        r (stemClass f) = stemClass (f.res H)) ∧
      (∀ x : BurnsideRing G,
        r (burnsideStemEquiv G x) = burnsideStemEquiv H (BurnsideRing.res H.subtype x)) ∧
      (∀ (K : Subgroup H) (z : StableStem G),
        stemDegree K (r z) = stemDegree (K.map H.subtype) z) ∧
      ∀ r' : StableStem G → StableStem H,
        (∀ (M : ComplexModule G) (f : SphereSelfMap G M.Space),
          r' (stemClass f) = stemClass (f.res H)) → r' = r := by
  refine ⟨stemRes H, fun V _ _ _ _ _ f ↦ stemRes_stemClass H f, stemRes_burnsideStemEquiv H,
    stemDegree_stemRes H, fun r' h ↦ funext fun z ↦ ?_⟩
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  rw [h, stemRes_stemClass]

end TomDieck
