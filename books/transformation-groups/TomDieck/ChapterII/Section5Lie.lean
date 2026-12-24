module

public import TomDieck.ChapterII.Section5Congruences
public import TopComb.EquivariantHomotopy.SphereDegreesLie.Homotopies

/-!
# Chapter II, Section 5. Maps between complex representation spheres, for compact Lie groups

T. tom Dieck, *Transformation Groups*, II §5, pp. 136–139: the congruences (5.13), (5.14), Theorem
(5.17) with its inductive step (5.18), and (5.19), Exercise 2, for a compact Lie group `G`. The
statements for finite groups are in `TomDieck.ChapterII.Section5Congruences` and
`TomDieck.ChapterII.Section5Oriented`, and the notation of the first of these files is used here.

* A compact Lie group is a compact topological group with
  `TopologicalGroup.IsFiniteDimRealLieGroup G`. A complex representation is a unitary representation
  `ρ : G →* (V ≃ₗᵢ[ℂ] V)` such that `(g, v) ↦ ρ g v` is continuous.
* `SubgroupSpace G` is the set of closed subgroups. The space `φ(G)` of the conjugacy classes `(H)`
  of closed subgroups with finite `WH` is `finiteWeylClasses G`; `⟨.mk H, hH⟩` is the class of `H`,
  and `c.1.rep` is a group in the class `c`. The group `C(G)` of the continuous functions
  `φ(G) → ℤ` is `LocallyConstant (finiteWeylClasses G) ℤ`.
* The sums over `(K) ∈ φ(G)` are finite: only the classes with `n(H, K) ≠ 0` contribute, and these
  are the classes of preimages of subgroups of the finite group `WH`.
-/

@[expose] public section

noncomputable section

open Module TauCeti TopComb TopComb.UnitaryRep TopComb.BurnsideRing
open scoped OnePoint Pointwise

namespace TomDieck

/-! ### The space `φ(G)` and the congruences -/

section Congruences

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **II §5, p. 136**: if `(H) ∈ φ(G)` and `H ⊆ K` for a closed subgroup `K`, then
`(K) ∈ φ(G)`. -/
theorem unnumbered_II_5_p136_finite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K : SubgroupSpace G} (hH : Finite (NormalizerQuotient H.toSubgroup)) (hHK : H ≤ K) :
    Finite (NormalizerQuotient K.toSubgroup) :=
  mk_mem_finiteWeylClasses_iff.1 (mem_finiteWeylClasses_of_le hG
    (mk_mem_finiteWeylClasses_iff.2 hH) (orbitType_mk_mono hHK))

/-- **The groups in the congruence (5.13)**. Let `H` be a closed subgroup of the compact Lie group
`G` with finite `WH`. The groups `K` with `H ⊴ K` which correspond to the subgroups `K/H` of `WH`
are closed, and they have finite `WK`. -/
theorem display_II_5_13_subgroups_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) [hW : Finite H.toSubgroup.WeylGroup]
    (L : Subgroup H.toSubgroup.WeylGroup) :
    IsClosed (weylPreimage H.toSubgroup L : Set G) ∧
      Finite (NormalizerQuotient (weylPreimage H.toSubgroup L)) :=
  have hW' : Finite (NormalizerQuotient H.toSubgroup) := hW
  have h := H.isClosed_weylPreimage L
  ⟨h, unnumbered_II_5_p136_finite hG (K := .mk _ h) hW' (le_weylPreimage H.toSubgroup L)⟩

/-- **Display II (5.13)** for maps `S^V → S^W` and a compact Lie group `G`. Let `H` be a closed
subgroup with finite `WH`. The sum over the conjugacy classes of subgroups `K/H` of `WH` of
`|NH : NH ∩ NK| n(V^H - W^H, K/H) d(f^K)` is a multiple of `|WH|`. All these groups `K` are closed
with finite `WK`, and the summands for groups `K/H` which are not cyclic are zero. -/
theorem display_II_5_13_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {f : C(OnePoint V, OnePoint W)} (hf : IsOnePointEquivariant ρ σ f) (H : SubgroupSpace G)
    [Finite H.toSubgroup.WeylGroup] :
    (∃ m : ℤ, ∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct H.toSubgroup.WeylGroup)
        (Subgroup H.toSubgroup.WeylGroup),
      ((Subgroup.normalizer (weylPreimage H.toSubgroup ω.out : Set G)).relIndex
        (Subgroup.normalizer (H.toSubgroup : Set G)) : ℂ) *
          degreeNumber (weylRep ρ H.toSubgroup) (weylRep σ H.toSubgroup) ω.out *
            onePointDegree (fixedOnePointMap hf (weylPreimage H.toSubgroup ω.out)) =
              Nat.card H.toSubgroup.WeylGroup * m) ∧
      ∀ L : Subgroup H.toSubgroup.WeylGroup, IsClosed (weylPreimage H.toSubgroup L : Set G) ∧
        Finite (NormalizerQuotient (weylPreimage H.toSubgroup L)) ∧ (¬ IsCyclic L →
          degreeNumber (weylRep ρ H.toSubgroup) (weylRep σ H.toSubgroup) L = 0) :=
  ⟨display_II_5_13 H.toSubgroup hf, fun L ↦
    have h := display_II_5_13_subgroups_lie hG H L
    ⟨h.1, h.2, degreeNumber_of_not_isCyclic _ _⟩⟩

/-- **Display II (5.13)** for maps `S(V) → S(W)` and a compact Lie group `G`. -/
theorem display_II_5_13_sphere_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : SubgroupSpace G)
    [Finite H.toSubgroup.WeylGroup] :
    (∃ m : ℤ, ∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct H.toSubgroup.WeylGroup)
        (Subgroup H.toSubgroup.WeylGroup),
      ((Subgroup.normalizer (weylPreimage H.toSubgroup ω.out : Set G)).relIndex
        (Subgroup.normalizer (H.toSubgroup : Set G)) : ℂ) *
          degreeNumber (weylRep ρ H.toSubgroup) (weylRep σ H.toSubgroup) ω.out *
            fixedDegree f (weylPreimage H.toSubgroup ω.out) =
              Nat.card H.toSubgroup.WeylGroup * m) ∧
      ∀ L : Subgroup H.toSubgroup.WeylGroup, IsClosed (weylPreimage H.toSubgroup L : Set G) ∧
        Finite (NormalizerQuotient (weylPreimage H.toSubgroup L)) ∧ (¬ IsCyclic L →
          degreeNumber (weylRep ρ H.toSubgroup) (weylRep σ H.toSubgroup) L = 0) :=
  ⟨display_II_5_13_sphere H.toSubgroup f, fun L ↦
    have h := display_II_5_13_subgroups_lie hG H L
    ⟨h.1, h.2, degreeNumber_of_not_isCyclic _ _⟩⟩

/-- **Display II (5.14)** for maps `S^V → S^W` and a compact Lie group `G`: for a closed subgroup
`H` with finite `WH` the sum of `n(H, K) d(f^K)` over `(K) ∈ φ(G)` is a multiple of `|WH|`. There is
no condition on the dimensions. The coefficients are those of `display_II_5_14_coefficient`. -/
theorem display_II_5_14_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {f : C(OnePoint V, OnePoint W)} (hf : IsOnePointEquivariant ρ σ f) (H : SubgroupSpace G)
    [Finite H.toSubgroup.WeylGroup] :
    ∃ m : ℤ, ∑ᶠ c : finiteWeylClasses G, weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup *
      onePointDegree (fixedOnePointMap hf c.1.rep.toSubgroup) =
        Nat.card H.toSubgroup.WeylGroup * m := by
  refine (satisfiesLieCongruence_rep_iff (H := H.toSubgroup) hG
    (z := fun K ↦ onePointDegree (fixedOnePointMap hf K)) (fun g K ↦ ?_) H.isClosed).2
      (satisfiesCongruence_onePointDegree hf H.toSubgroup)
  rw [← fixedDegree_suspEquivariant, ← fixedDegree_suspEquivariant]
  exact fixedDegree_conj _ g K

/-- **Display II (5.14)** for maps `S(V) → S(W)` and a compact Lie group `G`. -/
theorem display_II_5_14_sphere_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : SubgroupSpace G)
    [Finite H.toSubgroup.WeylGroup] :
    ∃ m : ℤ, ∑ᶠ c : finiteWeylClasses G, weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup *
      fixedDegree f c.1.rep.toSubgroup = Nat.card H.toSubgroup.WeylGroup * m :=
  (satisfiesLieCongruence_rep_iff (H := H.toSubgroup) hG (fixedDegree_conj f) H.isClosed).2
    (satisfiesCongruence_fixedDegree f H.toSubgroup)

end Congruences

/-! ### Degree functions -/

section DegreeFunctions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **II (5.14), integrality**, p. 136, for a compact Lie group `G`. If `dim V^H = dim W^H` for all
closed subgroups `H`, the numbers `n(H, K)` for `(H), (K) ∈ φ(G)` are integers with
`n(H, H) = 1`. -/
theorem display_II_5_14_integral_lie (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2)
    (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) →
      finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    ∃ n : SubgroupSpace G → finiteWeylClasses G → ℤ,
      (∀ (H : SubgroupSpace G) [Finite H.toSubgroup.WeylGroup] (c : finiteWeylClasses G),
        (n H c : ℂ) = weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup) ∧
      ∀ (H : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup)),
        n H ⟨.mk H, hH⟩ = 1 :=
  exists_int_weylCoefficient_of_lie hρ hσ h

/-- **II §5, p. 137, first part**: for `(K) ∈ φ(G)` with `V^K ≠ 0` there is an isotropy group
`H ⊇ K` of `S(V)` with `V^H = V^K`. It follows that `d(f^H) = d(f^K)` for each `G`-map
`f : S(V) → S(W)` if `dim V^L = dim W^L` for all closed subgroups `L`. -/
theorem unnumbered_II_5_p137_isotropy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (K : SubgroupSpace G) (hK : Finite (NormalizerQuotient K.toSubgroup))
    (h0 : finrank ℂ (fixed ρ K.toSubgroup) ≠ 0) :
    ∃ x : Sphere ρ, K.toSubgroup ≤ MulAction.stabilizer G x ∧
      fixed ρ (MulAction.stabilizer G x) = fixed ρ K.toSubgroup ∧
        ∀ f : EquivariantMap G (Sphere ρ) (Sphere σ),
          fixedDegree f (MulAction.stabilizer G x) = fixedDegree f K.toSubgroup :=
  let ⟨x, h1, h2⟩ := exists_mem_fixed_stabilizer_eq hG hρ K.isClosed hK h0
  ⟨x, h1, h2, fun f ↦
    fixedDegree_eq_of_fixed_eq_left (finrank_fixed_eq_of_isClosed hρ hσ h) f h2⟩

/-- **II §5, p. 137, second part**: for each closed subgroup `K` there is a closed subgroup `L` with
`(L) ∈ φ(G)` and `K ⊴ L` such that `L/K` is a torus. If `dim V^H = dim W^H` for all closed subgroups
`H`, then `d(f^K) = ± d(f^L)` for every `G`-map `f : S(V) → S(W)`. The sign can be chosen
independently of `f`. -/
theorem unnumbered_II_5_p137_torus_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (K : SubgroupSpace G) :
    ∃ L : SubgroupSpace G, IsTorusExtension K.toSubgroup L.toSubgroup ∧
      Finite (NormalizerQuotient L.toSubgroup) ∧ ∃ ε : ℤˣ,
        ∀ f : EquivariantMap G (Sphere ρ) (Sphere σ),
          fixedDegree f K.toSubgroup = ε * fixedDegree f L.toSubgroup :=
  let ⟨L, hL, hLW⟩ := exists_isTorusExtension_finite hG K
  ⟨L, hL, hLW, exists_sign_of_isTorusExtension
    (fun _ ↦ hρ.comp (continuous_id.prodMk continuous_const))
    (fun _ ↦ hσ.comp (continuous_id.prodMk continuous_const)) h hL K.isClosed L.isClosed⟩

/-- **The degree function is continuous** (p. 138): `(H) ↦ d(f^H)` is an element of `C(G)`. -/
theorem degreeFunction_II_5_continuous (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    ∃ z : LocallyConstant (finiteWeylClasses G) ℤ, ∀ (H : SubgroupSpace G)
      (hH : Finite (NormalizerQuotient H.toSubgroup)),
        z ⟨.mk H, hH⟩ = fixedDegree f H.toSubgroup :=
  ⟨⟨degreeFunction f, isLocallyConstant_degreeFunction hG hρ hσ f⟩, degreeFunction_mk f⟩

/-- **Theorem II (5.17)**. Let `V` and `W` be complex representations of the compact Lie group `G`
such that `dim V^H = dim W^H` for all closed subgroups `H`, and let `n(H, K)` be the integers of
(5.14), see `display_II_5_14_integral_lie`. A continuous function `z ∈ C(G)` is the degree function
`(H) ↦ d(f^H)` of a `G`-map `f : S(V) → S(W)` if and only if

* (i) `∑_(K) n(H, K) z(K) ≡ 0 mod |WH|` for each `(H) ∈ φ(G)`,
* (ii) `z(H) = 1` if `dim V^H = 0`,
* (iii) `z(H) = z(K)` if `V^H = V^K`. -/
theorem theorem_II_5_17_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    {n : SubgroupSpace G → finiteWeylClasses G → ℤ}
    (hn : ∀ (H : SubgroupSpace G) [Finite H.toSubgroup.WeylGroup] (c : finiteWeylClasses G),
      (n H c : ℂ) = weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup)
    (z : LocallyConstant (finiteWeylClasses G) ℤ) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ (H : SubgroupSpace G)
      (hH : Finite (NormalizerQuotient H.toSubgroup)),
        fixedDegree f H.toSubgroup = z ⟨.mk H, hH⟩) ↔
      (∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) →
        ∑ᶠ c : finiteWeylClasses G, n H c * z c ≡ 0
          [ZMOD Nat.card (NormalizerQuotient H.toSubgroup)]) ∧
      (∀ (H : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup)),
        finrank ℂ (fixed ρ H.toSubgroup) = 0 → z ⟨.mk H, hH⟩ = 1) ∧
      ∀ (H K : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup))
        (hK : Finite (NormalizerQuotient K.toSubgroup)),
        fixed ρ H.toSubgroup = fixed ρ K.toSubgroup → z ⟨.mk H, hH⟩ = z ⟨.mk K, hK⟩ := by
  have key : (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ (H : SubgroupSpace G)
      (hH : Finite (NormalizerQuotient H.toSubgroup)),
        fixedDegree f H.toSubgroup = z ⟨.mk H, hH⟩) ↔
      ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), degreeFunction f = z := by
    refine exists_congr fun f ↦ ⟨fun hf ↦ funext fun ⟨c, hc⟩ ↦ ?_, fun hf H hH ↦ ?_⟩
    · induction c using SubgroupClassSpace.ind with | h H => ?_
      exact (degreeFunction_mk f H hc).trans (hf H hc)
    · rw [← hf, degreeFunction_mk]
  rw [key, exists_degreeFunction_eq_iff hG hρ hσ h z]
  exact and_congr_left' (forall₂_congr fun H _ ↦
    satisfiesLieCongruence_iff_int H.toSubgroup (hn H) z)

/-- **The continuity of `z` in Theorem II (5.17)**. Condition (iii) implies that a function `z` on
`φ(G)` is continuous. So Theorem (5.17) holds for all functions `z : φ(G) → ℤ`. -/
theorem theorem_II_5_17_continuity (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {z : finiteWeylClasses G → ℤ}
    (hz : ∀ (H K : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup))
      (hK : Finite (NormalizerQuotient K.toSubgroup)),
      fixed ρ H.toSubgroup = fixed ρ K.toSubgroup → z ⟨.mk H, hH⟩ = z ⟨.mk K, hK⟩) :
    IsLocallyConstant z :=
  isLocallyConstant_of_fixed_eq hG hρ hz

/-- **Display II (5.18)**, the inductive step in the proof of (5.17), for a compact Lie group `G`.
Let `f : S(V) → S(W)` be a `G`-map with `d(f^L) = z(L)` for the closed groups `L` in a family `T` of
subgroups which is closed under conjugation and under larger groups. Let `H ∉ T` be an isotropy
group of `S(V)` with finite `WH` such that all larger closed groups are in `T`, and let `z` satisfy
the congruence (5.14) at `H`. Then there is a `G`-map `k` which agrees with `f` on `S(V)^L` for
`L ∈ T`, with `d(k^L) = z(L)` for the closed groups `L ∈ T` and for the groups `L` conjugate to
`H`. -/
theorem display_II_5_18_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    {z : Subgroup G → ℤ} (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    {T : Set (Subgroup G)} (hTc : ∀ L ∈ T, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ T)
    (hTm : ∀ L ∈ T, ∀ L', L ≤ L' → L' ∈ T) {f : EquivariantMap G (Sphere ρ) (Sphere σ)}
    (hf : ∀ L ∈ T, IsClosed (L : Set G) → fixedDegree f L = z L) {H : SubgroupSpace G}
    (hH : ∃ x : Sphere ρ, MulAction.stabilizer G x = H.toSubgroup)
    [Finite H.toSubgroup.WeylGroup] (hHT : H.toSubgroup ∉ T)
    (hH' : ∀ L : Subgroup G, IsClosed (L : Set G) → H.toSubgroup < L → L ∈ T)
    (hc : ∃ m : ℤ, ∑ᶠ c : finiteWeylClasses G,
      weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup * z c.1.rep.toSubgroup =
        Nat.card H.toSubgroup.WeylGroup * m) :
    ∃ k : EquivariantMap G (Sphere ρ) (Sphere σ),
      (∀ L ∈ T, ∀ x ∈ MulAction.fixedPoints L (Sphere ρ), k x = f x) ∧
      (∀ L ∈ T, IsClosed (L : Set G) → fixedDegree k L = z L) ∧
      ∀ g : G, fixedDegree k (H.toSubgroup.map (MulAut.conj g).toMonoidHom) = z H.toSubgroup :=
  exists_fixedDegree_eq_of_family_of_lie hG hρ hσ h hz hTc hTm hf hH hHT hH'
    ((satisfiesLieCongruence_rep_iff (H := H.toSubgroup) hG hz H.isClosed).1 hc)

omit [IsTopologicalGroup G] in
/-- **II §5, p. 136**: the `G`-homotopy class of a `G`-map `f : S(V) → S(W)` is determined by the
degrees `d(f^H)` for the isotropy groups `H` of `S(V)` with finite `WH`, if
`dim V^H = dim W^H` for all closed subgroups `H`. -/
theorem unnumbered_II_5_p136_homotopy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (f₀ f₁ : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    IsGHomotopic G f₀.toContinuousMap f₁.toContinuousMap ↔
      ∀ x : Sphere ρ, Finite (NormalizerQuotient (MulAction.stabilizer G x)) →
        fixedDegree f₀ (MulAction.stabilizer G x) = fixedDegree f₁ (MulAction.stabilizer G x) :=
  (isGHomotopic_iff_of_lie hG hρ hσ h ⟨_, f₀.map_smul⟩ ⟨_, f₁.map_smul⟩).trans
    ⟨fun hd x hx ↦ hd _ ⟨x, rfl⟩ hx, fun hd _ ⟨x, hx⟩ hW ↦ by subst hx; exact hd x hW⟩

/-! ### Exercise 2 -/

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  {τ : G →* (U ≃ₗᵢ[ℂ] U)}

/-- **Exercise II (5.19), 2** (p. 139). Let `V`, `W` and `U` be complex representations of the
compact Lie group `G`. If `S(V ⊕ U)` and `S(W ⊕ U)` are oriented homotopy equivalent, that is, if
there is a `G`-map `f` between them such that `f^H` has degree one for the canonical orientations
for each closed subgroup `H`, then the same holds for `S(V)` and `S(W)`. -/
theorem exercise_II_5_19_2_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (hτ : Continuous fun p : G × U ↦ τ p.1 p.2)
    (hf : ∃ f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)),
      ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ),
      ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree g H = 1 :=
  let ⟨f, h⟩ := hf
  let ⟨g, hg⟩ := exists_oriented_of_sum_of_lie hG hρ hσ hτ f h
  ⟨g, fun H _ ↦ hg H⟩

/-- **Exercise II (5.19), 2** (p. 139), with the converse: `S(V ⊕ U)` and `S(W ⊕ U)` are oriented
homotopy equivalent if and only if `S(V)` and `S(W)` are. For the converse one takes the join with
the identity of `S(U)`. -/
theorem exercise_II_5_19_2_iff_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (hτ : Continuous fun p : G × U ↦ τ p.1 p.2) :
    (∃ f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)),
      ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree f H = 1) ↔
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ),
      ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree g H = 1 :=
  ⟨exercise_II_5_19_2_lie hG hρ hσ hτ, fun ⟨g, hg⟩ ↦ ⟨joinMap g (idMap τ), fun H _ ↦
    fixedDegree_joinMap_idMap (fun K ↦ (fixedDegree_topologicalClosure hρ hσ g K).symm.trans
      (hg _ K.isClosed_topologicalClosure)) H⟩⟩

omit [IsTopologicalGroup G] in
/-- **The definition in Exercise II (5.19), 2** (p. 139), for a compact Lie group `G`. A `G`-map
`f : S(V) → S(W)` such that `f^H` has degree one for each closed subgroup `H` is a `G`-homotopy
equivalence, and it has a `G`-homotopy inverse `g` with the same property. -/
theorem exercise_II_5_19_2_equivalence_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere σ) (Sphere ρ),
      (∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree g H = 1) ∧
      IsGHomotopic G (g.toContinuousMap.comp f.toContinuousMap) (ContinuousMap.id _) ∧
      IsGHomotopic G (f.toContinuousMap.comp g.toContinuousMap) (ContinuousMap.id _) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_oriented_inverse_of_lie hG hρ hσ f hf
  have e1 : (compMap g f).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap :=
    ContinuousMap.ext (compMap_apply g f)
  have e2 : (compMap f g).toContinuousMap = f.toContinuousMap.comp g.toContinuousMap :=
    ContinuousMap.ext (compMap_apply f g)
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨g, fun H _ ↦ hg H, h1, h2⟩

end DegreeFunctions

end TomDieck
