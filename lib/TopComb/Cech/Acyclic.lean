module

public import TopComb.Cech.Spheres
public import TopComb.Cech.Bockstein
public import TopComb.Cech.SubgroupTransfer
public import TopComb.Cech.SmithOrbit
public import TopComb.Cech.FinitisticOrbit
public import TopComb.Smith.Acyclic
public import TopComb.TransformationGroups.OneTypeExtension
public import TopComb.TransformationGroups.OrbitSpace

@[expose] public section

/-!
# Acyclicity of orbit spaces of finite groups

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.12 (p. 145), with the proof
of Theorem III.5.4 (pp. 131–132) carried out in Čech cohomology.

* `Cech.quotientQuotientHomeomorph`: `(X/H)/(G/H) ≃ₜ X/G` for `H ⊴ G`, with the action of `G/H`
  on `X/H` (`Cech.continuousConstSMul_quotient_orbitRel`); orbit spaces of finite groups acting on
  paracompact Hausdorff spaces are paracompact Hausdorff
  (`Cech.t2Space_orbitRel_quotient_of_finite`, `Cech.paracompactSpace_orbitRel_quotient_of_finite`).
* Mod `p` acyclicity (`Cech.IsModCohomologyDisk p X ∅ 0`) passes to `X/G` for `G` of order `p`
  (`Cech.quotient_isModCohomologyDisk_of_card_eq_prime`: Theorem III.7.11 for `X^G`, then
  Theorem III.7.9 and the sequence of `(X*, X^G, ∅)`), for `p`-groups by induction through a
  normal subgroup of order `p` (`Cech.quotient_isModCohomologyDisk_of_isPGroup`), and for all
  finite groups through a Sylow subgroup (`Cech.quotient_isModCohomologyDisk`).
* `Cech.IsAcyclic X`: `X` is nonempty and `X → pt` induces isomorphisms in integral Čech
  cohomology. An acyclic space is mod `q` acyclic for every prime `q`
  (`Cech.IsAcyclic.isModCohomologyDisk`); integral acyclicity of `X/G` follows from its mod `q`
  acyclicity for all `q` and `μ^* π^* = |G|` (`Cech.IsAcyclic.of_transfer`), since the Bockstein
  sequences leave `Ȟ(X/G; ℤ)` without torsion (`Cech.eq_zero_of_prime_smul_eq_zero`).
* **Theorem III.7.12**: `Cech.IsAcyclic.quotient`.
-/

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

section Quotients

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **Orbit spaces of finite groups acting on Hausdorff spaces are Hausdorff** (Theorem I.3.1(1)
of Bredon, for `G` finite and discrete). -/
theorem t2Space_orbitRel_quotient_of_finite [Finite G] [T2Space X] :
    T2Space (orbitRel.Quotient G X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact t2Space_orbitRel_quotient

/-- **Orbit spaces of finite groups acting on paracompact spaces are paracompact**. -/
theorem paracompactSpace_orbitRel_quotient_of_finite [Finite G] [ParacompactSpace X] :
    ParacompactSpace (orbitRel.Quotient G X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact paracompactSpace_orbitRel_quotient

variable (H : Subgroup G) [H.Normal]

/-- **`G/H` acts on `X/H` by homeomorphisms** (Bredon, proof of Theorem III.5.4, p. 131). -/
instance continuousConstSMul_quotient_orbitRel :
    ContinuousConstSMul (G ⧸ H) (orbitRel.Quotient H X) where
  continuous_const_smul q := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    have h : (fun y : orbitRel.Quotient H X => (g : G ⧸ H) • y) =
        Quotient.lift (fun x => (Quotient.mk (orbitRel H X) (g • x) : orbitRel.Quotient H X))
          (fun x y hxy => congrArg ((g : G ⧸ H) • ·) (Quotient.sound hxy)) := by
      funext y
      induction y using Quotient.inductionOn' with | h x => rfl
    rw [h]
    exact (continuous_quotient_mk'.comp (continuous_const_smul g)).quotient_lift _

variable (X) in
/-- **`(X/H)/(G/H) ≃ₜ X/G`** for a normal subgroup `H` (Bredon, proof of Theorem III.5.4,
p. 131). -/
def quotientQuotientHomeomorph :
    orbitRel.Quotient (G ⧸ H) (orbitRel.Quotient H X) ≃ₜ orbitRel.Quotient G X where
  toEquiv := Smith.quotientQuotientEquiv X H
  continuous_toFun :=
    ((continuous_quotient_mk' (s := orbitRel G X)).quotient_lift _).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_quotient_mk').quotient_lift _

variable (G X) in
/-- **The orbit space of the trivial group**: for `G` trivial, `X ≃ₜ X/G`. -/
def quotientHomeomorphOfSubsingleton [Subsingleton G] : X ≃ₜ orbitRel.Quotient G X where
  toFun := Quotient.mk _
  invFun := Quotient.lift id fun x y ⟨g, hg⟩ => by
    have hg' : g • y = x := hg
    rw [Subsingleton.elim g 1, one_smul] at hg'
    exact hg'.symm
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨x⟩
    rfl
  continuous_toFun := continuous_quotient_mk'
  continuous_invFun := continuous_id.quotient_lift _

end Quotients

section PrimeOrder

variable {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime] {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction H X] [ContinuousConstSMul H X]

/-- **Mod `p` acyclicity passes to the orbit space, prime order** (Bredon, proof of
Theorem III.5.4, p. 131, in Čech cohomology, as in Theorem III.7.12, p. 145): for `H` of prime
order `p` and `X` finitistic and mod `p` acyclic, `X^H` is mod `p` acyclic (Theorem III.7.11),
Theorem III.7.9 with `ρ = σ` gives `Ȟ_σ(X) = 0`, so `Ȟ(X*, X^H) = 0` by (7.6), and the sequence
of the triple `(X*, X^H, ∅)` of (7.8) gives `Ȟ(X*) ≅ Ȟ(X^H)`. -/
theorem quotient_isModCohomologyDisk_of_card_eq_prime (hH : Nat.card H = p) {h₀ : H}
    (hh₀ : ∀ h : H, h ∈ Subgroup.zpowers h₀) (hX : Finitistic X)
    (hac : IsModCohomologyDisk p X ∅ 0) :
    IsModCohomologyDisk p (orbitRel.Quotient H X) ∅ 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hA : ∀ h : H, h • (∅ : Set X) ⊆ ∅ := fun h => by simp
  obtain ⟨r, hr, hF, -⟩ := prime_fixed_isModCohomologyDisk hH hh₀ hX isClosed_empty hA hac
  obtain rfl : r = 0 := by omega
  -- `Ȟ_σ(X) = 0` (Theorem III.7.9)
  have hσ : ∀ n, Subsingleton (smithCohomology H X hA .rel p h₀ (p - 1)
      (Smith.fieldCoeff.{0, u} (ZMod p)) n) := fun n => by
    have h := floyd_rank_inequality hA (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty hH hh₀
      hX (i := p - 1) (by omega) le_rfl n
    have hsum : ∑' j : Set.Ici n, rankENat (ZMod p) (fixedPointsCohomology H X p
        (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ j) = ∑' j : Set.Ici n, rankENat (ZMod p)
          (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
      tsum_congr fun j => (hF j).trans (hac j).symm
    rw [hsum] at h
    have hfin : ∑' j : Set.Ici n, rankENat (ZMod p)
        (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≠ ⊤ :=
      ne_top_of_le_ne_top ENat.one_ne_top
        (le_of_eq_of_le (tsum_congr fun j => hac j) (Smith.tsum_Ici_point n))
    refine Smith.subsingleton_of_rankENat_eq_zero (k := ZMod p) ?_
    have h0 : rankENat (ZMod p) (smithCohomology H X hA .rel p h₀ (p - 1)
        (Smith.fieldCoeff.{0, u} (ZMod p)) n) + ∑' j : Set.Ici n, rankENat (ZMod p)
          (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≤
        0 + ∑' j : Set.Ici n, rankENat (ZMod p)
          (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) := by
      rwa [zero_add]
    exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right hfin).mp h0)
  -- `Ȟ(X*, X^H) = 0` by (7.6)
  have hrel : ∀ n, Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient H X)
      (Quotient.mk (orbitRel H X) '' (∅ ∪ fixedPoints H X))
        (Smith.fieldCoeff.{0, u} (ZMod p)) n) := fun n => by
    have := hσ n
    exact (smithSigmaOrbitCohomologyIso hA (Smith.fieldCoeff.{0, u} (ZMod p)) hH hh₀
      n).toLinearEquiv.symm.toEquiv.subsingleton
  -- the sequence of the triple `(X*, X^H, ∅)`
  intro j
  have hinj : Function.Injective (orbitTripleRestriction hA (Smith.fieldCoeff.{0, u} (ZMod p))
      isClosed_empty j).hom := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    obtain ⟨z, rfl⟩ := (exact_orbitTripleProjection_restriction hA
      (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty j y).mp hy
    rw [Subsingleton.elim z 0, map_zero]
  have hsurj : Function.Surjective (orbitTripleRestriction hA
      (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty j).hom := fun y =>
    (exact_orbitTripleRestriction_connecting hA (Smith.fieldCoeff.{0, u} (ZMod p))
      isClosed_empty j y).mp (Subsingleton.elim _ _)
  have hrank := rankENat_congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  rw [image_empty] at hrank
  rw [hrank]
  exact hF j

end PrimeOrder

section Finite

variable {p : ℕ} [Fact p.Prime]

/-- **A mod `p` acyclic space is nonempty**: its `Ȟ⁰(X; 𝔽_p)` has rank one. -/
theorem nonempty_of_isModCohomologyDisk {X : Type u} [TopologicalSpace X]
    (hac : IsModCohomologyDisk p X ∅ 0) : Nonempty X := by
  by_contra hne
  have : IsEmpty X := not_nonempty_iff.mp hne
  have h := hac 0
  rw [rankENat_cohomology_of_isEmpty] at h
  simp at h

/-- **Mod `p` acyclicity passes to the orbit space of a `p`-group, by induction on `|G|`**
(Bredon, proof of Theorem III.5.4, p. 131, in Čech cohomology, as in Theorem III.7.12, p. 145):
the statement of `Cech.quotient_isModCohomologyDisk_of_isPGroup` for the `p`-groups of order
`m`, through a normal subgroup `H` of order `p` and `X/G ≃ₜ (X/H)/(G/H)`. -/
theorem quotient_isModCohomologyDisk_of_card (m : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X], Finitistic X → IsModCohomologyDisk p X ∅ 0 →
      IsModCohomologyDisk p (orbitRel.Quotient G X) ∅ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG X _ _ _ _ _ hX hac
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact hac.of_homeomorph (quotientHomeomorphOfSubsingleton G X) rfl
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
    have : Fact (Nat.card H).Prime := hHp ▸ inferInstance
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card (p := Nat.card H) rfl).exists_generator
    have hac₁ := quotient_isModCohomologyDisk_of_card_eq_prime hHp hh₀ hX hac
    have : T2Space (orbitRel.Quotient H X) := t2Space_orbitRel_quotient_of_finite
    have : ParacompactSpace (orbitRel.Quotient H X) :=
      paracompactSpace_orbitRel_quotient_of_finite
    have hac₂ := ih _ (hm ▸ card_quotient_lt_of_card_eq_prime H hHp) rfl (hG.to_quotient H)
      (finitistic_orbitRel_quotient hX) hac₁
    exact hac₂.of_homeomorph (quotientQuotientHomeomorph X H) rfl

/-- **Mod `p` acyclicity passes to the orbit space of a `p`-group** (Bredon, proof of
Theorem III.5.4, p. 131, in Čech cohomology, as in Theorem III.7.12, p. 145): if a `p`-group `G`
acts on a paracompact Hausdorff finitistic space `X` which is mod `p` acyclic, then `X/G` is
mod `p` acyclic. -/
theorem quotient_isModCohomologyDisk_of_isPGroup {G : Type v} [Group G] [Finite G]
    (hG : IsPGroup p G) {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)
    (hac : IsModCohomologyDisk p X ∅ 0) : IsModCohomologyDisk p (orbitRel.Quotient G X) ∅ 0 :=
  quotient_isModCohomologyDisk_of_card _ rfl hG hX hac

/-- **Mod `p` acyclicity passes to the orbit space of a finite group** (Bredon, proof of
Theorem III.5.4, p. 131, in Čech cohomology, as in Theorem III.7.12, p. 145): for a Sylow
`p`-subgroup `P` of `G`, `X/P` is mod `p` acyclic, and `Ȟ(X/G; 𝔽_p) → Ȟ(X/P; 𝔽_p)` is injective
since `[G : P]` is prime to `p`. -/
theorem quotient_isModCohomologyDisk {G : Type v} [Group G] [Finite G] {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) (hac : IsModCohomologyDisk p X ∅ 0) :
    IsModCohomologyDisk p (orbitRel.Quotient G X) ∅ 0 := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP := quotient_isModCohomologyDisk_of_isPGroup P.isPGroup hX hac
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  have hle : ∀ j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
      (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≤ rankENat (ZMod p) (cohomology PUnit.{1}
        (orbitRel.Quotient (P : Subgroup G) X) ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
    fun j => OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective _
      (injective_subgroupQuotientCohomologyMap_empty (P : Subgroup G)
        (Smith.fieldCoeff.{0, u} (ZMod p)) j hunit))
  obtain ⟨x⟩ := nonempty_of_isModCohomologyDisk hac
  have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk _ x⟩
  intro j
  refine le_antisymm ((hle j).trans (hP j).le) ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using one_le_rankENat_cohomology_zero (X := orbitRel.Quotient G X) p
  · simp [hj.ne']

end Finite

section Point

variable {R : Type v} [CommRing R]

/-- **The vertices of a covering of a point**: its only nonempty member is the point. -/
theorem subsingleton_vertex_point (𝒰 : Covering PUnit.{u + 1}) : Subsingleton 𝒰.Vertex :=
  ⟨fun V W => GCovering.Vertex.ext (V.nonempty.eq_univ.trans W.nonempty.eq_univ.symm)⟩

/-- **The Čech cohomology of a point vanishes in positive degrees**: the nerve of the covering
`{pt}` has no cells of positive dimension. -/
theorem isZero_cohomology_point (M : ModuleCat.{max u v} R) (n : ℕ) :
    IsZero (cohomology PUnit.{1} PUnit.{u + 1} ∅ M (n + 1)) := by
  have := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ M (n + 1))
  refine IsZero.of_iso ?_ (asIso (colimit.ι (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ M
    (n + 1)) pointCovering)).symm
  have := subsingleton_vertex_point pointCovering.{u}
  have : IsEmpty (Smith.RelCell pointCovering.{u}.nerve (pointCovering.{u}.subnerve .rel ∅)
      (n + 1)) := ⟨fun c => by
    have h₁ := c.cell.2
    have h₂ := Finset.card_le_one_of_subsingleton c.cell.1.1
    omega⟩
  have hz : IsZero ((Smith.relChainComplex pointCovering.{u}.nerve
      (pointCovering.{u}.subnerve .rel ∅) R).X (n + 1)) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton
      (Smith.RelCell pointCovering.{u}.nerve (pointCovering.{u}.subnerve .rel ∅) (n + 1) →₀ R)))
  rw [cohomologyDiagram_obj, Smith.relCohomology]
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  exact @ModuleCat.isZero_of_subsingleton _ _ _ (⟨fun f g => hz.eq_of_src f g⟩ :
    Subsingleton ((Smith.relChainComplex pointCovering.{u}.nerve
      (pointCovering.{u}.subnerve .rel ∅) R).X (n + 1) ⟶ M))

/-- **The Čech cohomology of a point in degree `0`**: `Ȟ⁰(pt; 𝔽_p)` has rank at most `1`, since
the nerve of `{pt}` has a single vertex. -/
theorem rankENat_cohomology_point_le (p : ℕ) [Fact p.Prime] :
    rankENat (ZMod p)
      (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) ≤ 1 := by
  have := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0)
  refine le_of_eq_of_le (rankENat_congr (asIso (colimit.ι (cohomologyDiagram PUnit.{1}
    PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0)
      pointCovering)).toLinearEquiv).symm ?_
  rw [cohomologyDiagram_obj, Smith.relCohomology]
  simp only [Smith.rankENat_cohomology_eq]
  have := subsingleton_vertex_point pointCovering.{u}
  have hcell : Subsingleton (Smith.RelCell pointCovering.{u}.nerve
      (pointCovering.{u}.subnerve .rel ∅) 0) := ⟨fun c d => by
    refine Smith.RelCell.cell_injective (AbstractSimplicialComplex.RealizationCell.ext ?_)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.cell.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp d.cell.2
    rw [ha, hb, Subsingleton.elim a b]⟩
  set C := Smith.relChainComplex pointCovering.{u}.nerve (pointCovering.{u}.subnerve .rel ∅)
    (ZMod p)
  rw [rankENat_congr C.isoHomologyι₀.toLinearEquiv]
  have hsurj : Function.Surjective (C.pOpcycles 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine (OrderHomClass.mono Cardinal.toENat
    (LinearMap.rank_le_of_surjective _ hsurj)).trans ?_
  change Cardinal.toENat (Module.rank (ZMod p) (Smith.RelCell pointCovering.{u}.nerve
    (pointCovering.{u}.subnerve .rel ∅) 0 →₀ ZMod p)) ≤ 1
  rw [rank_finsupp_self, Cardinal.toENat_le_one, Cardinal.lift_le_one_iff,
    Cardinal.le_one_iff_subsingleton]
  exact hcell

/-- **The map of `X → pt` in Čech cohomology**, `Ȟⁿ(pt; M) → Ȟⁿ(X; M)`. -/
abbrev pointCohomologyMap (X : Type u) [TopologicalSpace X] (M : ModuleCat.{max u v} R)
    (n : ℕ) : cohomology PUnit.{1} PUnit.{u + 1} ∅ M n ⟶ cohomology PUnit.{1} X ∅ M n :=
  cohomologyMap .rel M n (continuous_const : Continuous fun _ : X => PUnit.unit.{u + 1})
    (fun _ _ => rfl) (empty_subset _)

/-- **`Ȟⁿ(pt; M) → Ȟⁿ(X; M)` is injective for `X` nonempty**: `X → pt` has a right inverse. -/
theorem mono_pointCohomologyMap (X : Type u) [TopologicalSpace X] [Nonempty X]
    (M : ModuleCat.{max u v} R) (n : ℕ) : Mono (pointCohomologyMap X M n) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := (cohomologyMap_comp (k := .rel) (M := M) (n := n)
    (f := fun _ : PUnit.{u + 1} => x) (g := fun _ : X => PUnit.unit) continuous_const
    (fun _ _ => rfl) continuous_const (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _)).symm.trans
      (cohomologyMap_eq_id .rel _ n continuous_const _ (funext fun _ => rfl) (empty_subset _))
  exact mono_of_mono_fac h

end Point

section Integral

attribute [local instance 2000] ModuleCat.instLinear

/-- `X` is **acyclic** (Bredon, Theorem III.7.12, p. 145): `X` is nonempty and the map `X → pt`
induces isomorphisms `Ȟⁿ(pt; ℤ) ≅ Ȟⁿ(X; ℤ)` in integral Čech cohomology for all `n`. -/
def IsAcyclic (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ n, IsIso (pointCohomologyMap X intCoeff.{u} n)

variable (q : ℕ) [Fact q.Prime] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Reduction mod `q` is onto `Ȟⁿ(X; ℤ_q)` when `Ȟⁿ⁺¹(X; ℤ) = 0`**, by the coefficient
sequence. -/
theorem surjective_reduction_of_subsingleton (n : ℕ)
    (h : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} (n + 1))) :
    Function.Surjective
      (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) (reductionCoeff q) n).hom :=
  fun y => (exact_coefficientMap_reduction_bockstein q .rel ∅ n y).mp (Subsingleton.elim _ _)

/-- **`Ȟⁿ(X; 𝔽_q)` vanishes with `Ȟⁿ(X; ℤ_q)`.** -/
theorem rankENat_cohomology_eq_zero_of_subsingleton (n : ℕ)
    (h : Subsingleton (cohomology PUnit.{1} X ∅ (modCoeff.{u} q) n)) :
    rankENat (ZMod q) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod q)) n) = 0 := by
  have : Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod q)) n) :=
    @Equiv.subsingleton _ _ (modCohomologyIso q .rel ∅ n).toLinearEquiv.toEquiv h
  exact rankENat_eq_zero

/-- **`Ȟⁿ(X; ℤ_q)` vanishes with `Ȟⁿ(X; 𝔽_q)`.** -/
theorem subsingleton_of_rankENat_cohomology_eq_zero (n : ℕ)
    (h : rankENat (ZMod q) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod q)) n) = 0) :
    Subsingleton (cohomology PUnit.{1} X ∅ (modCoeff.{u} q) n) := by
  have := rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)
  exact @Equiv.subsingleton _ _ (modCohomologyIso q .rel ∅ n).symm.toLinearEquiv.toEquiv this

/-- **A map of spaces is onto in `Ȟⁿ(·; 𝔽_q)` if and only if it is onto in `Ȟⁿ(·; ℤ_q)`.** -/
theorem surjective_cohomologyMap_fieldCoeff_iff {f : X → Y} (hf : Continuous f) (n : ℕ) :
    Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod q))
        n hf (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅))).hom ↔
      Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel (modCoeff.{u} q) n hf
        (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅))).hom := by
  have h := modCohomologyIso_naturality q (G := PUnit.{1}) (k := .rel) (n := n) hf (fun _ _ => rfl)
    (empty_subset (f ⁻¹' ∅))
  have h' : ∀ w, (modCohomologyIso q .rel ∅ n).hom.hom
      ((cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod q)) n hf
        (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅))).hom w) =
      (cohomologyMap (G := PUnit.{1}) .rel (modCoeff.{u} q) n hf (fun _ _ => rfl)
        (empty_subset (f ⁻¹' ∅))).hom ((modCohomologyIso q .rel ∅ n).hom.hom w) :=
    fun w => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) w
  constructor
  · intro hF z
    obtain ⟨w, hw⟩ := hF ((modCohomologyIso q .rel ∅ n).inv.hom z)
    refine ⟨(modCohomologyIso q .rel ∅ n).hom.hom w, ?_⟩
    rw [← h', hw]
    exact (modCohomologyIso q .rel ∅ n).inv_hom_id_apply z
  · intro hQ z
    obtain ⟨w, hw⟩ := hQ ((modCohomologyIso q .rel ∅ n).hom.hom z)
    refine ⟨(modCohomologyIso q .rel ∅ n).inv.hom w, ?_⟩
    apply (modCohomologyIso q .rel ∅ n).toLinearEquiv.injective
    change (modCohomologyIso q .rel ∅ n).hom.hom _ = (modCohomologyIso q .rel ∅ n).hom.hom z
    exact (h' _).trans ((congrArg _ ((modCohomologyIso q .rel ∅ n).inv_hom_id_apply w)).trans hw)

/-- **An acyclic space is mod `q` acyclic** (universal coefficients, through the coefficient
sequence `0 → ℤ → ℤ → ℤ_q → 0`): `Ȟⁿ(X; ℤ_q)` is a quotient of `Ȟⁿ(X; ℤ)` when `Ȟⁿ⁺¹(X; ℤ) = 0`,
and `Ȟ⁰(pt; ℤ) → Ȟ⁰(X; ℤ) → Ȟ⁰(X; ℤ_q)` is onto. -/
theorem IsAcyclic.isModCohomologyDisk (hX : IsAcyclic X) : IsModCohomologyDisk q X ∅ 0 := by
  obtain ⟨hne, hiso⟩ := hX
  have hZ : ∀ m, Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} (m + 1)) := fun m =>
    ModuleCat.subsingleton_of_isZero ((isZero_cohomology_point intCoeff.{u} m).of_iso
      (asIso (pointCohomologyMap X intCoeff.{u} (m + 1))).symm)
  intro i
  rcases i with _ | m
  · simp only [↓reduceIte, Nat.cast_one]
    refine le_antisymm ?_ (one_le_rankENat_cohomology_zero q)
    have hred := surjective_reduction_of_subsingleton q 0 (hZ 0)
    have hsq := cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel)
      (g := reductionCoeff q) (n := 0) (B := (∅ : Set PUnit.{u + 1}))
      (continuous_const : Continuous fun _ : X => PUnit.unit.{u + 1}) (fun _ _ => rfl)
      (empty_subset _)
    have hpt : Function.Surjective (pointCohomologyMap X intCoeff.{u} 0).hom := by
      have := hiso 0
      exact (ModuleCat.epi_iff_surjective _).mp inferInstance
    have h1 := hred.comp hpt
    rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, hsq, ModuleCat.hom_comp,
      LinearMap.coe_comp] at h1
    have hF := (surjective_cohomologyMap_fieldCoeff_iff q _ 0).mpr h1.of_comp
    exact (OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective _ hF)).trans
      (rankENat_cohomology_point_le q)
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_zero]
    refine rankENat_cohomology_eq_zero_of_subsingleton q (m + 1) ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := surjective_reduction_of_subsingleton q (m + 1) (hZ (m + 1)) a
    obtain ⟨b', rfl⟩ := surjective_reduction_of_subsingleton q (m + 1) (hZ (m + 1)) b
    rw [Subsingleton.elim a' b']

/-- **Reduction mod `q` is onto `Ȟ⁰(Y; ℤ_q)` for `Y` mod `q` acyclic**: `Ȟ⁰(pt; 𝔽_q) → Ȟ⁰(Y; 𝔽_q)`
is injective between spaces of rank `1`, so `Ȟ⁰(pt; ℤ_q) → Ȟ⁰(Y; ℤ_q)` is onto, and so is
`Ȟ⁰(pt; ℤ) → Ȟ⁰(pt; ℤ_q)`. -/
theorem surjective_reduction_zero [Nonempty Y] (hY : IsModCohomologyDisk q Y ∅ 0) :
    Function.Surjective
      (coefficientMap (G := PUnit.{1}) .rel (∅ : Set Y) (reductionCoeff q) 0).hom := by
  have hinj := (ModuleCat.mono_iff_injective _).mp
    (mono_pointCohomologyMap Y (Smith.fieldCoeff.{0, u} (ZMod q)) 0)
  have hF : Function.Surjective
      (pointCohomologyMap Y (Smith.fieldCoeff.{0, u} (ZMod q)) 0).hom := by
    have h1 : Module.rank (ZMod q)
        (cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} (ZMod q)) 0) ≤ 1 := by
      have := hY 0
      simp only [↓reduceIte, Nat.cast_one] at this
      exact (Cardinal.toENat_eq_one.mp this).le
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp h1
    have : Nontrivial
        (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} (ZMod q)) 0) := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hs
      have := one_le_rankENat_cohomology_point.{u} q
      rw [rankENat_eq_zero] at this
      exact absurd this (by norm_num)
    obtain ⟨e, he⟩ := exists_ne (0 : cohomology PUnit.{1} PUnit.{u + 1} ∅
      (Smith.fieldCoeff.{0, u} (ZMod q)) 0)
    have hne : (pointCohomologyMap Y (Smith.fieldCoeff.{0, u} (ZMod q)) 0).hom e ≠ 0 :=
      fun h => he (hinj (h.trans (map_zero _).symm))
    obtain ⟨s, hs⟩ := hv₀ ((pointCohomologyMap Y (Smith.fieldCoeff.{0, u} (ZMod q)) 0).hom e)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hs
      exact hne hs.symm
    intro w
    obtain ⟨r, hr⟩ := hv₀ w
    refine ⟨(r * s⁻¹) • e, ?_⟩
    rw [map_smul, ← hs, smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one, hr]
  have hQ := (surjective_cohomologyMap_fieldCoeff_iff q _ 0).mp hF
  have hpt := surjective_reduction_of_subsingleton (X := PUnit.{u + 1}) q 0
    (ModuleCat.subsingleton_of_isZero (isZero_cohomology_point intCoeff.{u} 0))
  have hsq := cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel)
    (g := reductionCoeff q) (n := 0) (B := (∅ : Set PUnit.{u + 1}))
    (continuous_const : Continuous fun _ : Y => PUnit.unit.{u + 1}) (fun _ _ => rfl)
    (empty_subset _)
  have h2 := hQ.comp hpt
  rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, ← hsq, ModuleCat.hom_comp,
    LinearMap.coe_comp] at h2
  exact h2.of_comp

/-- **No `q`-torsion in `Ȟⁿ(Y; ℤ)` for `Y` mod `q` acyclic** (Bredon, proof of Theorem III.5.4,
p. 131): by the coefficient sequence, the kernel of multiplication by `q` on `Ȟⁿ(Y; ℤ)` is the
image of the Bockstein map of `Ȟⁿ⁻¹(Y; ℤ_q)`, which vanishes for `n ≥ 2` and, for `n = 1`, on the
image of the reduction mod `q`, which is all of `Ȟ⁰(Y; ℤ_q)`. -/
theorem eq_zero_of_prime_smul_eq_zero [Nonempty Y] (hY : IsModCohomologyDisk q Y ∅ 0) (n : ℕ)
    (z : cohomology PUnit.{1} Y ∅ intCoeff.{u} n) (hz : q • z = 0) : z = 0 := by
  have hz' := (coefficientMap_mul_apply q .rel (∅ : Set Y) n z).trans hz
  rcases n with _ | m
  · exact injective_coefficientMap_mul_zero q .rel ∅ (hz'.trans (map_zero _).symm)
  · obtain ⟨w, rfl⟩ := (exact_bockstein_coefficientMap_mul q .rel ∅ m z).mp hz'
    rcases m with _ | m
    · obtain ⟨v, rfl⟩ := surjective_reduction_zero q hY w
      exact (exact_coefficientMap_reduction_bockstein q .rel ∅ 0 _).mpr ⟨v, rfl⟩
    · have := subsingleton_of_rankENat_cohomology_eq_zero q (m + 1)
        ((hY (m + 1)).trans (by simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_zero]))
      rw [Subsingleton.elim w 0, map_zero]

omit [Fact q.Prime] in
private theorem eq_zero_of_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    (h : ∀ q : ℕ, q.Prime → ∀ z : A, q • z = 0 → z = 0) {N : ℕ} (hN : N ≠ 0) (z : A)
    (hz : N • z = 0) : z = 0 := by
  induction N using induction_on_primes generalizing z with
  | zero => exact absurd rfl hN
  | one => simpa using hz
  | prime_mul p a hp ih =>
    rw [mul_smul] at hz
    exact ih (right_ne_zero_of_mul hN) z (h p hp _ hz)

omit [Fact q.Prime] in
/-- **Integral acyclicity through a transfer** (Bredon, proof of Theorem III.5.4, p. 131): let
`π : X → Y`, `X` acyclic and `Y` mod `q` acyclic for every prime `q`. If `μ π^* = N` on
`Ȟⁿ(Y; ℤ)` for some `N ≠ 0`, then `Y` is acyclic: `Ȟⁿ(Y; ℤ)` has no torsion, and every class
of `Ȟⁿ(Y; ℤ)` differs from one of `Ȟⁿ(pt; ℤ)` by a class killed by `N`. -/
theorem IsAcyclic.of_transfer (hX : IsAcyclic X)
    (hY : ∀ (q : ℕ) [Fact q.Prime], IsModCohomologyDisk q Y ∅ 0) {π : X → Y}
    (hπ : Continuous π) {N : ℕ} (hN : N ≠ 0)
    (htr : ∀ n, ∃ μ : cohomology PUnit.{1} X ∅ intCoeff.{u} n ⟶
      cohomology PUnit.{1} Y ∅ intCoeff.{u} n,
        cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n hπ (fun _ _ => rfl) (empty_subset _) ≫
          μ = N • 𝟙 _) :
    IsAcyclic Y := by
  obtain ⟨⟨x₀⟩, hiso⟩ := hX
  have : Nonempty Y := ⟨π x₀⟩
  refine ⟨this, fun n => ?_⟩
  obtain ⟨μ, hμ⟩ := htr n
  have htf : ∀ z : cohomology PUnit.{1} Y ∅ intCoeff.{u} n, N • z = 0 → z = 0 :=
    eq_zero_of_nsmul_eq_zero (fun q hq z hz => by
      have : Fact q.Prime := ⟨hq⟩
      exact eq_zero_of_prime_smul_eq_zero q (hY q) n z hz) hN
  have hNy : ∀ y, N • y = μ.hom ((cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n hπ
      (fun _ _ => rfl) (empty_subset _)).hom y) :=
    fun y => (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hμ) y).symm
  have hcomp : pointCohomologyMap X intCoeff.{u} n = pointCohomologyMap Y intCoeff.{u} n ≫
      cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n hπ (fun _ _ => rfl) (empty_subset _) :=
    cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := intCoeff.{u}) (n := n)
      (g := fun _ : Y => PUnit.unit.{u + 1}) hπ (fun _ _ => rfl) continuous_const
      (fun _ _ => rfl) continuous_const (fun _ _ => rfl) (empty_subset _) (empty_subset _)
      (empty_subset _)
  have := hiso n
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective _).mp (mono_pointCohomologyMap Y intCoeff.{u} n),
    fun y => ?_⟩
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective (pointCohomologyMap X intCoeff.{u} n)).mp
    inferInstance ((cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n hπ (fun _ _ => rfl)
      (empty_subset _)).hom y)
  refine ⟨m, (sub_eq_zero.mp (htf _ ?_)).symm⟩
  rw [hNy, map_sub, ← hm, hcomp]
  exact (congrArg μ.hom (sub_eq_zero.mpr rfl)).trans (map_zero _)

/-- **Theorem III.7.12** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.12,
p. 145): let a finite group `G` act on a paracompact Hausdorff finitistic space `X`. If `X` is
acyclic, then so is `X/G`. Mod `q` acyclicity passes from `X` to `X/G` for every prime `q`
(`Cech.quotient_isModCohomologyDisk`), and `μ^* π^* = |G|` (Bredon, (7.1)). -/
theorem IsAcyclic.quotient {G : Type v} [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] (hX : Finitistic X)
    (hac : IsAcyclic X) : IsAcyclic (orbitRel.Quotient G X) := by
  have : Fintype G := Fintype.ofFinite G
  refine hac.of_transfer (fun q _ => quotient_isModCohomologyDisk hX (hac.isModCohomologyDisk q))
    continuous_quotient_mk' (Fintype.card_ne_zero (α := G)) fun n => ?_
  have hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅ := fun g => by simp
  have key : ∀ (B : Set (orbitRel.Quotient G X)) (_ : B = ∅)
      (hAB : (∅ : Set X) ⊆ @Quotient.mk' X (orbitRel G X) ⁻¹' B)
      (μ : cohomology PUnit.{1} X ∅ intCoeff.{u} n ⟶
        cohomology PUnit.{1} (orbitRel.Quotient G X) B intCoeff.{u} n),
      cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n continuous_quotient_mk' (fun _ _ => rfl)
        hAB ≫ μ =
        Fintype.card G • 𝟙 _ →
      ∃ μ' : cohomology PUnit.{1} X ∅ intCoeff.{u} n ⟶
        cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ intCoeff.{u} n,
        cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n continuous_quotient_mk'
          (fun _ _ => rfl) (empty_subset _) ≫ μ' = Fintype.card G • 𝟙 _ := by
    rintro B rfl hAB μ h
    exact ⟨μ, h⟩
  exact key _ (image_empty _) _ _ (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u}
    n hA)

end Integral

end TopComb.Cech
