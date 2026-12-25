module

public import TopComb.EquivariantHopf.RealSpheres.ConjugateComponents
public import TopComb.Index.OrbitDegreeCorollaries.ChainModels
public import TopComb.Index.OrbitDegreeCorollaries.InvariantSubspaces
public import TopComb.Index.OrbitDegreeCorollaries.TargetManifold
public import TopComb.Index.PrimeDegree.FixedSetDegrees

/-!
# Normal representations and maps of degree prime to `p`

Let `a` be a fixed point of a locally linear action of a finite `p`-group `G` on a closed oriented
manifold `M`, with tangent representation `T`, and let `V` be an orthogonal representation with
`dim T^L + 1 = dim V^L` for all subgroups `L`. The collapse of `M` onto the unit sphere of `ℝ ⊕ T`,
followed by an equivariant map of unit spheres of degree prime to `p`, is an equivariant map from
`M` to the unit sphere of `V` of degree prime to `p`. The assumption on the dimensions means that
`dim T^G + 1 = dim V^G`, and that the orthogonal complements of `T^G` in `T` and of `V^G` in `V`
have irreducible components which are conjugate in pairs. This is used in the proof of Theorem 5.8
in Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 122).

* `TopComb.OrbitDegree.complementRep`: the orthogonal complement of the fixed vectors;
* `TopComb.OrbitDegree.conjugateInPairs_complementRep_iff`: components which are conjugate in pairs
  and the dimensions of the fixed vectors;
* `TopComb.OrbitDegree.LinearTube.exists_not_dvd_deg_collapse`: the equivariant map.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

section Complement

variable {Q E F : Type} [Group Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The orthogonal complement of the fixed vectors** of an orthogonal representation. -/
def complementRep (θ : Q →* (E ≃ₗᵢ[ℝ] E)) :
    Q →* (↥(fixedVec θ ⊤)ᗮ ≃ₗᵢ[ℝ] ↥(fixedVec θ ⊤)ᗮ) :=
  restrictInvariant θ (fixedVec θ ⊤)ᗮ fun g _ hv => rep_mem_orthogonal (Subgroup.mem_top g) hv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The dimensions of the fixed vectors in the complement. -/
theorem finrank_fixedVec_complementRep (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (L : Subgroup Q) :
    finrank ℝ (fixedVec θ ⊤) + finrank ℝ (fixedVec (complementRep θ) L) =
      finrank ℝ (fixedVec θ L) := by
  have h := finrank_fixedVec_inf_orthogonal θ (J := L) (K := ⊤)
  rw [sup_top_eq] at h
  rw [complementRep, finrank_fixedVec_restrictInvariant, inf_comm]
  exact h

/-- **Components which are conjugate in pairs.** If `dim E^Q + 1 = dim F^Q`, the irreducible
components of the orthogonal complements of `E^Q` in `E` and of `F^Q` in `F` are conjugate in pairs
if and only if `dim E^L + 1 = dim F^L` for all subgroups `L`. -/
theorem conjugateInPairs_complementRep_iff [Finite Q] {θ : Q →* (E ≃ₗᵢ[ℝ] E)}
    {η : Q →* (F ≃ₗᵢ[ℝ] F)}
    (h : finrank ℝ (fixedVec θ ⊤) + 1 = finrank ℝ (fixedVec η ⊤)) :
    IsometryRep.ConjugateInPairs (complementRep θ) (complementRep η) ↔
      ∀ L : Subgroup Q, finrank ℝ (fixedVec θ L) + 1 = finrank ℝ (fixedVec η L) := by
  rw [IsometryRep.conjugateInPairs_iff]
  refine forall_congr' fun L => ?_
  have h₁ := finrank_fixedVec_complementRep θ L
  have h₂ := finrank_fixedVec_complementRep η L
  change finrank ℝ (fixedVec (complementRep θ) L) = finrank ℝ (fixedVec (complementRep η) L) ↔ _
  omega

end Complement

variable {G : Type} [Group G] [Finite G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {a : M} {p : ℕ} [Fact p.Prime]

/-- **Maps of degree prime to `p` through the collapse.** Let the finite `p`-group `G` act on the
closed connected oriented manifold `M`, and let `T` be a linear chart at a fixed point of `G`. If
`dim T^L + 1 = dim V^L` for all subgroups `L`, there is an equivariant map from `M` to the unit
sphere of `V` whose degree is prime to `p`. -/
theorem LinearTube.exists_not_dvd_deg_collapse (hG : IsPGroup p G)
    (τ : LinearTube M T (⊤ : Subgroup G) a)
    (h : ∀ L : Subgroup G, finrank ℝ (fixedVec τ.fullRep L) + 1 = finrank ℝ (fixedVec ρ L))
    (r : FixedRow ρ M ⊥) :
    ∃ (f : C(M, sphere (0 : V) 1)) (hf : IsEquiv ρ f), ¬ (p : ℤ) ∣ r.deg f hf := by
  have hb (x : M) : ∀ g ∈ (⊥ : Subgroup G), g • x = x := fun g hg => by
    rw [Subgroup.mem_bot.mp hg, one_smul]
  -- the representations on the vectors which are fixed by the trivial group, that is, all vectors
  have hinv {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (σ : G →* (U ≃ₗᵢ[ℝ] U))
      (g : G) (v : U) (_ : v ∈ fixedVec σ ⊥) : σ g v ∈ fixedVec σ ⊥ := fun k hk => by
    rw [Subgroup.mem_bot.mp hk, map_one]
    rfl
  let σ₀ := restrictInvariant τ.collapseRep (fixedVec τ.collapseRep ⊥) (hinv _)
  let ρ₀ := restrictInvariant ρ (fixedVec ρ ⊥) (hinv _)
  have hdim (L : Subgroup G) : RepSphere.dim σ₀ L = RepSphere.dim ρ₀ L := by
    have h₁ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (σ : G →* (U ≃ₗᵢ[ℝ] U)) :
        fixedVec σ ⊥ ⊓ fixedVec σ L = fixedVec σ L :=
      inf_eq_right.mpr (fixedVec_anti _ bot_le)
    change finrank ℝ (fixedVec σ₀ L) = finrank ℝ (fixedVec ρ₀ L)
    rw [finrank_fixedVec_restrictInvariant, finrank_fixedVec_restrictInvariant, h₁, h₁, ← h]
    exact finrank_fixedVec_suspensionRep _ _
  obtain ⟨g, hg⟩ := (RepSphere.exists_not_dvd_degree_iff hG).mpr hdim
  -- the collapse, followed by the map of the spheres
  let g₀ : C(sphere (0 : fixedVec τ.collapseRep ⊥) 1, sphere (0 : fixedVec ρ ⊥) 1) := g.1
  let c := fixedMap ⊥ τ.collapse τ.isEquiv_collapse
  let i : C(M, fixedSubMulAction (⊥ : Subgroup G) M) := ⟨fun x => ⟨x, hb x⟩, by fun_prop⟩
  let j : C(sphere (0 : fixedVec ρ ⊥) 1, sphere (0 : V) 1) :=
    ⟨fun y => ⟨(y : fixedVec ρ ⊥), mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.2)⟩,
      by fun_prop⟩
  let f : C(M, sphere (0 : V) 1) := j.comp (g₀.comp (c.comp i))
  have hf : IsEquiv ρ f := fun k x => by
    let c' (x : M) : RepSphere σ₀ := c (i x)
    have h₁ : c' (k • x) = k • c' x :=
      Subtype.ext (Subtype.ext (τ.isEquiv_collapse k x))
    have h₂ := (congrArg g.1 h₁).trans (g.2 k _)
    exact congrArg (fun y : sphere (0 : fixedVec ρ ⊥) 1 => ((y : fixedVec ρ ⊥) : V)) h₂
  refine ⟨f, hf, ?_⟩
  -- the degree
  have hU : finrank ℝ (fixedVec τ.collapseRep ⊥) = r.m + 1 + 1 :=
    (finrank_fixedVec_suspensionRep _ _).trans ((h ⊥).trans r.fact.out)
  have : Fact (finrank ℝ (fixedVec τ.collapseRep ⊥) = r.m + 1 + 1) := ⟨hU⟩
  obtain ⟨oU⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := fixedVec τ.collapseRep (⊥ : Subgroup G)) hU
  let oS := EquivHopf.sphereBoundaryOrientation (m := r.m) oU
  have : ConnectedSpace (sphere (0 : fixedVec τ.collapseRep (⊥ : Subgroup G)) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  have h₁ : r.deg f hf = oS.degree r.oS finrank_euclideanSpace_fin g₀ *
      r.o.degree oS r.finrank_eq c :=
    r.o.degree_comp oS r.oS r.finrank_eq finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      (g := g₀) (f := c) (ContinuousMap.continuous _).isProperMap
      (ContinuousMap.continuous _).isProperMap
  have h₂ := natAbs_degree_eq oS r.oS g₀
  have h₃ : (r.deg f hf).natAbs = (RepSphere.degree g).natAbs := by
    rw [h₁, Int.natAbs_mul, h₂]
    rcases τ.degree_collapse r.finrank_eq r.o oS with h₄ | h₄
    · exact (congrArg (_ * Int.natAbs ·) h₄).trans (mul_one _)
    · exact (congrArg (_ * Int.natAbs ·) h₄).trans (mul_one _)
  rwa [← Int.natAbs_dvd_natAbs, h₃, Int.natAbs_dvd_natAbs]

end TopComb.OrbitDegree
