module

public import TopComb.EquivariantHopf.CompactClassification.Extension
public import TopComb.Index.OrbitDegreeCompact.NormalModelCompact
public import TopComb.Index.OrbitDegreeCorollaries.SphereCongruence

/-!
# Equivariant homotopies in low dimensions for compact Lie groups

Let a compact Lie group `Q` act orthogonally on `E` and `V`, and let `φ` and `ψ` be equivariant maps
between the unit spheres which agree on a closed invariant set `A`.

* `TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt_compact`: the restrictions of `φ`
  and `ψ` to a closed invariant set `N ⊇ A` are equivariantly homotopic if `dim E^L < dim V^L` for
  the isotropy groups `L` of the points of `N` outside `A`.

For finite groups see `TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt`. The homotopy
is an extension of an equivariant map from a closed subset of `N × [0, 1]`, as in Theorem 5.5(a) of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace unitInterval

namespace TopComb.OrbitDegree

open EquivHopf OrbitDegreeCompact

variable {Q : Type*} [Group Q] [TopologicalSpace Q] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The action of a topological group on the unit sphere of a continuous orthogonal representation
is continuous. -/
theorem continuousSMul_sphereAction {η : Q →* (V ≃ₗᵢ[ℝ] V)}
    (hη : Continuous fun p : Q × V => η p.1 p.2) :
    letI := sphereAction η
    ContinuousSMul Q (sphere (0 : V) 1) :=
  letI := sphereAction η
  ⟨Continuous.subtype_mk (hη.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))) _⟩

variable [CompactSpace Q] [FiniteDimensional ℝ E]
  (hQ : TopologicalGroup.IsFiniteDimRealLieGroup Q)

include hQ

/-- The action of a compact Lie group on the unit sphere of an orthogonal representation is locally
smooth. -/
theorem isLocallySmooth_sphereAction {θ : Q →* (E ≃ₗᵢ[ℝ] E)}
    (hθ : Continuous fun p : Q × E => θ p.1 p.2) :
    letI := sphereAction θ
    IsLocallySmooth Q (sphere (0 : E) 1) :=
  isLocallySmooth_unitSphere hQ (toRepresentation θ) (fun g v => (θ g).norm_map v) hθ

variable [FiniteDimensional ℝ V]

/-- **Homotopies in low dimensions** for a compact Lie group. Let `φ` and `ψ` be equivariant maps
between the unit spheres of two orthogonal representations which agree on a closed invariant set
`A`. Let `N` be a closed invariant set such that `dim E^L < dim V^L` for the isotropy groups `L` of
the points of `N` outside `A`. The restrictions of `φ` and `ψ` to `N` are equivariantly
homotopic. -/
theorem exists_equivariant_homotopy_of_finrank_lt_compact (θ : Q →* (E ≃ₗᵢ[ℝ] E))
    (η : Q →* (V ≃ₗᵢ[ℝ] V)) (hθ : Continuous fun p : Q × E => θ p.1 p.2)
    (hη : Continuous fun p : Q × V => η p.1 p.2) :
    letI := sphereAction θ
    letI := sphereAction η
    ∀ {N A : Set (sphere (0 : E) 1)} (_ : IsClosed N) (hN : ∀ g : Q, ∀ x ∈ N, g • x ∈ N)
      (_ : IsClosed A) (_ : ∀ g : Q, ∀ x ∈ A, g • x ∈ A)
      (_ : ∀ x ∈ N, x ∉ A → finrank ℝ (fixedVec θ (stabilizer Q x)) <
        finrank ℝ (fixedVec η (stabilizer Q x)))
      (φ ψ : C(sphere (0 : E) 1, sphere (0 : V) 1)) (_ : ∀ (g : Q) x, φ (g • x) = g • φ x)
      (_ : ∀ (g : Q) x, ψ (g • x) = g • ψ x) (_ : ∀ x ∈ A, φ x = ψ x),
      ∃ H : C(N × I, sphere (0 : V) 1),
        (∀ (g : Q) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t)) ∧
        (∀ x : N, H (x, 0) = φ x) ∧ ∀ x : N, H (x, 1) = ψ x := by
  let _ := sphereAction θ
  let _ := sphereAction η
  have := continuousSMul_sphereAction hθ
  have := continuousSMul_sphereAction hη
  have hfin := (isLocallySmooth_sphereAction hQ hθ).finite_image_orbitTypeOf hQ
    (isCompact_univ (X := sphere (0 : E) 1))
  intro N A hN hNi hA hAi hd φ ψ hφ hψ h
  let _ : MulAction Q N :=
    { smul := fun g x => ⟨g • x.1, hNi g x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul Q x.1)
      mul_smul := fun g k x => Subtype.ext (mul_smul g k x.1) }
  let _ : MulAction Q (N × I) :=
    { smul := fun g x => (g • x.1, x.2)
      one_smul := fun x => Prod.ext (one_smul Q x.1) rfl
      mul_smul := fun g k x => Prod.ext (mul_smul g k x.1) rfl }
  have : ContinuousSMul Q N := ⟨((continuous_fst.smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _ :
      Continuous fun p : Q × N => (⟨p.1 • p.2.1, hNi p.1 p.2 p.2.2⟩ : N))⟩
  have : ContinuousSMul Q (N × I) := ⟨((continuous_fst.smul
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd) :
      Continuous fun p : Q × N × I => (p.1 • p.2.1, p.2.2))⟩
  let A' : Set N := {x | (x : sphere (0 : E) 1) ∈ A}
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hAi' (g : Q) (x : N) (hx : x ∈ A') : g • x ∈ A' := hAi g x hx
  let i : C(N, sphere (0 : E) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨f, fe, f0, f1, -⟩ := exists_cylinder_data hA' hAi' (φ.comp i) (ψ.comp i)
    (fun g x => hφ g x) (fun g x => hψ g x)
    ((φ.comp i).comp (⟨fun p => (p.1 : N), by fun_prop⟩ : C(A' × I, N)))
    (fun g a _ => hφ g a.1) (fun _ => rfl) fun a => h _ a.2
  have hst (p : N × I) : stabilizer Q p = stabilizer Q (p.1 : sphere (0 : E) 1) := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact ⟨fun h => congrArg (fun q : N × I => (q.1 : sphere (0 : E) 1)) h,
      fun h => Prod.ext (Subtype.ext h) rfl⟩
  obtain ⟨H, He, Hf⟩ := exists_equivariant_extension_unitSphere_of_lie (G := Q) (M := N × I)
    (ρ := η) hQ (fun _ _ => rfl) (isClosed_cylinderDataSet hA') (cylinderDataSet_invariant hAi')
    (hfin.subset (by
      rintro _ ⟨p, -, rfl⟩
      exact ⟨p.1, trivial, congrArg OrbitType.mk (hst p).symm⟩)) (fun p hp => by
    rw [hst]
    let L := stabilizer Q (p.1 : sphere (0 : E) 1)
    have hlt : finrank ℝ (fixedVec θ L) < finrank ℝ (fixedVec η L) :=
      hd p.1 p.1.2 fun h' => hp (Or.inl h')
    have hL : 0 < finrank ℝ (fixedVec θ L) :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨(p.1 : sphere (0 : E) 1), fun g hg =>
        (mem_stabilizer_sphereAction θ _ g).mp hg⟩, fun h' =>
          ne_zero_of_mem_unit_sphere (p.1 : sphere (0 : E) 1) (congrArg Subtype.val h')⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    have h₁ : HasCoveringDimLE (fixedSubMulAction L (sphere (0 : E) 1)) k :=
      coveringDim_le_iff.mp (coveringDim_fixedSphere (ρ := θ) (fun _ _ => rfl) hk).le
    have h₂ := h₁.prod_Icc_of_paracompact 0 1
    let j (q : fixedSubMulAction L (N × I)) : fixedSubMulAction L (sphere (0 : E) 1) × I :=
      (⟨q.1.1, fun g hg => congrArg (fun q : N × I => (q.1 : sphere (0 : E) 1)) (q.2 g hg)⟩,
        q.1.2)
    have hj : IsEmbedding j := (IsEmbedding.of_comp_iff
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).1
        ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal :
          IsEmbedding (Prod.map ((↑) : N → sphere (0 : E) 1) (id : I → I) ∘
            ((↑) : fixedSubMulAction L (N × I) → N × I)))
    refine (coveringDim_le_iff.mpr (hj.hasCoveringDimLE h₂)).trans ?_
    refine le_add_of_le_of_nonneg ?_ (coveringDim_nonneg_of_nonempty _)
    exact (le_coveringDim_fixedSphere_iff (ρ := η) fun _ _ => rfl).mpr (hk.symm.trans_lt hlt)) f fe
  exact ⟨H, fun g x t => He g (x, t), fun x => (Hf ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (f0 x),
    fun x => (Hf ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (f1 x)⟩

end TopComb.OrbitDegree
