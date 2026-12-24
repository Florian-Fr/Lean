module

public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.JoinDegrees
public import TopComb.TransformationGroups.CircleDegrees.SumDegree

/-!
# Two degrees for maps of unit spheres

The degree of a self-map of a homotopy sphere is defined by the action on the cohomology group
`Hⁿ(CX, X; ℤ)`, and the degree of a radial map `E → E` by the action on the homology of the unit
sphere `S(E)`. The two degrees agree for all spaces `E` of dimension different from `1`.

* `TopComb.RadialMap.sphereMap_prod`: the join of two maps of unit spheres as the map of the unit
  sphere of the direct sum;
* `TopComb.RadialMap.coneDegree_sphereMap`: the comparison.
-/

@[expose] public section

noncomputable section

open Set Metric Module

namespace TopComb.RadialMap

open HomotopySphere ConeCohomology

section Join

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

variable (E E') in
/-- The join of the unit spheres of `E` and `E'` is the unit sphere of `E ⊕ E'`. -/
def joinSphereHomeomorph :
    PairJoin (sphere (0 : E) 1) (sphere (0 : E') 1) ≃ₜ sphere (0 : WithLp 2 (E × E')) 1 :=
  (UnitPair.homeomorph E E').symm.trans (RepSphere.pairHomeomorph E E')

/-- The direct sum of two radial maps corresponds to the join of the maps of the unit spheres. -/
theorem sphereMap_prod (f : RadialMap E E) (f' : RadialMap E' E')
    (p : PairJoin (sphere (0 : E) 1) (sphere (0 : E') 1)) :
    joinSphereHomeomorph E E' (PairJoin.map f.sphereMap f'.sphereMap p) =
      (f.prod f').sphereMap (joinSphereHomeomorph E E' p) := by
  obtain ⟨z, rfl⟩ := (UnitPair.homeomorph E E').surjective p
  let z' : UnitPair E E' := ⟨(f z.1.1, f' z.1.2), by simpa using z.2⟩
  have hz : PairJoin.map f.sphereMap f'.sphereMap (UnitPair.homeomorph E E' z) =
      UnitPair.homeomorph E E' z' := by
    refine PairJoin.ext (Subtype.ext ?_) (fun _ _ ↦ Subtype.ext ?_) fun _ _ ↦ Subtype.ext ?_
    · exact (congrArg (· ^ 2) (f.norm_map z.1.1)).symm
    · change f (‖z.1.1‖⁻¹ • z.1.1) = ‖f z.1.1‖⁻¹ • f z.1.1
      rw [f.norm_map, f.map_smul (inv_nonneg.2 (norm_nonneg _))]
    · change f' (‖z.1.2‖⁻¹ • z.1.2) = ‖f' z.1.2‖⁻¹ • f' z.1.2
      rw [f'.norm_map, f'.map_smul (inv_nonneg.2 (norm_nonneg _))]
  rw [hz]
  change RepSphere.pairHomeomorph E E' ((UnitPair.homeomorph E E').symm _) =
    (f.prod f').sphereMap (RepSphere.pairHomeomorph E E' ((UnitPair.homeomorph E E').symm _))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rfl

/-- The unit sphere of a space of dimension `n` is a homotopy `(n - 1)`-sphere. -/
theorem hasIndex_sphere {n : ℕ} (h : finrank ℝ E = n) : HasIndex (sphere (0 : E) 1) n :=
  ⟨(RepSphere.congr (1 : Unit →* _) (1 : Unit →* _)
    ((stdOrthonormalBasis ℝ E).reindex (finCongr h)).repr).toHomotopyEquiv⟩

end Join

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem coneDegree_sphereMap_aux {n : ℕ} (hn : finrank ℝ E = n + 3)
    (f : RadialMap E E) : ConeCohomology.degree (n + 3) f.sphereMap = f.degree := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hi : HasIndex (sphere (0 : E) 1) (n + 1 + 2) := hasIndex_sphere hn
  obtain ⟨s⟩ := HomotopySphere.nonempty_sphere_cohomologyOrientation (n + 1)
  have hs : HasIndex (TopCat.sphere.{0} (n + 1 + 1)) (n + 1 + 2) :=
    ⟨Homeomorph.ulift.toHomotopyEquiv⟩
  obtain ⟨t⟩ := nonempty_equiv_int hs
  obtain ⟨b⟩ := nonempty_equiv_int hi
  obtain ⟨a, ha⟩ := exists_orientationsAgree s t hi b
  have h2 := mapDegree_eq_coneDegree ha ha f.sphereMap
  rw [coneDegree_self hi, mapDegree_eq_sphereDegree hn] at h2
  rw [degree_eq_sphereDegree]
  exact h2.symm

/-- **Comparison of degrees**: for a radial map `f` of a space `E` with `dim E ≠ 1`, the degree on
the cone cohomology of the unit sphere is the homological degree. -/
theorem coneDegree_sphereMap (h1 : finrank ℝ E ≠ 1) (f : RadialMap E E) :
    ConeCohomology.degree (finrank ℝ E) f.sphereMap = f.degree := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
  · have : Subsingleton E := finrank_zero_iff.1 h0
    rw [degree_of_subsingleton, show f.sphereMap = .id _ from ContinuousMap.ext fun x ↦
      Subtype.ext (Subsingleton.elim _ _), ConeCohomology.degree_id]
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have h3 : finrank ℝ (WithLp 2 (E × ℂ)) = finrank ℝ E + 2 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, h2]
  have h4 := degree_prod (by omega) h2.ge f (RadialMap.id ℂ)
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E + 2 = n + 3 := ⟨finrank ℝ E - 1, by omega⟩
  rw [RadialMap.degree_id, mul_one, ← coneDegree_sphereMap_aux (h3.trans hn), ← hn,
    ← ConeCohomology.degree_conj _ (joinSphereHomeomorph E ℂ).toHomotopyEquiv
      (PairJoin.map f.sphereMap (RadialMap.id ℂ).sphereMap) _ ?_,
    degree_map (hasIndex_sphere rfl) (hasIndex_sphere h2)] at h4
  · rw [← h4, show (RadialMap.id ℂ).sphereMap = .id _ from rfl, ConeCohomology.degree_id, mul_one]
  · rw [show (joinSphereHomeomorph E ℂ).toHomotopyEquiv.toFun.comp
      (PairJoin.map f.sphereMap (RadialMap.id ℂ).sphereMap) =
        (f.prod (RadialMap.id ℂ)).sphereMap.comp (joinSphereHomeomorph E ℂ).toHomotopyEquiv.toFun
      from ContinuousMap.ext fun p ↦ sphereMap_prod f (RadialMap.id ℂ) p]

end TopComb.RadialMap
