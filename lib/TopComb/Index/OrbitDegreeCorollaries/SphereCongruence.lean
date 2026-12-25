module

public import TopComb.Index.OrbitDegree.NormalModelExists
public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.TransformationGroups.HomotopyDimension

/-!
# Congruences for the degrees of maps between spheres of representations

Let a finite group `Q` act orthogonally on two Euclidean spaces `E` and `V` of the same dimension,
and let `P` be a subgroup which acts trivially on both. Two equivariant maps from the unit sphere of
`E` to the unit sphere of `V` which agree on a closed invariant set `A` have degrees which are
congruent modulo `|Q / P|`, if each point outside `A` has the isotropy group `P` or an isotropy
group `L` with `dim E^L < dim V^L`. The points of the second kind do not contribute, since the maps
are homotopic on them. This is a case of Theorem 2.1 in Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (p. 32), for the comparison of the numbers `α(K, H)` of p. 46.

* `TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt`: homotopies on the points of the
  second kind;
* `TopComb.OrbitDegree.degree_modEq_index_of_eqOn`: the congruence.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace unitInterval

namespace TopComb.OrbitDegree

open EquivHopf

variable {Q : Type*} [Group Q] {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The action on the unit sphere of an orthogonal representation is continuous. -/
theorem continuousConstSMul_sphereAction (ρ : Q →* (V ≃ₗᵢ[ℝ] V)) :
    letI := sphereAction ρ
    ContinuousConstSMul Q (sphere (0 : V) 1) :=
  letI := sphereAction ρ
  ⟨fun g => ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The elements of the isotropy group of a point of the unit sphere. -/
theorem mem_stabilizer_sphereAction (ρ : Q →* (V ≃ₗᵢ[ℝ] V)) (x : sphere (0 : V) 1) (g : Q) :
    letI := sphereAction ρ
    g ∈ stabilizer Q x ↔ ρ g x = x := by
  let _ := sphereAction ρ
  rw [mem_stabilizer_iff, Subtype.ext_iff]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Finite Q]

/-- The points of the orbit type `(L)` in the unit sphere of `E` form a set of dimension at most
`dim E^L - 1`. -/
theorem hasCoveringDimLE_pointsOfType_sphere (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (L : Subgroup Q) {n : ℕ}
    (h : finrank ℝ (fixedVec θ L) ≤ n + 1) :
    letI := sphereAction θ
    HasCoveringDimLE (pointsOfType Q L : Set (sphere (0 : E) 1)) n := by
  let _ := sphereAction θ
  -- the points of one orbit type lie in finitely many spheres
  let S : Set (sphere (0 : E) 1) := pointsOfType Q L
  let A (g : Q) : Set S := {y | ((y : sphere (0 : E) 1) : E) ∈
    fixedVec θ (L.map (MulAut.conj g).toMonoidHom)}
  refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := A) (fun g => ?_) ?_ fun g => ?_
  · have hc : IsClosed (fixedVec θ (L.map (MulAut.conj g).toMonoidHom) : Set E) :=
      Submodule.isClosed_of_finiteDimensional _
    exact (hc.preimage (by fun_prop : Continuous fun y : S =>
      ((y : sphere (0 : E) 1) : E))).isLocallyClosed
  · refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (show OrbitType.mk L =
      OrbitType.mk (stabilizer Q (y : sphere (0 : E) 1)) from y.2.symm)
    refine ⟨g, fun k hk => ?_⟩
    rw [hg] at hk
    exact (mem_stabilizer_sphereAction θ _ _).mp hk
  · have h₁ : HasCoveringDimLE (sphere (0 : fixedVec θ (L.map (MulAut.conj g).toMonoidHom)) 1) n :=
      hasCoveringDimLE_sphere (by rwa [finrank_fixedVec_map_conj])
    have h₂ : IsEmbedding (fun y : A g => (⟨⟨((y : S) : sphere (0 : E) 1), y.2⟩,
        mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp
          ((y : S) : sphere (0 : E) 1).2)⟩ :
        sphere (0 : fixedVec θ (L.map (MulAut.conj g).toMonoidHom)) 1)) := by
      refine (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.mp
        (?_ : IsEmbedding fun y : A g => (((y : S) : sphere (0 : E) 1) : E))
      exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
    exact h₂.hasCoveringDimLE h₁

omit [Finite Q] in
/-- The fixed set of `L` in the unit sphere of `V` is a Euclidean neighborhood retract which is
connected below `n`, for `n < dim V^L`. -/
theorem isENR_and_isConnBelow_fixedSphere (ρ : Q →* (V ≃ₗᵢ[ℝ] V)) (L : Subgroup Q) {n : ℕ}
    (h : n < finrank ℝ (fixedVec ρ L)) :
    letI := sphereAction ρ
    IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow n (fixedSubMulAction L (sphere (0 : V) 1)) := by
  let _ := sphereAction ρ
  let e := fixedSphereEquiv (ρ := ρ) (fun _ _ => rfl) L
  exact ⟨IsENR.of_homeomorph (Or.inr (isEuclideanNeighborhoodRetract_sphere _ (by omega))) e.symm,
    (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank h)⟩

attribute [local instance] homotopyAction

/-- **Homotopies in low dimensions.** Let `φ` and `ψ` be equivariant maps between the unit spheres
of two orthogonal representations which agree on a closed invariant set `A`. Let `N` be a closed
invariant set which contains `A`, such that `dim E^L < dim V^L` for the isotropy groups `L` of the
points of `N` outside `A`. The restrictions of `φ` and `ψ` to `N` are equivariantly homotopic. -/
theorem exists_equivariant_homotopy_of_finrank_lt (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V)) :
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
  have := continuousConstSMul_sphereAction θ
  have := continuousConstSMul_sphereAction η
  intro N A hN hNi hA hAi hd φ ψ hφ hψ h
  let _ : MulAction Q N :=
    { smul := fun g x => ⟨g • x.1, hNi g x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul Q x.1)
      mul_smul := fun g k x => Subtype.ext (mul_smul g k x.1) }
  have : ContinuousConstSMul Q N :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have : ContinuousConstSMul Q (N × I) := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  let A' : Set N := {x | (x : sphere (0 : E) 1) ∈ A}
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hAi' (g : Q) (x : N) (hx : x ∈ A') : g • x ∈ A' := hAi g x hx
  let i : C(N, sphere (0 : E) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨f, fe, f0, f1, -⟩ := exists_cylinder_data hA' hAi' (φ.comp i) (ψ.comp i)
    (fun g x => hφ g x) (fun g x => hψ g x)
    ((φ.comp i).comp (⟨fun p => (p.1 : N), by fun_prop⟩ : C(A' × I, N)))
    (fun g a _ => hφ g a.1) (fun _ => rfl) fun a => h _ a.2
  have hst (p : N × I) : stabilizer Q p = stabilizer Q (p.1 : sphere (0 : E) 1) := by
    rw [stabilizer_homotopyAction]
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  choose R hR using fun t : OrbitType Q => Quotient.exists_rep t
  let n (t : OrbitType Q) : ℕ := finrank ℝ (fixedVec θ (R t))
  have hn (L : Subgroup Q) : n (OrbitType.mk L) = finrank ℝ (fixedVec θ L) := by
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hR (OrbitType.mk L))
    have h₁ := finrank_fixedVec_map_conj θ (R (OrbitType.mk L)) g
    rw [hg] at h₁
    exact h₁.symm
  have hstr (p : N × I) : HasCoveringDimLE
      (pointsOfType Q (stabilizer Q p) \ cylinderDataSet A' : Set (N × I))
      (n (orbitTypeOf Q p)) := by
    -- the points of one orbit type
    let L := stabilizer Q (p.1 : sphere (0 : E) 1)
    have hL : 0 < finrank ℝ (fixedVec θ L) :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨(p.1 : sphere (0 : E) 1), fun g hg =>
        (mem_stabilizer_sphereAction θ _ g).mp hg⟩, fun h' =>
          ne_zero_of_mem_unit_sphere (p.1 : sphere (0 : E) 1) (congrArg Subtype.val h')⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hL
    rw [zero_add] at hk
    have h₁ := hasCoveringDimLE_pointsOfType_sphere θ L hk.le
    have h₂ := h₁.prod_Icc_of_paracompact 0 1
    have h₃ : n (orbitTypeOf Q p) = k + 1 := by
      rw [orbitTypeOf, hst, hn]
      exact hk
    rw [h₃, hst]
    let j (q : ↥(pointsOfType Q L \ cylinderDataSet A' : Set (N × I))) :
        ↥(pointsOfType Q L : Set (sphere (0 : E) 1)) × I :=
      (⟨q.1.1, (congrArg OrbitType.mk (hst q.1)).symm.trans q.2.1⟩, q.1.2)
    have h₄ : IsEmbedding (Prod.map ((↑) : N → sphere (0 : E) 1) (id : I → I) ∘
        ((↑) : ↥(pointsOfType Q L \ cylinderDataSet A' : Set (N × I)) → N × I)) :=
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
    have hj : IsEmbedding j :=
      (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).1 h₄
    exact hj.hasCoveringDimLE h₂
  have hY (p : N × I) (hp : p ∉ cylinderDataSet A') :
      IsENR (fixedSubMulAction (stabilizer Q p) (sphere (0 : V) 1)) ∧
        IsConnBelow (n (orbitTypeOf Q p))
          (fixedSubMulAction (stabilizer Q p) (sphere (0 : V) 1)) := by
    rw [orbitTypeOf, hst, hn]
    exact isENR_and_isConnBelow_fixedSphere η _
      (hd p.1 p.1.2 fun h' => hp (Or.inl h'))
  obtain ⟨H, He, Hf⟩ := exists_equivariant_extension_of_orbitTypes (G := Q) (X := N × I)
    (isClosed_cylinderDataSet hA') (cylinderDataSet_invariant hAi') n (fun p _ => hstr p) hY f fe
  exact ⟨H, fun g x t => He g (x, t), fun x => (Hf ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (f0 x),
    fun x => (Hf ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (f1 x)⟩

variable {m : ℕ} [Fact (finrank ℝ E = m + 1 + 1)] [Fact (finrank ℝ V = m + 1 + 1)]
  (oS : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (oT : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **Congruence of the degrees modulo `|Q / P|`.** Let a finite group `Q` act orthogonally on `E`
and `V`, and let the subgroup `P` act trivially on both. Let `φ` and `ψ` be equivariant maps between
the unit spheres which agree on a closed invariant set `A`. If each point of the unit sphere of `E`
outside `A` has the isotropy group `P` or an isotropy group `L` with `dim E^L < dim V^L`, the
degrees of `φ` and `ψ` are congruent modulo the index of `P`. -/
theorem degree_modEq_index_of_eqOn (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V))
    {P : Subgroup Q} (hP : ∀ g ∈ P, (∀ e, θ g e = e) ∧ ∀ v, η g v = v) {A : Set E}
    (hA : IsClosed A) (hAi : ∀ g, ∀ x ∈ A, θ g x ∈ A)
    (hd : ∀ x : E, x ≠ 0 → x ∉ A → ∀ L : Subgroup Q, (∀ g, g ∈ L ↔ θ g x = x) →
      L = P ∨ finrank ℝ (fixedVec θ L) < finrank ℝ (fixedVec η L))
    (φ ψ : C(sphere (0 : E) 1, sphere (0 : V) 1))
    (hφ : ∀ g, ∀ x y : sphere (0 : E) 1, (y : E) = θ g x → (φ y : V) = η g (φ x))
    (hψ : ∀ g, ∀ x y : sphere (0 : E) 1, (y : E) = θ g x → (ψ y : V) = η g (ψ x))
    (h : ∀ x : sphere (0 : E) 1, (x : E) ∈ A → φ x = ψ x) :
    oS.degree oT finrank_euclideanSpace_fin φ ≡
      oS.degree oT finrank_euclideanSpace_fin ψ [ZMOD (P.index : ℤ)] := by
  classical
  let _ := sphereAction θ
  let _ := sphereAction η
  have := continuousConstSMul_sphereAction θ
  have := continuousConstSMul_sphereAction η
  have : ConnectedSpace (sphere (0 : E) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have hφ' (g : Q) (x : sphere (0 : E) 1) : φ (g • x) = g • φ x := Subtype.ext (hφ g x _ rfl)
  have hψ' (g : Q) (x : sphere (0 : E) 1) : ψ (g • x) = g • ψ x := Subtype.ext (hψ g x _ rfl)
  have hst (x : sphere (0 : E) 1) (g : Q) := mem_stabilizer_sphereAction θ x g
  have hPs (x : sphere (0 : E) 1) : P ≤ stabilizer Q x := fun g hg => (hst x g).mpr ((hP g hg).1 x)
  let A' : Set (sphere (0 : E) 1) := {x | (x : E) ∈ A}
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hAi' (g : Q) (x : sphere (0 : E) 1) (hx : x ∈ A') : g • x ∈ A' := hAi g x hx
  -- the points of `A` and those with a larger isotropy group
  let N : Set (sphere (0 : E) 1) := A' ∪ {x | stabilizer Q x ≠ P}
  have hN : IsClosed N := by
    refine hA'.union ?_
    have h₁ : {x : sphere (0 : E) 1 | stabilizer Q x ≠ P} =
        ⋃ g ∈ {g : Q | g ∉ P}, {x | g • x = x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro hx
        by_contra hc
        push Not at hc
        exact hx (le_antisymm (fun g hg => by_contra fun hg' => hc g hg' hg) (hPs x))
      · rintro ⟨g, hg, hx⟩ he
        exact hg (he ▸ hx)
    rw [h₁]
    exact (toFinite _).isClosed_biUnion fun g _ =>
      isClosed_eq (continuous_const_smul g) continuous_id
  have hNi (g : Q) (x : sphere (0 : E) 1) (hx : x ∈ N) : g • x ∈ N := by
    refine hx.imp (hAi' g x) fun hx he => hx ?_
    refine (Subgroup.eq_of_le_of_card_ge (hPs x) ?_).symm
    rw [← he, stabilizer_smul_eq_stabilizer_map_conj]
    exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).ge
  obtain ⟨H, He, H0, H1⟩ := exists_equivariant_homotopy_of_finrank_lt θ η hN hNi hA' hAi'
    (fun x hx hx' => (hd x (ne_zero_of_mem_unit_sphere x) hx' _ (hst x)).resolve_left
      (hx.resolve_left hx')) φ ψ hφ' hψ' h
  have hs (x : sphere (0 : E) 1) (hx : x ∉ N) : stabilizer Q x = P := by
    by_contra h'
    exact hx (Or.inr h')
  have hE : finrank ℝ E = m + 1 + 1 := Fact.out
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  refine degree_modEq_of_dvd_index oS finrank_euclideanSpace_fin oT φ ψ hφ' hψ' hN hNi H He H0 H1
    (fun _ => m + 1) (fun x _ => ?_) (fun x hx => ?_) _ fun x hx => by rw [hs x hx]
  · exact IsEmbedding.subtypeVal.hasCoveringDimLE (hasCoveringDimLE_sphere hE.le)
  · refine isENR_and_isConnBelow_fixedSphere η _ ?_
    have h₁ : fixedVec η (stabilizer Q x) = ⊤ := by
      rw [hs x hx]
      exact eq_top_iff.mpr fun v _ g hg => (hP g hg).2 v
    rw [h₁, finrank_top, hV]
    omega

end TopComb.OrbitDegree
