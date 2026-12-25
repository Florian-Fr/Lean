module

public import TopComb.Index.DegreeFactorization
public import TopComb.Index.EquivHopf.OrbitTypeComparison
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.TietzeExtension

/-!
# Degrees of equivariant maps for actions which are free outside the fixed points

Let a finite group `Q` act linearly and orthogonally on a real inner product space `V`, freely
outside `V^Q`, and by homeomorphisms on a sphere `S` of the same dimension as `S(V)`. The degree of
an equivariant map `f : S(V) → S` is then determined modulo `|Q|` by the restriction to the fixed
points. If `Q` acts freely on both spheres, the degree is prime to `|Q|`. If the fixed points of `S`
form a sphere of smaller dimension than `S(V)^Q`, or if `f` is constant on the fixed points, the
degree is divisible by `|Q|`. These are the steps of the proofs of Propositions 5.4 and 5.5 in
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, pp. 115–116.

* `TopComb.EquivHopf.isCoprime_degree_of_free`: free actions on two spheres.
* `TopComb.EquivHopf.card_dvd_degree_of_eq_on_fixedPoints`: maps which are constant on the fixed
  points.
* `TopComb.EquivHopf.card_dvd_degree_of_finrank_lt`: targets whose fixed points form a sphere of
  smaller dimension.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval

namespace TopComb.EquivHopf

variable {G : Type*} [Group G] [Finite G]

/-- **Equivariant extension over the free part.** Let a finite group act on a metrizable space `X`,
freely outside the closed invariant set `A`, and let the dimension of `X` be at most `n`. An
equivariant map from `A` to a compact Euclidean neighborhood retract which is connected below `n`
extends to an equivariant map on `X`. -/
theorem exists_equivariant_extension_of_free {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] [CompactSpace Y] [T2Space Y] {A : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) {n : ℕ} (hd : HasCoveringDimLE X n)
    (hf : ∀ x ∉ A, stabilizer G x = ⊥) (hy : IsENR Y) (hc : IsConnBelow n Y)
    (f : C(A, Y)) (he : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  let e := fixedSubMulActionBotHomeomorph G Y
  exact exists_equivariant_extension_of_orbitTypes ha hi (fun _ => n)
    (fun x _ => IsEmbedding.subtypeVal.hasCoveringDimLE hd)
    (fun x hx => by
      rw [hf x hx]
      exact ⟨IsENR.of_homeomorph hy e.symm, (IsConnBelow.homeomorph_iff e _).mpr hc⟩) f he

section Degree

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}
  [Fact (finrank ℝ V = m + 1 + 1)] [Fact (finrank ℝ W = m + 1 + 1)]
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (oT : HomologicalOrientation (sphere (0 : W) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  [MulAction G (sphere (0 : W) 1)] [ContinuousConstSMul G (sphere (0 : W) 1)]

/-- The unit sphere of a real inner product space of dimension at most `n + 1` has dimension at most
`n`. -/
theorem hasCoveringDimLE_sphere {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {n : ℕ} (h : finrank ℝ U ≤ n + 1) :
    HasCoveringDimLE (sphere (0 : U) 1) n := by
  rcases Nat.eq_zero_or_pos (finrank ℝ U) with h0 | h0
  · have := finrank_zero_iff.mp h0
    have : IsEmpty (sphere (0 : U) 1) := ⟨fun x => by
      have := mem_sphere_zero_iff_norm.mp x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at this
      exact zero_ne_one this⟩
    exact (hasCoveringDimLT_zero_iff.mpr this).mono (Nat.zero_le _)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have : Fact (finrank ℝ U = k + 1) := ⟨hk⟩
    have : Nontrivial U := nontrivial_of_finrank_pos (R := ℝ) h0
    have := (NormedSpace.sphere_nonempty (x := (0 : U)).mpr zero_le_one).coe_sort
    have hd : HasCoveringDimLE (sphere (0 : U) 1) k :=
      coveringDim_le_iff.mp ((coveringDim_eq_of_chartedSpace (X := sphere (0 : U) 1)
        (E := EuclideanSpace ℝ (Fin k))).trans (congrArg Nat.cast finrank_euclideanSpace_fin)).le
    exact hd.mono (by omega)

section Free

variable [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (f : C(sphere (0 : V) 1, sphere (0 : W) 1))

/-- **Free actions on two spheres.** If a finite group acts freely by homeomorphisms on two spheres
of the same dimension, the degree of every equivariant map between them is prime to the order of the
group. -/
theorem isCoprime_degree_of_free (hV : ∀ x : sphere (0 : V) 1, stabilizer G x = ⊥)
    (hW : ∀ x : sphere (0 : W) 1, stabilizer G x = ⊥) (he : ∀ (g : G) x, f (g • x) = g • f x) :
    IsCoprime (oS.degree oT finrank_euclideanSpace_fin f) (Nat.card G : ℤ) := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : ConnectedSpace (sphere (0 : W) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have h₁ : finrank ℝ V = m + 1 + 1 := Fact.out
  have h₂ : finrank ℝ W = m + 1 + 1 := Fact.out
  obtain ⟨k, hk, -⟩ := exists_equivariant_extension_of_free (G := G) (X := sphere (0 : W) 1)
    (Y := sphere (0 : V) 1) isClosed_empty (fun _ _ h => h.elim)
    (hasCoveringDimLE_sphere h₂.le) (fun x _ => hW x)
    (Or.inr (isEuclideanNeighborhoodRetract_sphere V (by omega)))
    (isConnBelow_sphere_of_finrank (by omega))
    ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩ (fun _ x => x.2.elim)
  have h := degree_modEq_card (G := G) oS finrank_euclideanSpace_fin oS (k.comp f)
    (ContinuousMap.id _) (fun g x => by simp [he, hk]) (fun _ _ => rfl) isClosed_empty
    (fun _ _ h => h.elim) ⟨fun x => x.1.2.elim, continuous_of_discreteTopology⟩
    (fun _ x => x.2.elim) (fun x => x.2.elim) (fun x => x.2.elim) (fun x _ => hV x)
  rw [oS.degree_comp oT oS finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin k.continuous.isProperMap f.continuous.isProperMap,
    oS.degree_id] at h
  obtain ⟨c, hc⟩ := h.dvd
  exact ⟨oT.degree oS finrank_euclideanSpace_fin k, c, by linarith⟩

/-- **The degree modulo the order of the group is determined by the fixed points.** Let the action
of the finite group on the source be free outside the fixed points. Two equivariant maps which agree
on the fixed points have degrees congruent modulo the order of the group. -/
theorem degree_modEq_card_of_eq_on_fixedPoints
    (hV : ∀ x : sphere (0 : V) 1, x ∉ fixedPoints G (sphere (0 : V) 1) → stabilizer G x = ⊥)
    (f' : C(sphere (0 : V) 1, sphere (0 : W) 1)) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (he' : ∀ (g : G) x, f' (g • x) = g • f' x)
    (h : ∀ x ∈ fixedPoints G (sphere (0 : V) 1), f x = f' x) :
    oS.degree oT finrank_euclideanSpace_fin f ≡
      oS.degree oT finrank_euclideanSpace_fin f' [ZMOD (Nat.card G : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have hc : IsClosed (fixedPoints G (sphere (0 : V) 1)) := by
    rw [show fixedPoints G (sphere (0 : V) 1) = ⋂ g : G, {x | g • x = x} by ext; simp]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  exact degree_modEq_card (G := G) oS finrank_euclideanSpace_fin oT f f' he he' hc
    (fun g x hx => by rwa [hx g]) ⟨fun p => f p.1, by fun_prop⟩ (fun g x t => he g x)
    (fun _ => rfl) (fun x => h x x.2) hV

/-- **Maps which are constant on the fixed points.** If the action on the source is free outside
the fixed points, and an equivariant map is constant on the fixed points with a fixed value, its
degree is divisible by the order of the group. -/
theorem card_dvd_degree_of_eq_on_fixedPoints
    (hV : ∀ x : sphere (0 : V) 1, x ∉ fixedPoints G (sphere (0 : V) 1) → stabilizer G x = ⊥)
    (he : ∀ (g : G) x, f (g • x) = g • f x) (y : sphere (0 : W) 1) (hy : ∀ g : G, g • y = y)
    (h : ∀ x ∈ fixedPoints G (sphere (0 : V) 1), f x = y) :
    (Nat.card G : ℤ) ∣ oS.degree oT finrank_euclideanSpace_fin f := by
  have h' := degree_modEq_card_of_eq_on_fixedPoints oS oT f hV (ContinuousMap.const _ y) he
    (fun g _ => (hy g).symm) h
  have h0 : oS.degree oT finrank_euclideanSpace_fin (ContinuousMap.const _ y) = 0 :=
    degree_comp_eq_zero_of_hasCoveringDimLE (X := Unit) oS finrank_euclideanSpace_fin oT
      (n := 0) (hasCoveringDimLE_zero_of_subsingleton _) (by omega) (ContinuousMap.const _ y)
      (ContinuousMap.const _ ())
  rw [h0] at h'
  exact Int.modEq_zero_iff_dvd.mp h'

end Free

/-- **Targets whose fixed points form a sphere of smaller dimension.** Let a finite group act by
linear isometries on `V`, freely outside `V^G`, and by homeomorphisms on the sphere `S(W)` with
`dim W = dim V`. Let the fixed points of `S(W)` be the image of a sphere `S(E)` under a map with a
left inverse, where `dim E < dim V^G`. Then the degree of every equivariant map `S(V) → S(W)` is
divisible by the order of the group. The comparison is made with a map which factors through the
sphere of `E ⊕ (V^G)ᗮ`. -/
theorem card_dvd_degree_of_finrank_lt [MulAction G (sphere (0 : V) 1)]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V)
      = ρ g x)
    (F : Submodule ℝ V) (hF : ∀ v, v ∈ F ↔ ∀ g, ρ g v = v)
    (hfree : ∀ (g : G) v, ρ g v = v → g = 1 ∨ v ∈ F)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E < finrank ℝ F)
    (c : C({y : sphere (0 : W) 1 // ∀ g : G, g • y = y}, sphere (0 : E) 1))
    (d : C(sphere (0 : E) 1, sphere (0 : W) 1)) (hd : ∀ (g : G) e, g • d e = d e)
    (hcd : ∀ y, d (c y) = y)
    (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) (he : ∀ (g : G) x, f (g • x) = g • f x) :
    (Nat.card G : ℤ) ∣ oS.degree oT finrank_euclideanSpace_fin f := by
  classical
  have hF₁ : finrank ℝ V = m + 1 + 1 := Fact.out
  have hF₂ : finrank ℝ W = m + 1 + 1 := Fact.out
  have : ContinuousConstSMul G (sphere (0 : V) 1) := ⟨fun g => by
    refine Continuous.subtype_mk (f := fun x : sphere (0 : V) 1 => ρ g x) (by fun_prop)
      (fun x => by simp) |>.congr fun x => Subtype.ext (hρ g x).symm⟩
  have hfix (x : sphere (0 : V) 1) : x ∈ fixedPoints G (sphere (0 : V) 1) ↔ (x : V) ∈ F := by
    rw [hF, mem_fixedPoints]
    exact forall_congr' fun g => by rw [Subtype.ext_iff, hρ]
  -- the orthogonal complement of the fixed space is invariant
  have hinv (g : G) (v : V) (hv : v ∈ Fᗮ) : ρ g v ∈ Fᗮ := by
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    rw [← (hF u).mp hu g, LinearIsometryEquiv.inner_map_map]
    exact hv u hu
  let P := F.orthogonalProjectionOnto
  let R := Fᗮ.orthogonalProjectionOnto
  have hdec (v : V) : (P v : V) + R v = v := F.starProjection_add_starProjection_orthogonal v
  have hP (g : G) (v : V) : P (ρ g v) = P v ∧ (R (ρ g v) : V) = ρ g (R v) := by
    have h₁ : ρ g v = (P v : V) + ρ g (R v) := by
      conv_lhs => rw [← hdec v, map_add, (hF _).mp (P v).2 g]
    have h₂ : P (ρ g v) = P v := by
      rw [h₁, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (hinv g _ (R v).2), add_zero]
    refine ⟨h₂, add_left_cancel (a := (P v : V)) ?_⟩
    rw [← h₁, ← h₂]
    exact hdec _
  -- the sphere of `E ⊕ Fᗮ` with its action
  let Y := WithLp 2 (E × Fᗮ)
  let _ : MulAction G (sphere (0 : Y) 1) := {
    smul := fun g t => ⟨WithLp.toLp 2 (t.1.fst, ⟨ρ g t.1.snd, hinv g _ t.1.snd.2⟩), by
      have h := mem_sphere_zero_iff_norm.mp t.2
      rw [WithLp.prod_norm_eq_of_L2] at h
      rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
      simpa using h⟩
    one_smul := fun t => by
      apply Subtype.ext
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl (Subtype.ext (by change ρ 1 _ = _; rw [map_one]; rfl))
    mul_smul := fun g h t => by
      apply Subtype.ext
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl (Subtype.ext (by change ρ (g * h) _ = _; rw [map_mul]; rfl)) }
  have hsf (g : G) (t : sphere (0 : Y) 1) : (g • t).1.fst = t.1.fst := rfl
  have hss (g : G) (t : sphere (0 : Y) 1) : ((g • t).1.snd : V) = ρ g t.1.snd := rfl
  have : ContinuousConstSMul G (sphere (0 : Y) 1) := ⟨fun g => by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩
  let A : Set (sphere (0 : Y) 1) := {t | t.1.snd = 0}
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hAi (g : G) (t) (ht : t ∈ A) : g • t ∈ A := by
    apply Subtype.ext
    rw [hss, show t.1.snd = 0 from ht]
    simp
  have hnA (t : A) : t.1.1.fst ∈ sphere (0 : E) 1 := by
    have h := mem_sphere_zero_iff_norm.mp t.1.2
    rw [WithLp.prod_norm_eq_of_L2, show t.1.1.snd = 0 from t.2] at h
    simpa using h
  have hY : finrank ℝ Y ≤ m + 1 := by
    have h₁ : finrank ℝ Y = finrank ℝ E + finrank ℝ Fᗮ := by
      rw [(WithLp.linearEquiv 2 ℝ (E × Fᗮ)).finrank_eq, finrank_prod]
    have h₂ := F.finrank_add_finrank_orthogonal
    omega
  obtain ⟨k, hk, hkA⟩ := exists_equivariant_extension_of_free (G := G) hA hAi
    (hasCoveringDimLE_sphere hY) (fun t ht => by
      refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
      refine (hfree g t.1.snd ?_).resolve_right fun h => ht ?_
      · rw [← hss, mem_stabilizer_iff.mp hg]
      · exact Subtype.ext (Submodule.disjoint_def.mp F.orthogonal_disjoint _ h t.1.snd.2))
    (Or.inr (isEuclideanNeighborhoodRetract_sphere W (by omega)))
    (isConnBelow_sphere_of_finrank (by omega)) (d.comp ⟨fun t => ⟨t.1.1.fst, hnA t⟩, by fun_prop⟩)
    (fun g t => (hd g _).symm)
  -- a map from `S(V)` to the sphere of `E ⊕ Fᗮ`
  let B : Set V := {v | ‖v‖ = 1 ∧ v ∈ F}
  have hB : IsClosed B := (isClosed_eq continuous_norm continuous_const).inter
    F.isClosed_of_finiteDimensional
  let x₀ (v : B) : sphere (0 : V) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr v.2.1⟩
  have hx₀ (v : B) (g : G) : g • f (x₀ v) = f (x₀ v) := by
    rw [← he, show g • x₀ v = x₀ v from (hfix _).mpr v.2.2 g]
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq hB
    (⟨fun v => (c ⟨f (x₀ v), hx₀ v⟩ : E), by fun_prop⟩ : C(B, E))
  have hb' (v : B) : b v = c ⟨f (x₀ v), hx₀ v⟩ := ContinuousMap.congr_fun hb v
  let J (v : V) : Y := WithLp.toLp 2 (b (P v), R v)
  have hJc : Continuous J := by fun_prop
  have hPF (v : V) (h : v ∈ F) : (P v : V) = v ∧ R v = 0 := by
    have h₁ : (P v : V) = v := F.starProjection_eq_self_iff.mpr h
    exact ⟨h₁, Subtype.ext (by simpa [h₁] using hdec v)⟩
  have hJ (x : sphere (0 : V) 1) : J x ≠ 0 := by
    intro h
    have h₁ : b (P x) = 0 := congrArg (fun y : Y => y.fst) h
    have h₂ : R x = 0 := congrArg (fun y : Y => y.snd) h
    have h₃ : (P x : V) = x := by simpa [h₂] using hdec x
    have h₄ : (x : V) ∈ B := ⟨mem_sphere_zero_iff_norm.mp x.2, h₃ ▸ (P x).2⟩
    rw [h₃, hb' ⟨x, h₄⟩] at h₁
    simpa [h₁] using mem_sphere_zero_iff_norm.mp (c ⟨f (x₀ ⟨x, h₄⟩), hx₀ _⟩).2
  have hJn (x : sphere (0 : V) 1) : ‖J x‖⁻¹ • J x ∈ sphere (0 : Y) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hJ x))]
  let j : C(sphere (0 : V) 1, sphere (0 : Y) 1) := ⟨fun x => ⟨_, hJn x⟩,
    Continuous.subtype_mk (((hJc.comp continuous_subtype_val).norm.inv₀
      fun x => norm_ne_zero_iff.mpr (hJ x)).smul (hJc.comp continuous_subtype_val)) hJn⟩
  have hjg (g : G) (x : sphere (0 : V) 1) : j (g • x) = g • j x := by
    have h₁ : (J (g • x : sphere (0 : V) 1)).fst = (J x).fst := by
      change b (P _) = b (P _)
      rw [hρ, (hP g x).1]
    have h₂ : ((J (g • x : sphere (0 : V) 1)).snd : V) = ρ g (J x).snd := by
      change (R _ : V) = _
      rw [hρ, (hP g x).2]
      rfl
    have hn : ‖J (g • x : sphere (0 : V) 1)‖ = ‖J x‖ := by
      have h₃ : ‖(J (g • x : sphere (0 : V) 1)).snd‖ = ‖(J x).snd‖ := by
        rw [← Submodule.norm_coe, h₂, LinearIsometryEquiv.norm_map, Submodule.norm_coe]
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, h₁, h₃]
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change ‖_‖⁻¹ • (J _).fst = ‖_‖⁻¹ • (J _).fst
      rw [hn, h₁]
    · change ‖_‖⁻¹ • ((J _).snd : V) = ρ g (‖_‖⁻¹ • ((J _).snd : V))
      rw [hn, h₂, map_smul]
  have hjx (x : sphere (0 : V) 1) (hx : x ∈ fixedPoints G (sphere (0 : V) 1)) : k (j x) = f x := by
    have hx' := (hfix x).mp hx
    obtain ⟨h₁, h₂⟩ := hPF x hx'
    have hxB : (x : V) ∈ B := ⟨mem_sphere_zero_iff_norm.mp x.2, hx'⟩
    have h₃ : b (P x) = c ⟨f x, hx₀ ⟨x, hxB⟩⟩ := by rw [h₁]; exact hb' ⟨x, hxB⟩
    have hn : ‖J x‖ = 1 := by
      rw [WithLp.prod_norm_eq_of_L2]
      change √(‖b (P x)‖ ^ 2 + ‖R x‖ ^ 2) = 1
      rw [h₂, h₃, mem_sphere_zero_iff_norm.mp (c _).2]
      simp
    have hs : (j x).1.snd = 0 := by
      change ‖J x‖⁻¹ • R x = 0
      rw [h₂, smul_zero]
    refine (hkA ⟨j x, hs⟩).trans (Eq.trans (congrArg d (Subtype.ext ?_)) (hcd ⟨f x, hx₀ ⟨x, hxB⟩⟩))
    change ‖J x‖⁻¹ • b (P x) = _
    rw [hn, inv_one, one_smul, h₃]
  have h := degree_modEq_card_of_eq_on_fixedPoints oS oT f (fun x hx => by
      refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
      refine (hfree g x ?_).resolve_right fun h => hx ((hfix x).mpr h)
      rw [← hρ, mem_stabilizer_iff.mp hg]) (k.comp j) he
    (fun g x => by simp [hjg, hk]) (fun x hx => (hjx x hx).symm)
  rw [degree_comp_eq_zero_of_hasCoveringDimLE oS finrank_euclideanSpace_fin oT
    (hasCoveringDimLE_sphere hY) (Nat.lt_succ_self m) k j] at h
  exact Int.modEq_zero_iff_dvd.mp h

end Degree

end TopComb.EquivHopf
