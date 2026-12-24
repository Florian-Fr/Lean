module

public import TopComb.EquivariantRetracts.StrataExtension.PolyhedronBundles
public import TopComb.EquivariantRetracts.Quotients

/-!
# Extension of equivariant maps over one orbit type

Let `G` be a compact Lie group.

* `TopComb.IsGENR.exists_map_homotopic_over`: let `W` be a `G`-ENR with one orbit type `G/K`, `C` a
  compact subset of `W/G` with `dim C ≤ n`, and `g` an equivariant map to `Y` given over an open
  subset `O` of `W/G`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < n`, there is an equivariant
  map to `Y` over `C` which is equivariantly homotopic to `g` over a given closed subset
  `D ⊆ C ∩ O`.
* `TopComb.IsGENR.exists_extension_of_oneType`: let `(M, A)` be a pair of compact `G`-ENRs such that
  all points of `M ∖ A` have type `G/K` and `dim (M ∖ A)/G ≤ n`. With the same condition on `Y^K`
  every equivariant map `A → Y` extends to `M`.

There is no local condition on `Y`. The proof uses that `W/G` is a Euclidean neighborhood retract:
the inclusion `C → W/G` is homotopic to a map through a polyhedron of dimension at most `n`, and by
the covering homotopy theorem of Palais the homotopy is covered by an equivariant homotopy.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

local notation "I" => unitInterval

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {K : Subgroup G}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Equivariant maps over a compact set of orbits of one type.** Let `W` be a `G`-ENR with one
orbit type `G/K`, `C ⊆ W/G` compact with `dim C ≤ n`, `D ⊆ C` closed, `O` an open neighbourhood of
`D`, and `g` an equivariant map to `Y` defined over `O`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for
`i < n`, then there is an equivariant map `F` to `Y` defined over `C`, and an equivariant homotopy
over `D` from `g` to `F`. -/
theorem IsGENR.exists_map_homotopic_over (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {W : Type v} [TopologicalSpace W] [MulAction G W] (hW : IsGENR G W)
    (htype : ∀ w : W, orbitTypeOf G w = OrbitType.mk K) {C D O : Set (orbitRel.Quotient G W)}
    (hC : IsCompact C) {n : ℕ} (hn : HasCoveringDimLE C n) (hD : IsClosed D) (hDC : D ⊆ C)
    (hO : IsOpen O) (hDO : D ⊆ O) (hY : IsConnBelow n (MulAction.fixedPoints K Y))
    {g : W → Y} (hg : ContinuousOn g (Quotient.mk (orbitRel G W) ⁻¹' O))
    (hgG : ∀ (a : G) w, Quotient.mk (orbitRel G W) w ∈ O → g (a • w) = a • g w) :
    ∃ (F : W → Y) (H : W × I → Y), ContinuousOn F (Quotient.mk (orbitRel G W) ⁻¹' C) ∧
      (∀ (a : G) w, Quotient.mk (orbitRel G W) w ∈ C → F (a • w) = a • F w) ∧
      ContinuousOn H ((Quotient.mk (orbitRel G W) ⁻¹' D) ×ˢ univ) ∧
      (∀ (a : G) w t, Quotient.mk (orbitRel G W) w ∈ D → H (a • w, t) = a • H (w, t)) ∧
      ∀ w, Quotient.mk (orbitRel G W) w ∈ D → H (w, 0) = g w ∧ H (w, 1) = F w := by
  classical
  have := hG.isTopologicalGroup
  rcases isEmpty_or_nonempty W with hE | ⟨⟨w₀⟩⟩
  · exact ⟨g, fun p ↦ g p.1, continuousOn_of_forall_continuousAt fun w ↦ hE.elim w,
      fun _ w ↦ hE.elim w, continuousOn_of_forall_continuousAt fun p ↦ hE.elim p.1,
      fun _ w ↦ hE.elim w, fun w ↦ hE.elim w⟩
  have := hW.continuousSMul
  have := hW.isENR.metrizableSpace
  have hZ : IsENR (orbitRel.Quotient G W) := hW.isENR_orbitSpace hG
  have : Nonempty (orbitRel.Quotient G W) := ⟨Quotient.mk _ w₀⟩
  obtain ⟨m, S, p, r, k, hS, hSf, hr, hp, hk0, hk1, hkO, hSO⟩ :=
    hZ.exists_polyhedral_domination hC hn hD hDC hO hDO
  -- the map over the polyhedron
  let S₀ : Set (Finset (Fin m)) := {σ ∈ S | MapsTo r (simplexFace σ) O}
  have hS₀ : ∀ q ∈ orbitsOver (G := G) (W := W) r S₀, Quotient.mk (orbitRel G W) q.2 ∈ O := by
    rintro q ⟨h1, h2⟩
    obtain ⟨σ, hσ, hq⟩ := mem_simplexUnion.1 h1
    exact h2 ▸ hσ.2 hq
  obtain ⟨Φ, hΦ, hΦG, hΦg⟩ := exists_extension_orbitsOver (G := G) (W := W) (Y := Y) hG htype hY hS
    hSf (sep_subset S _) (fun σ hσ τ hτ hne ↦ ⟨hSf σ hσ.1 τ hτ hne,
      hσ.2.mono_left (simplexFace_mono hτ)⟩) hr (Φ := fun q ↦ g q.2)
    (hg.comp continuousOn_snd hS₀) fun a t w h ↦ hgG a w (hS₀ _ h)
  -- the covering homotopy
  let X : SubMulAction G W := ⟨Quotient.mk (orbitRel G W) ⁻¹' C, fun a w hw ↦ by
    rw [mem_preimage, quotient_mk_orbitRel_smul]; exact hw⟩
  have : MetrizableSpace X := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace (orbitRel.Quotient G X) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  let inc : EquivariantMap G X W := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩
  let j : orbitRel.Quotient G X → C := fun q ↦ ⟨orbitSpaceMap inc inc.map_smul q, by
    induction q using Quotient.inductionOn with
    | h x => exact x.2⟩
  have hj : Continuous j := (continuous_orbitSpaceMap inc.continuous _).subtype_mk _
  have hall : ∀ q : orbitRel.Quotient G W, orbitStructure G q = OrbitType.mk K := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h w => exact htype w
  have hallX : ∀ q : orbitRel.Quotient G X, orbitStructure G q = OrbitType.mk K := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h x =>
      refine Eq.trans ?_ (htype (x : W))
      exact congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x)
  obtain ⟨κ, hκG, hκ, hκ0⟩ := exists_covering_homotopy hG (fun U _ ↦ inferInstance) inc
    (k.comp ⟨fun q ↦ (j q.1, q.2), by fun_prop⟩) (fun q t ↦ (hall _).trans (hallX q).symm)
    (fun q ↦ hk0 (j q))
  have hκ' : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C) t,
      Quotient.mk (orbitRel G W) (κ (⟨w, hw⟩, t)) = k (⟨Quotient.mk _ w, hw⟩, t) :=
    fun w hw t ↦ hκ ⟨w, hw⟩ t
  have hpair : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C),
      (p ⟨Quotient.mk _ w, hw⟩, κ (⟨w, hw⟩, 1)) ∈ orbitsOver r S := fun w hw ↦
    ⟨hp _, (hκ' w hw 1).trans (hk1 _)⟩
  let F : W → Y := fun w ↦ if hw : Quotient.mk (orbitRel G W) w ∈ C then
    Φ (p ⟨Quotient.mk _ w, hw⟩, κ (⟨w, hw⟩, 1)) else g w
  have hF : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C),
      F w = Φ (p ⟨Quotient.mk _ w, hw⟩, κ (⟨w, hw⟩, 1)) := fun w hw ↦ dite_eq_left hw
  let H : W × I → Y := fun q ↦ if hw : Quotient.mk (orbitRel G W) q.1 ∈ C then
    g (κ (⟨q.1, hw⟩, q.2)) else g q.1
  have hH : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C) t,
      H (w, t) = g (κ (⟨w, hw⟩, t)) := fun w hw t ↦ dite_eq_left hw
  have hκO : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ D) t,
      Quotient.mk (orbitRel G W) (κ (⟨w, hDC hw⟩, t)) ∈ O := fun w hw t ↦ by
    rw [hκ' w (hDC hw)]
    exact hkO ⟨_, hDC hw⟩ hw t
  have hκG' : ∀ (a : G) (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C)
      (hw' : Quotient.mk (orbitRel G W) (a • w) ∈ C) t,
      κ (⟨a • w, hw'⟩, t) = a • κ (⟨w, hw⟩, t) := fun a w hw _ t ↦ hκG a ⟨w, hw⟩ t
  have hsm : ∀ {E : Set (orbitRel.Quotient G W)} (a : G) {w : W},
      Quotient.mk (orbitRel G W) w ∈ E → Quotient.mk (orbitRel G W) (a • w) ∈ E :=
    fun a w h ↦ by rwa [quotient_mk_orbitRel_smul]
  refine ⟨F, H, ?_, fun a w hw ↦ ?_, ?_, fun a w t hw ↦ ?_, fun w hw ↦ ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Quotient.mk (orbitRel G W) ⁻¹' C).domRestrict F = fun x : X ↦
        Φ (p (j (Quotient.mk _ x)), κ (x, 1)) := funext fun x ↦ hF x x.2
    rw [this]
    exact hΦ.comp_continuous (((p.continuous.comp (hj.comp continuous_quotient_mk'))).prodMk
      (by fun_prop)) fun x ↦ hpair x x.2
  · have h1 : (⟨Quotient.mk _ (a • w), hsm a hw⟩ : C) = ⟨Quotient.mk _ w, hw⟩ :=
      Subtype.ext (quotient_mk_orbitRel_smul a w)
    rw [hF _ (hsm a hw), hF _ hw, hκG' a w hw, h1]
    exact hΦG a _ _ (hpair w hw)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : ((Quotient.mk (orbitRel G W) ⁻¹' D) ×ˢ (univ : Set I)).domRestrict H =
        fun q ↦ g (κ (⟨q.1.1, hDC q.2.1⟩, q.1.2)) := funext fun q ↦ hH q.1.1 (hDC q.2.1) q.1.2
    rw [this]
    refine hg.comp_continuous (κ.continuous.comp ?_) fun q ↦ hκO q.1.1 q.2.1 q.1.2
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  · rw [hH _ (hDC (hsm a hw)), hH _ (hDC hw), hκG' a w (hDC hw)]
    exact hgG a _ (hκO w hw t)
  · rw [hH w (hDC hw), hκ0]
    rfl
  · rw [hH w (hDC hw), hF w (hDC hw)]
    obtain ⟨σ, hσ, hpσ, hσO⟩ := hSO ⟨_, hDC hw⟩ hw
    exact (hΦg (x := (p ⟨_, hDC hw⟩, κ (⟨w, hDC hw⟩, 1)))
      ⟨mem_simplexUnion.2 ⟨σ, ⟨hσ, hσO⟩, hpσ⟩, (hpair w (hDC hw)).2⟩).symm

/-- **Extension over one orbit type** (compare T. tom Dieck, *Transformation Groups*, II (3.15) and
II.4, where the spaces are `G`-complexes). Let `M` be a compact `G`-ENR for a compact Lie group `G`,
and `A` a closed invariant subspace which is a `G`-ENR, such that all points of `M ∖ A` have type
`G/K` and `dim (M ∖ A)/G ≤ n`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < n`, then every
equivariant map `A → Y` extends to an equivariant map `M → Y`. -/
theorem IsGENR.exists_extension_of_oneType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {M : Type v} [TopologicalSpace M] [CompactSpace M] [MulAction G M] (hM : IsGENR G M)
    (A : SubMulAction G M) (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (htype : ∀ x ∉ A, orbitTypeOf G x = OrbitType.mk K) {n : ℕ}
    (hn : HasCoveringDimLE (Quotient.mk (orbitRel G M) '' (A : Set M)ᶜ :
      Set (orbitRel.Quotient G M)) n)
    (hY : IsConnBelow n (MulAction.fixedPoints K Y)) {f : M → Y} (hf : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ x ∈ A, f (g • x) = g • f x) :
    ∃ F : C(M, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ EqOn F f A := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  -- extension to a neighbourhood
  obtain ⟨V, h, hV, hVG, hAV, hh, -, -, hh1, hhA, hhG⟩ := hM.exists_deformation_near hG A hA hAG
    isOpen_univ (fun _ _ _ ↦ mem_univ _) (subset_univ _)
  let f' : M → Y := fun x ↦ f (h (x, 1))
  have hf' : ContinuousOn f' V := hf.comp (hh.comp (by fun_prop) fun x hx ↦ ⟨hx, mem_univ _⟩) hh1
  have hf'G : ∀ (g : G), ∀ x ∈ V, f' (g • x) = g • f' x := fun g x hx ↦ by
    change f (h (g • x, 1)) = _
    rw [hhG g x hx, hfG g _ (hh1 x hx)]
  have hf'A : EqOn f' f A := fun x hx ↦ congrArg f (hhA x hx 1)
  obtain ⟨u, huG, hu1, hu0⟩ := exists_invariant_cutoff hA (fun g x hx ↦ A.smul_mem g hx) hV hAV
  have huV : ∀ x, 0 < (u x : ℝ) → x ∈ V := fun x hx ↦ by
    by_contra h
    rw [hu0 x h] at hx
    exact lt_irrefl _ hx
  -- the open stratum
  let W : SubMulAction G M := ⟨(A : Set M)ᶜ, fun g x hx h ↦ hx (by
    simpa using A.smul_mem g⁻¹ h)⟩
  have hWo : IsOpen (W : Set M) := hA.isOpen_compl
  have hWG : IsGENR G W := hM.of_isOpen hG W hWo
  have hWA : ∀ x, (u x : ℝ) < 1 → x ∈ W := fun x hx hxA ↦ by
    rw [hu1 x hxA] at hx
    exact lt_irrefl _ hx
  let q : W → orbitRel.Quotient G W := Quotient.mk (orbitRel G W)
  have hq : Continuous q := continuous_quotient_mk'
  let v : orbitRel.Quotient G W → ℝ := Quotient.lift (fun w : W ↦ (u w : ℝ)) (by
    rintro _ w ⟨g, rfl⟩
    exact congrArg Subtype.val (huG g w))
  have hv : Continuous v := (continuous_subtype_val.comp
    (u.continuous.comp continuous_subtype_val)).quotient_lift _
  have hvq : ∀ w : W, v (q w) = u w := fun _ ↦ rfl
  let C : Set (orbitRel.Quotient G W) := {z | v z ≤ 3 / 4}
  let D : Set (orbitRel.Quotient G W) := {z | 1 / 2 ≤ v z ∧ v z ≤ 3 / 4}
  let O : Set (orbitRel.Quotient G W) := {z | 0 < v z}
  have hC : IsCompact C := by
    have h1 : IsCompact {x : M | (u x : ℝ) ≤ 3 / 4} :=
      (isClosed_le (by fun_prop) continuous_const).isCompact
    have h2 : IsCompact {w : W | (u w : ℝ) ≤ 3 / 4} := by
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      convert h1 using 1
      ext x
      refine ⟨?_, fun hx ↦ ⟨⟨x, hWA x (lt_of_le_of_lt hx (by norm_num))⟩, hx, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
    convert h2.image hq using 1
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep z
      exact ⟨w, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  have hdim : HasCoveringDimLE C n := by
    have h1 := isEmbedding_orbitSpaceMap_subtype W
    have h2 : ∀ z, orbitSpaceMap ((↑) : W → M) (fun g s => SubMulAction.val_smul g s) z ∈
        (Quotient.mk (orbitRel G M) '' (A : Set M)ᶜ : Set (orbitRel.Quotient G M)) := fun z ↦ by
      induction z using Quotient.inductionOn with
      | h w => exact ⟨w, w.2, rfl⟩
    have h3 : IsEmbedding fun z : C ↦ (⟨_, h2 z⟩ :
        (Quotient.mk (orbitRel G M) '' (A : Set M)ᶜ : Set (orbitRel.Quotient G M))) :=
      (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 (h1.comp IsEmbedding.subtypeVal)
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
    exact h3.hasCoveringDimLE hn
  obtain ⟨F₁, H, hF₁, hF₁G, hH, hHG, hH01⟩ := hWG.exists_map_homotopic_over (Y := Y) hG
    (K := K) (fun w ↦ (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul w)).trans
      (htype w w.2)) hC hdim (D := D) (O := O)
    ((isClosed_le continuous_const hv).inter (isClosed_le hv continuous_const))
    (fun z hz ↦ hz.2) (isOpen_lt continuous_const hv)
    (fun z hz ↦ lt_of_lt_of_le (by norm_num) hz.1) hY (g := fun w ↦ f' w)
    (hf'.comp continuous_subtype_val.continuousOn fun w hw ↦ huV w hw)
    fun a w hw ↦ hf'G a w (huV w hw)
  -- the pieces
  let L : M → Y := fun x ↦
    if h1 : (u x : ℝ) ≤ 1 / 2 then F₁ ⟨x, hWA x (lt_of_le_of_lt h1 (by norm_num))⟩
    else if h2 : (u x : ℝ) ≤ 3 / 4 then
      H (⟨x, hWA x (lt_of_le_of_lt h2 (by norm_num))⟩, projIcc 0 1 zero_le_one (3 - 4 * (u x : ℝ)))
    else f' x
  have hL1 : ∀ x (h1 : (u x : ℝ) ≤ 1 / 2), L x = F₁ ⟨x, hWA x (lt_of_le_of_lt h1 (by norm_num))⟩ :=
    fun x h1 ↦ dite_eq_left h1
  have hL2 : ∀ x, 1 / 2 ≤ (u x : ℝ) → ∀ h2 : (u x : ℝ) ≤ 3 / 4,
      L x = H (⟨x, hWA x (lt_of_le_of_lt h2 (by norm_num))⟩,
        projIcc 0 1 zero_le_one (3 - 4 * (u x : ℝ))) := fun x h1 h2 ↦ by
    rcases h1.eq_or_lt with h | h
    · have e : 3 - 4 * (u x : ℝ) = 1 := by linarith
      rw [hL1 x h.ge, e, projIcc_right]
      exact (hH01 ⟨x, hWA x (lt_of_le_of_lt h2 (by norm_num))⟩ ⟨h1, h2⟩).2.symm
    · exact (dite_eq_right (not_le.2 h)).trans (dite_eq_left h2)
  have hL3 : ∀ x, 3 / 4 ≤ (u x : ℝ) → L x = f' x := fun x h1 ↦ by
    rcases h1.eq_or_lt with h | h
    · have e : 3 - 4 * (u x : ℝ) = 0 := by linarith
      rw [hL2 x (by rw [← h]; norm_num) h.ge, e, projIcc_left]
      exact (hH01 ⟨x, hWA x (by rw [← h]; norm_num)⟩
        ⟨by change 1 / 2 ≤ (u x : ℝ); rw [← h]; norm_num, h.ge⟩).1
    · exact (dite_eq_right (by linarith)).trans (dite_eq_right (not_le.2 h))
  have hcu : Continuous fun x ↦ (u x : ℝ) := by fun_prop
  have c1 : IsClosed {x | (u x : ℝ) ≤ 1 / 2} := isClosed_le hcu continuous_const
  have c2 : IsClosed {x | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4} :=
    (isClosed_le continuous_const hcu).inter (isClosed_le hcu continuous_const)
  have c3 : IsClosed {x | 3 / 4 ≤ (u x : ℝ)} := isClosed_le continuous_const hcu
  have hL : Continuous L := by
    have k1 : ContinuousOn L {x | (u x : ℝ) ≤ 1 / 2} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {x | (u x : ℝ) ≤ 1 / 2}.domRestrict L = fun x : {x : M | (u x : ℝ) ≤ 1 / 2} ↦
          F₁ ⟨x, hWA x (lt_of_le_of_lt x.2 (by norm_num))⟩ := funext fun x ↦ hL1 x x.2
      rw [this]
      exact hF₁.comp_continuous (continuous_subtype_val.subtype_mk _) fun x ↦
        x.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    have k2 : ContinuousOn L {x | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {x | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4}.domRestrict L =
          fun x : {x : M | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4} ↦
          H (⟨x, hWA x (lt_of_le_of_lt x.2.2 (by norm_num))⟩,
            projIcc 0 1 zero_le_one (3 - 4 * (u x : ℝ))) := funext fun x ↦ hL2 x x.2.1 x.2.2
      rw [this]
      exact hH.comp_continuous ((continuous_subtype_val.subtype_mk _).prodMk
        (continuous_projIcc.comp (by fun_prop))) fun x ↦ ⟨x.2, mem_univ _⟩
    have k3 : ContinuousOn L {x | 3 / 4 ≤ (u x : ℝ)} :=
      (hf'.mono fun x hx ↦ huV x (lt_of_lt_of_le (by norm_num) hx)).congr hL3
    have := (k1.union_of_isClosed (k2.union_of_isClosed k3 c2 c3) c1 (c2.union c3))
    rw [← continuousOn_univ]
    refine this.mono fun x _ ↦ ?_
    rcases le_total (u x : ℝ) (1 / 2) with h | h
    · exact Or.inl h
    · rcases le_total (u x : ℝ) (3 / 4) with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr h')
  refine ⟨⟨L, hL⟩, fun g x ↦ ?_, fun x hx ↦ ?_⟩
  · change L (g • x) = g • L x
    have hug : (u (g • x) : ℝ) = u x := congrArg Subtype.val (huG g x)
    rcases le_total (u x : ℝ) (1 / 2) with h | h
    · rw [hL1 _ (hug.trans_le h), hL1 x h]
      exact hF₁G g ⟨x, hWA x (lt_of_le_of_lt h (by norm_num))⟩
        (h.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))
    · rcases le_total (u x : ℝ) (3 / 4) with h' | h'
      · have e : 3 - 4 * (u (g • x) : ℝ) = 3 - 4 * (u x : ℝ) := by rw [hug]
        rw [hL2 _ (h.trans_eq hug.symm) (hug.trans_le h'), hL2 x h h', e]
        exact hHG g ⟨x, hWA x (lt_of_le_of_lt h' (by norm_num))⟩ _ ⟨h, h'⟩
      · rw [hL3 _ (h'.trans_eq hug.symm), hL3 x h']
        exact hf'G g x (huV x (lt_of_lt_of_le (by norm_num) h'))
  · refine (hL3 x ?_).trans (hf'A hx)
    rw [hu1 x hx]
    norm_num

end TopComb
