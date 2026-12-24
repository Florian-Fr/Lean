module

public import TopComb.EquivariantRetracts.StrataExtension.PolyhedralDomination
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.Homotopy.Sphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity

/-!
# Equivariant maps over a polyhedron of orbits

Let `G` be a compact Lie group, `W` a `G`-space with one orbit type `G/K` and `r : T → W/G` a map
from a finite polyhedron `T`. The pull-back of `W` along `r` is the space of all `(t, w)` with
`t ∈ T` and `r t = G w` (`TopComb.orbitsOver`).

* `TopComb.exists_section_simplexFace`: over a simplex the pull-back has a section with values in
  the points with isotropy group `K`. The simplex is contractible, and pull-backs along homotopic
  maps are isomorphic by the covering homotopy theorem of Palais.
* `TopComb.exists_extension_orbitsOver`: if `dim T ≤ n`, `Y^K` is nonempty and `πᵢ(Y^K) = 0` for
  `i < n`, then an equivariant map to `Y` on the part over a subcomplex extends to the pull-back.
  The extension is made simplex by simplex.
* `TopologicalSpace.IsConnBelow.nullhomotopic_sphere`: maps from spheres of small dimension to an
  `(n - 1)`-connected space are null-homotopic.
-/

@[expose] public section

open Set Topology Metric MulAction

local notation "I" => unitInterval

/-- Every map `Sᵏ → X` with `k < n` is null-homotopic if `X` is nonempty and `πᵢ(X) = 0` for
`i < n`. The case `k = 0` is included. -/
theorem TopologicalSpace.IsConnBelow.nullhomotopic_sphere {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (h : TopologicalSpace.IsConnBelow n X) (hk : k < n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) : f.Nullhomotopic := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : Subsingleton (ZerothHomotopy X) := by
      obtain ⟨x⟩ := h.1
      have := h.2 x 0 hk
      exact (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).symm.subsingleton
    rw [ContinuousMap.nullhomotopic_iff_exists_extension_closedBall]
    let e : EuclideanSpace ℝ (Fin (0 + 1)) := EuclideanSpace.single 0 1
    have he : e ∈ sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := by simp [e]
    have he' : -e ∈ sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := by simp [e]
    obtain ⟨γ⟩ : Joined (f ⟨-e, he'⟩) (f ⟨e, he⟩) := Quotient.exact
      (Subsingleton.elim (α := ZerothHomotopy X) _ _)
    have hF : ∀ i : Fin (0 + 1), i = 0 := fun i ↦ Fin.eq_zero i
    refine ⟨⟨fun x ↦ γ.extend ((x.1 0 + 1) / 2), by fun_prop⟩, fun x ↦ ?_⟩
    have h1 : |x.1 0| = 1 := by
      have := mem_sphere_zero_iff_norm.1 x.2
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at this
    have hx : ∀ c : ℝ, x.1 0 = c → x.1 = EuclideanSpace.single 0 c := fun c hc ↦ by
      ext i
      rw [hF i, hc]
      simp
    rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
    · have : x = ⟨e, he⟩ := Subtype.ext (hx 1 h2)
      change γ.extend ((x.1 0 + 1) / 2) = _
      rw [h2, this]
      norm_num
    · have : x = ⟨-e, he'⟩ := Subtype.ext ((hx (-1) h2).trans (by ext i; rw [hF i]; simp [e]))
      change γ.extend ((x.1 0 + 1) / 2) = _
      rw [h2, this]
      norm_num
  · have : NeZero k := ⟨hk0.ne'⟩
    exact TopComb.nullhomotopic_of_subsingleton_euclidean f (h.2 _ k hk)

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {W : Type v} [TopologicalSpace W] [MulAction G W] {ι : Type*} {K : Subgroup G}

theorem convex_simplexFace (σ : Finset ι) : Convex ℝ (simplexFace σ) := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), fun i hi ↦ ?_, ?_⟩
  · simp [hx1 i hi, hy1 i hi]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx2, hy2, mul_one, hab]

theorem isCompact_simplexFace (σ : Finset ι) : IsCompact (simplexFace σ) := by
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_simplexFace σ) fun w hw i _ ↦ ⟨hw.1 i, ?_⟩
  by_cases hi : i ∈ σ
  · rw [← hw.2.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) hi
  · rw [hw.2.1 i hi]
    exact zero_le_one

/-- A point of a simplex with all coordinates of `σ` different from zero lies in no simplex which
does not contain `σ`. -/
theorem subset_of_mem_simplexFace {σ τ : Finset ι} {w : ι → ℝ} (hτ : w ∈ simplexFace τ)
    (hσ : ∀ i ∈ σ, w i ≠ 0) : σ ⊆ τ := fun i hi ↦ by
  by_contra h
  exact hσ i hi (hτ.2.1 i h)

/-- The points `(t, w)` of the pull-back of `W` along `r`, a map to the orbit space of `W`, with `t`
in the union of the simplices of `S`. -/
def orbitsOver (r : (ι → ℝ) → orbitRel.Quotient G W) (S : Set (Finset ι)) : Set ((ι → ℝ) × W) :=
  {p | p.1 ∈ simplexUnion S ∧ Quotient.mk (orbitRel G W) p.2 = r p.1}

omit [TopologicalSpace G] [TopologicalSpace W] in
theorem smul_mem_orbitsOver {r : (ι → ℝ) → orbitRel.Quotient G W} {S : Set (Finset ι)}
    {t : ι → ℝ} {w : W} (h : (t, w) ∈ orbitsOver r S) (g : G) : (t, g • w) ∈ orbitsOver r S :=
  ⟨h.1, (quotient_mk_orbitRel_smul g w).trans h.2⟩

omit [TopologicalSpace G] [TopologicalSpace W] in
theorem orbitsOver_mono (r : (ι → ℝ) → orbitRel.Quotient G W) {S S' : Set (Finset ι)}
    (h : S ⊆ S') : orbitsOver r S ⊆ orbitsOver r S' :=
  fun _ hp ↦ ⟨simplexUnion_mono h hp.1, hp.2⟩

theorem isClosed_simplexUnion [Finite ι] (S : Set (Finset ι)) : IsClosed (simplexUnion S) :=
  S.toFinite.isClosed_biUnion fun σ _ ↦ isClosed_simplexFace σ

variable [CompactSpace G] [ContinuousSMul G W] [T2Space W]

theorem isClosed_orbitsOver [Finite ι] {r : (ι → ℝ) → orbitRel.Quotient G W} {S : Set (Finset ι)}
    (hr : ContinuousOn r (simplexUnion S)) : IsClosed (orbitsOver r S) := by
  have : T2Space (orbitRel.Quotient G W) := t2Space_orbitRel_quotient
  have h1 : IsClosed ((simplexUnion S) ×ˢ (univ : Set W)) :=
    (isClosed_simplexUnion S).prod isClosed_univ
  have h2 : ContinuousOn (fun p : (ι → ℝ) × W ↦ (Quotient.mk (orbitRel G W) p.2, r p.1))
      ((simplexUnion S) ×ˢ (univ : Set W)) :=
    (continuous_quotient_mk'.comp continuous_snd).continuousOn.prodMk
      (hr.comp continuousOn_fst fun p hp ↦ hp.1)
  convert h2.preimage_isClosed_of_isClosed h1 (isClosed_diagonal (X := orbitRel.Quotient G W))
    using 1
  ext p
  simp [orbitsOver]

/-- **Sections over a simplex.** Let all orbits of `W` have type `G/K`, for a compact Lie group `G`,
and let `r` be a map from a simplex to `W/G`. Then `r` lifts to a map to `W` whose values have the
isotropy group `K`. -/
theorem exists_section_simplexFace [Finite ι] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hW : ∀ w : W, orbitTypeOf G w = OrbitType.mk K) {σ : Finset ι} (hσ : (simplexFace σ).Nonempty)
    {r : (ι → ℝ) → orbitRel.Quotient G W} (hr : ContinuousOn r (simplexFace σ)) :
    ∃ s : (ι → ℝ) → W, ContinuousOn s (simplexFace σ) ∧
      ∀ t ∈ simplexFace σ, Quotient.mk (orbitRel G W) (s t) = r t ∧ stabilizer G (s t) = K := by
  classical
  obtain ⟨v, hv⟩ := hσ
  obtain ⟨w₀, hw₀, hK⟩ : ∃ w₀ : W, Quotient.mk (orbitRel G W) w₀ = r v ∧
      stabilizer G w₀ = K := by
    obtain ⟨w, hw⟩ := Quotient.exists_rep (r v)
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hW w)
    exact ⟨a • w, (quotient_mk_orbitRel_smul a w).trans hw, by
      rw [stabilizer_smul_eq_stabilizer_map_conj, ha]⟩
  let f₀ : C(simplexFace σ, orbitRel.Quotient G W) := ContinuousMap.const _ (r v)
  let f₁ : C(simplexFace σ, orbitRel.Quotient G W) := ⟨fun t ↦ r t, hr.domRestrict⟩
  have hc : Continuous fun p : I × simplexFace σ ↦ r ((1 - (p.1 : ℝ)) • v + (p.1 : ℝ) • p.2) :=
    hr.comp_continuous (by fun_prop) fun p ↦
      convex_simplexFace σ hv p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  let H : ContinuousMap.Homotopy f₀ f₁ :=
    { toFun := fun p ↦ r ((1 - (p.1 : ℝ)) • v + (p.1 : ℝ) • p.2)
      continuous_toFun := hc
      map_zero_left := fun t ↦ by
        change r _ = r v
        simp
      map_one_left := fun t ↦ by
        change r _ = r t
        simp }
  have hall : ∀ q : orbitRel.Quotient G W, orbitStructure G q = OrbitType.mk K := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h w => exact hW w
  obtain ⟨Θ, hΘ⟩ := exists_equivariantHomeomorph_pullback_of_homotopy hG
    (fun U _ ↦ inferInstance) (fun _ ↦ OrbitType.mk K) H fun _ _ ↦ hall _
  let j : simplexFace σ → Pullback f₀ := fun t ↦ Pullback.mk t w₀ hw₀.symm
  have hj : Continuous j := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  let s : simplexFace σ → W := fun t ↦ Pullback.snd f₁ (Θ (j t))
  have hs : Continuous s := (Pullback.snd f₁).continuous.comp (Θ.toHomeomorph.continuous.comp hj)
  refine ⟨fun t ↦ if ht : t ∈ simplexFace σ then s ⟨t, ht⟩ else w₀, ?_, fun t ht ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hs using 1
    exact funext fun t ↦ dite_eq_left t.2
  · have h1 : (if ht : t ∈ simplexFace σ then s ⟨t, ht⟩ else w₀) = s ⟨t, ht⟩ := dite_eq_left ht
    beta_reduce
    rw [h1]
    constructor
    · change _ = f₁ ⟨t, ht⟩
      have h2 : Pullback.fst f₁ (Θ (j ⟨t, ht⟩)) = ⟨t, ht⟩ := hΘ _
      have h3 := Pullback.apply_fst (h := f₁) (Θ (j ⟨t, ht⟩))
      rw [h2] at h3
      exact h3.symm
    · change stabilizer G (Pullback.snd f₁ (Θ (j ⟨t, ht⟩))) = K
      rw [← Pullback.stabilizer_eq, ← hK]
      have h2 : stabilizer G (j ⟨t, ht⟩) = stabilizer G w₀ := Pullback.stabilizer_eq _
      rw [← h2]
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Θ.map_smul]
      exact Θ.toHomeomorph.injective.eq_iff

section Extension

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- Extension over one simplex: if an equivariant map is given over a subcomplex which contains all
proper faces of `σ`, but not `σ`, it extends over the simplex `σ`. -/
private theorem exists_extension_insert [Finite ι]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hW : ∀ w : W, orbitTypeOf G w = OrbitType.mk K) {n : ℕ}
    (hY : TopologicalSpace.IsConnBelow n (fixedPoints K Y)) {S : Set (Finset ι)} {σ : Finset ι}
    (hne : σ.Nonempty) (hcard : σ.card ≤ n + 1) (hSf : ∀ ρ ∈ S, ∀ τ ⊆ ρ, τ.Nonempty → τ ∈ S)
    (hσS : σ ∉ S) (hσf : ∀ τ ⊂ σ, τ.Nonempty → τ ∈ S) {r : (ι → ℝ) → orbitRel.Quotient G W}
    (hr : ContinuousOn r (simplexUnion (insert σ S))) {Φ : (ι → ℝ) × W → Y}
    (hΦ : ContinuousOn Φ (orbitsOver r S))
    (hΦG : ∀ (g : G) t w, (t, w) ∈ orbitsOver r S → Φ (t, g • w) = g • Φ (t, w)) :
    ∃ Ψ : (ι → ℝ) × W → Y, ContinuousOn Ψ (orbitsOver r (insert σ S)) ∧
      (∀ (g : G) t w, (t, w) ∈ orbitsOver r (insert σ S) → Ψ (t, g • w) = g • Ψ (t, w)) ∧
      EqOn Ψ Φ (orbitsOver r S) := by
  classical
  have hσ' : simplexFace σ ⊆ simplexUnion (insert σ S) :=
    simplexFace_subset_simplexUnion (mem_insert _ _)
  have hne' : (simplexFace σ).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨Pi.single i 1, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · exact Pi.single_eq_of_ne (fun h : j = i ↦ hj (h ▸ hi)) _
    · rw [Finset.sum_pi_single']
      exact ite_eq_left hi
  obtain ⟨s, hs, hsr⟩ := exists_section_simplexFace hG hW hne' (hr.mono hσ')
  -- the boundary of the simplex
  let B : Set (ι → ℝ) := {t ∈ simplexFace σ | ∃ i ∈ σ, t i = 0}
  have hBS : ∀ t ∈ B, t ∈ simplexUnion S := by
    rintro t ⟨ht, i, hi, hti⟩
    have h1 := mem_simplexFace_erase ht hti
    exact mem_simplexUnion.2 ⟨_, hσf _ (Finset.erase_ssubset hi) (simplexFace_nonempty_of_mem h1),
      h1⟩
  have hSB : ∀ t ∈ simplexFace σ, t ∈ simplexUnion S → t ∈ B := fun t ht htS ↦ by
    refine ⟨ht, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨ρ, hρ, htρ⟩ := mem_simplexUnion.1 htS
    exact hσS (hSf ρ hρ σ (subset_of_mem_simplexFace htρ h) hne)
  have hsB : ∀ t ∈ B, (t, s t) ∈ orbitsOver r S := fun t ht ↦ ⟨hBS t ht, (hsr t ht.1).1⟩
  have hfix : ∀ t ∈ B, Φ (t, s t) ∈ fixedPoints K Y := fun t ht k ↦ by
    have hk : (k : G) • s t = s t := by
      have : (k : G) ∈ stabilizer G (s t) := (hsr t ht.1).2 ▸ k.2
      exact this
    change (k : G) • Φ (t, s t) = _
    rw [← hΦG _ _ _ (hsB t ht), hk]
  obtain ⟨y₀⟩ := hY.1
  let g₀ : (ι → ℝ) → fixedPoints K Y := fun t ↦
    if ht : Φ (t, s t) ∈ fixedPoints K Y then ⟨_, ht⟩ else y₀
  have hg₀ : ∀ t ∈ B, (g₀ t : Y) = Φ (t, s t) := fun t ht ↦
    congrArg Subtype.val (dite_eq_left (hfix t ht))
  have hg₀c : ContinuousOn g₀ B := by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun t ↦ Φ (t, s t)) ?_ hg₀
    exact hΦ.comp (continuousOn_id.prodMk (hs.mono fun t ht ↦ ht.1)) hsB
  -- the map on the section
  obtain ⟨φ, hφ, hφB⟩ : ∃ φ : (ι → ℝ) → fixedPoints K Y, ContinuousOn φ (simplexFace σ) ∧
      EqOn φ g₀ B := by
    obtain ⟨k, hk⟩ | h1 : (∃ k, σ.card = k + 2) ∨ σ.card = 1 := by
      have := hne.card_pos
      rcases Nat.lt_or_ge σ.card 2 with h | h
      · exact Or.inr (by omega)
      · exact Or.inl ⟨σ.card - 2, by omega⟩
    · obtain ⟨φ, h1, -, h2⟩ := exists_extension_simplexFace hk (Subset.refl (univ : Set
        (fixedPoints K Y))) (fun f ↦ by
          let e : C((univ : Set (fixedPoints K Y)), fixedPoints K Y) :=
            ⟨Subtype.val, continuous_subtype_val⟩
          let e' : C(fixedPoints K Y, (univ : Set (fixedPoints K Y))) :=
            ⟨fun y ↦ ⟨y, mem_univ y⟩, by fun_prop⟩
          exact (hY.nullhomotopic_sphere (k := k) (by omega) (e.comp f)).comp_right e') hg₀c
        fun _ _ ↦ mem_univ _
      exact ⟨φ, h1, h2⟩
    · refine ⟨fun _ ↦ y₀, continuousOn_const, fun t ht ↦ ?_⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      obtain ⟨⟨-, -, h2⟩, j, hj, h3⟩ := ht
      rw [hi, Finset.sum_singleton] at h2
      rw [hi, Finset.mem_singleton] at hj
      rw [hj, h2] at h3
      exact (one_ne_zero h3).elim
  have hφΦ : ∀ t ∈ B, (φ t : Y) = Φ (t, s t) := fun t ht ↦ by rw [hφB ht, hg₀ t ht]
  -- the map over the simplex
  have hex : ∀ t ∈ simplexFace σ, ∀ w, Quotient.mk (orbitRel G W) w = r t →
      ∃ g : G, g • s t = w := fun t ht w hw ↦
    Quotient.exact (hw.trans (hsr t ht).1.symm)
  let F : (ι → ℝ) × W → Y := fun p ↦
    if h : ∃ g : G, g • s p.1 = p.2 then h.choose • (φ p.1 : Y) else y₀
  have hF : ∀ t ∈ simplexFace σ, ∀ g : G, F (t, g • s t) = g • (φ t : Y) := fun t ht g ↦ by
    have h : ∃ g' : G, g' • s t = g • s t := ⟨g, rfl⟩
    have h1 : F (t, g • s t) = h.choose • (φ t : Y) := dite_eq_left h
    have h2 : g⁻¹ * h.choose ∈ K := by
      rw [← (hsr t ht).2, mem_stabilizer_iff, mul_smul, h.choose_spec, inv_smul_smul]
    have h3 : (g⁻¹ * h.choose) • (φ t : Y) = φ t := (φ t).2 ⟨_, h2⟩
    rw [h1]
    conv_rhs => rw [← h3, ← mul_smul, mul_inv_cancel_left]
  have hFG : ∀ t ∈ simplexFace σ, ∀ (g : G) w, Quotient.mk (orbitRel G W) w = r t →
      F (t, g • w) = g • F (t, w) := fun t ht g w hw ↦ by
    obtain ⟨a, rfl⟩ := hex t ht w hw
    rw [smul_smul, hF t ht, hF t ht, mul_smul]
  have hFΦ : ∀ t ∈ B, ∀ w, Quotient.mk (orbitRel G W) w = r t → F (t, w) = Φ (t, w) := by
    intro t ht w hw
    obtain ⟨a, rfl⟩ := hex t ht.1 w hw
    rw [hF t ht.1, hΦG _ _ _ (hsB t ht), hφΦ t ht]
  let P : Set ((ι → ℝ) × W) := {p | p.1 ∈ simplexFace σ ∧ Quotient.mk (orbitRel G W) p.2 = r p.1}
  have : CompactSpace (simplexFace σ) := isCompact_iff_compactSpace.1 (isCompact_simplexFace σ)
  have hs' : Continuous fun t : simplexFace σ ↦ s t := hs.domRestrict
  let Q : G × simplexFace σ → P := fun p ↦ ⟨(p.2, p.1 • s p.2), p.2.2,
    (quotient_mk_orbitRel_smul _ _).trans (hsr p.2 p.2.2).1⟩
  have hQ : Continuous Q := Continuous.subtype_mk ((continuous_subtype_val.comp
    continuous_snd).prodMk (continuous_fst.smul (hs'.comp continuous_snd))) _
  have hQs : Function.Surjective Q := by
    rintro ⟨⟨t, w⟩, ht, hw⟩
    obtain ⟨a, ha⟩ := hex t ht w hw
    exact ⟨(a, ⟨t, ht⟩), Subtype.ext (Prod.ext rfl ha)⟩
  have hFc : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict, (hQ.isClosedMap.isQuotientMap hQ
      hQs).continuous_iff]
    have : (P.domRestrict F) ∘ Q = fun p : G × simplexFace σ ↦ p.1 • (φ p.2 : Y) :=
      funext fun p ↦ hF p.2 p.2.2 p.1
    rw [this]
    exact continuous_fst.smul ((continuous_subtype_val.comp hφ.domRestrict).comp continuous_snd)
  have hPeq : orbitsOver r (insert σ S) = P ∪ orbitsOver r S := by
    ext p
    have : p.1 ∈ simplexUnion (insert σ S) ↔ p.1 ∈ simplexFace σ ∨ p.1 ∈ simplexUnion S := by
      rw [simplexUnion, biUnion_insert]
      rfl
    change _ ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [this, or_and_right]
  have hPc : IsClosed P := by
    have : P = orbitsOver r {σ} := by
      ext p
      simp [orbitsOver, P, simplexUnion]
    rw [this]
    exact isClosed_orbitsOver (hr.mono (simplexUnion_mono (by simp)))
  have hSc : IsClosed (orbitsOver r S) :=
    isClosed_orbitsOver (hr.mono (simplexUnion_mono (subset_insert _ _)))
  let Ψ : (ι → ℝ) × W → Y := fun p ↦ if p.1 ∈ simplexFace σ then F p else Φ p
  have hΨP : EqOn Ψ F P := fun p hp ↦ ite_eq_left hp.1
  have hΨS : EqOn Ψ Φ (orbitsOver r S) := fun p hp ↦ by
    by_cases h : p.1 ∈ simplexFace σ
    · exact (ite_eq_left h).trans (hFΦ p.1 (hSB _ h hp.1) p.2 hp.2)
    · exact ite_eq_right h
  refine ⟨Ψ, ?_, fun g t w htw ↦ ?_, hΨS⟩
  · rw [hPeq]
    exact (hFc.congr hΨP).union_of_isClosed (hΦ.congr hΨS) hPc hSc
  · rw [hPeq] at htw
    rcases htw with h | h
    · have h' : (t, g • w) ∈ P := ⟨h.1, (quotient_mk_orbitRel_smul g w).trans h.2⟩
      rw [hΨP h, hΨP h']
      exact hFG t h.1 g w h.2
    · rw [hΨS h, hΨS (smul_mem_orbitsOver h g)]
      exact hΦG g t w h

/-- **Extension over a polyhedron of orbits.** Let `G` be a compact Lie group, `W` a `G`-space all
of whose orbits have type `G/K`, `S` a finite complex of dimension at most `n`, `S₀` a subcomplex
and `r` a map from the polyhedron of `S` to `W/G`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for
`i < n`, then an equivariant map to `Y` from the part of the pull-back of `W` over `S₀` extends to
the pull-back of `W`. -/
theorem exists_extension_orbitsOver [Finite ι] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hW : ∀ w : W, orbitTypeOf G w = OrbitType.mk K) {n : ℕ}
    (hY : TopologicalSpace.IsConnBelow n (fixedPoints K Y)) {S S₀ : Set (Finset ι)}
    (hS : ∀ σ ∈ S, σ.Nonempty ∧ σ.card ≤ n + 1) (hSf : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S)
    (hS₀ : S₀ ⊆ S) (hS₀f : ∀ σ ∈ S₀, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S₀)
    {r : (ι → ℝ) → orbitRel.Quotient G W} (hr : ContinuousOn r (simplexUnion S))
    {Φ : (ι → ℝ) × W → Y} (hΦ : ContinuousOn Φ (orbitsOver r S₀))
    (hΦG : ∀ (g : G) t w, (t, w) ∈ orbitsOver r S₀ → Φ (t, g • w) = g • Φ (t, w)) :
    ∃ Ψ : (ι → ℝ) × W → Y, ContinuousOn Ψ (orbitsOver r S) ∧
      (∀ (g : G) t w, (t, w) ∈ orbitsOver r S → Ψ (t, g • w) = g • Ψ (t, w)) ∧
      EqOn Ψ Φ (orbitsOver r S₀) := by
  classical
  induction hN : (S \ S₀).ncard using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  rcases (S \ S₀).eq_empty_or_nonempty with h | h
  · rw [Subset.antisymm (sdiff_eq_empty.1 h) hS₀]
    exact ⟨Φ, hΦ, hΦG, fun _ _ ↦ rfl⟩
  -- a simplex of the largest dimension
  obtain ⟨σ, ⟨hσS, hσS₀⟩, hmax⟩ := (S \ S₀).toFinite.exists_maximalFor Finset.card _ h
  let S' := S \ {σ}
  have hS'S : S' ⊆ S := sdiff_subset
  have hins : insert σ S' = S := insert_sdiff_self_of_mem hσS
  have hS₀' : S₀ ⊆ S' := fun ρ hρ ↦ ⟨hS₀ hρ, fun h ↦ hσS₀ (h ▸ hρ)⟩
  have hS'f : ∀ ρ ∈ S', ∀ τ ⊆ ρ, τ.Nonempty → τ ∈ S' := fun ρ hρ τ hτ hne ↦ by
    refine ⟨hSf ρ hρ.1 τ hτ hne, fun h ↦ ?_⟩
    obtain rfl : τ = σ := h
    have hρ₀ : ρ ∉ S₀ := fun h ↦ hσS₀ (hS₀f ρ h τ hτ hne)
    have h1 := hmax ⟨hρ.1, hρ₀⟩ (Finset.card_le_card hτ)
    exact hρ.2 (Finset.eq_of_subset_of_card_le hτ h1).symm
  have hlt : (S' \ S₀).ncard < N := by
    rw [← hN]
    refine ncard_lt_ncard ⟨sdiff_subset_sdiff_left hS'S, fun h ↦ ?_⟩ (toFinite _)
    exact (h ⟨hσS, hσS₀⟩).1.2 rfl
  obtain ⟨Ψ, h1, h2, h3⟩ := ih _ hlt (S := S') (fun ρ hρ ↦ hS ρ hρ.1) hS'f
    hS₀' (hr.mono (simplexUnion_mono hS'S)) rfl
  obtain ⟨Ψ', h1', h2', h3'⟩ := exists_extension_insert hG hW hY (hS σ hσS).1 (hS σ hσS).2 hS'f
    (fun h ↦ h.2 rfl) (fun τ hτ hne ↦ ⟨hSf σ hσS τ hτ.1 hne, fun h ↦ hτ.ne h⟩) (hins ▸ hr) h1 h2
  rw [hins] at h1' h2'
  exact ⟨Ψ', h1', h2', fun p hp ↦ (h3' (orbitsOver_mono r hS₀' hp)).trans (h3 hp)⟩

end Extension

end TopComb
